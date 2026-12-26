/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Kernel
public import PartialSQG.Euler
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Normalization, velocity decomposition and smooth drift estimates

The inverse coefficient is the multiplier of the difference kernel at the
first coordinate vector. We verify absolute integrability and strict
positivity before using the real inverse.

The differenced far kernel annihilates constants. Moving the cutoff to
any smaller radius gives a smooth divergence-free drift, with the stated
logarithmic speed, gradient and Hessian bounds. Its time measurability
and spatial estimates give exactly the hypotheses of the Euler-step lemma.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set

theorem cBetaIntegrand_nonneg (β : ℝ) (x : X) : 0 ≤ cBetaIntegrand β x :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg (len_nonneg _) _)

theorem cBetaIntegrand_le_near (β : ℝ) (x : X) :
    cBetaIntegrand β x ≤ len x ^ (2 - β - 2) := by
  by_cases hx : x = 0
  · subst x
    have he : cBetaIntegrand β 0 = 0 := by simp [cBetaIntegrand]
    rw [he]
    exact Real.rpow_nonneg (len_nonneg _) _
  have hc : 1 - Real.cos x.1 ≤ len x ^ 2 := by
    rw [len_sq]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x.1), sq_nonneg x.1, sq_nonneg x.2]
  calc
    _ ≤ len x ^ 2 * len x ^ (-(2 + β)) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (len_nonneg _) _)
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_add (len_pos hx),
          show (2 : ℝ) + -(2 + β) = 2 - β - 2 by ring]

theorem cBetaIntegrand_le_far (β : ℝ) (x : X) :
    cBetaIntegrand β x ≤ 2 * len x ^ (-β - 2) := by
  unfold cBetaIntegrand
  rw [show -(2 + β) = -β - 2 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos x.1])
    (Real.rpow_nonneg (len_nonneg _) _)

theorem integrable_cBetaIntegrand {β : ℝ} (hβ : 0 < β) (hβ' : β < 2) :
    Integrable (cBetaIntegrand β) := by
  have hm : Measurable (cBetaIntegrand β) := by
    unfold cBetaIntegrand
    fun_prop
  have h₁ : IntegrableOn (cBetaIntegrand β) (ball (0 : X) 1) := by
    refine Integrable.mono' (integrableOn_len_ball (sub_pos.mpr hβ') zero_lt_one)
      hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (cBetaIntegrand_nonneg β x)]
    exact cBetaIntegrand_le_near β x
  have h₂ : IntegrableOn (cBetaIntegrand β) (ball (0 : X) 1)ᶜ := by
    refine Integrable.mono' ((integrableOn_len_ball_compl hβ zero_lt_one).const_mul 2)
      hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (cBetaIntegrand_nonneg β x)]
    exact cBetaIntegrand_le_far β x
  simpa using h₁.union h₂

theorem integral_cBetaIntegrand_pos {β : ℝ} (hβ : 0 < β) (hβ' : β < 2) :
    0 < ∫ x : X, cBetaIntegrand β x := by
  rw [integral_pos_iff_support_of_nonneg (cBetaIntegrand_nonneg β)
    (integrable_cBetaIntegrand hβ hβ')]
  let U : Set X := {x | Real.cos x.1 < 1}
  have ho : IsOpen U := isOpen_lt (Real.continuous_cos.comp continuous_fst) continuous_const
  have hu : U.Nonempty := ⟨(Real.pi, 0), by simp [U]⟩
  refine (ho.measure_pos volume hu).trans_le (measure_mono ?_)
  intro x hx
  change Real.cos x.1 < 1 at hx
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  exact (mul_pos (sub_pos.mpr hx) (Real.rpow_pos_of_pos (len_pos hn) (-(2 + β)))).ne'

theorem cBeta_pos {β : ℝ} (hβ : 0 < β) (hβ' : β < 2) : 0 < cBeta β :=
  inv_pos.mpr (integral_cBetaIntegrand_pos hβ hβ')

theorem cBeta_mul_integral {β : ℝ} (hβ : 0 < β) (hβ' : β < 2) :
    cBeta β * (∫ x : X, (1 - Real.cos x.1) * len x ^ (-(2 + β))) = 1 :=
  inv_mul_cancel₀ (integral_cBetaIntegrand_pos hβ hβ').ne'


/-! ## Exact cancellation of constant scalars in the differenced far field

A taper of the form R / (R + |z|) gives separately integrable translates.
In the difference its variation contributes an integrable inverse cube
uniformly in R. This avoids assigning a value to either untapered integral.
-/

open Filter Topology

theorem integrable_farK_sub (x : X) :
    Integrable (fun y : X => farK (x - y) - farK (-y)) := by
  have h := (integrable_farIntegrand_of_bounded (θ := fun _ _ => 1) (t := 0)
        measurable_const zero_le_one (Filter.Eventually.of_forall fun _ => le_of_eq (abs_one)) x)
  unfold farIntegrand at h
  simpa only [one_smul] using h

private def envelope (x : X) : ℝ :=
  {z : X | 1 ≤ len z}.indicator (fun z => len z ^ (-3 : ℝ)) x

private theorem envelope_integrable : Integrable envelope := by
  unfold envelope
  rw [integrable_indicator_iff (measurableSet_le measurable_const measurable_len)]
  simpa only [show (-(1 : ℝ) - 2) = -3 by norm_num] using
    integrableOn_len_far zero_lt_one zero_lt_one

private theorem envelope_neg (x : X) : envelope (-x) = envelope x := by
  simp [envelope, indicator]

private theorem inv_len_mul_norm_farK (x : X) :
    (len x)⁻¹ * ‖farK x‖ ≤ envelope x := by
  by_cases hx : 1 ≤ len x
  · have hp := zero_lt_one.trans_le hx
    rw [envelope, indicator_of_mem (show x ∈ {z : X | 1 ≤ len z} from hx),
      farK_eq_kernel hx]
    apply (mul_le_mul_of_nonneg_left (norm_kernel_le x) (inv_nonneg.mpr hp.le)).trans_eq
    rw [← Real.rpow_neg_one, ← Real.rpow_add hp]
    norm_num
  · simp [envelope, indicator, hx, farK, nearK, lt_of_not_ge hx]

private def taper (R : ℝ) (x : X) : ℝ := R / (R + len x)

private def taperK (R : ℝ) (x : X) : X := taper R x • farK x

private theorem taper_bounds {R : ℝ} (hR : 0 < R) (x : X) :
    0 ≤ taper R x ∧ taper R x ≤ 1 := by
  have hn := len_nonneg x
  exact ⟨div_nonneg hR.le (add_nonneg hR.le hn),
    (div_le_one (add_pos_of_pos_of_nonneg hR hn)).mpr (le_add_of_nonneg_right hn)⟩

private theorem integrable_taperK {R : ℝ} (hR : 0 < R) : Integrable (taperK R) := by
  have hm : Measurable (taperK R) := by
    unfold taperK taper
    fun_prop
  refine Integrable.mono' (envelope_integrable.const_mul R) hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [taperK, norm_smul, Real.norm_eq_abs, abs_of_nonneg (taper_bounds hR x).1]
  by_cases hx : x = 0
  · simp [hx, farK, nearK, envelope, indicator]
  have hu : taper R x ≤ R * (len x)⁻¹ := by
    rw [taper, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (len_pos hx) (le_add_of_nonneg_left hR.le)) hR.le
  calc
    _ ≤ R * (len x)⁻¹ * ‖farK x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inv_len_mul_norm_farK x) hR.le

private theorem taper_sub_bound {R : ℝ} (hR : 0 < R) (x y : X) :
    |taper R x - taper R y| * ‖farK y‖ ≤ len (x - y) * envelope y := by
  by_cases hy : y = 0
  · simp [hy, farK, nearK, envelope, indicator]
  have hx' := add_pos_of_pos_of_nonneg hR (len_nonneg x)
  have hy' := add_pos_of_pos_of_nonneg hR (len_nonneg y)
  have he : taper R x - taper R y =
      taper R x * ((len y - len x) / (R + len y)) := by
    unfold taper
    field_simp
    ring
  have ht : |taper R x - taper R y| ≤ len (x - y) * (len y)⁻¹ := by
    rw [he, abs_mul, abs_of_nonneg (taper_bounds hR x).1, abs_div, abs_of_pos hy', abs_sub_comm]
    apply (mul_le_of_le_one_left (by positivity) (taper_bounds hR x).2).trans
    rw [div_eq_mul_inv]
    exact mul_le_mul (abs_len_sub_le x y)
      (inv_anti₀ (len_pos hy) (le_add_of_nonneg_left hR.le)) (by positivity) (len_nonneg _)
  apply (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_len_mul_norm_farK y) (len_nonneg _)

private theorem taperK_diff_bound {R : ℝ} (hR : 0 < R) (x y : X) :
    ‖taperK R x - taperK R y‖ ≤ ‖farK x - farK y‖ + len (x - y) * envelope y := by
  have he : taperK R x - taperK R y =
      taper R x • (farK x - farK y) + (taper R x - taper R y) • farK y := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
    rfl
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (taper_bounds hR x).1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (taper_bounds hR x).2)
    (taper_sub_bound hR x y)

private theorem tendsto_taperK (x : X) :
    Tendsto (fun R : ℝ => taperK R x) atTop (𝓝 (farK x)) := by
  have hs : Tendsto (fun R : ℝ => R + len x) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hd : Tendsto (fun R : ℝ => len x / (R + len x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have ht : Tendsto (fun R => taper R x) atTop (𝓝 1) := by
    have ht' : Tendsto (fun R : ℝ => 1 - len x / (R + len x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hp := add_pos_of_pos_of_nonneg hR (len_nonneg x)
    unfold taper
    field_simp
    ring
  simpa only [taperK, one_smul] using ht.smul (tendsto_const_nhds (x := farK x))

/-- The subtracted far field annihilates constants. -/
theorem integral_farK_sub_eq_zero (x : X) :
    (∫ y : X, farK (x - y) - farK (-y)) = 0 := by
  let F (R : ℝ) (y : X) := taperK R (x - y) - taperK R (-y)
  let g (y : X) := farK (x - y) - farK (-y)
  let b (y : X) := ‖g y‖ + len x * envelope y
  have hb : Integrable b :=
    (integrable_farK_sub x).norm.add (envelope_integrable.const_mul (len x))
  have hlim : Tendsto (fun R => ∫ y, F R y) atTop (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (((integrable_taperK hR).comp_sub_left x).sub
        (integrable_taperK hR).comp_neg).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      filter_upwards with y
      simpa only [F, b, g, sub_neg_eq_add, sub_add_cancel, envelope_neg] using
        taperK_diff_bound hR (x - y) (-y)
    · exact Filter.Eventually.of_forall fun y =>
        (tendsto_taperK (x - y)).sub (tendsto_taperK (-y))
  have hz : Tendsto (fun R => ∫ y, F R y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hi := integrable_taperK hR
    unfold F
    rw [integral_sub (hi.comp_sub_left x) hi.comp_neg,
      integral_sub_left_eq_self, integral_neg_eq_self, sub_self]
  exact tendsto_nhds_unique hlim hz

/-! ## Smooth radial decomposition

The subtracted far term keeps the reference kernel at the unit scale.
Changing the first kernel adds the translate of an integrable odd function.
This identifies the velocity without separate values for either divergent tail.
-/

open scoped ContDiff

def tailWeight (r : ℝ) (x : X) : ℝ := Real.smoothTransition (2 * len x / r - 1)

def smoothTailK (r : ℝ) (x : X) : X := tailWeight r x • kernel x

def smoothNearK (r : ℝ) (x : X) : X := kernel x - smoothTailK r x

def cutCorrection (r : ℝ) (x : X) : X := farK x - smoothTailK r x

def smoothNearIntegrand (θ : Scalar) (t r : ℝ) (x y : X) : X :=
  (θ t y - θ t x) • smoothNearK r (x - y)

def coarseIntegrand (θ : Scalar) (t r : ℝ) (x y : X) : X :=
  θ t y • (smoothTailK r (x - y) - farK (-y))

def coarse (θ : Scalar) (b : ℝ → X) (r t : ℝ) (x : X) : X :=
  b t + ∫ y : X, coarseIntegrand θ t r x y

theorem tailWeight_bounds (r : ℝ) (x : X) : 0 ≤ tailWeight r x ∧ tailWeight r x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem tailWeight_zero {r : ℝ} {x : X} (hr : 0 < r) (hx : len x ≤ r / 2) :
    tailWeight r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr (by linarith)))

theorem tailWeight_one {r : ℝ} {x : X} (hr : 0 < r) (hx : r ≤ len x) :
    tailWeight r x = 1 :=
  Real.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr ((le_div_iff₀ hr).mpr (by linarith)))

theorem smoothTailK_zero {r : ℝ} {x : X} (hr : 0 < r) (hx : len x ≤ r / 2) :
    smoothTailK r x = 0 := by rw [smoothTailK, tailWeight_zero hr hx, zero_smul]

theorem smoothTailK_outer {r : ℝ} {x : X} (hr : 0 < r) (hx : r ≤ len x) :
    smoothTailK r x = kernel x := by rw [smoothTailK, tailWeight_one hr hx, one_smul]

theorem smoothNearK_outer {r : ℝ} {x : X} (hr : 0 < r) (hx : r ≤ len x) :
    smoothNearK r x = 0 := by rw [smoothNearK, smoothTailK_outer hr hx, sub_self]

theorem smoothNearK_eq (r : ℝ) (x : X) :
    smoothNearK r x = (1 - tailWeight r x) • kernel x := by
  rw [smoothNearK,smoothTailK,sub_smul,one_smul]

theorem norm_smoothNearK_le (r : ℝ) (x : X) : ‖smoothNearK r x‖ ≤ ‖kernel x‖ := by
  rw [smoothNearK_eq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (tailWeight_bounds r x).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (tailWeight_bounds r x).1)

theorem norm_smoothTailK_le (r : ℝ) (x : X) : ‖smoothTailK r x‖ ≤ ‖kernel x‖ := by
  rw [smoothTailK,norm_smul,Real.norm_eq_abs,abs_of_nonneg (tailWeight_bounds r x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (tailWeight_bounds r x).2

theorem smoothTailK_neg (r : ℝ) (x : X) : smoothTailK r (-x) = -smoothTailK r x := by
  simp [smoothTailK,tailWeight,kernel_neg]

theorem cutCorrection_neg (r : ℝ) (x : X) : cutCorrection r (-x) = -cutCorrection r x := by
  simp only [cutCorrection,farK,kernel_neg,nearK_neg,smoothTailK_neg]
  abel

@[fun_prop] theorem measurable_smoothTailK (r : ℝ) : Measurable (smoothTailK r) :=
  (Real.smoothTransition.continuous.measurable.comp
    (((measurable_const.mul measurable_len).div_const r).sub_const _)).smul measurable_kernel

@[fun_prop] theorem measurable_cutCorrection (r : ℝ) : Measurable (cutCorrection r) :=
  measurable_farK.sub (measurable_smoothTailK r)

theorem norm_cutCorrection_le (r : ℝ) (x : X) : ‖cutCorrection r x‖ ≤ ‖kernel x‖ := by
  rcases lt_or_ge (len x) 1 with hx | hx
  · simpa [cutCorrection,farK,nearK,hx] using norm_smoothTailK_le r x
  · rw [cutCorrection,farK_eq_kernel hx]
    exact norm_smoothNearK_le r x

def cutShell (r : ℝ) := {x : X | min (r / 2) 1 ≤ len x ∧ len x < max r 1}

theorem cutCorrection_zero {r : ℝ} (hr : 0 < r) {x : X} (hx : x ∉ cutShell r) :
    cutCorrection r x = 0 := by
  rcases lt_or_ge (len x) (min (r / 2) 1) with hi | hi
  · have hh := lt_min_iff.mp hi
    simp [cutCorrection,farK,nearK,hh.2,smoothTailK_zero hr hh.1.le]
  · have hh := max_le_iff.mp (not_lt.mp fun h => hx ⟨hi,h⟩)
    rw [cutCorrection,farK_eq_kernel hh.2,smoothTailK_outer hr hh.1,sub_self]

private theorem shell_integrable {r : ℝ} (hr : 0 < r) :
    Integrable ((cutShell r).indicator kernel) := by
  rw [cutShell,integrable_indicator_iff (measurableSet_len_annulus _ _)]
  exact integrableOn_kernel_annulus (lt_min (half_pos hr) zero_lt_one) (lt_max_of_lt_left hr)

private theorem norm_cutCorrection_shell {r : ℝ} (hr : 0 < r) (x : X) :
    ‖cutCorrection r x‖ ≤ ‖(cutShell r).indicator kernel x‖ := by
  by_cases hx : x ∈ cutShell r
  · rw [indicator_of_mem hx]
    exact norm_cutCorrection_le r x
  · rw [cutCorrection_zero hr hx,norm_zero]
    exact norm_nonneg _

theorem integrable_cutCorrection {r : ℝ} (hr : 0 < r) : Integrable (cutCorrection r) :=
  (shell_integrable hr).mono (measurable_cutCorrection r).aestronglyMeasurable
    (Eventually.of_forall (norm_cutCorrection_shell hr))

theorem integral_norm_cutCorrection_le {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ y, ‖cutCorrection r y‖) ≤ 8 * Real.log (1 / (r / 2 / 2)) := by
  apply (integral_mono (integrable_cutCorrection hr).norm (shell_integrable hr).norm
    (norm_cutCorrection_shell hr)).trans
  have he : (fun x => ‖(cutShell r).indicator kernel x‖) =
      (cutShell r).indicator (fun x => ‖kernel x‖) := by
    funext x
    by_cases hx : x ∈ cutShell r <;> simp [hx]
  rw [he,cutShell,integral_indicator (measurableSet_len_annulus _ _),
    min_eq_left ((half_le_self hr.le).trans hr'), max_eq_right hr']
  exact integral_norm_kernel_annulus_le (half_pos hr) ((half_le_self hr.le).trans hr')

theorem integral_cutCorrection_zero (r : ℝ) : (∫ y, cutCorrection r y) = 0 := by
  have he : (fun y => cutCorrection r (-y)) = fun y => -cutCorrection r y :=
    funext (cutCorrection_neg r)
  have hu := integral_neg_eq_self (cutCorrection r) (volume : Measure X)
  rw [he,integral_neg] at hu
  apply Prod.ext
  · exact CharZero.neg_eq_self_iff.mp (congrArg Prod.fst hu)
  · exact CharZero.neg_eq_self_iff.mp (congrArg Prod.snd hu)

theorem smoothNearK_eq_nearK_add (r : ℝ) (x : X) :
    smoothNearK r x = nearK x + cutCorrection r x := by
  unfold smoothNearK cutCorrection farK
  abel

theorem smoothTailK_sub_eq (r : ℝ) (x y : X) :
    smoothTailK r (x-y) - farK (-y) = (farK (x-y) - farK (-y)) - cutCorrection r (x-y) := by
  unfold cutCorrection
  abel

theorem integrable_smoothTailK_sub {r : ℝ} (hr : 0 < r) (x : X) :
    Integrable (fun y : X => smoothTailK r (x-y) - farK (-y)) := by
  simp_rw [smoothTailK_sub_eq]
  exact (integrable_farK_sub x).sub ((integrable_cutCorrection hr).comp_sub_left x)

theorem integral_smoothTailK_sub_eq_zero {r : ℝ} (hr : 0 < r) (x : X) :
    (∫ y : X, smoothTailK r (x-y) - farK (-y)) = 0 := by
  simp_rw [smoothTailK_sub_eq]
  rw [integral_sub (integrable_farK_sub x) ((integrable_cutCorrection hr).comp_sub_left x),
    integral_farK_sub_eq_zero,integral_sub_left_eq_self,integral_cutCorrection_zero,sub_zero]

theorem integrable_coarseIntegrand {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (_hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) (x : X) :
    Integrable (coarseIntegrand θ t r x) := by
  have hm : Measurable (coarseIntegrand θ t r x) := by
    unfold coarseIntegrand
    fun_prop
  refine Integrable.mono' ((integrable_smoothTailK_sub hr x).norm.const_mul M)
    hm.aestronglyMeasurable ?_
  filter_upwards [hb] with y hy
  rw [coarseIntegrand,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- The graph is unchanged by the smooth cutoff, including the drift constant. -/
theorem velocity_split {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M)
    (b : ℝ → X) {x : X} (hn : Integrable (nearIntegrand θ t x)) :
    Integrable (smoothNearIntegrand θ t r x) ∧
    Integrable (coarseIntegrand θ t r x) ∧
    b t + (∫ y, nearIntegrand θ t x y) + (∫ y, farIntegrand θ t x y) =
      coarse θ b r t x + (∫ y, smoothNearIntegrand θ t r x y) := by
  have hc := integrable_coarseIntegrand hr hθ hM hb x
  have hf := integrable_farIntegrand_of_bounded hθ hM hb x
  have hz : Integrable (fun y => θ t x • cutCorrection r (x-y)) :=
    ((integrable_cutCorrection hr).comp_sub_left x).smul (θ t x)
  have hv : Integrable (fun y => nearIntegrand θ t x y + farIntegrand θ t x y) :=
    hn.add hf
  have hw : Integrable (fun y =>
      nearIntegrand θ t x y + farIntegrand θ t x y - coarseIntegrand θ t r x y) := hv.sub hc
  have he : smoothNearIntegrand θ t r x = fun y =>
      nearIntegrand θ t x y + farIntegrand θ t x y - coarseIntegrand θ t r x y -
        θ t x • cutCorrection r (x-y) := by
    funext y
    rw [smoothNearIntegrand,smoothNearK_eq_nearK_add,smul_add,
      sub_smul (θ t y) (θ t x) (cutCorrection r (x-y)), nearIntegrand,
      coarseIntegrand,smoothTailK_sub_eq,smul_sub (θ t y),farIntegrand]
    abel
  rw [he]
  refine ⟨((hn.add hf).sub hc).sub hz,hc,?_⟩
  rw [coarse,integral_sub hw hz,integral_sub hv hc,
    integral_add hn hf, integral_smul,integral_sub_left_eq_self,integral_cutCorrection_zero,
    smul_zero]
  abel

/-! ## Smoothness and vanishing divergence of the cutoff kernel -/

private def radialCoeff (r s : ℝ) : ℝ :=
  Real.smoothTransition (2 * Real.sqrt s / r - 1) * (2 * Real.pi * (Real.sqrt s)^3)⁻¹

private def radSq (x : X) := x.1 * x.1 + x.2 * x.2

private theorem radSq_pos {x : X} (hx : x ≠ 0) : 0 < radSq x := by
  have h := sq_pos_of_pos (len_pos hx)
  rw [len_sq] at h
  simpa [sq,radSq] using h

private theorem smoothTailK_radial (r : ℝ) :
    smoothTailK r = fun x => radialCoeff r (radSq x) • (x.2,-x.1) := by
  funext x
  simp only [smoothTailK,tailWeight,kernel,radialCoeff,radSq,len,mul_smul,← sq]

private theorem radialCoeff_contDiffAt (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (radialCoeff r) s := by
  have h : ContDiffAt ℝ ∞ Real.sqrt s := contDiffAt_id.sqrt hs.ne'
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have ht := hc.comp_contDiffAt s
    (((contDiffAt_const (c := (2 : ℝ))).mul h).div_const r |>.sub (contDiffAt_const (c := 1)))
  have hp : 2 * Real.pi * (Real.sqrt s)^3 ≠ 0 := by have := Real.pi_pos; positivity
  exact ht.mul ((contDiffAt_const.mul (h.pow 3)).inv hp)

private theorem smoothTailK_eventually_zero {r : ℝ} (hr : 0 < r) {x : X}
    (hx : len x < r / 2) : smoothTailK r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_len.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact smoothTailK_zero hr hy.le

theorem smoothTailK_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (smoothTailK r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (smoothTailK_eventually_zero hr (by rw [hx,len_zero]; exact half_pos hr))
  have hs : ContDiffAt ℝ ∞ radSq x := by unfold radSq; fun_prop
  rw [smoothTailK_radial]
  exact ((radialCoeff_contDiffAt r (radSq_pos hx)).comp x hs).smul
    (contDiffAt_snd.prodMk contDiffAt_fst.neg)

theorem smoothTailK_hasFDerivAt {r : ℝ} (hr : 0 < r) (x : X) :
    HasFDerivAt (smoothTailK r) (fderiv ℝ (smoothTailK r) x) x :=
  ((smoothTailK_contDiff hr).differentiable (by simp) x).hasFDerivAt

theorem smoothTailK_divergence {r : ℝ} (hr : 0 < r) (x : X) :
    (fderiv ℝ (smoothTailK r) x (1,0)).1 + (fderiv ℝ (smoothTailK r) x (0,1)).2 = 0 := by
  by_cases hx : x = 0
  · have hz := smoothTailK_eventually_zero hr (x := x)
      (by rw [hx,len_zero]; exact half_pos hr)
    rw [hz.fderiv_eq]
    simp
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hg := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hs := (hf.mul hf).add (hg.mul hg)
  have hc := ((radialCoeff_contDiffAt r (radSq_pos hx)).differentiableAt
    (by simp)).hasDerivAt
  have hu := (hc.comp_hasFDerivAt x hs).smul (hg.prodMk hf.neg)
  have he : smoothTailK r = (radialCoeff r ∘ radSq) •
      (fun z : X => (z.2,(-Prod.fst) z)) := smoothTailK_radial r
  rw [he,hu.fderiv]
  simp
  ring

/-! ## Gradient bounds, including the transition annulus -/

theorem transitionBound :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ,
      |Real.smoothTransition a - Real.smoothTransition b| ≤ C * |a - b| := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨A,ha⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hs.continuous_deriv_one.continuousOn
  let C := max A 1
  have hc : 0 < C := lt_max_of_lt_right zero_lt_one
  have hb : ∀ z ∈ (univ : Set ℝ), ‖deriv Real.smoothTransition z‖ ≤ C := by
    intro z _
    rcases lt_or_ge z 0 with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 z] fun _ => 0 :=
        (gt_mem_nhds h).mono fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
      rw [he.deriv_eq,deriv_const,norm_zero]
      exact hc.le
    rcases le_or_gt z 1 with h' | h'
    · exact (ha z ⟨h,h'⟩).trans (le_max_left _ _)
    · have he : Real.smoothTransition =ᶠ[𝓝 z] fun _ => 1 :=
        (lt_mem_nhds h').mono fun _ hx => Real.smoothTransition.one_of_one_le hx.le
      rw [he.deriv_eq,deriv_const,norm_zero]
      exact hc.le
  refine ⟨C,hc,fun a b => ?_⟩
  have hd : ∀ z ∈ (univ : Set ℝ), HasDerivWithinAt Real.smoothTransition
      (deriv Real.smoothTransition z) univ z :=
    fun z _ => (hs.differentiable (by simp) z).hasDerivAt.hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (mem_univ b) (mem_univ a)

def transC : ℝ := Classical.choose transitionBound

private theorem transC_pos : 0 < transC := (Classical.choose_spec transitionBound).1

def tailGradC : ℝ := 16 + 4 * transC

theorem tailGradC_pos : 0 < tailGradC := by unfold tailGradC; linarith [transC_pos]

private theorem tailWeight_sub_le {r : ℝ} (hr : 0 < r) (x y : X) :
    |tailWeight r x - tailWeight r y| ≤ 4 * transC * ‖x - y‖ / r := by
  apply ((Classical.choose_spec transitionBound).2 _ _).trans
  rw [sub_sub_sub_cancel_right,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_pos hr,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have h := (abs_len_sub_le x y).trans (len_le_two_mul_norm _)
  calc
    _ ≤ transC * (2 * (2 * ‖x-y‖) / r) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) hr.le) transC_pos.le
    _ = _ := by ring

private theorem norm_smoothTailK_sub_le {r : ℝ} (hr : 0 < r) {x y : X}
    (hx : 0 < len x) (hy : len x / 2 ≤ len y) (hrx : len x ≤ r) :
    ‖smoothTailK r y - smoothTailK r x‖ ≤ tailGradC * len x ^ (-3 : ℝ) * ‖y - x‖ := by
  have he : smoothTailK r y - smoothTailK r x =
      tailWeight r y • (kernel y - kernel x) +
      (tailWeight r y - tailWeight r x) • kernel x := by
    unfold smoothTailK
    rw [smul_sub,sub_smul,sub_add_sub_cancel]
  have h₁ : ‖kernel y - kernel x‖ ≤ 16 * len x ^ (-3 : ℝ) * ‖y - x‖ := by
    apply (norm_kernel_sub_le (half_pos hx) hy (half_le_self hx.le)).trans
    apply (mul_le_mul_of_nonneg_right (len_le_two_mul_norm _) (by positivity)).trans_eq
    rw [Real.div_rpow hx.le (by norm_num),
      Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_ofNat]
    ring
  have h₂ : |tailWeight r y - tailWeight r x| * ‖kernel x‖ ≤
      4 * transC * len x ^ (-3 : ℝ) * ‖y-x‖ := by
    have hC := transC_pos
    have ht := (tailWeight_sub_le hr y x).trans
      (div_le_div_of_nonneg_left (by positivity) hx hrx)
    apply (mul_le_mul ht (norm_kernel_le x) (norm_nonneg _) (by positivity)).trans_eq
    rw [Real.rpow_neg hx.le, Real.rpow_two,Real.rpow_neg hx.le,Real.rpow_ofNat]
    field_simp
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (tailWeight_bounds r y).1]
  apply (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (tailWeight_bounds r y).2).trans h₁)
    h₂).trans_eq
  unfold tailGradC
  ring

def gradWeight (r : ℝ) (x : X) : ℝ := (max (r / 2) (len x)) ^ (-3 : ℝ)

theorem gradWeight_nonneg (r : ℝ) (x : X) : 0 ≤ gradWeight r x :=
  Real.rpow_nonneg ((len_nonneg x).trans (le_max_right _ _)) _

theorem smoothTailK_gradient {r : ℝ} (hr : 0 < r) (x : X) :
    ‖fderiv ℝ (smoothTailK r) x‖ ≤ tailGradC * gradWeight r x := by
  rcases lt_or_ge (len x) (r/2) with hl | hl
  · rw [(smoothTailK_eventually_zero hr hl).fderiv_eq,fderiv_const_apply,norm_zero]
    exact mul_nonneg tailGradC_pos.le (gradWeight_nonneg r x)
  have hx : 0 < len x := (half_pos hr).trans_le hl
  rw [gradWeight,max_eq_right hl]
  rcases le_or_gt (len x) r with hu | hu
  · apply (smoothTailK_hasFDerivAt hr x).le_of_lip'
      (mul_nonneg tailGradC_pos.le (by positivity))
    filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds (half_lt_self hx))]
      with y hy
    exact norm_smoothTailK_sub_le hr hx hy.le hu
  · have he : smoothTailK r =ᶠ[𝓝 x] kernel :=
      (continuous_len.continuousAt.eventually (lt_mem_nhds hu)).mono
        fun _ hy => smoothTailK_outer hr hy.le
    rw [he.fderiv_eq]
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    exact (norm_fderiv_kernel_le hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) transC_pos.le)) (by positivity))

theorem gradWeight_cost {r : ℝ} (hr : 0 < r) :
    Integrable (gradWeight r) ∧ (∫ x, gradWeight r x) ≤ 24 / r := by
  have hp := half_pos hr
  have hm : Measurable (gradWeight r) :=
    (measurable_const.max measurable_len).pow_const _
  have hv : volume (ball (0 : X) (r/2)) ≠ ⊤ := by
    rw [volume_ball_X _ hp.le]
    exact ENNReal.ofReal_ne_top
  have hi : IntegrableOn (fun _ : X => (r/2) ^ (-3 : ℝ)) (ball 0 (r/2)) :=
    integrableOn_const hv
  have h₁ (x : X) : gradWeight r x ≤ (r/2) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hp (le_max_left _ _) (by norm_num)
  have h₂ : IntegrableOn (gradWeight r) (ball (0 : X) (r/2)) := by
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (gradWeight_nonneg _ _)]
    exact h₁ x
  have ht := norm_rpow_ball_compl zero_lt_one hp
  rw [show -(1 : ℝ) - 2 = -3 by norm_num] at ht
  have h₃ : ∀ᵐ x ∂volume.restrict (ball (0 : X) (r/2))ᶜ, gradWeight r x ≤ ‖x‖ ^ (-3 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hh : r/2 ≤ ‖x‖ := not_lt.mp (fun h => hx (mem_ball_zero_iff.mpr h))
    exact Real.rpow_le_rpow_of_nonpos (hp.trans_le hh)
      ((norm_le_len x).trans (le_max_right _ _)) (by norm_num)
  have h₄ : IntegrableOn (gradWeight r) (ball (0 : X) (r/2))ᶜ := by
    refine Integrable.mono' ht.1 hm.aestronglyMeasurable ?_
    filter_upwards [h₃] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (gradWeight_nonneg _ _)]
    exact hx
  have h : Integrable (gradWeight r) := by simpa using h₂.union h₄
  refine ⟨h,?_⟩
  rw [← integral_add_compl (measurableSet_ball (x := (0:X)) (ε := r/2)) h]
  apply (add_le_add (integral_mono h₂ hi h₁) (integral_mono_ae h₄ ht.1 h₃)).trans_eq
  rw [setIntegral_const,smul_eq_mul,volume_real_ball_X _ hp.le,ht.2,
    Real.rpow_neg hp.le,Real.rpow_ofNat,Real.rpow_neg_one]
  field_simp
  ring

theorem gradWeight_shift_le {r : ℝ} (hr : 0 < r) {x z : X} (hz : z ∈ ball x (r/4)) (y : X) :
    gradWeight r (z-y) ≤ 8 * gradWeight r (x-y) := by
  have hz' : ‖x-z‖ < r/4 := by rw [← dist_eq_norm,dist_comm]; exact hz
  have h₁ := len_add_le (x-z) (z-y)
  rw [sub_add_sub_cancel] at h₁
  have h₂ : max (r/2) (len (x-y)) / 2 ≤ max (r/2) (len (z-y)) := by
    rw [div_le_iff₀ zero_lt_two,max_le_iff]
    constructor <;> linarith [len_le_two_mul_norm (x-z),le_max_left (r/2) (len (z-y)),
      le_max_right (r/2) (len (z-y))]
  have h₃ : 0 < max (r/2) (len (x-y)) := lt_max_of_lt_left (half_pos hr)
  unfold gradWeight
  apply (Real.rpow_le_rpow_of_nonpos (half_pos h₃) h₂ (by norm_num : (-3:ℝ) ≤ 0)).trans_eq
  rw [Real.div_rpow h₃.le (by norm_num),
    Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_ofNat]
  ring

/-! ## Differentiation of the coarse velocity -/

def coarseDIntegrand (θ : Scalar) (t r : ℝ) (x y : X) : X →L[ℝ] X :=
  θ t y • fderiv ℝ (smoothTailK r) (x-y)

def coarseD (θ : Scalar) (r t : ℝ) (x : X) : X →L[ℝ] X :=
  ∫ y : X, coarseDIntegrand θ t r x y

theorem coarseIntegrand_deriv (θ : Scalar) (t : ℝ) {r : ℝ} (hr : 0 < r) (x y : X) :
    HasFDerivAt (fun z => coarseIntegrand θ t r z y) (coarseDIntegrand θ t r x y) x := by
  have hd := (smoothTailK_hasFDerivAt hr (x-y)).comp x
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) y)
  exact (hd.sub_const (farK (-y))).const_smul (θ t y)

theorem measurable_coarseDIntegrand {θ : Scalar} {t r : ℝ}
    (hr : 0 < r) (hθ : Measurable (θ t)) (x : X) :
    Measurable (coarseDIntegrand θ t r x) :=
  hθ.smul (((smoothTailK_contDiff hr).continuous_fderiv (by simp)).measurable.comp
    (measurable_const.sub measurable_id))

theorem coarseDIntegrand_bound {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) {y : X} (hb : |θ t y| ≤ M) (x : X) :
    ‖coarseDIntegrand θ t r x y‖ ≤ M * tailGradC * gradWeight r (x-y) := by
  rw [coarseDIntegrand,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul hb (smoothTailK_gradient hr _) (norm_nonneg _) hM

theorem integrable_coarseDIntegrand {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) (x : X) :
    Integrable (coarseDIntegrand θ t r x) := by
  refine Integrable.mono' (((gradWeight_cost hr).1.comp_sub_left x).const_mul (M * tailGradC))
    (measurable_coarseDIntegrand hr hθ x).aestronglyMeasurable ?_
  filter_upwards [hb] with y hy
  exact coarseDIntegrand_bound hr hM hy x

theorem coarse_hasFDerivAt {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M)
    (b : ℝ → X) (x : X) :
    HasFDerivAt (coarse θ b r t) (coarseD θ r t x) x := by
  unfold coarse coarseD
  apply HasFDerivAt.const_add
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := coarseIntegrand θ t r) (F' := coarseDIntegrand θ t r)
    (bound := fun y => 8 * (M * tailGradC) * gradWeight r (x-y))
    (ball_mem_nhds x (show 0 < r / 4 by positivity))
  · exact Eventually.of_forall fun z =>
      (integrable_coarseIntegrand hr hθ hM hb z).aestronglyMeasurable
  · exact integrable_coarseIntegrand hr hθ hM hb x
  · exact (measurable_coarseDIntegrand hr hθ x).aestronglyMeasurable
  · filter_upwards [hb] with y hy
    intro z hz
    apply (coarseDIntegrand_bound hr hM hy z).trans
    apply (mul_le_mul_of_nonneg_left (gradWeight_shift_le hr hz y)
      (mul_nonneg hM tailGradC_pos.le)).trans_eq
    ring
  · exact ((gradWeight_cost hr).1.comp_sub_left x).const_mul _
  · exact Eventually.of_forall fun y z _ => coarseIntegrand_deriv θ t hr z y

theorem coarseD_bound {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) (x : X) :
    ‖coarseD θ r t x‖ ≤ 24 * tailGradC * M / r := by
  have hg := gradWeight_cost hr
  unfold coarseD
  apply (norm_integral_le_integral_norm _).trans
  have hle : ∀ᵐ y : X, ‖coarseDIntegrand θ t r x y‖ ≤ M * tailGradC * gradWeight r (x-y) :=
    hb.mono fun _ hy => coarseDIntegrand_bound hr hM hy x
  apply (integral_mono_ae (integrable_coarseDIntegrand hr hθ hM hb x).norm
    ((hg.1.comp_sub_left x).const_mul (M * tailGradC)) hle).trans
  rw [integral_const_mul,integral_sub_left_eq_self]
  apply (mul_le_mul_of_nonneg_left hg.2 (mul_nonneg hM tailGradC_pos.le)).trans_eq
  ring

theorem coarseD_divergence {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) (x : X) :
    (coarseD θ r t x (1,0)).1 + (coarseD θ r t x (0,1)).2 = 0 := by
  have hi := integrable_coarseDIntegrand hr hθ hM hb x
  have h₁ := hi.apply_continuousLinearMap ((1,0) : X)
  have h₂ := hi.apply_continuousLinearMap ((0,1) : X)
  rw [coarseD,ContinuousLinearMap.integral_apply hi,ContinuousLinearMap.integral_apply hi,
    fst_integral h₁,snd_integral h₂,← integral_add h₁.fst h₂.snd]
  have he : (fun y : X => (coarseDIntegrand θ t r x y (1,0)).1 +
      (coarseDIntegrand θ t r x y (0,1)).2) = fun _ => 0 := by
    funext y
    change θ t y • (fderiv ℝ (smoothTailK r) (x-y) (1,0)).1 +
      θ t y • (fderiv ℝ (smoothTailK r) (x-y) (0,1)).2 = 0
    rw [← smul_add,smoothTailK_divergence hr,smul_zero]
  rw [he,integral_zero]

theorem smoothNearK_neg (r : ℝ) (x : X) : smoothNearK r (-x) = -smoothNearK r x := by
  rw [smoothNearK,smoothNearK,kernel_neg,smoothTailK_neg]
  abel

@[fun_prop] theorem measurable_smoothNearK (r : ℝ) : Measurable (smoothNearK r) :=
  measurable_kernel.sub (measurable_smoothTailK r)

theorem measurable_coarse {θ : Scalar} {b : ℝ → X}
    (hθ : Measurable (Function.uncurry θ)) (hb : Measurable b) (r : ℝ) :
    Measurable (Function.uncurry (coarse θ b r)) := by
  let f (p : Z) (y : X) := coarseIntegrand θ p.1 r p.2 y
  have hm : Measurable (Function.uncurry f) :=
    (hθ.comp (measurable_fst.fst.prodMk measurable_snd)).smul
      (((measurable_smoothTailK r).comp (measurable_fst.snd.sub measurable_snd)).sub
        (measurable_farK.comp measurable_snd.neg))
  exact (hb.comp measurable_fst).add
    (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurable_coarse_time {θ : Scalar} {b : ℝ → X}
    (hθ : Measurable (Function.uncurry θ)) (hb : Measurable b) (r : ℝ) (x : X) :
    Measurable (fun t => coarse θ b r t x) :=
  (measurable_coarse hθ hb r).comp (measurable_id.prodMk measurable_const)

theorem coarse_sub_le {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M)
    (b : ℝ → X) (x y : X) :
    ‖coarse θ b r t x - coarse θ b r t y‖ ≤ 24 * tailGradC * M / r * ‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (coarse_hasFDerivAt hr hθ hM hb b z).hasFDerivWithinAt)
    (fun z _ => coarseD_bound hr hθ hM hb z) (mem_univ y) (mem_univ x)

theorem coarseD_continuous {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) :
    Continuous (coarseD θ r t) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt coarseD
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => 8 * (M * tailGradC) * gradWeight r (x-y)) ?_ ?_
    (((gradWeight_cost hr).1.comp_sub_left x).const_mul _) ?_
  · exact Eventually.of_forall fun z => (measurable_coarseDIntegrand hr hθ z).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x (show 0 < r / 4 by positivity)] with z hz
    filter_upwards [hb] with y hy
    apply (coarseDIntegrand_bound hr hM hy z).trans
    apply (mul_le_mul_of_nonneg_left (gradWeight_shift_le hr hz y)
      (mul_nonneg hM tailGradC_pos.le)).trans_eq
    ring
  · filter_upwards with y
    have hc : Continuous (fun z => coarseDIntegrand θ t r z y) :=
      (continuous_const (y := θ t y)).smul
        (((smoothTailK_contDiff hr).continuous_fderiv (by simp)).comp
          (continuous_id.sub (continuous_const (y := y))))
    exact hc.continuousAt

theorem coarse_contDiff_one {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) (b : ℝ → X) :
    ContDiff ℝ 1 (coarse θ b r t) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨coarseD θ r t, coarseD_continuous hr hθ hM hb,
    coarse_hasFDerivAt hr hθ hM hb b⟩

/-! ## Logarithmic growth of the velocity on bounded sets -/

private def cutTerm (θ : Scalar) (t r : ℝ) (x : X) : X :=
  ∫ y, θ t y • cutCorrection r (x-y)

private theorem cutTerm_bound {θ : Scalar} {t r M : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M) (x : X) :
    ‖cutTerm θ t r x‖ ≤ M * (8 * Real.log (4/r)) := by
  have hi := ((integrable_cutCorrection hr).norm.comp_sub_left x).const_mul M
  have h : ∀ᵐ y : X, ‖θ t y • cutCorrection r (x-y)‖ ≤ M * ‖cutCorrection r (x-y)‖ := by
    filter_upwards [hb] with y hy
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  apply (norm_integral_le_of_norm_le hi h).trans
  rw [integral_const_mul,integral_sub_left_eq_self (fun y => ‖cutCorrection r y‖),
    show 4 / r = 1 / (r / 2 / 2) by ring]
  exact mul_le_mul_of_nonneg_left (integral_norm_cutCorrection_le hr hr') hM

private theorem coarse_formula {θ : Scalar} {t r M : ℝ} (hr : 0 < r)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M)
    (b : ℝ → X) (x : X) :
    coarse θ b r t x = b t + (∫ y, farIntegrand θ t x y) - cutTerm θ t r x := by
  have hf := integrable_farIntegrand_of_bounded hθ hM hb x
  have hc := integrable_coarseIntegrand hr hθ hM hb x
  have he : (fun y => θ t y • cutCorrection r (x-y)) = fun y =>
      farIntegrand θ t x y - coarseIntegrand θ t r x y := by
    funext y
    rw [farIntegrand,coarseIntegrand,smoothTailK_sub_eq,smul_sub _ _ (cutCorrection r (x-y)),sub_sub_cancel]
  rw [cutTerm,he,integral_sub hf hc,coarse]
  abel

/-- The speed has only a logarithmic loss as the positive cutoff shrinks.
The additive term is at most linear in the position. -/
theorem coarse_bound {θ : Scalar} {t r M : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hθ : Measurable (θ t)) (hM : 0 ≤ M) (hb : ∀ᵐ y : X, |θ t y| ≤ M)
    (b : ℝ → X) (x : X) :
    ‖coarse θ b r t x‖ ≤ ‖b t‖ + 24 * tailGradC * M * ‖x‖ + 24 * M * Real.log (4/r) := by
  have h₁ := coarse_sub_le zero_lt_one hθ hM hb b x 0
  rw [div_one,sub_zero] at h₁
  have h₂ := cutTerm_bound hr hr' hM hb x
  have h₃ (z : X) : ‖cutTerm θ t 1 z‖ ≤ M * (8 * Real.log (4/r)) := by
    apply (cutTerm_bound zero_lt_one le_rfl hM hb z).trans
    rw [div_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (le_div_self (by norm_num) hr hr'))
      (by norm_num)) hM
  have hz : farIntegrand θ t 0 = fun _ => 0 := by
    funext y
    simp [farIntegrand]
  have he : coarse θ b r t x =
      b t + (coarse θ b 1 t x - coarse θ b 1 t 0) +
        cutTerm θ t 1 x - cutTerm θ t 1 0 - cutTerm θ t r x := by
    rw [coarse_formula hr hθ hM hb,coarse_formula zero_lt_one hθ hM hb,
      coarse_formula zero_lt_one hθ hM hb,hz,integral_zero]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h₁)) (h₃ x))) (h₃ 0))) h₂).trans_eq
  ring

/-- All cutoff radii have the same exceptional set in the velocity splitting. -/
theorem graph_split_on_slab {I : Set ℝ} {θ : Scalar} {u : Vector} {b : ℝ → X}
    {s t M : ℝ} (hθ : Measurable (Function.uncurry θ)) (hg : graph I θ u b)
    (hI : Icc s t ⊆ I) (hM : 0 ≤ M)
    (hb : ∀ᵐ τ ∂volume.restrict (Icc s t), ∀ᵐ x : X, |θ τ x| ≤ M) :
    ∀ᵐ τ ∂volume.restrict (Icc s t), ∀ᵐ x : X, ∀ r : ℝ, 0 < r →
      Integrable (smoothNearIntegrand θ τ r x) ∧ Integrable (coarseIntegrand θ τ r x) ∧
      u τ x = coarse θ b r τ x + (∫ y, smoothNearIntegrand θ τ r x y) := by
  filter_upwards [hb,ae_restrict_of_ae_restrict_of_subset hI hg] with τ hbτ hgτ
  filter_upwards [hgτ] with x hx
  intro r hr
  rw [hx.2.2]
  exact velocity_split hr (hθ.comp (measurable_const.prodMk measurable_id)) hM hbτ b hx.1

/-- A single slab bound works simultaneously for all positions and radii.
The velocity identity is asserted at almost every position, while the
coarse estimates hold everywhere on one and the same time slice. -/
theorem coarse_on_slab {I : Set ℝ} {β s t : ℝ} {θ : Scalar} {u : Vector} {b : ℝ → X}
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b) (hg : graph I θ u b)
    (hst : s < t) (hI : Icc s t ⊆ I) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᵐ τ ∂volume.restrict (Icc s t),
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : X,
        ‖coarse θ b r τ x‖ ≤ M + 24 * tailGradC * M * ‖x‖ + 24 * M * Real.log (4/r) ∧
        HasFDerivAt (coarse θ b r τ) (coarseD θ r τ x) x ∧
        ‖coarseD θ r τ x‖ ≤ 24 * tailGradC * M / r ∧
        (coarseD θ r τ x (1,0)).1 + (coarseD θ r τ x (0,1)).2 = 0) ∧
      (∀ᵐ x : X, ∀ r : ℝ, 0 < r →
        Integrable (smoothNearIntegrand θ τ r x) ∧ Integrable (coarseIntegrand θ τ r x) ∧
        u τ x = coarse θ b r τ x + (∫ y, smoothNearIntegrand θ τ r x y)) := by
  obtain ⟨M,hM,hb,_⟩ := hs s t hst hI
  have hm := zero_le_one.trans hM
  refine ⟨M,hM,?_⟩
  filter_upwards [hb,graph_split_on_slab hθ hg hI hm (hb.mono fun _ h => h.2)] with τ hτ hv
  have hθτ : Measurable (θ τ) := hθ.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun r hr hr' x => ?_, hv⟩
  exact ⟨(coarse_bound hr hr' hθτ hm hτ.2 b x).trans
      (add_le_add_left (add_le_add_left hτ.1 _) _),
    coarse_hasFDerivAt hr hθτ hm hτ.2 b x, coarseD_bound hr hθτ hm hτ.2 x,
    coarseD_divergence hr hθτ hm hτ.2 x⟩

/-! ## Second derivatives at the scale of the cutoff

On the shell where |x| is much larger than r the cutoff can be replaced
locally by the one at |x| / 2. Two applications of the chain rule reduce
all estimates to a single bounded set of the unit-scale kernel.
-/

private theorem tail_rescale {r : ℝ} (hr : 0 < r) :
    smoothTailK r = r⁻¹ ^ 2 • (fun z : X => smoothTailK 1 (r⁻¹ • z)) := by
  funext z
  have hw : tailWeight 1 (r⁻¹ • z) = tailWeight r z := by
    rw [tailWeight,tailWeight,len_smul,abs_of_pos (inv_pos.mpr hr),div_one]
    congr 2
    ring
  rw [Pi.smul_apply,smoothTailK,smoothTailK,hw,kernel,kernel,len_smul,
    abs_of_pos (inv_pos.mpr hr)]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,mul_inv,
    inv_pow,inv_inv] <;> field_simp

private theorem deriv2_tail_rescale {r : ℝ} (hr : 0 < r) (x : X) :
    fderiv ℝ (fderiv ℝ (smoothTailK r)) x =
      r⁻¹ ^ 4 • fderiv ℝ (fderiv ℝ (smoothTailK 1)) (r⁻¹ • x) := by
  have he : fderiv ℝ (smoothTailK r) =
       r⁻¹ ^ 3 • (fun z : X => fderiv ℝ (smoothTailK 1) (r⁻¹ • z)) := by
    rw [tail_rescale hr,fderiv_const_smul_field]
    funext z
    rw [Pi.smul_apply,Pi.smul_apply,fderiv_comp_smul,smul_smul,← pow_succ]
  rw [he,fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,smul_smul,← pow_succ]

private theorem tail_locally_at_scale {r : ℝ} (hr : 0 < r) (x : X) :
    smoothTailK r =ᶠ[𝓝 x] smoothTailK (max r (len x / 2)) := by
  rcases le_or_gt (len x / 2) r with h | h
  · rw [max_eq_left h]
  rw [max_eq_right h.le]
  have hx : 0 < len x := by linarith
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds (half_lt_self hx))]
    with y hy
  rw [smoothTailK_outer hr (h.le.trans hy.le),smoothTailK_outer (half_pos hx) hy.le]

private theorem gradWeight_scale_le {r : ℝ} (hr : 0 < r) (x : X) :
    (max r (len x / 2))⁻¹ ^ 4 ≤ 8 / r * gradWeight r x := by
  let m := max r (len x / 2)
  let n := max (r / 2) (len x)
  have hm : 0 < m := lt_max_of_lt_left hr
  have hn : 0 < n := lt_max_of_lt_left (half_pos hr)
  have he : n / 2 ≤ m := by
    rw [div_le_iff₀ zero_lt_two]
    exact max_le (by linarith [show r ≤ m from le_max_left _ _])
      (by linarith [show len x / 2 ≤ m from le_max_right _ _])
  have h₁ : m⁻¹ ≤ (n/2)⁻¹ := inv_anti₀ (half_pos hn) he
  have h₂ : m⁻¹ ≤ r⁻¹ := inv_anti₀ hr (le_max_left _ _)
  rw [pow_succ]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3) h₂
    (by positivity) (by positivity)).trans_eq
  change (n/2)⁻¹ ^ 3 * r⁻¹ = 8 / r * n ^ (-3 : ℝ)
  rw [Real.rpow_neg hn.le,Real.rpow_ofNat]
  field_simp
  norm_num

private theorem norm_smul_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (T : X →L[ℝ] E) : ‖a • T‖ = |a| * ‖T‖ := by
  rw [norm_smul,Real.norm_eq_abs]

theorem smoothTailK_hessian :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ x : X,
      ‖fderiv ℝ (fderiv ℝ (smoothTailK r)) x‖ ≤ C / r * gradWeight r x := by
  have hc := (contDiff_infty_iff_fderiv.mp (smoothTailK_contDiff zero_lt_one)).2
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  let B := max A 1
  have hp : 0 < B := lt_max_of_lt_right zero_lt_one
  refine ⟨8 * B,by positivity,fun r hr x => ?_⟩
  let m := max r (len x / 2)
  have hm : 0 < m := lt_max_of_lt_left hr
  have hx : m⁻¹ • x ∈ closedBall (0:X) 2 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm]
    exact (norm_le_len x).trans (by linarith [show len x / 2 ≤ m from le_max_right _ _])
  rw [(tail_locally_at_scale hr x).fderiv.fderiv_eq,deriv2_tail_rescale hm]
  rw [norm_smul_clm,abs_of_nonneg (by positivity)]
  apply (mul_le_mul (gradWeight_scale_le hr x) ((hA _ hx).trans (le_max_left A 1))
    (norm_nonneg _) (mul_nonneg (by positivity) (gradWeight_nonneg _ _))).trans_eq
  unfold B
  ring

/-- Uniform Hessian control for the original subtracted velocity integral. -/
theorem coarse_hessian :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : Scalar) (b : ℝ → X) (t r M : ℝ), 0 < r →
      Measurable (θ t) → 0 ≤ M → (∀ᵐ y : X, |θ t y| ≤ M) → ∀ x : X,
      DifferentiableAt ℝ (fderiv ℝ (coarse θ b r t)) x ∧
      ‖fderiv ℝ (fderiv ℝ (coarse θ b r t)) x‖ ≤ C * M / r ^ 2 := by
  obtain ⟨C,hC,hK⟩ := smoothTailK_hessian
  refine ⟨24 * C,by positivity,?_⟩
  intro θ b t r M hr hθ hM hb x
  have he : fderiv ℝ (coarse θ b r t) = coarseD θ r t :=
    funext fun z => (coarse_hasFDerivAt hr hθ hM hb b z).fderiv
  rw [he]
  let K := fderiv ℝ (smoothTailK r)
  let F (z y : X) := θ t y • fderiv ℝ K (z-y)
  have hk : ContDiff ℝ ∞ K := (contDiff_infty_iff_fderiv.mp (smoothTailK_contDiff hr)).2
  have hf {y : X} (hy : |θ t y| ≤ M) (z : X) :
      ‖F z y‖ ≤ M * (C / r) * gradWeight r (z-y) := by
    unfold F
    rw [norm_smul_clm,mul_assoc]
    exact mul_le_mul hy (hK r hr (z-y)) (norm_nonneg _) hM
  have hd : HasFDerivAt (coarseD θ r t) (∫ y, F x y) x := by
    unfold coarseD
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := coarseDIntegrand θ t r) (F' := F)
      (bound := fun y => 8 * (M * (C / r)) * gradWeight r (x-y))
      (ball_mem_nhds x (show 0 < r / 4 by positivity))
    · exact Eventually.of_forall fun z =>
        (measurable_coarseDIntegrand hr hθ z).aestronglyMeasurable
    · exact integrable_coarseDIntegrand hr hθ hM hb x
    · have hm : Measurable (F x) :=
        hθ.smul ((hk.continuous_fderiv (by simp)).measurable.comp
          (measurable_const.sub measurable_id))
      exact hm.aestronglyMeasurable
    · filter_upwards [hb] with y hy
      intro z hz
      apply (hf hy z).trans
      apply (mul_le_mul_of_nonneg_left (gradWeight_shift_le hr hz y)
        (by positivity : 0 ≤ M * (C/r))).trans_eq
      ring
    · exact ((gradWeight_cost hr).1.comp_sub_left x).const_mul _
    · filter_upwards with y
      intro z _
      exact (((hk.differentiable (by simp) (z-y)).hasFDerivAt).comp z
        (hasFDerivAt_sub_const (𝕜 := ℝ) (x := z) y)).const_smul (θ t y)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  have hi := ((gradWeight_cost hr).1.comp_sub_left x).const_mul (M * (C/r))
  apply (norm_integral_le_of_norm_le hi (hb.mono fun _ hy => hf hy x)).trans
  rw [integral_const_mul,integral_sub_left_eq_self]
  apply (mul_le_mul_of_nonneg_left (gradWeight_cost hr).2 (by positivity : 0 ≤ M * (C/r))).trans_eq
  ring

/-- The local coarse velocities satisfy all quantitative Euler hypotheses
with a slab constant independent of the center and scale. -/
theorem coarse_eulerBounds {I : Set ℝ} {β s t : ℝ} {θ : Scalar} {u : Vector} {b : ℝ → X}
    (hθ : Measurable (Function.uncurry θ)) (hb : Measurable b)
    (hs : boundedSlab I β θ b) (hg : graph I θ u b) (hst : s < t) (hI : Icc s t ⊆ I) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ (c : X) (R : ℝ), 0 ≤ R →
      EulerBounds (coarse θ b r) (coarseD θ r) s t c R
        (M + 24 * tailGradC * M * (‖c‖ + R) + 24 * M * Real.log (4/r))
        (24 * tailGradC * M / r) := by
  obtain ⟨M,hM,hm⟩ := coarse_on_slab hθ hs hg hst hI
  refine ⟨M,hM,?_⟩
  intro r hr hr' c R hR
  have hM' := zero_lt_one.trans_le hM
  have hC := tailGradC_pos
  have hl : 0 ≤ Real.log (4/r) :=
    Real.log_nonneg ((one_le_div hr).mpr (by linarith))
  refine EulerBounds.of_velocity (by positivity) (by positivity) ?_ ?_
  · exact fun y _ => (measurable_coarse_time hθ hb r y).aestronglyMeasurable
  · rw [uIcc_of_le hst.le]
    filter_upwards [hm] with τ hτ
    intro x hx
    obtain ⟨h₁,h₂⟩ := hτ.1 r hr hr' x
    refine ⟨h₁.trans ?_,h₂⟩
    have hy : ‖x‖ ≤ ‖c‖ + R := by
      have hz := mem_ball.mp hx
      rw [dist_eq_norm] at hz
      linarith [norm_sub_norm_le x c]
    exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hy (by positivity)) _) _

theorem suitableLift.coarse_control {I : Set ℝ} {β α s t : ℝ} {θ : Scalar} {u : Vector}
    (h : suitableLift I β α θ u) (hst : s < t) (hI : Icc s t ⊆ I) :
    ∃ b : ℝ → X, Measurable b ∧ boundedSlab I β θ b ∧ graph I θ u b ∧
      ∃ M : ℝ, 1 ≤ M ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ (c : X) (R : ℝ), 0 ≤ R →
        EulerBounds (coarse θ b r) (coarseD θ r) s t c R
          (M + 24 * tailGradC * M * (‖c‖ + R) + 24 * M * Real.log (4/r))
          (24 * tailGradC * M / r) := by
  obtain ⟨b,hb,hs,hg⟩ := h.2.2.1
  exact ⟨b,hb,hs,hg,coarse_eulerBounds h.1 hb hs hg hst hI⟩

end PartialSQG
