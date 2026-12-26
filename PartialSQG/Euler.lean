/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal ContDiff Interval
noncomputable section
namespace PartialSQG

/-!
# Compression of a time-integrated Euler step

Freeze position but retain the full dependence of the velocity on time.
The divergence term vanishes upon integration. Thus the two-dimensional
Jacobian loses at most a quadratic term in the length of the time step.
The area inequality applies to arbitrary sets of anchors.
-/

abbrev EulerPoint := ℝ × ℝ
abbrev EulerDrift := ℝ → EulerPoint → EulerPoint
abbrev EulerMatrix := EulerPoint →L[ℝ] EulerPoint
abbrev EulerGradient := ℝ → EulerPoint → EulerMatrix

/-- The bounds are only required in the open spatial ball and almost
everywhere in time, with a common exceptional set for all positions. -/
structure EulerBounds (B : EulerDrift) (D : EulerGradient) (s t : ℝ)
    (c : EulerPoint) (R M L : ℝ) : Prop where
  speed_nonneg : 0 ≤ M
  lip_nonneg : 0 ≤ L
  speed_int : ∀ x ∈ ball c R, IntervalIntegrable (fun u => B u x) volume s t
  grad_int : ∀ x ∈ ball c R, IntervalIntegrable (fun u => D u x) volume s t
  good : ∀ᵐ u ∂volume.restrict (uIcc s t), ∀ x ∈ ball c R,
    ‖B u x‖ ≤ M ∧ HasFDerivAt (B u) (D u x) x ∧ ‖D u x‖ ≤ L ∧
      (D u x (1,0)).1 + (D u x (0,1)).2 = 0

def eulerShift (B : EulerDrift) (s t : ℝ) (x : EulerPoint) : EulerPoint :=
  ∫ u in s..t, B u x

def eulerStep (B : EulerDrift) (s t : ℝ) (x : EulerPoint) : EulerPoint :=
  x + eulerShift B s t x

def eulerDShift (D : EulerGradient) (s t : ℝ) (x : EulerPoint) : EulerMatrix :=
  ∫ u in s..t, D u x

variable {B : EulerDrift} {D : EulerGradient} {s t R M L : ℝ} {c x : EulerPoint}

/-- Time measurability at individual spatial points suffices. The spatial
derivative inherits measurability from its two directional difference quotients. -/
theorem EulerBounds.of_velocity
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hmeas : ∀ y ∈ ball c R, AEStronglyMeasurable (fun u => B u y)
      (volume.restrict (uIcc s t)))
    (hgood : ∀ᵐ u ∂volume.restrict (uIcc s t), ∀ y ∈ ball c R,
      ‖B u y‖ ≤ M ∧ HasFDerivAt (B u) (D u y) y ∧ ‖D u y‖ ≤ L ∧
        (D u y (1,0)).1 + (D u y (0,1)).2 = 0) :
    EulerBounds B D s t c R M L := by
  classical
  let μ := (volume : Measure ℝ).restrict (uIcc s t)
  have hle : (volume : Measure ℝ).restrict (Ι s t) ≤ μ :=
    Measure.restrict_mono uIoc_subset_uIcc le_rfl
  have hg := ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hgood
  refine ⟨hM,hL,?_,?_,hgood⟩
  · intro y hy
    exact (intervalIntegrable_const (c := M)).mono_fun' ((hmeas y hy).mono_measure hle)
      (hg.mono fun _ hu => (hu y hy).1)
  · intro y hy
    let W (z : EulerPoint) (u : ℝ) := if z ∈ ball c R then B u z else 0
    have hW (z : EulerPoint) : AEStronglyMeasurable (W z) μ := by
      by_cases hz : z ∈ ball c R
      · simpa only [W,hz,ite_true] using hmeas z hz
      · simp only [W,hz,ite_false]
        exact aestronglyMeasurable_const
    have hcol (v : EulerPoint) : AEStronglyMeasurable (fun u => D u y v) μ := by
      apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
        (f := fun a u => a⁻¹ • (W (y + a • v) u - W y u))
      · intro a
        exact ((hW (y + a • v)).sub (hW y)).const_smul a⁻¹
      · filter_upwards [hgood] with u hu
        have hd : HasFDerivAt (fun z => W z u) (D u y) y := by
          apply (hu y hy).2.1.congr_of_eventuallyEq
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz
          exact ite_eq_left hz
        exact (hd.hasLineDerivAt v).tendsto_slope_zero
    let f₁ := StrongDual.smulRightL ℝ EulerPoint EulerPoint (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let f₂ := StrongDual.smulRightL ℝ EulerPoint EulerPoint (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hD : AEStronglyMeasurable (fun u => D u y) μ := by
      have heq : (fun u => D u y) =
          (f₁ ∘ fun u => D u y (1,0)) + (f₂ ∘ fun u => D u y (0,1)) := by
        funext u
        apply ContinuousLinearMap.ext
        intro z
        change D u y z = z.1 • D u y (1,0) + z.2 • D u y (0,1)
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        ext <;> simp
      rw [heq]
      exact (f₁.continuous.comp_aestronglyMeasurable (hcol (1,0))).add
        (f₂.continuous.comp_aestronglyMeasurable (hcol (0,1)))
    exact (intervalIntegrable_const (c := L)).mono_fun' (hD.mono_measure hle)
      (hg.mono fun _ hu => (hu y hy).2.2.1)

theorem EulerBounds.subinterval (h : EulerBounds B D s t c R M L) {a b : ℝ}
    (hab : uIcc a b ⊆ uIcc s t) : EulerBounds B D a b c R M L :=
  ⟨h.speed_nonneg, h.lip_nonneg, fun y hy => (h.speed_int y hy).mono_set hab,
    fun y hy => (h.grad_int y hy).mono_set hab,
    ae_restrict_of_ae_restrict_of_subset hab h.good⟩

theorem EulerBounds.lipschitz (h : EulerBounds B D s t c R M L) :
    ∀ᵐ u ∂volume.restrict (uIcc s t), ∀ x ∈ ball c R, ∀ y ∈ ball c R,
      ‖B u y - B u x‖ ≤ L * ‖y - x‖ := by
  filter_upwards [h.good] with u hu
  intro x hx y hy
  exact (convex_ball c R).norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := D u)
    (fun z hz => (hu z hz).2.1.hasFDerivWithinAt) (fun z hz => (hu z hz).2.2.1) hx hy

theorem EulerBounds.shift_le (h : EulerBounds B D s t c R M L)
    (hx : x ∈ ball c R) : ‖eulerShift B s t x‖ ≤ M * |t - s| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc
    (h.good.mono fun _ hu => (hu x hx).1))

theorem EulerBounds.dshift_le (h : EulerBounds B D s t c R M L)
    (hx : x ∈ ball c R) : ‖eulerDShift D s t x‖ ≤ L * |t - s| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc
    (h.good.mono fun _ hu => (hu x hx).2.2.1))

theorem EulerBounds.shift_deriv (h : EulerBounds B D s t c R M L)
    (hx : x ∈ ball c R) :
    HasFDerivAt (eulerShift B s t) (eulerDShift D s t x) x := by
  have hg := ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc h.good
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y u => B u y) (F' := fun y u => D u y) (bound := fun _ => L)
    (isOpen_ball.mem_nhds hx) ?_ (h.speed_int x hx)
    (h.grad_int x hx).def'.aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (h.speed_int y hy).def'.aestronglyMeasurable
  · exact hg.mono fun _ hu y hy => (hu y hy).2.2.1
  · exact hg.mono fun _ hu y hy => (hu y hy).2.1

/-- Matrix trace as a continuous linear function on the derivative space. -/
def eulerTrace : EulerMatrix →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ EulerPoint (1,0)) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ EulerPoint (0,1))

theorem eulerTrace_apply (A : EulerMatrix) :
    eulerTrace A = (A (1,0)).1 + (A (0,1)).2 := rfl

theorem EulerBounds.dshift_trace (h : EulerBounds B D s t c R M L)
    (hx : x ∈ ball c R) : eulerTrace (eulerDShift D s t x) = 0 := by
  unfold eulerDShift
  rw [← eulerTrace.intervalIntegral_comp_comm (h.grad_int x hx)]
  have he : (fun u => eulerTrace (D u x)) =ᵐ[volume.restrict (Ι s t)] (fun _ => (0 : ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc
      (h.good.mono fun _ hu => (hu x hx).2.2.2)
  rw [intervalIntegral.integral_congr_ae_restrict he]
  simp

theorem euler_det_formula (A : EulerMatrix) :
    (ContinuousLinearMap.id ℝ EulerPoint + A).det =
      1 + eulerTrace A + (A (1,0)).1 * (A (0,1)).2 - (A (0,1)).1 * (A (1,0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two, eulerTrace_apply]
  simp [LinearMap.toMatrix_apply]
  ring

/-- A divergence-free increment changes area only to second order. -/
theorem euler_det_lower (A : EulerMatrix) (hA : eulerTrace A = 0)
    {ξ : ℝ} (hξ : ‖A‖ ≤ ξ) :
    1 - 2 * ξ ^ 2 ≤ |(ContinuousLinearMap.id ℝ EulerPoint + A).det| := by
  have h1 : ‖A (1,0)‖ ≤ ξ := by
    simpa [Prod.norm_def] using A.le_of_opNorm_le hξ (1,0)
  have h2 : ‖A (0,1)‖ ≤ ξ := by
    simpa [Prod.norm_def] using A.le_of_opNorm_le hξ (0,1)
  have hb {v w : ℝ} (hv : ‖v‖ ≤ ξ) (hw : ‖w‖ ≤ ξ) : |v * w| ≤ ξ^2 := by
    rw [← Real.norm_eq_abs, norm_mul, sq]
    exact mul_le_mul hv hw (norm_nonneg _) ((norm_nonneg _).trans hv)
  have hdiag := hb ((norm_fst_le _).trans h1) ((norm_snd_le _).trans h2)
  have hoff := hb ((norm_fst_le _).trans h2) ((norm_snd_le _).trans h1)
  apply le_trans _ (le_abs_self _)
  rw [euler_det_formula, hA]
  linarith only [(abs_le.mp hdiag).1, (abs_le.mp hoff).2]

theorem EulerBounds.step_injOn (h : EulerBounds B D s t c R M L)
    (hL : L * |t - s| < 1) : InjOn (eulerStep B s t) (ball c R) := by
  intro x hx y hy he
  have lip := (convex_ball c R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (h.shift_deriv hz).hasFDerivWithinAt) (fun _ hz => h.dshift_le hz) hx hy
  have heq : eulerShift B s t y - eulerShift B s t x = x - y := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa [eulerStep, add_comm, add_left_comm, add_assoc] using he.symm
  rw [heq, norm_sub_rev x y] at lip
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  exact (not_lt_of_ge lip) (mul_lt_of_lt_one_left hpos hL)

/-- A measurable hull of the image suffices. In particular this lemma does
not impose a measurability condition on a singular set of anchors. -/
theorem euler_area {U S : Set EulerPoint} {F : EulerPoint → EulerPoint}
    {A : EulerPoint → EulerMatrix} {q : ℝ}
    (hU : MeasurableSet U) (hS : S ⊆ U)
    (hd : ∀ x ∈ U, HasFDerivAt F (A x) x)
    (hinj : InjOn F U) (hl : ∀ x ∈ U, q ≤ |(A x).det|) :
    ENNReal.ofReal q * volume S ≤ volume (F '' S) := by
  classical
  let T := toMeasurable volume (F '' S)
  let G : EulerPoint → EulerPoint := U.piecewise F 0
  have hc : ContinuousOn F U := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hg : Measurable G := hc.measurable_piecewise continuous_zero.continuousOn hU
  let V := U ∩ G ⁻¹' T
  have hm : MeasurableSet V := hU.inter (hg (measurableSet_toMeasurable _ _))
  have hGF : EqOn G F U := piecewise_eqOn _ _ _
  have hSV : S ⊆ V := by
    intro y hy
    refine ⟨hS hy, ?_⟩
    change G y ∈ T
    rw [hGF (hS hy)]
    exact subset_toMeasurable _ _ (mem_image_of_mem _ hy)
  have hVT : F '' V ⊆ T := by
    rintro _ ⟨y,hy,rfl⟩
    rw [← hGF hy.1]
    exact hy.2
  calc
    _ ≤ ENNReal.ofReal q * volume V := mul_le_mul_right (measure_mono hSV) _
    _ = ∫⁻ _ in V, ENNReal.ofReal q := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in V, ENNReal.ofReal |(A x).det| := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with x hx
      exact ENNReal.ofReal_le_ofReal (hl x hx.1)
    _ ≤ volume (F '' V) := lintegral_abs_det_fderiv_le_addHaar_image
      ((volume : Measure ℝ).prod volume) hm
      (fun y hy => (hd y hy.1).hasFDerivWithinAt) (hinj.mono inter_subset_left)
    _ ≤ volume T := measure_mono hVT
    _ = volume (F '' S) := measure_toMeasurable _

theorem EulerBounds.step_compression (h : EulerBounds B D s t c R M L)
    (hL : L * |t - s| < 1) {S : Set EulerPoint} (hS : S ⊆ ball c R) :
    ENNReal.ofReal (1 - 2 * (L * |t - s|) ^ 2) * volume S ≤
      volume (eulerStep B s t '' S) := by
  refine euler_area (A := fun x => ContinuousLinearMap.id ℝ EulerPoint + eulerDShift D s t x)
    measurableSet_ball hS ?_ (h.step_injOn hL) ?_
  · exact fun x hx => (hasFDerivAt_id x).add (h.shift_deriv hx)
  · exact fun x hx => euler_det_lower _ (h.dshift_trace hx) (h.dshift_le hx)

end PartialSQG
