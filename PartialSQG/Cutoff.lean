/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Iteration
public import PartialSQG.Speed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Spatial cutoffs and smooth unit-mass averaging

We use the finite-dimensional smooth bump theorem for the product norm
on the plane. Differentiation is applied to the smooth bump itself.
Scaling a fixed bump gives one derivative constant for all radii. The
translated cutoff with inner radius half the averaging radius has
mass at least the area of the inner square.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Metric MeasureTheory
open scoped ContDiff

def unitCut : ContDiffBump (0 : X) := ⟨1, 2, zero_lt_one, by norm_num⟩

/-- Spatial cutoff with inner radius L and outer radius 2L for L positive. -/
def cutoff (L : ℝ) (x : X) : ℝ := unitCut (L⁻¹ • x)

theorem cutoff_contDiff (L : ℝ) : ContDiff ℝ ∞ (cutoff L) :=
  (unitCut.contDiff (n := ⊤)).comp ((contDiff_const (c := L⁻¹)).smul contDiff_id)

theorem cutoff_nonneg (L : ℝ) (x : X) : 0 ≤ cutoff L x := unitCut.nonneg

theorem cutoff_le_one (L : ℝ) (x : X) : cutoff L x ≤ 1 := unitCut.le_one

theorem cutoff_even (L : ℝ) (x : X) : cutoff L (-x) = cutoff L x := by
  rw [cutoff, smul_neg, unitCut.neg]
  rfl

variable {L : ℝ} {x y : X}

theorem cutoff_one_closed (hL : 0 < L) (hx : x ∈ closedBall 0 L) : cutoff L x = 1 := by
  apply unitCut.one_of_mem_closedBall
  change dist (L⁻¹ • x) 0 ≤ (1 : ℝ)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL,
    ← div_eq_inv_mul, div_le_one hL]
  simpa only [mem_closedBall, dist_zero_right] using hx

theorem cutoff_one (hL : 0 < L) (hx : x ∈ ball 0 L) : cutoff L x = 1 :=
  cutoff_one_closed hL (ball_subset_closedBall hx)

theorem cutoff_zero (hL : 0 < L) (hx : x ∉ ball 0 (2*L)) : cutoff L x = 0 := by
  apply unitCut.zero_of_le_dist
  change (2 : ℝ) ≤ dist (L⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL,
    ← div_eq_inv_mul, le_div_iff₀ hL]
  simpa only [mem_ball, dist_zero_right, not_lt] using hx

theorem cutoff_tsupport (hL : 0 < L) : tsupport (cutoff L) ⊆ closedBall 0 (2*L) := by
  refine closure_minimal (fun z hz => ball_subset_closedBall ?_) isClosed_closedBall
  exact by_contra fun hn => hz (cutoff_zero hL hn)

theorem cutoff_compact (hL : 0 < L) : HasCompactSupport (cutoff L) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (2*L))
    fun _ hx => cutoff_zero hL (fun hy => hx (ball_subset_closedBall hy))

theorem cutoff_integrable (hL : 0 < L) : Integrable (cutoff L) :=
  (cutoff_contDiff L).continuous.integrable_of_hasCompactSupport (cutoff_compact hL)

theorem cutoff_data (hL : 0 < L) : Iteration.cutoffData cutoff L :=
  ⟨(cutoff_contDiff L).continuous.measurable, (cutoff_integrable hL).integrableOn,
    Eventually.of_forall (cutoff_nonneg L), fun _ hx => cutoff_one hL hx,
    Eventually.of_forall (cutoff_le_one L)⟩

theorem unitCut_grad :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : X, ‖fderiv ℝ unitCut x‖ ≤ C := by
  have hf : ContDiff ℝ ∞ unitCut := unitCut.contDiff
  obtain ⟨C,hC⟩ := (unitCut.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  exact ⟨max 1 C, le_max_left _ _, fun z => (hC z).trans (le_max_right _ _)⟩

def cutoffC : ℝ := unitCut_grad.choose

theorem cutoffC_one : 1 ≤ cutoffC := unitCut_grad.choose_spec.1

theorem cutoff_lip (hL : 0 < L) (x y : X) :
    |cutoff L x - cutoff L y| ≤ cutoffC / L * dist x y := by
  have hf : ContDiff ℝ ∞ unitCut := unitCut.contDiff
  have hb : ∀ z : X, ‖fderiv ℝ unitCut z‖ ≤ cutoffC := unitCut_grad.choose_spec.2
  have h := (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hb z)
    (mem_univ (L⁻¹ • y)) (mem_univ (L⁻¹ • x))
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_smul₀, Real.norm_eq_abs, abs_inv,
    abs_of_pos hL, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

theorem cutoff_grad (hL : 0 < L) (x : X) : ‖fderiv ℝ (cutoff L) x‖ ≤ cutoffC / L := by
  apply ((cutoff_contDiff L).differentiable (by simp) x).hasFDerivAt.le_of_lip'
    (div_nonneg (zero_le_one.trans cutoffC_one) hL.le)
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, ← dist_eq_norm]
    exact cutoff_lip hL y x

/-- Smooth time localization on an arbitrary open set. No relation
between the endpoints is required. -/
theorem exists_time_cutoff {I : Set ℝ} {a b : ℝ} (hI : IsOpen I) (hab : Icc a b ⊆ I) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ I ∧
      (∀ t, 0 ≤ η t) ∧ (∀ t, η t ≤ 1) ∧ ∀ t ∈ Icc a b, η t = 1 := by
  obtain ⟨V,hV,hsub,hcl,hc⟩ := exists_open_between_and_isCompact_closure isCompact_Icc hI hab
  obtain ⟨f,hf,hfd,hfr⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g,hg,hgd,hgr⟩ :=
    (isClosed_Icc (a := a) (b := b)).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hn (t : ℝ) : 0 ≤ f t := (hfr (mem_range_self t)).1
  have hm (t : ℝ) : 0 ≤ g t := (hgr (mem_range_self t)).1
  have hp (t : ℝ) : 0 < f t + g t := by
    by_cases ht : t ∈ Icc a b
    · have h : t ∈ Function.support f := hf.symm ▸ hsub ht
      exact add_pos_of_pos_of_nonneg ((hn t).lt_of_ne (Ne.symm h)) (hm t)
    · have h : t ∈ Function.support g := by rw [hg]; exact ht
      exact add_pos_of_nonneg_of_pos (hn t) ((hm t).lt_of_ne (Ne.symm h))
  let η : ℝ → ℝ := fun t => f t / (f t + g t)
  have hs : tsupport η = closure V := by
    have hs' : Function.support (fun t => f t + g t) = univ :=
      eq_univ_of_forall (fun t => (hp t).ne')
    simp only [tsupport, η, Function.support_div, hs', hf, inter_univ]
  refine ⟨η, hfd.div (hfd.add hgd) (fun t => (hp t).ne'), by rw [HasCompactSupport, hs]; exact hc,
    by rw [hs]; exact hcl,
    fun t => div_nonneg (hn t) (hp t).le,
    fun t => (div_le_one (hp t)).mpr (le_add_of_nonneg_right (hm t)), ?_⟩
  intro t ht
  have hz : g t = 0 := by
    by_contra h
    have ht' : t ∈ Function.support g := h
    rw [hg] at ht'
    exact ht' ht
  exact (div_eq_one_iff_eq (hp t).ne').mpr (by rw [hz, add_zero])

/-- Mass of a translated cutoff whose outer radius is L. -/
def mollifierMass (L : ℝ) (x : X) : ℝ :=
  ∫ y, cutoff (L / 2) (y - x)

/-- A unit-mass nonnegative smooth weight on the open ball of radius L. -/
def mollifier (L : ℝ) (x y : X) : ℝ :=
  cutoff (L / 2) (y-x) / mollifierMass L x

private theorem cut_center_zero (hL : 0 < L) (hy : y ∉ ball x L) :
    cutoff (L / 2) (y-x) = 0 := by
  apply cutoff_zero (half_pos hL)
  simpa only [mem_ball, dist_zero_right, show 2*(L/2) = L by ring,
    dist_eq_norm,sub_zero] using hy

private theorem cut_center_smooth (L : ℝ) (x : X) :
    ContDiff ℝ ∞ (fun y => cutoff (L / 2) (y - x)) :=
  (cutoff_contDiff _).comp (contDiff_id.sub (contDiff_const (c := x)))

private theorem cut_center_integrable (hL : 0 < L) (x : X) :
    Integrable (fun y => cutoff (L / 2) (y - x)) :=
  (cut_center_smooth L x).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall x L)
      fun _ hy => cut_center_zero hL (fun hb => hy (ball_subset_closedBall hb)))

theorem mollifierMass_lower (hL : 0 < L) (x : X) : L ^ 2 ≤ mollifierMass L x := by
  have hv : volume.real (ball x (L/2)) = L ^ 2 := by
    rw [← ball_prod_same x.1 x.2, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_ball (half_pos hL).le, Real.volume_real_ball (half_pos hL).le]
    ring
  calc
    _ = ∫ _y in ball x (L/2), (1 : ℝ) := by rw [setIntegral_const, hv, smul_eq_mul, mul_one]
    _ = ∫ y in ball x (L/2), cutoff (L/2) (y-x) := by
      refine setIntegral_congr_fun measurableSet_ball (fun y hy => (cutoff_one (half_pos hL) ?_).symm)
      simpa only [mem_ball, dist_zero_right, dist_eq_norm,sub_zero] using hy
    _ ≤ _ := setIntegral_le_integral (cut_center_integrable hL x)
      (Eventually.of_forall fun _ => cutoff_nonneg _ _)

theorem mollifierMass_pos (hL : 0 < L) (x : X) : 0 < mollifierMass L x :=
  (pow_pos hL 2).trans_le (mollifierMass_lower hL x)

theorem mollifier_contDiff (L : ℝ) (x : X) : ContDiff ℝ ∞ (mollifier L x) :=
  (cut_center_smooth L x).div_const _

theorem mollifier_zero (hL : 0 < L) (hy : y ∉ ball x L) : mollifier L x y = 0 := by
  rw [mollifier, cut_center_zero hL hy, zero_div]

theorem mollifier_tsupport (hL : 0 < L) (x : X) :
    tsupport (mollifier L x) ⊆ closedBall x L := by
  refine closure_minimal (fun z hz => ball_subset_closedBall ?_) isClosed_closedBall
  exact by_contra fun hn => hz (mollifier_zero hL hn)

theorem mollifier_compact (hL : 0 < L) (x : X) : HasCompactSupport (mollifier L x) :=
  HasCompactSupport.intro (isCompact_closedBall x L)
    fun _ hy => mollifier_zero hL (fun hb => hy (ball_subset_closedBall hb))

theorem mollifier_integrable (hL : 0 < L) (x : X) : Integrable (mollifier L x) :=
  (cut_center_integrable hL x).div_const _

theorem mollifier_integral (hL : 0 < L) (x : X) : (∫ y, mollifier L x y) = 1 := by
  unfold mollifier
  rw [integral_div]
  exact div_self (mollifierMass_pos hL x).ne'

theorem mollifier_nonneg (hL : 0 < L) (x y : X) : 0 ≤ mollifier L x y :=
  div_nonneg (cutoff_nonneg _ _) (mollifierMass_pos hL x).le

theorem mollifier_le (hL : 0 < L) (x y : X) : mollifier L x y ≤ 1 / L ^ 2 :=
  (div_le_div_of_nonneg_right (cutoff_le_one _ _) (mollifierMass_pos hL x).le).trans
    (div_le_div_of_nonneg_left zero_le_one (pow_pos hL 2) (mollifierMass_lower hL x))

theorem mollifier_weight : speedWeight 1 mollifier :=
  fun _ hL x => ⟨mollifier_integrable hL x, mollifier_integral hL x,
    fun _ hy => mollifier_zero hL hy,
    fun y => ⟨mollifier_nonneg hL x y, mollifier_le hL x y⟩⟩

def mollifierC : ℝ := 2 * cutoffC

theorem mollifierC_one : 1 ≤ mollifierC :=
  one_le_mul_of_one_le_of_one_le (by norm_num) cutoffC_one

theorem mollifierMass_translate (L : ℝ) (x : X) : mollifierMass L x = mollifierMass L 0 := by
  unfold mollifierMass
  rw [integral_sub_right_eq_self, integral_sub_right_eq_self]

theorem mollifier_translate (L : ℝ) (x y : X) :
    mollifier L x y = mollifier L 0 (y-x) := by
  rw [mollifier, mollifier, mollifierMass_translate L x, sub_zero]

theorem mollifier_symm (L : ℝ) (x y : X) : mollifier L x y = mollifier L y x := by
  rw [mollifier, mollifier, mollifierMass_translate L x, mollifierMass_translate L y,
    ← neg_sub x y, cutoff_even]

theorem mollifier_lip (hL : 0 < L) (x y z : X) :
    |mollifier L x y - mollifier L x z| ≤ mollifierC / L ^ 3 * dist y z := by
  rw [mollifier, mollifier, ← sub_div, abs_div, abs_of_pos (mollifierMass_pos hL x)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hL 2)
    (mollifierMass_lower hL x)).trans ?_
  refine (div_le_div_of_nonneg_right (cutoff_lip (half_pos hL) (y-x) (z-x))
    (pow_pos hL 2).le).trans ?_
  rw [dist_sub_right, mollifierC]
  exact le_of_eq (by field_simp)

theorem mollifier_grad (hL : 0 < L) (x y : X) :
    ‖fderiv ℝ (mollifier L x) y‖ ≤ mollifierC / L ^ 3 := by
  apply ((mollifier_contDiff L x).differentiable (by simp) y).hasFDerivAt.le_of_lip'
    (div_nonneg (zero_le_one.trans mollifierC_one) (pow_pos hL 3).le)
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, ← dist_eq_norm]
    exact mollifier_lip hL x z y

theorem mollifier_add (L : ℝ) (x y z : X) :
    mollifier L x (y+z) = mollifier L (x-z) y := by
  rw [mollifier_translate L x, mollifier_translate L (x-z)]
  congr 1
  abel

/-! ## Uniform bounds for derivatives of the averaging kernel -/

private theorem compact_grad_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : X, ‖f x - f y‖ ≤ C * dist x y := by
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨max 1 C, le_max_left _ _, fun x y => ?_⟩
  rw [dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => (hC z).trans (le_max_right _ _))
    (mem_univ y) (mem_univ x)

theorem unitCut_hess :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : X, ‖fderiv ℝ unitCut x - fderiv ℝ unitCut y‖ ≤ C * dist x y := by
  have hf : ContDiff ℝ ∞ unitCut := unitCut.contDiff
  exact compact_grad_lip (hf.fderiv_right (by simp)) (unitCut.hasCompactSupport.fderiv ℝ)

def cutoffD : ℝ := unitCut_hess.choose

theorem cutoffD_one : 1 ≤ cutoffD := unitCut_hess.choose_spec.1

def mollifierD : ℝ := 4 * cutoffD

theorem mollifierD_one : 1 ≤ mollifierD :=
  one_le_mul_of_one_le_of_one_le (by norm_num) cutoffD_one

private theorem unitCut_grad_lip (x y : X) :
    ‖fderiv ℝ unitCut x - fderiv ℝ unitCut y‖ ≤ cutoffD * dist x y :=
  unitCut_hess.choose_spec.2 x y

private theorem cut_norm_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (u v : F) :
    ‖a • (b • u) - a • (b • v)‖ = |a| * (|b| * ‖u - v‖) := by
  rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The exact scaling identity keeps the translated argument visible. -/
theorem mollifier_grad_eq (L : ℝ) (x y : X) :
    fderiv ℝ (mollifier L x) y =
      (mollifierMass L x)⁻¹ • ((L/2)⁻¹ • fderiv ℝ unitCut ((L/2)⁻¹ • (y-x))) := by
  let g : X → X := fun z => (L/2)⁻¹ • (z-x)
  have hg : HasFDerivAt g ((L/2)⁻¹ • ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul (L/2)⁻¹
  have hf : ContDiff ℝ ∞ unitCut := unitCut.contDiff
  have he : mollifier L x = (mollifierMass L x)⁻¹ • ((unitCut : X → ℝ) ∘ g) := by
    funext z
    simp only [mollifier, cutoff, g, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      div_eq_inv_mul]
  rw [he, (((hf.differentiable (by simp) (g y)).hasFDerivAt.comp y hg).const_smul
    (mollifierMass L x)⁻¹).fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

theorem mollifier_grad_lip (hL : 0 < L) (x y z : X) :
    ‖fderiv ℝ (mollifier L x) y - fderiv ℝ (mollifier L x) z‖ ≤
      mollifierD / L ^ 4 * dist y z := by
  have hM := mollifierMass_pos hL x
  have hI : 0 < (L/2)⁻¹ := inv_pos.mpr (half_pos hL)
  rw [mollifier_grad_eq, mollifier_grad_eq]
  refine (cut_norm_sub (mollifierMass L x)⁻¹ (L/2)⁻¹
    (fderiv ℝ unitCut ((L/2)⁻¹ • (y-x))) (fderiv ℝ unitCut ((L/2)⁻¹ • (z-x)))).le.trans ?_
  rw [abs_of_pos (inv_pos.mpr hM), abs_of_pos hI, ← div_eq_inv_mul]
  refine (div_le_div_of_nonneg_left (mul_nonneg hI.le (norm_nonneg _)) (pow_pos hL 2)
    (mollifierMass_lower hL x)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (unitCut_grad_lip _ _) hI.le) (pow_pos hL 2).le).trans ?_
  rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos hI, mollifierD]
  exact le_of_eq (by field_simp; ring)

theorem mollifier_hess (hL : 0 < L) (x y : X) :
    ‖fderiv ℝ (fderiv ℝ (mollifier L x)) y‖ ≤ mollifierD / L ^ 4 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (mollifier L x)) :=
    (mollifier_contDiff L x).fderiv_right (by simp)
  apply (hd.differentiable (by simp) y).hasFDerivAt.le_of_lip'
    (div_nonneg (zero_le_one.trans mollifierD_one) (pow_pos hL 4).le)
  exact Eventually.of_forall fun z => by
    rw [← dist_eq_norm z y]
    exact mollifier_grad_lip hL x z y

theorem mollifier_grad_translate (L : ℝ) (x y : X) :
    fderiv ℝ (mollifier L x) y = fderiv ℝ (mollifier L 0) (y-x) := by
  rw [mollifier_grad_eq, mollifier_grad_eq, mollifierMass_translate L x, sub_zero]

theorem mollifier_grad_center_lip (hL : 0 < L) (x y z : X) :
    ‖fderiv ℝ (mollifier L x) z - fderiv ℝ (mollifier L y) z‖ ≤
      mollifierD / L ^ 4 * dist x y := by
  rw [mollifier_grad_translate L x, mollifier_grad_translate L y]
  simpa only [dist_sub_left] using mollifier_grad_lip hL 0 (z-x) (z-y)

theorem mollifier_grad_zero (hL : 0 < L) (hy : y ∉ ball x L) :
    fderiv ℝ (mollifier L x) y = 0 := by
  have hm : IsLocalMin (mollifier L x) y := Eventually.of_forall fun z =>
    (mollifier_zero hL hy).le.trans (mollifier_nonneg hL x z)
  exact hm.fderiv_eq_zero

theorem cutoff_grad_inner (hL : 0 < L) (hx : x ∈ closedBall 0 L) :
    fderiv ℝ (cutoff L) x = 0 := by
  have hm : IsLocalMax (cutoff L) x := Eventually.of_forall fun z =>
    (cutoff_le_one L z).trans_eq (cutoff_one_closed hL hx).symm
  exact hm.fderiv_eq_zero

theorem cutoff_grad_outer (hL : 0 < L) (hx : x ∉ ball 0 (2*L)) :
    fderiv ℝ (cutoff L) x = 0 := by
  have hm : IsLocalMin (cutoff L) x := Eventually.of_forall fun z =>
    (cutoff_zero hL hx).le.trans (cutoff_nonneg L z)
  exact hm.fderiv_eq_zero

end PartialSQG
