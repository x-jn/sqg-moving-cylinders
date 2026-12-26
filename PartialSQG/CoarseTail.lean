/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.NearPair
public import PartialSQG.CappedTail
public import PartialSQG.Iteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail integrals at one and two reference scales

The cutoff change on bounded patches costs a constant depending on the child
scale and the patch radius. The exterior kernel is estimated by an inverse
cube. A separate interior estimate retains the full Lᵖ gain of the scalar.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {μ R σ q p M A L : ℝ} {x y : X} {f : X → ℝ}

theorem smoothTailK_uniform (hμ : 0 < μ) (z : X) :
    ‖smoothTailK μ z‖ ≤ (μ/2) ^ (-2:ℝ) := by
  rcases le_total (len z) (μ/2) with hz | hz
  · rw [smoothTailK_zero hμ hz,norm_zero]
    positivity
  exact ((norm_smoothTailK_le _ _).trans (norm_kernel_le _)).trans
    (Real.rpow_le_rpow_of_nonpos (half_pos hμ) hz (by norm_num))

@[fun_prop] theorem measurable_relativeTail (μ : ℝ) (x : X) :
    Measurable (relativeTail μ x) :=
  ((measurable_smoothTailK μ).comp (measurable_const.sub measurable_id)).sub
    ((measurable_smoothTailK _).comp measurable_neg)

theorem relativeTail_far (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hy : 2 * (1 + len x) ≤ ‖y‖) :
    ‖relativeTail μ x y‖ ≤ 8 * len x * (max 1 ‖y‖) ^ (-3:ℝ) := by
  have h := hy.trans (norm_le_len y)
  have hx := len_nonneg x
  have hy1 : 1 ≤ ‖y‖ := by linarith
  have h1 : 1 ≤ len (x-y) := by
    linarith only [h,hx,(abs_le.mp (abs_len_sub_le x y)).1]
  have h2 : 1 ≤ len (-y) := by rw [len_neg]; exact hy1.trans (norm_le_len _)
  rw [relativeTail,smoothTailK_outer hμ (hμ1.trans h1),smoothTailK_outer one_pos h2,
    ← farK_eq_kernel h1, ← farK_eq_kernel h2,max_eq_right hy1]
  exact (norm_farK_sub_le x y h).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hy1) (norm_le_len _) (by norm_num))
    (by positivity))

def coarseKernelC (R μ : ℝ) : ℝ :=
  16 * R + 2 * (μ/2) ^ (-2:ℝ) * (6*R)^3

def coarseGrowthC (R μ σ : ℝ) : ℝ := coarseKernelC R μ * (5 * cappedTailC σ)

theorem coarseKernelC_pos (hR : 1 ≤ R) (hμ : 0 < μ) : 0 < coarseKernelC R μ := by
  have := one_pos.trans_le hR
  unfold coarseKernelC
  positivity

theorem coarseGrowthC_pos (hR : 1 ≤ R) (hμ : 0 < μ) (hσ : σ < 1) :
    0 < coarseGrowthC R μ σ :=
  mul_pos (coarseKernelC_pos hR hμ) (mul_pos (by norm_num) (cappedTailC_pos hσ))


theorem relativeTail_bound (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hx : x ∈ ball (0:X) R) (y : X) :
    ‖relativeTail μ x y‖ ≤ coarseKernelC R μ * (max 1 ‖y‖)^(-3:ℝ) := by
  have hx' : ‖x‖ < R := by simpa [mem_ball] using hx
  have hlen : len x ≤ 2 * R := (len_le_two_mul_norm _).trans (by linarith)
  have hR0 := one_pos.trans_le hR
  have hy0 : 0 < max 1 ‖y‖ := one_pos.trans_le (le_max_left _ _)
  by_cases hy : 2 * (1 + len x) ≤ ‖y‖
  · refine (relativeTail_far hμ hμ1 hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold coarseKernelC
    exact (show 8 * len x ≤ 16 * R by linarith).trans (le_add_of_nonneg_right (by positivity))
  have hmax : max 1 ‖y‖ ≤ 6*R := max_le (by linarith) (by linarith)
  have hk : ‖relativeTail μ x y‖ ≤ 2 * (μ/2) ^ (-2:ℝ) := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (smoothTailK_uniform hμ _)
      ((smoothTailK_uniform zero_lt_one _).trans ?_))
    exact Real.rpow_le_rpow_of_nonpos (half_pos hμ) (by linarith) (by norm_num)
  rw [Real.rpow_neg hy0.le, Real.rpow_ofNat, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul hk (pow_le_pow_left₀ hy0.le hmax 3) (by positivity)
    (by positivity)).trans (le_add_of_nonneg_left (by positivity))

/-- The fixed-ball estimate (R0) for the normalized tail, also valid for
the child-scale comparison. No global amplitude enters the result. -/
theorem relativeTail_growth (hq : 1 ≤ q) (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hσ : σ < 1) (hf : Measurable f) (hM : ∀ᵐ z : X, |f z| ≤ M)
    (hg : ∀ D : ℝ, 1 ≤ D → Iteration.mass q f 0 D 0 ≤ D^(2+σ*q))
    (hx : x ∈ ball (0:X) R) :
    Integrable (relativeTailIntegrand μ f x) ∧
    ‖∫ z, relativeTailIntegrand μ f x z‖ ≤ coarseGrowthC R μ σ := by
  have hi (D : ℝ) (_ : 1 ≤ D) : IntegrableOn (fun y => |f y|^q) (ball 0 D) := by
    simpa only [sub_zero] using (Iteration.localMoments_of_bounded
      (one_pos.trans_le hq) hf hM 0 D 0)
  have hg' (D : ℝ) (hD : 1 ≤ D) : (∫ y in ball 0 D, |f y|^q) ≤ 1 * D^(2+q*σ) := by
    simpa only [Iteration.mass, sub_zero, one_mul, mul_comm q σ] using hg D hD
  obtain ⟨hI, hL⟩ := capped_tail_of_rpow hσ hq hf hi hg'
  let F := relativeTailIntegrand μ f x
  let W := fun y => |f y| * (max 1 ‖y‖)^(-3:ℝ)
  have hm : Measurable F := hf.smul (measurable_relativeTail _ _)
  have hdom (y) : ‖F y‖ ≤ coarseKernelC R μ * W y := by
    unfold F relativeTailIntegrand W
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (relativeTail_bound hR hμ hμ1 hx _) (abs_nonneg _)
  have hW := hI.const_mul (coarseKernelC R μ)
  have hF := hW.mono' hm.aestronglyMeasurable (Eventually.of_forall hdom)
  refine ⟨hF, (norm_integral_le_integral_norm F).trans ((integral_mono hF.norm hW hdom).trans ?_)⟩
  rw [integral_const_mul]
  rw [show (4:ℝ)+1 = 5 by norm_num] at hL
  exact mul_le_mul_of_nonneg_left hL (coarseKernelC_pos hR hμ).le


def tailLpCost (p : ℝ) : ℝ :=
  kernelC (2*p-2) * ((1:ℝ)/2) ^ (-(2*p-2))

def tailHolderCost (q : ℝ) : ℝ :=
  tailLpCost (Real.conjExponent q) ^ (1/Real.conjExponent q)

theorem tailLpCost_pos (hp : 1 < p) : 0 < tailLpCost p :=
  mul_pos (kernelC_pos (by linarith)) (by positivity)

theorem tailHolderCost_pos (hq : 1 < q) : 0 < tailHolderCost q :=
  Real.rpow_pos_of_pos (tailLpCost_pos (Real.HolderConjugate.conjExponent hq).symm.lt) _

/-- The unit smooth tail is in every strictly superunit Lᵖ space. -/
theorem smoothTail_power (hp : 1 < p) :
    Integrable (fun z => ‖smoothTailK 1 z‖ ^ p) ∧
    (∫ z, ‖smoothTailK 1 z‖ ^ p) ≤ tailLpCost p := by
  let s := 2*p-2
  let E := {z : X | 1/2 ≤ len z}
  let W := E.indicator (fun z => len z ^ (-s-2))
  have he : MeasurableSet E := measurableSet_le measurable_const measurable_len
  have hs : 0 < s := by unfold s; linarith
  have hW : Integrable W :=
    (integrableOn_len_far hs (by norm_num : (0:ℝ)<1/2)).integrable_indicator he
  have hd (z : X) : ‖smoothTailK 1 z‖ ^ p ≤ W z := by
    by_cases hz : z ∈ E
    · have hl : 0 < len z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hz
      refine (Real.rpow_le_rpow (norm_nonneg _)
        ((norm_smoothTailK_le _ _).trans (norm_kernel_le z)) (one_pos.trans hp).le).trans_eq ?_
      unfold W
      rw [indicator_of_mem hz, ← Real.rpow_mul hl.le, show -2 * p = -s - 2 by unfold s; ring]
    have hl : len z ≤ 1/2 := (not_le.mp hz).le
    unfold W
    rw [indicator_of_notMem hz, smoothTailK_zero zero_lt_one hl, norm_zero,
      Real.zero_rpow (one_pos.trans hp).ne']
  have hi : Integrable (fun z => ‖smoothTailK 1 z‖ ^ p) := by
    refine hW.mono' ((measurable_smoothTailK _).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hd z
  refine ⟨hi, (integral_mono hi hW hd).trans ?_⟩
  unfold W
  rw [integral_indicator he]
  exact integral_len_far_le hs (by norm_num)


theorem smoothTail_holder {B : Set X} (hq : 1 < q) (hf : Measurable f)
    (hi : IntegrableOn (fun y => |f y| ^ q) B) (x : X) :
    IntegrableOn (fun z => f z • smoothTailK 1 (x-z)) B ∧
    ‖∫ z in B, f z • smoothTailK 1 (x-z)‖ ≤
      (∫ z in B, |f z| ^ q) ^ (1/q) * tailHolderCost q := by
  let p := Real.conjExponent q
  let k := fun z => ‖smoothTailK 1 (x-z)‖
  have hp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hkm : Measurable k :=
    ((measurable_smoothTailK _).comp (measurable_const.sub measurable_id)).norm
  have hk := smoothTail_power hp.symm.lt
  have hki : Integrable (fun z => k z ^ p) := hk.1.comp_sub_left x
  have hfm : MemLp f (ENNReal.ofReal q) (volume.restrict B) := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp.pos) ENNReal.ofReal_ne_top).mp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.pos.le, Real.norm_eq_abs] using hi
  have hkp : MemLp k (ENNReal.ofReal p) (volume.restrict B) := by
    apply (integrable_norm_rpow_iff hkm.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp.symm.pos) ENNReal.ofReal_ne_top).mp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.symm.pos.le, k,norm_norm] using
      (hki.integrableOn (s := B))

  let _ : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hp.ennrealOfReal
  have hm : Integrable (fun y => ‖f y‖ * k y) (volume.restrict B) := hfm.norm.integrable_mul hkp
  have hv : IntegrableOn (fun z => f z • smoothTailK 1 (x-z)) B := by
    refine hm.mono' (hf.smul ((measurable_smoothTailK _).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => (norm_smul _ _).le
  have hho := integral_mul_norm_le_Lp_mul_Lq hp hfm hkp
  simp only [k,Real.norm_eq_abs,abs_norm] at hho
  have hkb : (∫ z in B, k z ^ p) ≤ tailLpCost p := by
    refine (setIntegral_le_integral hki
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg (smoothTailK 1 (x-z))) p)).trans ?_
    rw [show (∫ z, k z ^ p) = ∫ z, ‖smoothTailK 1 z‖ ^ p from
      integral_sub_left_eq_self (fun z => ‖smoothTailK 1 z‖ ^ p) volume x]
    exact hk.2
  refine ⟨hv, (norm_integral_le_integral_norm _).trans ?_⟩
  simp_rw [norm_smul, Real.norm_eq_abs]
  exact hho.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (smoothTailK 1 (x-z))) p)
      hkb hp.symm.one_div_nonneg) (Real.rpow_nonneg
        (integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg (f z)) _) _))


private theorem relativeTail_inner {B : Set X} (hq : 1 < q) (hf : Measurable f)
    (hi : IntegrableOn (fun y => |f y| ^ q) B) (x : X) :
    IntegrableOn (relativeTailIntegrand 1 f x) B ∧
    ‖∫ z in B, relativeTailIntegrand 1 f x z‖ ≤
      2 * ((∫ z in B, |f z| ^ q) ^ (1/q) * tailHolderCost q) := by
  obtain ⟨h₁,e₁⟩ := smoothTail_holder hq hf hi x
  obtain ⟨h₂,e₂⟩ := smoothTail_holder hq hf hi 0
  have he : relativeTailIntegrand 1 f x = fun z =>
      f z • smoothTailK 1 (x-z) - f z • smoothTailK 1 (0-z) := by
    funext z
    rw [relativeTailIntegrand,relativeTail, zero_sub,smul_sub]
  rw [he]
  refine ⟨h₁.integrable.sub h₂.integrable,?_⟩
  rw [integral_sub h₁.integrable h₂.integrable,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add e₁ e₂)

def outerWeight (f : X → ℝ) (y : X) : ℝ := |f y| * (max 1 ‖y‖)^(-3:ℝ)

theorem outerWeight_nonneg (f : X → ℝ) (y : X) : 0 ≤ outerWeight f y := by
  unfold outerWeight
  positivity


/-- The integral up to radius 16L retains the scalar exponent. Beyond it use
the inverse-cube decay of a difference of tails. -/
theorem relativeTail_split (hq : 1 < q) (hL : 1 ≤ L) (hf : Measurable f)
    (hi : IntegrableOn (fun y => |f y| ^ q) (ball 0 (16*L)))
    (hw : IntegrableOn (outerWeight f) (ball 0 L)ᶜ)
    (hx : x ∈ ball 0 (2*L)) :
    Integrable (relativeTailIntegrand 1 f x) ∧
    ‖∫ y, relativeTailIntegrand 1 f x y‖ ≤
      2 * ((∫ y in ball 0 (16*L), |f y| ^ q) ^ (1/q) * tailHolderCost q) +
        32 * L * ∫ y in (ball 0 L)ᶜ, outerWeight f y := by
  let B := ball (0:X) (16*L)
  have hL0 := one_pos.trans_le hL
  have hB : MeasurableSet B := measurableSet_ball
  have hsub : Bᶜ ⊆ (ball 0 L)ᶜ := compl_subset_compl.mpr (ball_subset_ball (by linarith))
  have hnx : ‖x‖ < 2*L := by simpa [mem_ball] using hx
  have hl : len x ≤ 4*L := by linarith only [len_le_two_mul_norm x,hnx]
  have hm : Measurable (relativeTailIntegrand 1 f x) := hf.smul (measurable_relativeTail _ _)
  have hd : ∀ᵐ y ∂volume.restrict Bᶜ,
      ‖relativeTailIntegrand 1 f x y‖ ≤ 32 * L * outerWeight f y := by
    filter_upwards [ae_restrict_mem hB.compl] with y hy
    have hy' : 16*L ≤ ‖y‖ := by simpa [B,mem_ball] using hy
    have h := relativeTail_far (x := x) (y := y) one_pos le_rfl (by linarith)
    rw [relativeTailIntegrand,norm_smul,Real.norm_eq_abs,outerWeight,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity))) (abs_nonneg _)
  have hw' := (hw.mono_set hsub).integrable.const_mul (32*L)
  have ho : IntegrableOn (relativeTailIntegrand 1 f x) Bᶜ :=
    hw'.mono' hm.aestronglyMeasurable hd
  obtain ⟨hj, hj'⟩ := relativeTail_inner hq hf hi x
  have hv : Integrable (relativeTailIntegrand 1 f x) := by
    simpa only [B,union_compl_self,integrableOn_univ] using hj.union ho
  refine ⟨hv,?_⟩
  rw [← integral_add_compl hB hv]
  refine (norm_add_le _ _).trans (add_le_add hj' ?_)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae ho.integrable.norm
    hw' hd).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hw
    (Eventually.of_forall (outerWeight_nonneg _)) (Eventually.of_forall fun _ hh => hsub hh))
    (by positivity)


/-- Small growth at scales beyond L suffices for the tail bound. Inside L
the scalar is deliberately discarded before applying the growth estimate. -/
theorem outerWeight_control {η : ℝ} (hq : 1 ≤ q) (hσ : σ < 1)
    (hη : 0 < η) (hA : 0 ≤ A) (hf : Measurable f)
    (hi : ∀ D : ℝ, 1 ≤ D → IntegrableOn (fun y => |f y|^q) (ball 0 D))
    (hg : ∀ D : ℝ, L ≤ D → (∫ y in ball 0 D, |f y|^q) ≤ A * η^q * D^(2+q*σ)) :
    IntegrableOn (outerWeight f) (ball 0 L)ᶜ ∧
    (∫ y in (ball 0 L)ᶜ, outerWeight f y) ≤ η * ((4+A) * cappedTailC σ) := by
  let B := (ball (0:X) L)ᶜ
  let g := B.indicator (fun y => f y / η)
  have hB : MeasurableSet B := measurableSet_ball.compl
  have hgm : Measurable g := (hf.div_const η).indicator hB
  have hq0 := zero_lt_one.trans_le hq
  have hge : (fun y => |g y|^q) =
      B.indicator (fun y => |f y|^q / η^q) := by
    funext y
    by_cases hy : y ∈ B
    · simp only [g, indicator_of_mem hy, abs_div, abs_of_pos hη,
        Real.div_rpow (abs_nonneg _) hη.le]
    · simp [g, indicator_of_notMem hy, Real.zero_rpow hq0.ne']
  have hgi (D : ℝ) (hD : 1 ≤ D) : IntegrableOn (fun y => |g y|^q) (ball 0 D) := by
    rw [hge]
    exact ((hi D hD).integrable.div_const _).indicator hB

  have hbound (D : ℝ) (hD : 1 ≤ D) : (∫ y in ball 0 D, |g y|^q) ≤ A * D^(2+q*σ) := by
    have hD0 := one_pos.trans_le hD
    rw [hge, setIntegral_indicator hB]
    by_cases h : L ≤ D
    · rw [integral_div, div_le_iff₀ (by positivity)]
      exact (setIntegral_mono_set (s := ball 0 D ∩ B) (hi D hD) (Eventually.of_forall fun y =>
        Real.rpow_nonneg (abs_nonneg (f y)) q) (Eventually.of_forall fun _ h => h.1)).trans
          ((hg D h).trans_eq (by ring))
    have he : ball (0:X) D ∩ B = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun y hy =>
        hy.2 (ball_subset_ball (not_le.mp h).le hy.1)
    rw [he, setIntegral_empty]
    positivity
  obtain ⟨hgi',hbound'⟩ := capped_tail_of_rpow hσ hq hgm hgi hbound
  have he : B.indicator (outerWeight f) = fun y => η * outerWeight g y := by
    funext y
    by_cases hy : y ∈ B
    · simp only [g,outerWeight,indicator_of_mem hy,abs_div, abs_of_pos hη]
      rw [← mul_assoc, mul_div_cancel₀ _ hη.ne']
    · simp [g, outerWeight,hy]
  rw [← integrable_indicator_iff hB, ← integral_indicator hB, he, integral_const_mul]
  exact ⟨hgi'.const_mul η, mul_le_mul_of_nonneg_left hbound' hη.le⟩

end PartialSQG
