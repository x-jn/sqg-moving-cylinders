/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.DifferenceTime
public import PartialSQG.MovingTest
public import PartialSQG.CapNear
public import PartialSQG.Mollify
import PartialSQG.NearPair
import Mathlib.Tactic.Ring

/-!
# The distributional law for spatial differences

Tests of integral zero remove the unknown time-dependent additive constant.
The symmetric dissipation pairing can be split into two absolutely integrable
terms for bounded measurable scalars and exponents strictly between zero and one.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

/-- The normalized weak equation modulo spatial constants. The velocity
in this equation is multiplied by the normalization amplitude. -/
def ZeroMeanLaw (I : Set ℝ) (α β e : ℝ) (f : Scalar) (v : Vector) : Prop :=
  ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ y, ψ y) = 0 →
    WeakTimeDerivative I (fun t => ∫ y, ψ y * f t y)
      (fun t => e * (∫ y, f t y * fderiv ℝ ψ y (v t y)) -
        (α / 2) * ∫ z : X × X,
          (f t z.1 - f t (z.1 + z.2)) * (ψ z.1 - ψ (z.1 + z.2)) *
            len z.2 ^ (-(2 + β)))

variable {I : Set ℝ} {a b α β e ε M : ℝ} {f : Scalar} {v : Vector}

private theorem time_pairing {η : ℝ → ℝ} (hab : a < b) (hs : tsupport η ⊆ Ioo a b)
    (F : ℝ → ℝ) : (∫ t in a..b, F t * η t) = ∫ t, F t * η t := by
  rw [intervalIntegral.integral_of_le hab.le]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h : t ∉ tsupport η := fun he => ht (Ioo_subset_Ioc_self (hs he))
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- Pass from the interval formulation to tests on the ambient line. -/
theorem MovingWeakBalance.weakTimeDerivative {φ : X → ℝ} {Y w : ℝ → X}
    (hw : MovingWeakBalance α β f v φ Y w a b) (hab : a < b) :
    WeakTimeDerivative (Ioo a b) (movingWeakMass f φ Y) (movingWeakRHS α β f v φ Y w) := by
  have hi {F : ℝ → ℝ} (h : IntervalIntegrable F volume a b) :
      LocallyIntegrableOn F (Ioo a b) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp h).mono_set
      Ioo_subset_Icc_self).locallyIntegrableOn
  refine ⟨hi hw.mass, hi hw.rhs, ?_⟩
  intro ψ hψ _ hs
  have h := hw.distrib a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) hab ψ hψ
    (hs.trans Ioo_subset_Icc_self)
  rw [time_pairing hab (tsupport_deriv_subset.trans hs), time_pairing hab hs] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A fixed test center and transport velocity `e • v` give the zero-mean law. -/
theorem zeroMeanLaw_of_balance (hab : a < b)
    (hw : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ y, ψ y) = 0 →
      MovingWeakBalance α β f (fun t y => e • v t y) ψ 0 0 a b) :
    ZeroMeanLaw (Ioo a b) α β e f v := by
  intro ψ hψ hc hz
  have h := (hw ψ hψ hc hz).weakTimeDerivative hab
  refine h.congr (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · simp only [movingWeakMass, Pi.zero_apply, sub_zero]
  · simp only [movingWeakRHS, movingDrift, Pi.zero_apply, sub_zero, map_smul,
      smul_eq_mul, mul_assoc, integral_const_mul]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- The first difference in a smooth test suffices for absolute integrability
of the kernel. At large displacements only the test's L¹ norm is used. -/
theorem test_dissipation_integrable {ψ : X → ℝ} (hb : 0 < β) (hu : β < 1)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z : X × X =>
      (ψ z.1 - ψ (z.1 + z.2)) * len z.2 ^ (-(2 + β))) (volume.prod volume) := by
  let D := fun z : X × X => (ψ z.1 - ψ (z.1 + z.2)) * len z.2 ^ (-(2 + β))
  let g := fun z : X => ∫ y : X, ‖D (y,z)‖
  have hm : Measurable D :=
    ((hψ.continuous.measurable.comp measurable_fst).sub
      (hψ.continuous.measurable.comp (measurable_fst.add measurable_snd))).mul
        ((measurable_len_rpow _).comp measurable_snd)
  have hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hsm : StronglyMeasurable g := hm.norm.stronglyMeasurable.integral_prod_left'
  have he (z : X) : ‖g z‖ = (∫ y : X, ‖ψ (y+z) - ψ y‖) * len z ^ (-(2+β)) := by
    have hgz : 0 ≤ g z := integral_nonneg fun y => norm_nonneg (D (y,z))
    rw [Real.norm_eq_abs, abs_of_nonneg hgz, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [D]
    rw [norm_mul, norm_sub_rev, Real.norm_eq_abs (len z ^ _),
      abs_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)]
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun z => (hi.sub (hi.comp_add_right z)).mul_const
      (len z ^ (-(2 + β))), ?_⟩
  have hn : IntegrableOn g (ball 0 1) := by
    refine ((integrableOn_norm_diss hu one_pos).integrable.mul_const
      (∫ y : X, ‖fderiv ℝ ψ y‖)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [he, mul_right_comm ‖z‖]
    exact mul_le_mul_of_nonneg_right (test_translate_l1 z hψ hc)
      (Real.rpow_nonneg (len_nonneg _) _)
  have hf : IntegrableOn g (ball 0 1)ᶜ := by
    refine ((integrableOn_len_ball_compl hb one_pos).integrable.const_mul
      (2 * ∫ y : X, ‖ψ y‖)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [he, show -β-2 = -(2+β) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (len_nonneg _) _)
    have ht : Integrable (fun y => ‖ψ (y+z)‖) := (hi.comp_add_right z).norm
    refine (integral_mono ((hi.comp_add_right z).sub hi).norm (ht.add hi.norm)
      (fun _ => norm_sub_le _ _)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add ht hi.norm, integral_add_right_eq_self (fun y => ‖ψ y‖), two_mul]
  simpa only [union_compl_self, integrableOn_univ] using hn.union hf

/-- Pairing a bounded scalar against the first difference of the test.
The equality follows by the measure-preserving involution
`(y,z) ↦ (y+z,-z)` and Fubini. Both sides are absolutely integrable. -/
theorem weak_pair_test {ψ u : X → ℝ} (hb : 0 < β) (hu : β < 1)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hm : Measurable u) (hM : ∀ᵐ y : X, |u y| ≤ M) :
    Integrable (fun z : X × X =>
      (u z.1 - u (z.1 + z.2)) * (ψ z.1 - ψ (z.1 + z.2)) * len z.2 ^ (-(2 + β))) ∧
    Integrable (fun z : X =>
      (∫ y : X, (ψ y - ψ (y+z)) * u y) * len z ^ (-(2 + β))) ∧
    (∫ z : X × X,
      (u z.1 - u (z.1 + z.2)) * (ψ z.1 - ψ (z.1 + z.2)) * len z.2 ^ (-(2 + β))) =
    2 * ∫ z : X, (∫ y : X, (ψ y - ψ (y+z)) * u y) * len z ^ (-(2 + β)) := by
  let F := fun z : X × X =>
    (ψ z.1 - ψ (z.1 + z.2)) * u z.1 * len z.2 ^ (-(2 + β))
  have hfm : Measurable F :=
    (((hψ.continuous.measurable.comp measurable_fst).sub
      (hψ.continuous.measurable.comp (measurable_fst.add measurable_snd))).mul
        (hm.comp measurable_fst)).mul ((measurable_len_rpow _).comp measurable_snd)
  have hi : Integrable F (volume.prod volume) := by
    refine ((test_dissipation_integrable hb hu hψ hc).norm.mul_const M).mono'
      hfm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM] with z hz
    simp only [F, norm_mul, Real.norm_eq_abs (u z.1)]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let S := fun z : X × X => (z.1 + z.2, -z.2)
  have hp : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_prod_neg (volume : Measure X) (volume : Measure X)).comp
      Measure.measurePreserving_swap
  have hj : Integrable (fun z => F (S z)) (volume.prod volume) :=
    (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, F z ∂volume.prod volume) = ∫ z, F (S z) ∂volume.prod volume := by
    have h := integral_map_of_stronglyMeasurable (μ := volume.prod volume)
      hp.measurable hfm.stronglyMeasurable
    rwa [hp.map_eq] at h
  have hs : (fun z : X × X =>
      (u z.1 - u (z.1 + z.2)) * (ψ z.1 - ψ (z.1 + z.2)) * len z.2 ^ (-(2 + β))) =
      fun z => F z + F (S z) := by
    funext z
    simp only [S, F, len_neg, add_neg_cancel_right]
    ring
  have ht (z : X) : (∫ y : X, F (y,z)) =
      (∫ y : X, (ψ y - ψ (y+z)) * u y) * len z ^ (-(2 + β)) :=
    integral_mul_const (len z ^ (-(2 + β))) (fun y : X => (ψ y - ψ (y+z)) * u y)
  rw [Measure.volume_eq_prod X X, hs]
  refine ⟨hi.add hj, ?_, ?_⟩
  · simpa only [ht] using hi.integral_prod_right
  · rw [integral_add hi hj, ← he, ← two_mul, integral_prod_symm _ hi]
    simp only [ht]

/-- Test the spatial difference with displacement `h` from base point `x`. -/
def differenceTest (ε : ℝ) (h x y : X) : ℝ :=
  mollifier ε (x+h) y - mollifier ε x y

def differenceFlux (e ε : ℝ) (u : X → ℝ) (w : X → X) (h x : X) : ℝ :=
  e * ∫ y, u y * fderiv ℝ (differenceTest ε h x) y (w y)

theorem differenceTest_contDiff (ε : ℝ) (h x : X) :
    ContDiff ℝ ∞ (differenceTest ε h x) :=
  (mollifier_contDiff ε (x+h)).sub (mollifier_contDiff ε x)

theorem differenceTest_compact (hε : 0 < ε) (h x : X) :
    HasCompactSupport (differenceTest ε h x) :=
  (mollifier_compact hε (x+h)).sub (mollifier_compact hε x)

theorem differenceTest_mean (hε : 0 < ε) (h x : X) :
    (∫ y, differenceTest ε h x y) = 0 := by
  unfold differenceTest
  rw [integral_sub (mollifier_integrable hε _) (mollifier_integrable hε _),
    mollifier_integral hε, mollifier_integral hε, sub_self]

theorem differenceTest_add (ε : ℝ) (h x y z : X) :
    differenceTest ε h x (y+z) = differenceTest ε h (x-z) y := by
  rw [differenceTest, differenceTest, mollifier_add, mollifier_add, add_sub_right_comm]

theorem differenceTest_mul_integrable {u : X → ℝ} (hε : 0 < ε)
    (hm : Measurable u) (hM : ∀ᵐ y : X, |u y| ≤ M) (h x : X) :
    Integrable (fun y => differenceTest ε h x y * u y) := by
  simp only [differenceTest, sub_mul]
  exact (mollifier_mul_integrable hε hm hM (x+h)).sub (mollifier_mul_integrable hε hm hM x)

/-- The full symmetric pairing against the two mollifiers is twice the
fractional operator applied to the spatial difference of convolutions. -/
theorem mollDiff_dissipation {u : X → ℝ} (hb : 0 < β) (hu : β < 1) (hε : 0 < ε)
    (hm : Measurable u) (hM : ∀ᵐ y : X, |u y| ≤ M) (h x : X) :
    Integrable (fun z : X × X =>
      (u z.1 - u (z.1 + z.2)) * (differenceTest ε h x z.1 -
        differenceTest ε h x (z.1 + z.2)) * len z.2 ^ (-(2 + β))) ∧
    Integrable (fun z : X =>
      (mollDiff ε u h x - mollDiff ε u h (x-z)) * len z ^ (-(2 + β))) ∧
    (∫ z : X × X,
      (u z.1 - u (z.1 + z.2)) * (differenceTest ε h x z.1 -
        differenceTest ε h x (z.1 + z.2)) * len z.2 ^ (-(2 + β))) =
    2 * capDiff β (mollDiff ε u h) x := by
  have ht (z : X) :
      (∫ y : X, (differenceTest ε h x y - differenceTest ε h x (y+z)) * u y) =
      mollDiff ε u h x - mollDiff ε u h (x-z) := by
    simp only [differenceTest_add, sub_mul]
    rw [integral_sub (differenceTest_mul_integrable hε hm hM h x)
      (differenceTest_mul_integrable hε hm hM h (x-z)),
      mollDiff_eq_integral hε hm hM, mollDiff_eq_integral hε hm hM]
    rfl
  simpa only [ht, capDiff] using weak_pair_test hb hu
    ((differenceTest_contDiff ε h x).of_le (by simp : 1 ≤ ∞))
    (differenceTest_compact hε h x) hm hM

/-- The distributional difference equation at every spatial base point
and displacement. The bound used to pass the kernel is allowed to depend
on the time slice and on the normalization. -/
theorem ZeroMeanLaw.mollified (hw : ZeroMeanLaw I α β e f v)
    (hb : 0 < β) (hu : β < 1) (hε : 0 < ε)
    (hf : ∀ᵐ t ∂volume.restrict I, Measurable (f t) ∧ ∃ B : ℝ, ∀ᵐ y : X, |f t y| ≤ B)
    (h x : X) :
    WeakTimeDerivative I (fun t => mollDiff ε (f t) h x)
      (fun t => differenceFlux e ε (f t) (v t) h x - α * capDiff β (mollDiff ε (f t) h) x) := by
  have ht := hw _ (differenceTest_contDiff ε h x) (differenceTest_compact hε h x)
    (differenceTest_mean hε h x)
  refine ht.congr ?_ ?_
  · filter_upwards [hf] with t ht
    obtain ⟨hm, B, hB⟩ := ht
    exact (mollDiff_eq_integral hε hm hB h x).symm
  · filter_upwards [hf] with t ht
    obtain ⟨hm, B, hB⟩ := ht
    rw [(mollDiff_dissipation hb hu hε hm hB h x).2.2, differenceFlux]
    ring

end PartialSQG
