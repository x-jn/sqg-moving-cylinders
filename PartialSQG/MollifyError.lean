/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Mollify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local fractional error of the spatial mollification

The pair integral uses Euclidean length while the averaging domain is a
square. Their comparison costs at most 2^(2+β), hence at most eight. The
time estimate allows any closed subinterval of the normalized chart.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Metric MeasureTheory Iteration Propagation

/-- The q-th power of the error norm on the inner square. -/
def mollError (q ε : ℝ) (f : X → ℝ) : ℝ :=
  ∫ x in ball (0:X) 8, |f x - mollify ε f x|^q

theorem mollError_nonneg (q ε : ℝ) (f : X → ℝ) : 0 ≤ mollError q ε f :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem measurable_mollError {F : Scalar} (hf : Measurable (Function.uncurry F)) (q ε : ℝ) :
    Measurable (fun t => mollError q ε (F t)) := by
  have hm : Measurable (fun z : Z => |F z.1 z.2 - mollify ε (F z.1) z.2|^q) :=
    (continuous_abs.measurable.comp (hf.sub (measurable_mollify hf ε))).pow_const _
  exact hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (ball (0:X) 8)) |>.measurable

variable {β q ε M : ℝ} {f : X → ℝ}

/-- The normalized averages have the area ratio four. -/
theorem mollify_average_rpow_le {R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (hq : 1 ≤ q)
    (hf : Measurable f) (hb : ∀ᵐ z ∂volume, |f z| ≤ M) :
    (∫ x in ball (0:X) R, |mollify ε f x|^q) / volume.real (ball (0:X) R) ≤
      4 * ((∫ x in ball (0:X) (2*R), |f x|^q) / volume.real (ball (0:X) (2*R))) := by
  have hr := hε.trans_le hR
  rw [Iteration.volume_ball _ hr.le, Iteration.volume_ball _ (by positivity)]
  refine (div_le_div_of_nonneg_right (mollify_integral_rpow_le hε hR hq hf hb)
    (by positivity : 0 ≤ 4 * R^2)).trans_eq ?_
  field_simp
  ring

/-- A bounded scalar has finite error moments even without a pair estimate. -/
theorem mollify_error_integrable (hε : 0 < ε) (hq : 0 < q) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (Y : X) (R : ℝ) :
    IntegrableOn (fun x => |f x - mollify ε f x|^q) (ball Y R) := by
  have hm : Measurable (fun x => f x - mollify ε f x) :=
    hf.sub (mollify_continuous hε hf hb).measurable
  have hx : ∀ᵐ z ∂volume, |f z - mollify ε f z| ≤ M + M := by
    filter_upwards [hb] with z hz
    exact (abs_sub _ _).trans (add_le_add hz (mollify_abs_le hε hf hb z))
  simpa only [sub_zero] using localMoments_of_bounded hq hm hx Y R 0

/-- Simultaneous growth control at every radius above one. -/
theorem Iteration.chartSize.mollify_mass {σ b : ℝ} {F : Scalar}
    (hf : chartSize β q σ 1 b F) (hq : 1 ≤ q) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Icc (-1) b), ∀ R : ℝ, 1 ≤ R →
      (∫ x in ball (0:X) R, |mollify ε (F t) x|^q) ≤
        (2:ℝ)^(2+σ*q) * R^(2+σ*q) := by
  obtain ⟨M, _, hM⟩ := hf.2.1
  filter_upwards [hM,hf.2.2.1] with t ht hp
  intro R hR
  refine (mollify_integral_rpow_le hε (hε'.trans hR) hq hf.1.of_uncurry_left ht).trans ?_
  simpa only [mass, sub_zero, Real.one_rpow, one_mul,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hR)]
    using hp.2 (2*R) (by linarith only [hR])

private theorem mollifier_jump_factor (hε : 0 < ε) (hu : β ≤ 1) :
    (1/ε^2) * (2*ε)^(2+β) ≤ 8 * ε^β := by
  have hp : (2:ℝ)^(2+β) ≤ 8 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2+β ≤ (3:ℝ) by linarith only [hu])).trans_eq ?_
    norm_num
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hε.le, Real.rpow_add hε, Real.rpow_two]
  calc
    _ = (2:ℝ)^(2+β) * ε^β := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hε.le _)

/-- Pointwise comparison with no division by the distance on the diagonal. -/
theorem mollifier_jump_le (hβ : 0 < β) (hu : β ≤ 1) (hq : 0 < q)
    (hε : 0 < ε) (f : X → ℝ) (x y : X) :
    mollifier ε x y * |f y - f x|^q ≤ (8*ε^β) * powerJump β q f x y := by
  by_cases h : y ∈ ball x ε
  · rcases eq_or_ne x y with rfl | hne
    · simp [powerJump, Real.zero_rpow hq.ne']
    have hp : 0 < len (x-y) := len_pos (sub_ne_zero.mpr hne)
    have hd : len (x-y) ≤ 2*ε := by
      refine (len_le_two_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← dist_eq_norm,dist_comm]
      exact (mem_ball.mp h).le
    have hd' : |f y - f x|^q ≤ (2*ε)^(2+β) * powerJump β q f x y := by
      calc
        _ = len (x-y)^(2+β) * powerJump β q f x y := by
          unfold powerJump
          rw [Real.rpow_neg hp.le, ← mul_assoc, mul_right_comm,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hp (2+β)).ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hp.le hd (by positivity)) (powerJump_nonneg ..)
    refine (mul_le_mul (mollifier_le hε x y) hd'
      (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mollifier_jump_factor hε hu) (powerJump_nonneg ..)
  · rw [mollifier_zero hε h, zero_mul]
    exact mul_nonneg (by positivity) (powerJump_nonneg ..)

/-- The pointwise error needs just one integrable slice of the pair kernel. -/
theorem mollify_error_pointwise (hβ : 0 < β) (hu : β ≤ 1) (hq : 1 ≤ q)
    (hε : 0 < ε) (hf : Measurable f) (hb : ∀ᵐ z ∂volume, |f z| ≤ M)
    {x : X} {B : Set X} (hs : ball x ε ⊆ B) (hi : IntegrableOn (powerJump β q f x) B) :
    |f x - mollify ε f x|^q ≤ (8*ε^β) * ∫ y in B, powerJump β q f x y := by
  have hq' := zero_lt_one.trans_le hq
  have hd : ∀ᵐ y ∂volume, |f y - f x| ≤ M + |f x| := by
    filter_upwards [hb] with y hy
    exact (abs_sub _ _).trans (add_le_add_left hy _)
  have he : mollify ε (fun y => f y - f x) x = mollify ε f x - f x := by
    unfold mollify
    simp_rw [mul_sub]
    rw [integral_sub (mollifier_mul_integrable hε hf hb x)
      ((mollifier_integrable hε x).mul_const (f x)),
      integral_mul_const, mollifier_integral hε x, one_mul]
  have hj := mollify_jensen hε hq (hf.sub_const (f x)) hd x
  rw [he, abs_sub_comm (mollify ε f x)] at hj
  refine hj.trans ?_
  have hm : Measurable (fun y => |f y - f x|^q) :=
    (continuous_abs.measurable.comp (hf.sub_const (f x))).pow_const _
  have hd' : ∀ᵐ y ∂volume, |(|f y - f x|^q)| ≤ (M + |f x|)^q := by
    filter_upwards [hd] with y hy
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy hq'.le
  have hzero : ∀ y ∉ B, mollifier ε x y * |f y - f x|^q = 0 := by
    intro y hy
    rw [mollifier_zero hε (fun h => hy (hs h)), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
  exact integral_mono (mollifier_mul_integrable hε hm hd' x).integrableOn
    (hi.integrable.const_mul _) (mollifier_jump_le hβ hu hq' hε f x)

theorem mollError_le_pair (hβ : 0 < β) (hu : β ≤ 1) (hq : 1 ≤ q)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hf : Measurable f) (hb : ∀ᵐ z ∂volume, |f z| ≤ M)
    (hi : finitePair β q f 0 16) :
    mollError q ε f ≤ 8*ε^β * pair β q f 0 16 := by
  have hB : ball (0:X) 8 ⊆ ball (0:X) 16 := ball_subset_ball (by norm_num)
  let D := fun x => ∫ y in ball (0:X) 16, powerJump β q f x y
  have hn (x : X) : 0 ≤ D x := integral_nonneg fun _ => powerJump_nonneg ..
  rw [pair_eq_iterated hi]
  unfold finitePair IntegrableOn at hi
  rw [← ball_prod_same, Measure.volume_eq_prod X X, ← Measure.prod_restrict] at hi
  have hdi : IntegrableOn D (ball (0:X) 16) := hi.integral_prod_left
  have hd : ∀ᵐ x ∂volume.restrict (ball (0:X) 8),
      |f x - mollify ε f x|^q ≤ 8*ε^β * D x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hB hi.prod_right_ae] with x hx hix
    refine mollify_error_pointwise hβ hu hq hε hf hb ?_ hix
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt
      (by linarith only [mem_ball.mp hy, mem_ball.mp hx, hε']))
  have hi' := (hdi.mono_set hB).integrable.const_mul (8*ε^β)
  have he := mollify_error_integrable hε (zero_lt_one.trans_le hq) hf hb 0 8
  refine (integral_mono_ae he.integrable hi' hd).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hdi (Eventually.of_forall hn) hB.eventuallySubset) (by positivity)

/-- The error term in the time-integrated one-step estimate. -/
theorem Iteration.chartSize.mollError_bound {σ b s t : ℝ} {F : Scalar}
    (hf : chartSize β q σ 1 b F) (hβ : 0 < β) (hu : β ≤ 1) (hq : 1 ≤ q)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hsub : Icc s t ⊆ Icc (-1) b) :
    IntegrableOn (fun u => mollError q ε (F u)) (Icc s t) ∧
      cum (fun u => mollError q ε (F u)) s t ≤ 16*ε^β := by
  obtain ⟨M, _, hM⟩ := hf.2.1
  have hp := hf.2.2.2.1
  have hi := (hp.mono_set hsub).integrable.const_mul (8*ε^β)
  have hd : ∀ᵐ u ∂volume.restrict (Icc s t),
      mollError q ε (F u) ≤ 8*ε^β * pair β q (F u) 0 16 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM,
      ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.1] with u huM huP
    exact mollError_le_pair hβ hu hq hε hε' hf.1.of_uncurry_left huM huP.1
  have he : IntegrableOn (fun u => mollError q ε (F u)) (Icc s t) := by
    refine hi.mono' (measurable_mollError hf.1 q ε).aestronglyMeasurable ?_
    filter_upwards [hd] with u hu'
    rw [Real.norm_eq_abs, abs_of_nonneg (mollError_nonneg ..)]
    exact hu'
  refine ⟨he, (integral_mono_ae he.integrable hi hd).trans ?_⟩
  rw [integral_const_mul]
  have hp' : (∫ u in Icc s t, pair β q (F u) 0 16) ≤ 1 := by
    refine (setIntegral_mono_set hp (Eventually.of_forall fun _ => pair_nonneg ..)
      hsub.eventuallySubset).trans ?_
    simpa only [cum, Real.one_rpow] using hf.2.2.2.2
  exact (mul_le_of_le_one_right (by positivity) hp').trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hε.le _))

end PartialSQG
