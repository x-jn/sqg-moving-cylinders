/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CapNear

/-!
# The dissipative lower bound at a cubic weighted maximum

Only the full difference integrand is assumed integrable. Its capped
part and the translated capped convolution are then integrable as well.
The bound never separates the two terms of the singular numerator.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter

variable {β ℓ D : ℝ} {H : X → ℝ} {x : X}

private theorem cubic_cost {u A B : ℝ} (hD : 0 < D) (hu : 0 ≤ u) (huD : 2*u ≤ D)
    (ha : 0 ≤ A) (hm : (D-u)^3 * B ≤ D^3 * A) :
    -(24*A/D) * u ≤ A - B := by
  have hp : 0 < D-u := by linarith
  have h₁ : D^3 - (D-u)^3 ≤ 3 * D^2 * u := by
    linarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 3*D-u by linarith)]
  have h₂ : (D-u)^3 * (B-A) ≤ 3 * D^2 * u * A := by
    linarith only [hm, mul_le_mul_of_nonneg_right h₁ ha]
  have h₃ := pow_le_pow_left₀ (half_pos hD).le (show D/2 ≤ D-u by linarith) 3
  have h : B - A ≤ 24*A/D * u := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    refine h₂.trans ?_
    calc
      _ = (D/2)^3 * (24*A/D * u) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  linarith only [h]

/-- A measurable factor bounded by one reduces the full integrand to
its capped part. At the origin the numerator vanishes. -/
theorem cap_numerator_integrable (hb : 0 < β) (ℓ : ℝ)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    Integrable (fun z : X => (H x - H (x-z)) * capped β ℓ z) := by
  let m := fun z : X => capped β ℓ z / len z ^ (-(2+β))
  have hm : Measurable m := (measurable_capped β ℓ).div (measurable_len_rpow _)
  have h₁ (z : X) : ‖m z‖ ≤ 1 := by
    by_cases hz : z = 0
    · dsimp only [m]
      rw [hz, len_zero, Real.zero_rpow (by linarith : -(2+β) ≠ 0), div_zero, norm_zero]
      exact zero_le_one
    have hp := Real.rpow_pos_of_pos (len_pos hz) (-(2+β))
    dsimp only [m]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (capped_nonneg _ _ _) hp.le),
      div_le_iff₀ hp, one_mul]
    exact capped_le_kernel hb hz
  refine (hi.mul_bdd hm.aestronglyMeasurable (Eventually.of_forall h₁)).congr ?_
  filter_upwards with z
  by_cases hz : z = 0
  · simp [hz]
  have hp := Real.rpow_pos_of_pos (len_pos hz) (-(2+β))
  dsimp only [m]
  rw [mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem cap_remainder_integrable (hb : 0 < β) (ℓ : ℝ)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    Integrable (fun z : X => (H x - H (x-z)) * (len z ^ (-(2+β)) - capped β ℓ z)) := by
  simpa only [mul_sub] using hi.sub' (cap_numerator_integrable hb ℓ hi)

theorem capped_translate_integrable (hb : 0 < β) (hl : 0 < ℓ)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    Integrable (fun z : X => capped β ℓ z * H (x-z)) := by
  have hh := ((capped_integrable hb hl).const_mul (H x)).sub' (cap_numerator_integrable hb ℓ hi)
  exact hh.congr (Eventually.of_forall fun z => by ring)

theorem capDiff_split (hb : 0 < β) (hl : 0 < ℓ)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    capDiff β H x =
      (∫ z : X, (H x - H (x-z)) * (len z ^ (-(2+β)) - capped β ℓ z)) +
      H x * (∫ z : X, capped β ℓ z) - (∫ z : X, capped β ℓ z * H (x-z)) := by
  have hn := cap_remainder_integrable hb ℓ hi
  have hc := (capped_integrable hb hl).const_mul (H x)
  have ht := capped_translate_integrable hb hl hi
  have hnc : Integrable (fun z : X => (H x - H (x-z)) * (len z ^ (-(2+β)) - capped β ℓ z) +
      H x * capped β ℓ z) := hn.add hc
  rw [capDiff, ← integral_const_mul, ← integral_add hn hc, ← integral_sub hnc ht]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

private theorem cap_remainder_point (hb : 0 < β) (hl : 0 < ℓ) (hD : 2*ℓ ≤ D)
    (hX : 0 ≤ H x) (hm : ∀ z : X, ‖z‖ < ℓ → (D-‖z‖)^3 * H (x-z) ≤ D^3 * H x)
    (z : X) :
    -(24 * H x / D) * (ball (0 : X) ℓ).indicator
      (fun w => ‖w‖ * len w ^ (-(2+β))) z ≤
      (H x - H (x-z)) * (len z ^ (-(2+β)) - capped β ℓ z) := by
  by_cases hz : z ∈ ball (0 : X) ℓ
  · rw [indicator_of_mem hz]
    by_cases h0 : z = 0
    · simp [h0]
    have h := mem_ball_zero_iff.mp hz
    have hp : 0 < D := by linarith
    have hcost := cubic_cost hp (norm_nonneg z) (by linarith) hX (hm z h)
    have hk := capped_le_kernel (ℓ := ℓ) hb h0
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonpos_left (sub_le_self _ (capped_nonneg β ℓ z))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (norm_nonneg z))).trans
      (mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hk))
  have h : ℓ ≤ len z :=
    (le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))).trans (norm_le_len z)
  rw [indicator_of_notMem hz, capped_eq_far h, sub_self, mul_zero, mul_zero]

/-- The singular remainder can cost at most the first moment of the
kernel on the product ball, times the loss from the cubic weight. -/
theorem cap_remainder_lower (hb : 0 < β) (hu : β < 1) (hl : 0 < ℓ)
    (hD : 2 * ℓ ≤ D) (hX : 0 ≤ H x)
    (hm : ∀ z : X, ‖z‖ < ℓ → (D-‖z‖)^3 * H (x-z) ≤ D^3 * H x)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    -(24 * H x / D) * (kernelC (1-β) * ℓ ^ (1-β)) ≤
      ∫ z : X, (H x - H (x-z)) * (len z ^ (-(2+β)) - capped β ℓ z) := by
  have hp : 0 < D := by linarith
  have hs := (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_norm_diss hu hl)
  have h := integral_mono (hs.const_mul (-(24 * H x / D)))
    (cap_remainder_integrable hb ℓ hi) (cap_remainder_point hb hl hD hX hm)
  rw [integral_const_mul, integral_indicator measurableSet_ball] at h
  exact (mul_le_mul_of_nonpos_left (integral_norm_diss_le hu hl)
    (neg_nonpos.mpr (by positivity))).trans h

/-- A lower bound at the positive maximum of the cubic interior weight.
All dependence on the exterior field remains in a single capped convolution. -/
theorem capDiff_lower (hb : 0 < β) (hu : β < 1) (hl : 0 < ℓ)
    (hD : 2 * ℓ ≤ D) (hX : 0 ≤ H x)
    (hm : ∀ z : X, ‖z‖ < ℓ → (D-‖z‖)^3 * H (x-z) ≤ D^3 * H x)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    H x - (24 * kernelC (1-β)) * (ℓ / D) * H x -
      ℓ^β * |∫ z : X, capped β ℓ z * H (x-z)| ≤ ℓ^β * capDiff β H x := by
  have hn := cap_remainder_lower hb hu hl hD hX hm hi
  have hc := mul_le_mul_of_nonneg_left (capped_mass_lower hb hl) hX
  have ht := le_abs_self (∫ z : X, capped β ℓ z * H (x-z))
  have he₁ : ℓ^β * (-(24 * H x / D) * (kernelC (1-β) * ℓ ^ (1-β))) =
      -(24 * kernelC (1-β) * (ℓ / D) * H x) := by
    calc
      _ = -(24 * kernelC (1-β) * ((ℓ^β * ℓ^(1-β)) / D) * H x) := by ring
      _ = _ := by rw [← Real.rpow_add hl, add_sub_cancel, Real.rpow_one]
  have he₂ : ℓ^β * (H x * ℓ^(-β)) = H x := by
    rw [mul_left_comm, ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [capDiff_split hb hl hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add hn hc) ht)
    (Real.rpow_nonneg hl.le _))
  rw [mul_sub, mul_add, he₁, he₂]
  exact le_of_eq (by ring)


/-- A Lipschitz numerator also controls the absolute error of replacing
the singular kernel by the cap. The spatial bound is needed only inside
the product ball of radius ℓ. -/
theorem capDiff_capped_error {L : ℝ} (hb : 0 < β) (hu : β < 1) (hl : 0 < ℓ)
    (hL : 0 ≤ L) (h : ∀ z : X, ‖z‖ < ℓ → |H x - H (x-z)| ≤ L * ‖z‖)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    |capDiff β H x - ∫ z : X, (H x - H (x-z)) * capped β ℓ z| ≤
      L * (kernelC (1-β) * ℓ^(1-β)) := by
  have hp (z : X) :
      ‖(H x - H (x-z)) * (len z ^ (-(2+β)) - capped β ℓ z)‖ ≤
        L * (ball (0 : X) ℓ).indicator (fun w => ‖w‖ * len w ^ (-(2+β))) z := by
    by_cases hz : z ∈ ball (0 : X) ℓ
    · rw [indicator_of_mem hz]
      by_cases h₀ : z = 0
      · simp [h₀]
      have hk := capped_le_kernel (ℓ := ℓ) hb h₀
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk), ← mul_assoc]
      exact mul_le_mul (h z (mem_ball_zero_iff.mp hz))
        (sub_le_self _ (capped_nonneg β ℓ z)) (sub_nonneg.mpr hk) (by positivity)
    have he : ℓ ≤ len z :=
      (le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))).trans (norm_le_len z)
    rw [indicator_of_notMem hz, capped_eq_far he, sub_self, mul_zero, norm_zero, mul_zero]
  have hs := (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_norm_diss hu hl)
  have hm := integral_mono (cap_remainder_integrable hb ℓ hi).norm (hs.const_mul L) hp
  rw [integral_const_mul, integral_indicator measurableSet_ball] at hm
  rw [capDiff, ← integral_sub hi (cap_numerator_integrable hb ℓ hi), ← Real.norm_eq_abs]
  simp_rw [← mul_sub]
  exact (norm_integral_le_integral_norm _).trans
    (hm.trans (mul_le_mul_of_nonneg_left (integral_norm_diss_le hu hl) hL))

open scoped Topology

/-- In the strictly sub-first-order range the capped differences recover
the untruncated operator from the right, with no principal value convention. -/
theorem tendsto_capped_capDiff {L : ℝ} (hb : 0 < β) (hu : β < 1)
    (hL : 0 ≤ L) (h : ∀ z : X, |H x - H (x-z)| ≤ L * ‖z‖)
    (hi : Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β)))) :
    Tendsto (fun ℓ : ℝ => ∫ z : X, (H x - H (x-z)) * capped β ℓ z)
      (𝓝[>] 0) (𝓝 (capDiff β H x)) := by
  have h₀ : Tendsto (fun ℓ : ℝ => ℓ^(1-β)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const (sub_nonneg.mpr hu.le)).continuousWithinAt
      (s := Ioi 0) (x := 0)
    simpa only [Real.zero_rpow (sub_pos.mpr hu).ne'] using hc.tendsto
  have h₁ : Tendsto (fun ℓ : ℝ => L * (kernelC (1-β) * ℓ^(1-β))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (h₀.const_mul (kernelC (1-β))).const_mul L
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₁
  filter_upwards [self_mem_nhdsWithin] with ℓ hl
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact capDiff_capped_error hb hu hl hL (fun z _ => h z) hi

end PartialSQG
