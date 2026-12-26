/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CapNear
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Finite differences of the capped dissipation kernel

After changing variables we keep the difference of the two kernels
inside a single integral. The global scalar bound justifies both changes
of variables. Only an inverse-cubic weighted integral enters the estimate.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter

variable {β ℓ : ℝ} {x h : X} {g : X → ℝ}

/-- Constant for the window of radius 24 and increments of norm at most 8. -/
def cappedC (β : ℝ) : ℝ := 2 * (2+β) * (33:ℝ)^(3+β)

theorem cappedC_pos (hβ : 0 < β) : 0 < cappedC β := by unfold cappedC; positivity

/-- One lower radius works throughout the window, including the exterior. -/
private theorem capped_radius (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hx : ‖x‖ ≤ 32) (y : X) :
    ℓ/33 * max 1 ‖y‖ ≤ max ℓ (len (x-y)) := by
  have h₁ := le_max_left ℓ (len (x-y))
  have h₂ := le_max_right ℓ (len (x-y))
  rcases le_total ‖y‖ 1 with hy | hy
  · rw [max_eq_left hy]
    linarith only [h₁, hℓ]
  rw [max_eq_right hy]
  have hd : ‖y‖ ≤ 32 + len (x-y) := by
    have hv := norm_sub_norm_le y x
    rw [norm_sub_rev] at hv
    linarith only [hv, hx, norm_le_len (x-y)]
  linarith only [mul_le_mul_of_nonneg_left hd hℓ.le,
    mul_le_of_le_one_left (len_nonneg (x-y)) hℓ1, h₁, h₂]

/-- Uniform cancellation of the translated caps. In particular the
exterior majorant gains the derivative needed for sublinear growth. -/
theorem capped_shift_le (hβ : 0 < β) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hx : ‖x‖ ≤ 24) (hh : ‖h‖ ≤ 8) (y : X) :
    |capped β ℓ (x+h-y) - capped β ℓ (x-y)| ≤
      cappedC β * ‖h‖ * ℓ^(-(3+β)) * (max 1 ‖y‖)^(-3:ℝ) := by
  have hx' : ‖x+h‖ ≤ 32 := (norm_add_le _ _).trans (by linarith only [hx, hh])
  have hy : 1 ≤ max 1 ‖y‖ := le_max_left _ _
  have hy' := zero_lt_one.trans_le hy
  have hd : |max ℓ (len (x+h-y)) - max ℓ (len (x-y))| ≤ 2 * ‖h‖ := by
    rw [max_comm ℓ, max_comm ℓ]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_len_sub_le _ _).trans ?_)
    rw [show x+h-y-(x-y) = h by abel]
    exact len_le_two_mul_norm _
  have hr := abs_rpow_neg_sub_le (show 0 < 2+β by positivity) (by positivity)
    (capped_radius hℓ hℓ1 hx' y) (capped_radius hℓ hℓ1 (by linarith only [hx] : ‖x‖ ≤ 32) y)
  unfold capped
  refine hr.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
  rw [show -(2+β)-1 = -(3+β) by ring, Real.mul_rpow (by positivity) hy'.le,
    Real.div_rpow hℓ.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 33),
    div_inv_eq_mul]
  calc
    _ = cappedC β * ‖h‖ * ℓ^(-(3+β)) * (max 1 ‖y‖)^(-(3+β)) := by unfold cappedC; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith only [hβ]))
      (by have := cappedC_pos hβ; positivity)

theorem capped_weight_integrable :
    Integrable (fun y : X => (max 1 ‖y‖)^(-3:ℝ)) := by
  have hn : IntegrableOn (fun y : X => (max 1 ‖y‖)^(-3:ℝ)) (ball 0 1) := by
    refine (integrableOn_const (C := (1:ℝ)) measure_ball_ne_top).congr_fun ?_ measurableSet_ball
    intro y hy
    simp only [max_eq_left (mem_ball_zero_iff.mp hy).le, Real.one_rpow]
  have hf : IntegrableOn (fun y : X => (max 1 ‖y‖)^(-3:ℝ)) (ball 0 1)ᶜ := by
    refine (norm_rpow_ball_compl zero_lt_one zero_lt_one).1.congr_fun ?_ measurableSet_ball.compl
    intro y hy
    have ht : 1 ≤ ‖y‖ := le_of_not_gt (fun h => hy (mem_ball_zero_iff.mpr h))
    norm_num [max_eq_right ht]
  simpa using hn.union hf

theorem capped_weighted_integrable (hg : Measurable g) (hb : ∃ B : ℝ, ∀ y, |g y| ≤ B) :
    Integrable (fun y => |g y| * (max 1 ‖y‖)^(-3:ℝ)) := by
  obtain ⟨B, hB⟩ := hb
  refine capped_weight_integrable.bdd_mul (c := B) (continuous_abs.measurable.comp hg).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, abs_abs] using hB y

private theorem capped_translate (hβ : 0 < β) (hℓ : 0 < ℓ) (hg : Measurable g)
    (hb : ∃ B : ℝ, ∀ y, |g y| ≤ B) (x : X) :
    Integrable (fun z => capped β ℓ z * g (x-z)) ∧
    Integrable (fun y => capped β ℓ (x-y) * g y) ∧
    (∫ z, capped β ℓ z * g (x-z)) = ∫ y, capped β ℓ (x-y) * g y := by
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable (fun z => capped β ℓ z * g (x-z)) := by
    apply (capped_integrable hβ hℓ).mul_bdd (c := B)
    · exact (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB (x-z)
  refine ⟨hi, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using hi.comp_sub_left x
  · rw [← integral_sub_left_eq_self (fun z => capped β ℓ z * g (x-z)) (volume : Measure X) x]
    simp only [sub_sub_cancel]

/-- Move the full spatial increment onto the kernel. -/
theorem capped_difference_eq (hβ : 0 < β) (hℓ : 0 < ℓ)
    (hg : Measurable g) (hb : ∃ B : ℝ, ∀ y, |g y| ≤ B) (x h : X) :
    (∫ z, capped β ℓ z * (g (x-z+h) - g (x-z))) =
      ∫ y, (capped β ℓ (x+h-y) - capped β ℓ (x-y)) * g y := by
  have h₁ := capped_translate hβ hℓ hg hb (x+h)
  have h₂ := capped_translate hβ hℓ hg hb x
  simp_rw [show ∀ z : X, x-z+h = x+h-z by intro z; abel, mul_sub, sub_mul]
  rw [integral_sub h₁.1 h₂.1, integral_sub h₁.2.1 h₂.2.1, h₁.2.2, h₂.2.2]

/-- A cap of radius ℓ costs three powers of ℓ beyond the dissipative
scale. No exterior decay of the separate undifferenced tails is used. -/
theorem capped_difference_le (hβ : 0 < β) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hx : ‖x‖ ≤ 24) (hh : ‖h‖ ≤ 8)
    (hg : Measurable g) (hb : ∃ B : ℝ, ∀ y, |g y| ≤ B) :
    |∫ z, capped β ℓ z * (g (x-z+h) - g (x-z))| ≤
      cappedC β * ‖h‖ * ℓ^(-(3+β)) * (∫ y, |g y| * (max 1 ‖y‖)^(-3:ℝ)) := by
  have hi : Integrable (fun y => (capped β ℓ (x+h-y) - capped β ℓ (x-y)) * g y) := by
    simpa only [sub_mul] using (capped_translate hβ hℓ hg hb (x+h)).2.1.sub'
      (capped_translate hβ hℓ hg hb x).2.1
  rw [capped_difference_eq hβ hℓ hg hb, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    ((capped_weighted_integrable hg hb).const_mul _) ?_)
  intro y
  simp only [Real.norm_eq_abs, abs_mul]
  apply (mul_le_mul_of_nonneg_right (capped_shift_le hβ hℓ hℓ1 hx hh y)
    (abs_nonneg (g y))).trans_eq
  ring

end PartialSQG
