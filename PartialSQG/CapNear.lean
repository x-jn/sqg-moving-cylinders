/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Kernel

/-!
# Capping the dissipative kernel

The integration variable is the displacement from the evaluation point.
The fractional kernel uses Euclidean length, whereas the interior weight
and the Lipschitz estimate use the product norm on the plane.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter

/-- The far kernel is constant inside the Euclidean ball of radius ℓ. -/
def capped (β ℓ : ℝ) (z : X) : ℝ := (max ℓ (len z)) ^ (-(2+β))

/-- The unnormalized fractional operator. Its normalization is part of
the positive coefficient in the weak equation. -/
def capDiff (β : ℝ) (H : X → ℝ) (x : X) : ℝ :=
  ∫ z : X, (H x - H (x-z)) * len z ^ (-(2+β))

theorem capped_nonneg (β ℓ : ℝ) (z : X) : 0 ≤ capped β ℓ z :=
  Real.rpow_nonneg ((len_nonneg z).trans (le_max_right _ _)) _

@[fun_prop] theorem measurable_capped (β ℓ : ℝ) : Measurable (capped β ℓ) :=
  (measurable_const.max measurable_len).pow_const _

variable {β ℓ : ℝ} {z : X}

theorem capped_eq_far (hz : ℓ ≤ len z) :
    capped β ℓ z = len z ^ (-(2+β)) := by rw [capped, max_eq_right hz]

theorem capped_eq_near (hz : len z ≤ ℓ) :
    capped β ℓ z = ℓ ^ (-(2+β)) := by rw [capped, max_eq_left hz]

theorem capped_le_kernel (hb : 0 < β) (hz : z ≠ 0) :
    capped β ℓ z ≤ len z ^ (-(2+β)) :=
  Real.rpow_le_rpow_of_nonpos (len_pos hz) (le_max_right _ _) (by linarith)

theorem capped_le_const (hb : 0 < β) (hl : 0 < ℓ) (z : X) :
    capped β ℓ z ≤ ℓ ^ (-(2+β)) :=
  Real.rpow_le_rpow_of_nonpos hl (le_max_left _ _) (by linarith)

theorem capped_integrable (hb : 0 < β) (hl : 0 < ℓ) : Integrable (capped β ℓ) := by
  have hn : IntegrableOn (capped β ℓ) (ball 0 ℓ) := by
    refine Integrable.mono' (integrableOn_const (C := ℓ ^ (-(2+β))) measure_ball_ne_top)
      (measurable_capped β ℓ).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (capped_nonneg _ _ _)]
    exact capped_le_const hb hl z
  have hf : IntegrableOn (capped β ℓ) (ball 0 ℓ)ᶜ := by
    refine (integrableOn_len_ball_compl hb hl).congr_fun ?_ measurableSet_ball.compl
    intro z hz
    have h : ℓ ≤ len z := (le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))).trans
      (norm_le_len z)
    rw [capped_eq_far h, show -β-2 = -(2+β) by ring]
  simpa using hn.union hf

/-- Even the inner product-metric square contributes ℓ^(-β) to the mass. -/
theorem capped_mass_lower (hb : 0 < β) (hl : 0 < ℓ) :
    ℓ ^ (-β) ≤ ∫ z : X, capped β ℓ z := by
  calc
    _ = ∫ _z in ball (0 : X) (ℓ/2), ℓ ^ (-(2+β)) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_ball_X 0 (half_pos hl).le,
        mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← Real.rpow_two, ← Real.rpow_add hl,
        show 2 + -(2+β) = -β by ring]
    _ = ∫ z in ball (0 : X) (ℓ/2), capped β ℓ z := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hh := mem_ball_zero_iff.mp hz
      have he : len z ≤ ℓ := by linarith only [len_le_two_mul_norm z, hh]
      exact (capped_eq_near he).symm
    _ ≤ _ := setIntegral_le_integral (capped_integrable hb hl)
      (Eventually.of_forall (capped_nonneg β ℓ))


/-- A time-independent majorant for the full difference integrand. -/
def capMajor (β B L : ℝ) (z : X) : ℝ :=
  min (2*B) (L*‖z‖) * len z ^ (-(2+β))

variable {B L : ℝ}

theorem capMajor_integrable (hb : 0 < β) (hu : β < 1) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    Integrable (capMajor β B L) := by
  have hm : Measurable (capMajor β B L) := by unfold capMajor; fun_prop
  have hp (z : X) : 0 ≤ capMajor β B L z :=
    mul_nonneg (le_min (by positivity) (by positivity)) (Real.rpow_nonneg (len_nonneg z) _)
  have hn : IntegrableOn (capMajor β B L) (ball 0 1) := by
    refine Integrable.mono' ((integrableOn_norm_diss hu zero_lt_one).const_mul L)
      hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hp z), capMajor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (len_nonneg z) _)
  have hf : IntegrableOn (capMajor β B L) (ball 0 1)ᶜ := by
    refine Integrable.mono' ((integrableOn_len_ball_compl hb zero_lt_one).const_mul (2*B))
      hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hp z), capMajor, show -β-2 = -(2+β) by ring]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (len_nonneg z) _)
  simpa using hn.union hf

theorem capMajor_bound {H : X → ℝ} (β : ℝ)
    (hB : ∀ x, |H x| ≤ B) (hL : ∀ x y, |H x - H y| ≤ L * ‖x-y‖) (x z : X) :
    ‖(H x - H (x-z)) * len z ^ (-(2+β))‖ ≤ capMajor β B L z := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (len_nonneg z) _)]
  refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (Real.rpow_nonneg (len_nonneg z) _)
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hB x) (hB (x-z)))
  · simpa only [sub_sub_cancel] using hL x (x-z)

theorem capDiff_integrable {H : X → ℝ} (hb : 0 < β) (hu : β < 1)
    (hm : Measurable H) (hB : ∀ x, |H x| ≤ B) (hL : ∀ x y, |H x-H y| ≤ L * ‖x-y‖) (x : X) :
    Integrable (fun z : X => (H x - H (x-z)) * len z ^ (-(2+β))) := by
  have hb' := (abs_nonneg _).trans (hB 0)
  have hl : 0 ≤ L := by
    simpa [Prod.norm_def] using (abs_nonneg _).trans (hL (1,0) 0)
  refine Integrable.mono' (capMajor_integrable hb hu hb' hl) ?_
    (Eventually.of_forall (capMajor_bound β hB hL x))
  exact ((measurable_const.sub (hm.comp (measurable_const.sub measurable_id))).mul
    (measurable_len_rpow _)).aestronglyMeasurable

/-- Continuity uses the bounds of the individual normalization only. -/
theorem capDiff_continuousOn_time {a b β M : ℝ} {H : Scalar}
    (hb : 0 < β) (hu : β < 1) (hM : 0 ≤ M)
    (hc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ))
    (hsp : ∀ t ∈ Icc a b, (∀ x, |H t x| ≤ M) ∧
      (∀ x y, |H t x - H t y| ≤ M * ‖x-y‖)) (x : X) :
    ContinuousOn (fun t => capDiff β (H t) x) (Icc a b) := by
  have ht (y : X) : ContinuousOn (fun t => H t y) (Icc a b) :=
    hc.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) (fun _ h => ⟨h, mem_univ _⟩)
  have hx (t : ℝ) (h : t ∈ Icc a b) : Continuous (H t) :=
    continuousOn_univ.mp (hc.comp ((continuousOn_const (c := t)).prodMk continuousOn_id)
      (fun _ _ => ⟨h, mem_univ _⟩))
  refine continuousOn_of_dominated
    (F := fun t z => (H t x - H t (x-z)) * len z ^ (-(2+β)))
    (fun t h => (capDiff_integrable hb hu (hx t h).measurable (hsp t h).1
      (hsp t h).2 x).aestronglyMeasurable)
    (fun t h => Eventually.of_forall (capMajor_bound β (hsp t h).1 (hsp t h).2 x))
    (capMajor_integrable hb hu hM hM) ?_
  exact Eventually.of_forall fun z => ((ht x).sub (ht (x-z))).mul continuousOn_const

end PartialSQG
