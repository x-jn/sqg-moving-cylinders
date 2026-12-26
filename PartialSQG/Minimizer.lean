/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.ShiftPower
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp

/-!
# The optimal spatial shift for a weighted entropy

The cutoff can be any integrable nonnegative weight with positive mass.
The measure itself need not be finite. In a moving cylinder one can use
Lebesgue measure restricted to the outer ball. No derivative of the
minimizing parameter in the time variable is required.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set MeasureTheory Filter
open scoped NNReal

variable {E : Type*} [MeasurableSpace E]

/-- A weighted spatial section of a translated entropy. -/
def shiftEnergy (μ : Measure E) (q : ℝ) (ψ f : E → ℝ) (b : ℝ) : ℝ :=
  ∫ x, ψ x * |f x - b| ^ q ∂μ

/-- The weighted average of the entropy derivative, with no normalization. -/
def shiftMoment (μ : Measure E) (q : ℝ) (ψ f : E → ℝ) (b : ℝ) : ℝ :=
  ∫ x, ψ x * shiftSlope q (f x - b) ∂μ

/-- The zero of the weighted derivative. Existence and uniqueness for the
bounded sections used below are proved in this file. -/
def shiftMin (μ : Measure E) (q : ℝ) (ψ f : E → ℝ) : ℝ := by
  classical
  exact if h : ∃ b, shiftMoment μ q ψ f b = 0 then h.choose else 0

variable {μ : Measure E} {q B : ℝ} {ψ f : E → ℝ}

theorem continuous_shiftPower (hq : 2 ≤ q) : Continuous (fun t : ℝ => |t| ^ q) :=
  continuous_iff_continuousAt.mpr (fun t =>
    (hasDerivAt_shiftPower (by linarith : 1 < q) t).continuousAt)

theorem integrable_shiftEnergy (hq : 2 ≤ q) (hψ : Integrable ψ μ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (b : ℝ) :
    Integrable (fun x => ψ x * |f x - b| ^ q) μ := by
  apply hψ.mul_bdd (c := (B + |b|) ^ q)
  · exact ((continuous_shiftPower hq).measurable.comp (hf.sub measurable_const)).aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx le_rfl)) (by linarith)

theorem integrable_shiftMoment (hq : 2 ≤ q) (hψ : Integrable ψ μ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (b : ℝ) :
    Integrable (fun x => ψ x * shiftSlope q (f x - b)) μ := by
  apply hψ.mul_bdd (c := q * (B + |b|) ^ (q - 1))
  · exact ((continuous_shiftSlope hq).measurable.comp (hf.sub measurable_const)).aestronglyMeasurable
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs, abs_shiftSlope hq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add hx le_rfl)) (by linarith)) (by linarith)

theorem shiftEnergy_nonneg (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (q : ℝ) (f : E → ℝ) (b : ℝ) :
    0 ≤ shiftEnergy μ q ψ f b := by
  apply integral_nonneg_of_ae
  filter_upwards [hψ₀] with x hx
  exact mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _)

/-- An integral comparison strictly increasing on the positive-weight set. -/
private theorem strict_shift_integral {g h : E → ℝ}
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hle : ∀ x, 0 ≤ ψ x → g x ≤ h x)
    (hlt : ∀ x, 0 < ψ x → g x < h x) :
    (∫ x, g x ∂μ) < ∫ x, h x ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ] fun x => h x - g x := by
    filter_upwards [hψ₀] with x hx
    exact sub_nonneg.mpr (hle x hx)
  apply sub_pos.mp
  rw [← integral_sub hh hg]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hh.sub hg)).mp he.symm
  have hzψ : ψ =ᵐ[μ] 0 := by
    filter_upwards [hψ₀, hz] with x hx hzx
    exact le_antisymm (le_of_not_gt fun hpos => (sub_pos.mpr (hlt x hpos)).ne' hzx) hx
  exact hm.ne' ((integral_congr_ae hzψ).trans (integral_zero E ℝ))

theorem shiftMoment_strictAnti (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    StrictAnti (shiftMoment μ q ψ f) := by
  intro b c hbc
  exact strict_shift_integral hψ₀ hm (integrable_shiftMoment hq hψ hf hb c)
    (integrable_shiftMoment hq hψ hf hb b)
    (fun x hx => mul_le_mul_of_nonneg_left
      (shiftSlope_strictMono hq (sub_lt_sub_left hbc (f x))).le hx)
    (fun x hx => mul_lt_mul_of_pos_left
      (shiftSlope_strictMono hq (sub_lt_sub_left hbc (f x))) hx)

private theorem shift_integral_lipschitz {g h : E → ℝ} {C : ℝ}
    (hψ : Integrable ψ μ) (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x)
    (hg : Integrable (fun x => ψ x * g x) μ)
    (hh : Integrable (fun x => ψ x * h x) μ)
    (hd : ∀ᵐ x ∂μ, |g x - h x| ≤ C) :
    |(∫ x, ψ x * g x ∂μ) - ∫ x, ψ x * h x ∂μ| ≤ (∫ x, ψ x ∂μ) * C := by
  rw [← integral_sub hg hh, ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hψ.mul_const C)
  filter_upwards [hψ₀, hd] with x hx hdx
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hdx hx

theorem shiftMoment_lipschitz (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {D b c : ℝ} (hb' : |b| ≤ D) (hc' : |c| ≤ D) :
    |shiftMoment μ q ψ f b - shiftMoment μ q ψ f c| ≤
      (∫ x, ψ x ∂μ) * (q * (q-1) * (B+D) ^ (q-2)) * |b-c| := by
  rw [mul_assoc (∫ x, ψ x ∂μ)]
  refine shift_integral_lipschitz hψ hψ₀ (integrable_shiftMoment hq hψ hf hb b)
    (integrable_shiftMoment hq hψ hf hb c) ?_
  filter_upwards [hb] with x hx
  have h := shiftSlope_lipschitz hq
    ((abs_sub (f x) b).trans (add_le_add hx hb'))
    ((abs_sub (f x) c).trans (add_le_add hx hc'))
  rwa [show f x-b-(f x-c) = c-b by ring, abs_sub_comm c b] at h

theorem shiftEnergy_lipschitz (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {D b c : ℝ} (hb' : |b| ≤ D) (hc' : |c| ≤ D) :
    |shiftEnergy μ q ψ f b - shiftEnergy μ q ψ f c| ≤
      (∫ x, ψ x ∂μ) * (q * (B+D) ^ (q-1)) * |b-c| := by
  rw [mul_assoc (∫ x, ψ x ∂μ)]
  refine shift_integral_lipschitz hψ hψ₀ (integrable_shiftEnergy hq hψ hf hb b)
    (integrable_shiftEnergy hq hψ hf hb c) ?_
  filter_upwards [hb] with x hx
  have h := shiftPower_lipschitz hq
    ((abs_sub (f x) b).trans (add_le_add hx hb'))
    ((abs_sub (f x) c).trans (add_le_add hx hc'))
  rwa [show f x-b-(f x-c) = c-b by ring, abs_sub_comm c b] at h

/-- The signed form allows the spatial weight to contain the transport
velocity paired with a cutoff derivative. -/
theorem shiftEnergy_lipschitz_signed (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) {D b c : ℝ}
    (hb' : |b| ≤ D) (hc' : |c| ≤ D) :
    |shiftEnergy μ q ψ f b - shiftEnergy μ q ψ f c| ≤
      |b-c| * (q * (B+D) ^ (q-1) * ∫ x, |ψ x| ∂μ) := by
  rw [shiftEnergy, shiftEnergy, ← integral_sub (integrable_shiftEnergy hq hψ hf hb b)
    (integrable_shiftEnergy hq hψ hf hb c), ← Real.norm_eq_abs,
    ← integral_const_mul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hψ.abs.const_mul _).const_mul _)
  filter_upwards [hb] with x hx
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  have h := shiftPower_lipschitz hq
    ((abs_sub (f x) b).trans (add_le_add hx hb'))
    ((abs_sub (f x) c).trans (add_le_add hx hc'))
  rw [show f x-b-(f x-c) = c-b by ring, abs_sub_comm c b] at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

theorem exists_shiftMoment_zero (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    ∃ b ∈ Icc (-B) B, shiftMoment μ q ψ f b = 0 := by
  let C := (∫ x, ψ x ∂μ) * (q * (q-1) * (B+B) ^ (q-2))
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hlip : LipschitzOnWith C.toNNReal (shiftMoment μ q ψ f) (Icc (-B) B) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro b hb' c hc'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC]
    exact shiftMoment_lipschitz hq hψ hψ₀ hf hb (abs_le.mpr hb') (abs_le.mpr hc')
  apply intermediate_value_Icc' (neg_le_self hB) hlip.continuousOn
  constructor
  · refine integral_nonpos_of_ae ?_
    filter_upwards [hψ₀, hb] with x hx hbx
    apply mul_nonpos_of_nonneg_of_nonpos hx
    simpa only [shiftSlope_zero] using
      (shiftSlope_strictMono hq).monotone (sub_nonpos.mpr (abs_le.mp hbx).2)
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hψ₀, hb] with x hx hbx
    apply mul_nonneg hx
    simpa only [shiftSlope_zero] using
      (shiftSlope_strictMono hq).monotone (sub_nonneg.mpr (abs_le.mp hbx).1)

/-- Equation (M) for the actual spatial shift. -/
theorem shiftMoment_shiftMin (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    shiftMoment μ q ψ f (shiftMin μ q ψ f) = 0 := by
  classical
  obtain ⟨b, _, he⟩ := exists_shiftMoment_zero hq hψ hψ₀ hm hf hB hb
  have h : ∃ c, shiftMoment μ q ψ f c = 0 := ⟨b, he⟩
  rw [shiftMin, dite_eq_left h]
  exact h.choose_spec

theorem abs_shiftMin_le (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    |shiftMin μ q ψ f| ≤ B := by
  obtain ⟨b, hbound, he⟩ := exists_shiftMoment_zero hq hψ hψ₀ hm hf hB hb
  have hm' := shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb
  rw [(shiftMoment_strictAnti hq hψ hψ₀ hm hf hb).injective (hm'.trans he.symm)]
  exact abs_le.mpr hbound

theorem shiftMin_lt_iff (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (c : ℝ) :
    shiftMin μ q ψ f < c ↔ shiftMoment μ q ψ f c < 0 := by
  rw [← shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb]
  exact (shiftMoment_strictAnti hq hψ hψ₀ hm hf hb).lt_iff_gt.symm

/-- Pointwise essential barriers also bound the optimal shift. -/
theorem shiftMin_mem_Icc (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) {u v : ℝ}
    (hb' : ∀ᵐ x ∂μ, 0 < ψ x → f x ∈ Icc u v) :
    shiftMin μ q ψ f ∈ Icc u v := by
  have ha := shiftMoment_strictAnti hq hψ hψ₀ hm hf hb
  have he := shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb
  constructor
  · apply ha.le_iff_ge.mp
    rw [he]
    apply integral_nonneg_of_ae
    filter_upwards [hψ₀, hb'] with x hx hbx
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    apply mul_nonneg hx
    simpa only [shiftSlope_zero] using
      (shiftSlope_strictMono hq).monotone (sub_nonneg.mpr (hbx h).1)
  · apply ha.le_iff_ge.mp
    rw [he]
    apply integral_nonpos_of_ae
    filter_upwards [hψ₀, hb'] with x hx hbx
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    apply mul_nonpos_of_nonneg_of_nonpos hx
    simpa only [shiftSlope_zero] using
      (shiftSlope_strictMono hq).monotone (sub_nonpos.mpr (hbx h).2)

theorem shiftEnergy_lt_of_shiftMoment_zero (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) {m b : ℝ}
    (he : shiftMoment μ q ψ f m = 0) (hne : b ≠ m) :
    shiftEnergy μ q ψ f m < shiftEnergy μ q ψ f b := by
  have hi := (integrable_shiftMoment hq hψ hf hb m).mul_const (m-b)
  have hj : Integrable (fun x => ψ x * |f x-b| ^ q - ψ x * |f x-m| ^ q) μ :=
    (integrable_shiftEnergy hq hψ hf hb b).sub (integrable_shiftEnergy hq hψ hf hb m)
  have hpt (x : E) : shiftSlope q (f x-m) * (m-b) <
      |f x-b| ^ q - |f x-m| ^ q := by
    have h := shiftPower_tangent_lt hq (show f x-m ≠ f x-b by exact fun e => hne (by linarith))
    rwa [show f x-b-(f x-m) = m-b by ring] at h
  have h := strict_shift_integral hψ₀ hm hi hj
    (fun x hx => by
      rw [mul_assoc, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hpt x).le hx)
    (fun x hx => by
      rw [mul_assoc, ← mul_sub]
      exact mul_lt_mul_of_pos_left (hpt x) hx)
  rw [integral_mul_const, integral_sub (integrable_shiftEnergy hq hψ hf hb b)
    (integrable_shiftEnergy hq hψ hf hb m)] at h
  unfold shiftMoment at he
  rw [he, zero_mul] at h
  exact sub_pos.mp h

theorem shiftEnergy_shiftMin_lt (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {b : ℝ} (hne : b ≠ shiftMin μ q ψ f) :
    shiftEnergy μ q ψ f (shiftMin μ q ψ f) < shiftEnergy μ q ψ f b :=
  shiftEnergy_lt_of_shiftMoment_zero hq hψ hψ₀ hm hf hb
    (shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb) hne

theorem shiftEnergy_shiftMin_le (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (b : ℝ) :
    shiftEnergy μ q ψ f (shiftMin μ q ψ f) ≤ shiftEnergy μ q ψ f b := by
  rcases eq_or_ne b (shiftMin μ q ψ f) with h | h
  · rw [h]
  · exact (shiftEnergy_shiftMin_lt hq hψ hψ₀ hm hf hB hb h).le

theorem shiftEnergy_minimizes_iff (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (m : ℝ) :
    (∀ b, shiftEnergy μ q ψ f m ≤ shiftEnergy μ q ψ f b) ↔ m = shiftMin μ q ψ f := by
  constructor
  · intro h
    by_contra hne
    exact (shiftEnergy_shiftMin_lt hq hψ hψ₀ hm hf hB hb hne).not_ge (h _)
  · rintro rfl
    exact shiftEnergy_shiftMin_le hq hψ hψ₀ hm hf hB hb

theorem existsUnique_shiftEnergy_min (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    ∃! m : ℝ, ∀ b, shiftEnergy μ q ψ f m ≤ shiftEnergy μ q ψ f b :=
  ⟨_, shiftEnergy_shiftMin_le hq hψ hψ₀ hm hf hB hb,
    fun m => (shiftEnergy_minimizes_iff hq hψ hψ₀ hm hf hB hb m).mp⟩

/-- The normalized, weighted form of (M'). -/
theorem shiftMin_half_pow_bound (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (b : ℝ) :
    (∫ x, ψ x ∂μ) * (|shiftMin μ q ψ f - b| / 2) ^ q ≤ shiftEnergy μ q ψ f b := by
  let m := shiftMin μ q ψ f
  have hp (x : E) :
      2 * (|m-b| / 2) ^ q ≤ |f x-b| ^ q + |f x-m| ^ q := by
    have hc := (convexOn_rpow (by linarith : 1 ≤ q)).2
      (show |f x-b| ∈ Ici (0:ℝ) from abs_nonneg _)
      (show |f x-m| ∈ Ici (0:ℝ) from abs_nonneg _)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hc
    have htri := abs_sub (f x-b) (f x-m)
    rw [show f x-b-(f x-m) = m-b by ring] at htri
    have ht := Real.rpow_le_rpow (by positivity : 0 ≤ |m-b|/2)
      (show |m-b|/2 ≤ 1/2 * |f x-b| + 1/2 * |f x-m| by linarith)
      (show 0 ≤ q by linarith)
    linarith
  have hj : Integrable (fun x => ψ x * |f x-b| ^ q + ψ x * |f x-m| ^ q) μ :=
    (integrable_shiftEnergy hq hψ hf hb b).add (integrable_shiftEnergy hq hψ hf hb m)
  have h := integral_mono_ae (hψ.mul_const (2 * (|m-b| / 2) ^ q)) hj
    (by
      filter_upwards [hψ₀] with x hx
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (hp x) hx)
  rw [integral_mul_const, integral_add (integrable_shiftEnergy hq hψ hf hb b)
    (integrable_shiftEnergy hq hψ hf hb m)] at h
  have hmin := shiftEnergy_shiftMin_le hq hψ hψ₀ hm hf hB hb b
  change (∫ x, ψ x ∂μ) * (2 * (|m-b| / 2) ^ q) ≤
    shiftEnergy μ q ψ f b + shiftEnergy μ q ψ f m at h
  change shiftEnergy μ q ψ f m ≤ shiftEnergy μ q ψ f b at hmin
  change (∫ x, ψ x ∂μ) * (|m-b| / 2) ^ q ≤ shiftEnergy μ q ψ f b
  linarith

theorem abs_shiftMin_sub_le (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (b : ℝ) :
    |shiftMin μ q ψ f - b| ≤ 2 * (shiftEnergy μ q ψ f b / ∫ x, ψ x ∂μ) ^ (1/q) := by
  have h := shiftMin_half_pow_bound hq hψ hψ₀ hm hf hB hb b
  rw [mul_comm] at h
  have hq0 : 0 ≤ q := by linarith
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg
    (show 0 ≤ |shiftMin μ q ψ f-b|/2 by positivity) q)
    ((le_div_iff₀ hm).mpr h) (show 0 ≤ q⁻¹ by positivity)
  rw [Real.rpow_rpow_inv (by positivity) (by linarith : q ≠ 0)] at ht
  rw [one_div]
  linarith

/-- Spatial form of (M'). Use the restricted measure on the outer ball.
The mass hypothesis follows if the cutoff is one on a set of area
at least the square of the radius. -/
theorem abs_shiftMin_sub_le_scale [IsFiniteMeasure μ]
    (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hψ₁ : ∀ᵐ x ∂μ, ψ x ≤ 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hm : ℓ^2 ≤ ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (b : ℝ) :
    |shiftMin μ q ψ f - b| ≤ 2 * ℓ ^ (-2/q) * (∫ x, |f x-b| ^ q ∂μ) ^ (1/q) := by
  have hpos : 0 < ℓ ^ 2 := by positivity
  have hm' := hpos.trans_le hm
  have hq0 : 0 ≤ q := by linarith
  have ht : Integrable (fun x => |f x-b| ^ q) μ := by
    simpa only [one_mul] using
      (integrable_shiftEnergy hq (integrable_const (μ := μ) (1:ℝ)) hf hb b)
  have hle : shiftEnergy μ q ψ f b ≤ ∫ x, |f x-b| ^ q ∂μ := by
    refine integral_mono_ae (integrable_shiftEnergy hq hψ hf hb b) ht ?_
    filter_upwards [hψ₁] with x hx
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hx
  have hn := (shiftEnergy_nonneg hψ₀ q f b).trans hle
  have hi := Real.rpow_le_rpow
    (div_nonneg (shiftEnergy_nonneg hψ₀ q f b) hm'.le)
    (div_le_div₀ hn hle hpos hm) (show 0 ≤ 1/q by positivity)
  apply (abs_shiftMin_sub_le hq hψ hψ₀ hm' hf hB hb b).trans
  apply (mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 2 by norm_num)).trans
  rw [Real.div_rpow hn hpos.le, ← Real.rpow_natCast_mul hℓ.le, div_eq_mul_inv _ (ℓ ^ _),
    ← Real.rpow_neg hℓ.le]
  apply le_of_eq
  rw [show -((↑(2 : ℕ) : ℝ) * (1 / q)) = -2 / q by push_cast; ring]
  ring

theorem shiftEnergy_shiftMin_le_mass (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) :
    shiftEnergy μ q ψ f (shiftMin μ q ψ f) ≤ (∫ x, ψ x ∂μ) * B ^ q := by
  apply (shiftEnergy_shiftMin_le hq hψ hψ₀ hm hf hB hb 0).trans
  rw [← integral_mul_const]
  apply integral_mono_ae (integrable_shiftEnergy hq hψ hf hb 0) (hψ.mul_const _)
  filter_upwards [hψ₀, hb] with x hx hbx
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hbx (by linarith)) hx

theorem shiftMin_congr {g : E → ℝ} (q : ℝ) (ψ : E → ℝ) (hfg : f =ᵐ[μ] g) :
    shiftMin μ q ψ f = shiftMin μ q ψ g := by
  have he : shiftMoment μ q ψ f = shiftMoment μ q ψ g := by
    funext b
    apply integral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  classical
  exact congrArg (fun F : ℝ → ℝ => if h : ∃ b, F b = 0 then h.choose else (0 : ℝ)) he

theorem shiftEnergy_congr {g : E → ℝ} (q : ℝ) (ψ : E → ℝ) (hfg : f =ᵐ[μ] g)
    (b : ℝ) : shiftEnergy μ q ψ f b = shiftEnergy μ q ψ g b := by
  apply integral_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Equivariance of the optimally centering constant under scalar subtraction. -/
theorem shiftMin_sub_const (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (d : ℝ) :
    shiftMin μ q ψ (fun x => f x - d) = shiftMin μ q ψ f - d := by
  have hf' : Measurable (fun x => f x-d) := hf.sub measurable_const
  have hb' : ∀ᵐ x ∂μ, |f x-d| ≤ B + |d| := by
    filter_upwards [hb] with x hx
    exact (abs_sub _ _).trans (add_le_add hx le_rfl)
  apply (shiftMoment_strictAnti hq hψ hψ₀ hm hf' hb').injective
  rw [shiftMoment_shiftMin hq hψ hψ₀ hm hf' (add_nonneg hB (abs_nonneg _)) hb']
  simpa only [shiftMoment, sub_sub_sub_cancel_right] using
    (shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb).symm

theorem shiftEnergy_min_sub_const (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B) (d : ℝ) :
    shiftEnergy μ q ψ (fun x => f x-d) (shiftMin μ q ψ (fun x => f x-d)) =
      shiftEnergy μ q ψ f (shiftMin μ q ψ f) := by
  rw [shiftMin_sub_const hq hψ hψ₀ hm hf hB hb]
  simp only [shiftEnergy, sub_sub_sub_cancel_right]

/-- Stability under a change of the bounded spatial field. The right side
is independent of any choice of the two minimizing constants. -/
theorem shiftEnergy_min_stability (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {g : E → ℝ} (hg : Measurable g) (hbg : ∀ᵐ x ∂μ, |g x| ≤ B) :
    |shiftEnergy μ q ψ f (shiftMin μ q ψ f) - shiftEnergy μ q ψ g (shiftMin μ q ψ g)| ≤
      (∫ x, ψ x * |f x - g x| ∂μ) * (q * (2*B) ^ (q-1)) := by
  have hdist : Integrable (fun x => ψ x * |f x-g x|) μ := by
    apply hψ.mul_bdd (c := 2*B)
    · exact (continuous_abs.measurable.comp (hf.sub hg)).aestronglyMeasurable
    filter_upwards [hb, hbg] with x hx hy
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hfixed (b : ℝ) (hb' : |b| ≤ B) :
      |shiftEnergy μ q ψ f b - shiftEnergy μ q ψ g b| ≤
        (∫ x, ψ x * |f x - g x| ∂μ) * (q * (2*B) ^ (q-1)) := by
    rw [shiftEnergy, shiftEnergy, ← integral_sub (integrable_shiftEnergy hq hψ hf hb b)
      (integrable_shiftEnergy hq hψ hg hbg b), ← integral_mul_const, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hdist.mul_const _)
    filter_upwards [hψ₀, hb, hbg] with x hx h1 h2
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, mul_assoc]
    have h := shiftPower_lipschitz hq
      ((abs_sub (f x) b).trans (show |f x| + |b| ≤ 2*B by linarith))
      ((abs_sub (g x) b).trans (show |g x| + |b| ≤ 2*B by linarith))
    rw [show f x-b-(g x-b) = f x-g x by ring, mul_comm _ |f x-g x|] at h
    exact mul_le_mul_of_nonneg_left h hx
  have h1 := abs_le.mp (hfixed _ (abs_shiftMin_le hq hψ hψ₀ hm hf hB hb))
  have h2 := abs_le.mp (hfixed _ (abs_shiftMin_le hq hψ hψ₀ hm hg hB hbg))
  have h3 := shiftEnergy_shiftMin_le hq hψ hψ₀ hm hf hB hb (shiftMin μ q ψ g)
  have h4 := shiftEnergy_shiftMin_le hq hψ hψ₀ hm hg hB hbg (shiftMin μ q ψ f)
  exact abs_le.mpr ⟨by linarith only [h1.1,h4], by linarith only [h2.2,h3]⟩

theorem shiftMin_mono (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {g : E → ℝ} {D : ℝ} (hg : Measurable g) (hD : 0 ≤ D) (hbg : ∀ᵐ x ∂μ, |g x| ≤ D)
    (hfg : f ≤ᵐ[μ] g) : shiftMin μ q ψ f ≤ shiftMin μ q ψ g := by
  apply (shiftMoment_strictAnti hq hψ hψ₀ hm hf hb).le_iff_ge.mp
  rw [shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb]
  rw [← shiftMoment_shiftMin hq hψ hψ₀ hm hg hD hbg]
  apply integral_mono_ae (integrable_shiftMoment hq hψ hf hb _)
    (integrable_shiftMoment hq hψ hg hbg _)
  filter_upwards [hψ₀, hfg] with x hx hx'
  exact mul_le_mul_of_nonneg_left
    ((shiftSlope_strictMono hq).monotone (sub_le_sub_right hx' _)) hx

/-- The optimal shift is nonexpansive in the spatial essential supremum. -/
theorem shiftMin_dist_le (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {g : E → ℝ} (hg : Measurable g) (hbg : ∀ᵐ x ∂μ, |g x| ≤ B)
    {δ : ℝ} (hfg : ∀ᵐ x ∂μ, |f x-g x| ≤ δ) :
    |shiftMin μ q ψ f - shiftMin μ q ψ g| ≤ δ := by
  have hle (u v : E → ℝ) (hu : Measurable u) (hv : Measurable v)
      (hub : ∀ᵐ x ∂μ, |u x| ≤ B) (hvb : ∀ᵐ x ∂μ, |v x| ≤ B)
      (huv : ∀ᵐ x ∂μ, u x-v x ≤ δ) :
      shiftMin μ q ψ u - δ ≤ shiftMin μ q ψ v := by
    rw [← shiftMin_sub_const hq hψ hψ₀ hm hu hB hub δ]
    apply shiftMin_mono hq hψ hψ₀ hm (hu.sub measurable_const)
      (add_nonneg hB (abs_nonneg δ)) _ hv hB hvb
    · filter_upwards [huv] with x hx
      exact sub_le_comm.mp hx
    · filter_upwards [hub] with x hx
      exact (abs_sub _ _).trans (add_le_add hx le_rfl)
  have h₁ := hle f g hf hg hb hbg (by
    filter_upwards [hfg] with x hx
    exact (abs_le.mp hx).2)
  have h₂ := hle g f hg hf hbg hb (by
    filter_upwards [hfg] with x hx
    rw [abs_sub_comm] at hx
    exact (abs_le.mp hx).2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For an exterior value y, the nonnegative part of the dissipation can be
discarded. Subtracting a constant k from the kernel in the other part is
exact at the optimal shift. Only the oscillation D of the kernel remains. -/
theorem shiftPair_exterior (hq : 2 ≤ q) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |f x| ≤ B)
    {K : E → ℝ} {k D : ℝ} (hK : Measurable K) (hK₀ : ∀ᵐ x ∂μ, 0 ≤ K x)
    (hD : ∀ᵐ x ∂μ, |K x-k| ≤ D) (y : ℝ) :
    let m := shiftMin μ q ψ f
    let P := fun x => shiftPair q (ψ x) 0 (f x) y m * K x
    Integrable P μ ∧
      -(q * D * |y-m| * ∫ x, ψ x * |f x-m| ^ (q-1) ∂μ) ≤ ∫ x, P x ∂μ := by
  let m := shiftMin μ q ψ f
  let M := fun x => ψ x * shiftSlope q (f x-m)
  let P := fun x => shiftPair q (ψ x) 0 (f x) y m * K x
  have hM : Integrable M μ := integrable_shiftMoment hq hψ hf hb m
  have hzero : ∫ x, M x ∂μ = 0 := shiftMoment_shiftMin hq hψ hψ₀ hm hf hB hb
  have he (x : E) : P x = M x * ((f x-y) * K x) := by
    simp only [P, M, shiftPair, zero_mul, sub_zero]
    ring
  have hP : Integrable P μ := by
    rw [show P = fun x => M x * ((f x-y) * K x) from funext he]
    apply hM.mul_bdd (c := (B + |y|) * (D + |k|))
    · exact ((hf.sub measurable_const).mul hK).aestronglyMeasurable
    filter_upwards [hb, hD] with x hx hdx
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul ((abs_sub _ _).trans (add_le_add hx le_rfl)) _ (abs_nonneg _) (by positivity)
    have hk := abs_add_le (K x-k) k
    rw [sub_add_cancel] at hk
    exact hk.trans (add_le_add hdx le_rfl)
  refine ⟨hP, ?_⟩
  have hj : Integrable (fun x => P x + M x * ((y-m)*k)) μ :=
    hP.add (hM.mul_const _)
  have hl := integral_mono_ae (hM.abs.mul_const (-(D * |y-m|))) hj (by
    filter_upwards [hψ₀, hK₀, hD] with x hx hx' hdx
    have hn : 0 ≤ (f x-m) * M x * K x := by
      unfold M shiftSlope
      rw [show (f x-m) * (ψ x * (q * (f x-m) * |f x-m| ^ (q-2))) =
        ψ x * q * (f x-m)^2 * |f x-m| ^ (q-2) by ring]
      have hq0 : 0 ≤ q := by linarith
      positivity
    have hpos := mul_le_mul_of_nonneg_left hdx
      (mul_nonneg (abs_nonneg (M x)) (abs_nonneg (y-m)))
    rw [← abs_mul, ← abs_mul] at hpos
    have ht := le_abs_self (M x * (y-m) * (K x-k))
    have hs := ht.trans hpos
    rw [abs_mul] at hs
    rw [he]
    linarith only [hn,hs])
  rw [integral_mul_const, integral_add hP (hM.mul_const _), integral_mul_const, hzero,
    zero_mul, add_zero] at hl
  have ha : (∫ x, |M x| ∂μ) = (∫ x, ψ x * |f x-m| ^ (q-1) ∂μ) * q := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hψ₀] with x hx
    rw [show M x = ψ x * shiftSlope q (f x-m) by rfl, abs_mul,
      abs_of_nonneg hx, abs_shiftSlope hq]
    ring
  rw [ha] at hl
  change -(q * D * |y-m| * ∫ x, ψ x * |f x-m| ^ (q-1) ∂μ) ≤ ∫ x, P x ∂μ
  linarith only [hl]


section Pairing

/-- The same two spatial majorants control a single pairing and the modulus
in its shift. Neither bound sacrifices a factor of the scalar jump in the
term weighted by the undifferenced cutoff. -/
theorem abs_shiftPair (hq : 2 ≤ q) (d e : ℝ) {x y b : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hb : |b| ≤ B) :
    |shiftPair q d e x y b| ≤
      |d| * (q * (q-1) * (2*B) ^ (q-2)) * (x-y)^2 +
      |d-e| * (q * (2*B) ^ (q-1)) * |x-y| := by
  have hxb := (abs_sub x b).trans (show |x|+|b| ≤ 2*B by linarith)
  have hyb := (abs_sub y b).trans (show |y|+|b| ≤ 2*B by linarith)
  have h1 := shiftSlope_lipschitz hq hxb hyb
  rw [sub_sub_sub_cancel_right] at h1
  have h2 : |shiftSlope q (y-b)| ≤ q * (2*B) ^ (q-1) := by
    rw [abs_shiftSlope hq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hyb (by linarith)) (by linarith)
  rw [shiftPair, show d * shiftSlope q (x-b) - e * shiftSlope q (y-b) =
    d * (shiftSlope q (x-b) - shiftSlope q (y-b)) + (d-e) * shiftSlope q (y-b) by ring,
    abs_mul]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans
  rw [abs_mul d, abs_mul (d-e)]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg d))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg (d-e)))) (abs_nonneg (x-y))).trans
  rw [← sq_abs (x-y)]
  exact le_of_eq (by ring)

private theorem pair_dominated {P S T : E → ℝ} {A D L : ℝ}
    (hP : Measurable P) (hS : Integrable S μ) (hT : Integrable T μ)
    (he : ∀ᵐ x ∂μ, |P x| ≤ L * (A * S x + D * T x)) :
    Integrable P μ ∧ |∫ x, P x ∂μ| ≤ L * (A * (∫ x, S x ∂μ) + D * ∫ x, T x ∂μ) := by
  have h : Integrable (fun x => L * (A * S x + D * T x)) μ :=
    ((hS.const_mul A).add (hT.const_mul D)).const_mul L
  have he' : ∀ᵐ x ∂μ, ‖P x‖ ≤ L * (A * S x + D * T x) := by
    simpa only [Real.norm_eq_abs] using he
  refine ⟨h.mono' hP.aestronglyMeasurable he', ?_⟩
  have hi := norm_integral_le_of_norm_le h he'
  rwa [Real.norm_eq_abs, integral_const_mul, integral_add (hS.const_mul A) (hT.const_mul D),
    integral_const_mul, integral_const_mul] at hi

variable {d e g K : E → ℝ}

/-- Integrated Lipschitz control with simultaneous integrability for every
bounded shift. The two spatial inputs depend on the field and cutoff alone.
The measure can be a measure on ordered pairs or on points and increments. -/
theorem shiftPair_integral (hq : 3 ≤ q)
    (hd : Measurable d) (he : Measurable e) (hf : Measurable f)
    (hg : Measurable g) (hK : Measurable K)
    (hfB : ∀ᵐ x ∂μ, |f x| ≤ B) (hgB : ∀ᵐ x ∂μ, |g x| ≤ B)
    (hS : Integrable (fun x => |d x| * (f x-g x)^2 * |K x|) μ)
    (hT : Integrable (fun x => |d x-e x| * |f x-g x| * |K x|) μ) :
    let P := fun b x => shiftPair q (d x) (e x) (f x) (g x) b * K x
    let S := ∫ x, |d x| * (f x-g x)^2 * |K x| ∂μ
    let T := ∫ x, |d x-e x| * |f x-g x| * |K x| ∂μ
    (∀ b, |b| ≤ B → Integrable (P b) μ ∧
      |∫ x, P b x ∂μ| ≤ q * (q-1) * (2*B) ^ (q-2) * S + q * (2*B) ^ (q-1) * T) ∧
    (∀ b c, |b| ≤ B → |c| ≤ B →
      |(∫ x, P b x ∂μ) - ∫ x, P c x ∂μ| ≤
        |b-c| * (q * (q-1) * ((q-2) * (2*B) ^ (q-3)) * S +
          q * (q-1) * (2*B) ^ (q-2) * T)) := by
  let P := fun b x => shiftPair q (d x) (e x) (f x) (g x) b * K x
  have hq' : 2 ≤ q := by linarith
  have hG := (continuous_shiftSlope hq').measurable
  have hm (b : ℝ) : Measurable (P b) :=
    ((hf.sub hg).mul ((hd.mul (hG.comp (hf.sub measurable_const))).sub
      (he.mul (hG.comp (hg.sub measurable_const))))).mul hK
  have hfixed (b : ℝ) (hb : |b| ≤ B) :
      Integrable (P b) μ ∧ |∫ x, P b x ∂μ| ≤
        q * (q-1) * (2*B) ^ (q-2) * (∫ x, |d x| * (f x-g x)^2 * |K x| ∂μ) +
        q * (2*B) ^ (q-1) * ∫ x, |d x-e x| * |f x-g x| * |K x| ∂μ := by
    have h := pair_dominated (A := q * (q-1) * (2*B) ^ (q-2))
      (D := q * (2*B) ^ (q-1)) (L := 1) (hm b) hS hT (by
        filter_upwards [hfB,hgB] with x hx hy
        unfold P
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_right
          (abs_shiftPair hq' (d x) (e x) hx hy hb) (abs_nonneg (K x))).trans
        exact le_of_eq (by ring))
    rwa [one_mul] at h
  refine ⟨hfixed, ?_⟩
  intro b c hb hc
  have hdiff : Measurable (fun x => P b x - P c x) := (hm b).sub (hm c)
  have h := pair_dominated (A := q * (q-1) * ((q-2) * (2*B) ^ (q-3)))
    (D := q * (q-1) * (2*B) ^ (q-2)) (L := |b-c|) hdiff hS hT (by
      filter_upwards [hfB,hgB] with x hx hy
      unfold P
      rw [← sub_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_right
        (shiftPair_lipschitz hq (d x) (e x) hx hy hb hc) (abs_nonneg (K x))).trans
      exact le_of_eq (by ring))
  rw [integral_sub (hfixed b hb).1 (hfixed c hc).1] at h
  exact h.2

/-- The positive energy can be recovered from the integrability of the
signed pairing and the cutoff error, without assuming that energy finite. -/
theorem shiftPair_integral_lower (hq : 2 ≤ q) (b : ℝ)
    (hd : Measurable d) (he : Measurable e) (hf : Measurable f)
    (hg : Measurable g) (hK : Measurable K)
    (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x) (he₀ : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hK₀ : ∀ᵐ x ∂μ, 0 ≤ K x)
    (hP : Integrable (fun x => shiftPair q (d x) (e x) (f x) (g x) b * K x) μ)
    (hT : Integrable (fun x => |d x-e x| *
      (2 * q * (|f x-b| ^ q + |g x-b| ^ q)) * K x) μ) :
    let H := fun x => min (d x) (e x) * (q * (2 : ℝ) ^ (2-q) * |f x-g x| ^ q) * K x
    Integrable H μ ∧
      (∫ x, H x ∂μ) ≤ (∫ x, shiftPair q (d x) (e x) (f x) (g x) b * K x ∂μ) +
        ∫ x, |d x-e x| * (2 * q * (|f x-b| ^ q + |g x-b| ^ q)) * K x ∂μ := by
  let H := fun x => min (d x) (e x) * (q * (2 : ℝ) ^ (2-q) * |f x-g x| ^ q) * K x
  have hm : Measurable H := ((hd.min he).mul
    (measurable_const.mul ((continuous_shiftPower hq).measurable.comp (hf.sub hg)))).mul hK
  have hi : Integrable H μ := by
    refine (hP.add hT).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hd₀,he₀,hK₀] with x hx hy hk
    have hq0 : 0 ≤ q := by linarith
    have hmin : 0 ≤ min (d x) (e x) := le_min hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold H; positivity : 0 ≤ H x)]
    have h := mul_le_mul_of_nonneg_right (shiftPair_lower hq hx hy (f x) (g x) b) hk
    rw [sub_mul] at h
    exact sub_le_iff_le_add.mp h
  refine ⟨hi, ?_⟩
  rw [← integral_add hP hT]
  refine integral_mono_ae hi (hP.add hT) ?_
  filter_upwards [hd₀,he₀,hK₀] with x hx hy hk
  have h := mul_le_mul_of_nonneg_right (shiftPair_lower hq hx hy (f x) (g x) b) hk
  rw [sub_mul] at h
  exact sub_le_iff_le_add.mp h

end Pairing

section Parametric

variable {T : Type*} [MeasurableSpace T] [SFinite μ] {F : T → E → ℝ}

theorem measurable_shiftMoment (hq : 2 ≤ q) (hψm : Measurable ψ)
    (hF : Measurable (Function.uncurry F)) (b : ℝ) :
    Measurable (fun t => shiftMoment μ q ψ (F t) b) := by
  have h : Measurable (fun p : T × E => ψ p.2 * shiftSlope q (F p.1 p.2 - b)) :=
    (hψm.comp measurable_snd).mul
      ((continuous_shiftSlope hq).measurable.comp (hF.sub measurable_const))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_shiftEnergy (hq : 2 ≤ q) (hψm : Measurable ψ)
    (hF : Measurable (Function.uncurry F)) {b : T → ℝ} (hb : Measurable b) :
    Measurable (fun t => shiftEnergy μ q ψ (F t) (b t)) := by
  have h : Measurable (fun p : T × E => ψ p.2 * |F p.1 p.2 - b p.1| ^ q) :=
    (hψm.comp measurable_snd).mul
      ((continuous_shiftPower hq).measurable.comp (hF.sub (hb.comp measurable_fst)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurable selection follows directly from the sign of a fixed-shift moment. -/
theorem measurable_shiftMin (hq : 2 ≤ q) (hψm : Measurable ψ) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hF : Measurable (Function.uncurry F)) (hB : 0 ≤ B)
    (hb : ∀ t, ∀ᵐ x ∂μ, |F t x| ≤ B) :
    Measurable (fun t => shiftMin μ q ψ (F t)) := by
  apply measurable_of_Iio
  intro c
  have he : (fun t => shiftMin μ q ψ (F t)) ⁻¹' Iio c =
      (fun t => shiftMoment μ q ψ (F t) c) ⁻¹' Iio 0 := by
    ext t
    exact shiftMin_lt_iff hq hψ hψ₀ hm hF.of_uncurry_left hB (hb t) c
  rw [he]
  exact (measurable_shiftMoment hq hψm hF c) measurableSet_Iio

theorem measurable_shiftEnergy_min (hq : 2 ≤ q) (hψm : Measurable ψ) (hψ : Integrable ψ μ)
    (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hF : Measurable (Function.uncurry F)) (hB : 0 ≤ B)
    (hb : ∀ t, ∀ᵐ x ∂μ, |F t x| ≤ B) :
    Measurable (fun t => shiftEnergy μ q ψ (F t) (shiftMin μ q ψ (F t))) :=
  measurable_shiftEnergy hq hψm hF (measurable_shiftMin hq hψm hψ hψ₀ hm hF hB hb)

/-- A globally measurable and bounded choice even when only almost every time
section of the original scalar is essentially bounded. It agrees with the
true minimizer at every good section, independently of the time measure. -/
theorem exists_measurable_shiftMin (hq : 2 ≤ q) (hψm : Measurable ψ)
    (hψ : Integrable ψ μ) (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hF : Measurable (Function.uncurry F)) (hB : 0 ≤ B) :
    ∃ b : T → ℝ, Measurable b ∧ (∀ t, |b t| ≤ B) ∧
      ∀ t, (∀ᵐ x ∂μ, |F t x| ≤ B) → b t = shiftMin μ q ψ (F t) := by
  let g : T → E → ℝ := fun t x => max (-B) (min B (F t x))
  have hg : Measurable (Function.uncurry g) :=
    measurable_const.max (measurable_const.min hF)
  have hgb (t : T) : ∀ᵐ x ∂μ, |g t x| ≤ B := by
    apply ae_of_all
    intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩
  refine ⟨fun t => shiftMin μ q ψ (g t), measurable_shiftMin hq hψm hψ hψ₀ hm hg hB hgb,
    fun t => abs_shiftMin_le hq hψ hψ₀ hm hg.of_uncurry_left hB (hgb t), ?_⟩
  intro t ht
  apply shiftMin_congr
  filter_upwards [ht] with x hx
  simp only [g, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

/-- The exact selection package for a time-increment argument. The good
set may omit any exceptional rows of the spacetime essential bound. -/
theorem exists_shiftMin_on (hq : 2 ≤ q) (hψm : Measurable ψ)
    (hψ : Integrable ψ μ) (hψ₀ : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hm : 0 < ∫ x, ψ x ∂μ)
    (hF : Measurable (Function.uncurry F)) (hB : 0 ≤ B) {S : Set T}
    (hb : ∀ t ∈ S, ∀ᵐ x ∂μ, |F t x| ≤ B) :
    ∃ b : T → ℝ, Measurable b ∧ (∀ t, b t ∈ Icc (-B) B) ∧
      (∀ t ∈ S, ∀ c, shiftEnergy μ q ψ (F t) (b t) ≤ shiftEnergy μ q ψ (F t) c) ∧
      (∀ t ∈ S, shiftMoment μ q ψ (F t) (b t) = 0) ∧
      Measurable (fun t => shiftEnergy μ q ψ (F t) (b t)) := by
  obtain ⟨b, hb₁, hb₂, he⟩ := exists_measurable_shiftMin hq hψm hψ hψ₀ hm hF hB
  refine ⟨b, hb₁, fun t => abs_le.mp (hb₂ t), ?_, ?_, measurable_shiftEnergy hq hψm hF hb₁⟩
  · intro t ht c
    rw [he t (hb t ht)]
    exact shiftEnergy_shiftMin_le hq hψ hψ₀ hm hF.of_uncurry_left hB (hb t ht) c
  · intro t ht
    rw [he t (hb t ht)]
    exact shiftMoment_shiftMin hq hψ hψ₀ hm hF.of_uncurry_left hB (hb t ht)

theorem measurable_shiftEnergy_joint (hq : 2 ≤ q) (hψm : Measurable ψ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (fun b t => shiftEnergy μ q ψ (F t) b)) := by
  have hg : Measurable (Function.uncurry (fun p : ℝ × T => F p.2)) :=
    hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact measurable_shiftEnergy hq hψm hg measurable_fst

end Parametric

section Planar

open Metric

variable {c : ℝ × ℝ} {ℓ : ℝ} {χ θ : ℝ × ℝ → ℝ}

theorem shiftCutoff_mass (hℓ : 0 < ℓ)
    (hi : IntegrableOn χ (ball c (2*ℓ)))
    (h₀ : ∀ᵐ x ∂volume.restrict (ball c (2*ℓ)), 0 ≤ χ x)
    (h₁ : ∀ x ∈ ball c ℓ, χ x = 1) :
    ℓ^2 ≤ ∫ x in ball c (2*ℓ), χ x := by
  have hs : ball c ℓ ⊆ ball c (2*ℓ) := ball_subset_ball (by linarith)
  apply le_trans _ (setIntegral_mono_set hi h₀ (Eventually.of_forall hs))
  rw [setIntegral_congr_fun measurableSet_ball
    (show EqOn χ (fun _ => (1:ℝ)) (ball c ℓ) from fun x hx => h₁ x hx),
    setIntegral_const, smul_eq_mul, mul_one]
  rcases c with ⟨x,y⟩
  rw [← ball_prod_same, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_ball hℓ.le, Real.volume_real_ball hℓ.le]
  nlinarith [sq_nonneg ℓ]

/-- The moment equation, minimizing property and comparison estimate in
one weighted spatial patch. The measure on the right uses the outer ball
and no cutoff. -/
theorem shiftMin_ball (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hi : IntegrableOn χ (ball c (2*ℓ)))
    (h₀ : ∀ᵐ x ∂volume.restrict (ball c (2*ℓ)), 0 ≤ χ x)
    (h₁ : ∀ x ∈ ball c ℓ, χ x = 1)
    (h₂ : ∀ᵐ x ∂volume.restrict (ball c (2*ℓ)), χ x ≤ 1)
    (hf : Measurable θ) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volume.restrict (ball c (2*ℓ)), |θ x| ≤ B) :
    let m := shiftMin (volume.restrict (ball c (2*ℓ))) q χ θ
    |m| ≤ B ∧
    (∫ x in ball c (2*ℓ), χ x * (q * (θ x-m) * |θ x-m| ^ (q-2))) = 0 ∧
    (∀ b, (∫ x in ball c (2*ℓ), χ x * |θ x-m| ^ q) ≤
      ∫ x in ball c (2*ℓ), χ x * |θ x-b| ^ q) ∧
    ∀ b, |m-b| ≤ 2 * ℓ ^ (-2/q) * (∫ x in ball c (2*ℓ), |θ x-b| ^ q) ^ (1/q) := by
  have hm := shiftCutoff_mass hℓ hi h₀ h₁
  have hm' := (sq_pos_of_pos hℓ).trans_le hm
  let : IsFiniteMeasure (volume.restrict (ball c (2*ℓ))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact ⟨abs_shiftMin_le hq hi h₀ hm' hf hB hb, shiftMoment_shiftMin hq hi h₀ hm' hf hB hb,
    shiftEnergy_shiftMin_le hq hi h₀ hm' hf hB hb,
    abs_shiftMin_sub_le_scale hq hi h₀ h₂ hℓ hm hf hB hb⟩

end Planar

end PartialSQG
