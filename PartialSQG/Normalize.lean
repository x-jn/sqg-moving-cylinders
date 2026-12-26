/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Iteration
public import PartialSQG.MovingTest

/-!
# Change of variables in a moving cylinder

Time runs at rate r^β/ν. The spatial translation acts on the base point
only, while both the base point and the increment are dilated by r.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter MeasureTheory
open scoped ContDiff

variable {α β ν r e t a b : ℝ}

/-- Velocity in a moving chart. The factor e is kept outside the
transport term in the normalized equation. -/
def physicalVelocity (β ν α r e t : ℝ) (P V : ℝ → X) (u : Vector) : Vector :=
  fun s y =>
    let τ := stamp β ν r t s
    (ν*r^α*e)⁻¹ • (u τ (P τ + r • y) - V τ)

theorem stamp_strictMono (hr : 0 < r) (hν : 0 < ν) (β t : ℝ) :
    StrictMono (stamp β ν r t) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (by positivity)) _

theorem ae_stamp {R : ℝ → Prop} (hr : 0 < r) (hν : 0 < ν)
    (h : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)), R τ) :
    ∀ᵐ s ∂volume.restrict (Icc a b), R (stamp β ν r t s) := by
  have h₁ := (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict h)
  have h₂ := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (by positivity : r^β/ν ≠ 0)).ae h₁
  have hm := (stamp_strictMono hr hν β t).monotone
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h₂] with s hs
  exact fun hmem => hs ⟨hm hmem.1, hm hmem.2⟩

theorem integrable_stamp {F : ℝ → ℝ} (hr : 0 < r) (hν : 0 < ν) (hab : a ≤ b)
    (h : IntegrableOn F (Icc (stamp β ν r t a) (stamp β ν r t b))) :
    IntegrableOn (fun s => F (stamp β ν r t s)) (Icc a b) := by
  have hw : 0 < r^β/ν := by positivity
  have h' := (intervalIntegrable_iff_integrableOn_Icc_of_le
    ((stamp_strictMono hr hν β t).monotone hab)).mpr h
  refine integrable_dilate hw hab (F := fun τ => F (t+τ)) ?_
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (mul_le_mul_of_nonneg_left hab hw.le)).mp
  simpa only [stamp, add_sub_cancel_left] using h'.comp_add_left t

theorem integral_stamp (hr : 0 < r) (hν : 0 < ν) (β t a b : ℝ) (F : ℝ → ℝ) :
    (∫ s in a..b, F (stamp β ν r t s)) =
      (r^β/ν)⁻¹ * ∫ τ in (stamp β ν r t a)..(stamp β ν r t b), F τ := by
  unfold stamp
  rw [intervalIntegral.integral_comp_add_mul F (by positivity : r^β/ν ≠ 0) t, smul_eq_mul]

theorem integral_stamp_all (hr : 0 < r) (hν : 0 < ν) (β t : ℝ) (F : ℝ → ℝ) :
    (∫ s, F (stamp β ν r t s)) = (r^β/ν)⁻¹ * ∫ τ, F τ := by
  unfold stamp
  rw [Measure.integral_comp_mul_left (fun τ => F (t+τ)) (r^β/ν),
    abs_of_pos (by positivity : 0 < (r^β/ν)⁻¹), smul_eq_mul, integral_add_left_eq_self]

variable {E : Type*} [NormedAddCommGroup E]

theorem integral_space (hr : 0 < r) (p : X) (F : X → ℝ) :
    (∫ y, F (p + r • y)) = (r^2)⁻¹ * ∫ x, F x := by
  have hd : Module.finrank ℝ X = 2 := by simp [X, Module.finrank_prod]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y => F (p+y)) r (hR := hr.le),
    hd, smul_eq_mul, integral_add_left_eq_self]

theorem integrable_space {F : X → E} (hr : 0 < r) (p : X) (hF : Integrable F) :
    Integrable (fun y => F (p + r • y)) :=
  (hF.comp_add_left p).comp_smul hr.ne'

local instance : Measure.IsAddHaarMeasure (volume : Measure (X × X)) := by
  rw [Measure.volume_eq_prod X X]
  infer_instance

theorem integral_incr (hr : 0 < r) (p : X) (F : X × X → ℝ) :
    (∫ z : X × X, F (p + r • z.1, r • z.2)) = (r^4)⁻¹ * ∫ z, F z := by
  have hd : Module.finrank ℝ (X × X) = 4 := by simp [X, Module.finrank_prod]
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun z : X × X => F ((p,0)+z)) r (hR := hr.le)
  rw [hd, smul_eq_mul, integral_add_left_eq_self] at h
  change (∫ z : X × X, F (p + r • z.1, 0 + r • z.2)) = _ at h
  simpa only [zero_add] using h

theorem integrable_incr {F : X × X → E} (hr : 0 < r) (p : X) (hF : Integrable F) :
    Integrable (fun z : X × X => F (p + r • z.1, r • z.2)) := by
  have h := (hF.comp_add_left (p,0)).comp_smul hr.ne'
  change Integrable (fun z : X × X => F (p + r • z.1, 0 + r • z.2)) at h
  simpa only [zero_add] using h

theorem ae_incr {R : X × X → Prop} (hr : 0 < r) (p : X)
    (h : ∀ᵐ z ∂volume, R z) :
    ∀ᵐ z : X × X ∂volume, R (p + r • z.1, r • z.2) := by
  have ha := (measurePreserving_add_left (volume : Measure (X × X)) (p,0)).quasiMeasurePreserving.ae h
  have hb := (Measure.quasiMeasurePreserving_smul (volume : Measure (X × X)) hr.ne').ae ha
  change ∀ᵐ z : X × X ∂volume, R (p + r • z.1, 0 + r • z.2) at hb
  simpa only [zero_add] using hb

/-- Homogeneity of the dissipation kernel, including the assigned diagonal value. -/
theorem scaled_kernel (hr : 0 < r) (β : ℝ) (h : X) :
    len (r • h) ^ (-(2+β)) = (r^2 * r^β)⁻¹ * len h ^ (-(2+β)) := by
  rw [len_smul, abs_of_pos hr, Real.mul_rpow hr.le (len_nonneg _), Real.rpow_neg hr.le,
    Real.rpow_add hr, Real.rpow_two]

/-- Physical spatial test corresponding to a test in the normalized coordinates. -/
def scaleTest (r : ℝ) (φ : X → ℝ) : X → ℝ := fun x => φ (r⁻¹ • x)

variable {φ : X → ℝ}

theorem scaleTest_apply (hr : 0 < r) (φ : X → ℝ) (x : X) :
    scaleTest r φ (r • x) = φ x := by
  rw [scaleTest, inv_smul_smul₀ hr.ne']

theorem scaleTest_contDiff (r : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (scaleTest r φ) :=
  hφ.comp (r⁻¹ • ContinuousLinearMap.id ℝ X).contDiff

theorem scaleTest_compact (hr : 0 < r) (hc : HasCompactSupport φ) :
    HasCompactSupport (scaleTest r φ) := by
  have hs : IsCompact (tsupport φ) := hc
  apply HasCompactSupport.of_support_subset_isCompact
    (hs.image (r • ContinuousLinearMap.id ℝ X).continuous)
  intro x hx
  exact ⟨r⁻¹ • x, subset_tsupport φ hx, smul_inv_smul₀ hr.ne' x⟩

theorem scaleTest_fderiv (hr : 0 < r) (hφ : ContDiff ℝ ∞ φ) (x w : X) :
    fderiv ℝ (scaleTest r φ) (r • x) w = r⁻¹ * fderiv ℝ φ x w := by
  let A : X →L[ℝ] X := r⁻¹ • ContinuousLinearMap.id ℝ X
  have hx : A (r • x) = x := inv_smul_smul₀ hr.ne' _
  have hd := ((hφ.differentiable (by simp) (A (r • x))).hasFDerivAt.comp (r • x)
    A.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ A) (r • x) w = _
  rw [hd, ContinuousLinearMap.comp_apply, hx, show A w = r⁻¹ • w from rfl,
    map_smul, smul_eq_mul]

theorem scaled_drift (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hα : α + β = 1)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (P V : ℝ → X) (u : Vector) (s : ℝ) (y : X) :
    e * fderiv ℝ φ y (physicalVelocity β ν α r e t P V u s y) =
      (r^β/ν) * movingDrift u (scaleTest r φ) P V (stamp β ν r t s)
        (P (stamp β ν r t s) + r • y) := by
  have hpow : r^α * r^β = r := by rw [← Real.rpow_add hr, hα, Real.rpow_one]
  have hcoeff : e * (ν*r^α*e)⁻¹ = (r^β/ν) * r⁻¹ := by
    have ha : 0 < r^α := by positivity
    field_simp
    linarith only [hpow]
  simp only [physicalVelocity, movingDrift, add_sub_cancel_left, scaleTest_fderiv hr hφ,
    map_smul, smul_eq_mul, ← mul_assoc, hcoeff]

end PartialSQG.Iteration
