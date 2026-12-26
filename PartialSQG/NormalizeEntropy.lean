/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EntropyPair
public import PartialSQG.Normalize
public import PartialSQG.EntropyLift

/-! # Minimizing translates in rescaled spatial coordinates -/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set MeasureTheory Filter Metric

def normAdv (q ℓ : ℝ) (f : X → ℝ) (v : X → X) (x : X) : ℝ :=
  fderiv ℝ (cutoff ℓ) x (v x) * |f x - Iteration.center q cutoff f ℓ|^q

def normFlux (α β ν q e ℓ : ℝ) (f : Scalar) (v : Vector) (s : ℝ) : ℝ :=
  e * (∫ x, normAdv q ℓ (f s) (v s) x) - (α / (2*ν)) *
    ∫ z, entropyPairIncr β q (cutoff ℓ) (f s) (Iteration.center q cutoff (f s) ℓ) z

/-- Entropy increment on an arbitrary normalized time window. -/
structure NormalizedEntropy (α β ν q e ℓ a b : ℝ) (f : Scalar) (v : Vector) (G : Set ℝ) : Prop where
  sub : G ⊆ Icc a b
  full : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ G
  adv : ∀ s ∈ G, Integrable (normAdv q ℓ (f s) (v s))
  pair : ∀ s ∈ G,
    Integrable (entropyPairIncr β q (cutoff ℓ) (f s) (Iteration.center q cutoff (f s) ℓ))
  int : IntegrableOn (normFlux α β ν q e ℓ f v) (Icc a b)
  incr : ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
    Iteration.entropy q cutoff (f t) ℓ - Iteration.entropy q cutoff (f s) ℓ ≤
      Propagation.cum (normFlux α β ν q e ℓ f v) s t

/-- Endpoint information can be shared across paths without choosing
representatives of velocity or flux on exceptional slices. -/
structure NormalizedEntropyOn (α β ν q e ℓ a b : ℝ) (f : Scalar) (v : Vector) (G : Set ℝ) : Prop where
  sub : G ⊆ Icc a b
  full : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ G
  adv : ∀ᵐ s ∂volume.restrict (Icc a b), Integrable (normAdv q ℓ (f s) (v s))
  pair : ∀ᵐ s ∂volume.restrict (Icc a b),
    Integrable (entropyPairIncr β q (cutoff ℓ) (f s) (Iteration.center q cutoff (f s) ℓ))
  int : IntegrableOn (normFlux α β ν q e ℓ f v) (Icc a b)
  incr : ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
    Iteration.entropy q cutoff (f t) ℓ - Iteration.entropy q cutoff (f s) ℓ ≤
      Propagation.cum (normFlux α β ν q e ℓ f v) s t

theorem NormalizedEntropy.onSet {α β ν q e ℓ a b : ℝ} {f : Scalar} {v : Vector} {G : Set ℝ}
    (h : NormalizedEntropy α β ν q e ℓ a b f v G) :
    NormalizedEntropyOn α β ν q e ℓ a b f v G :=
  ⟨h.sub, h.full, h.full.mono h.adv, h.full.mono h.pair, h.int, h.incr⟩

theorem NormalizedEntropyOn.restrict {α β ν q e ℓ a b : ℝ} {f : Scalar} {v : Vector}
    {G S : Set ℝ} (h : NormalizedEntropyOn α β ν q e ℓ a b f v G)
    (hs : S ⊆ G) (hS : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ S) :
    NormalizedEntropyOn α β ν q e ℓ a b f v S :=
  ⟨hs.trans h.sub, hS, h.adv, h.pair, h.int, fun _ hx _ hy => h.incr _ (hs hx) _ (hs hy)⟩

namespace EntropyZoom

open Iteration
variable {β α ν r t e a b ℓ s q D B : ℝ}

theorem shiftPower (hD : 0 < D) (q x m c : ℝ) :
    |(x-m)/D - (c-m)/D| ^ q = (D^q)⁻¹ * |x-c| ^ q := by
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hD,
    Real.div_rpow (abs_nonneg _) hD.le, div_eq_inv_mul]

theorem shiftSlope_scale (hD : 0 < D) (q x m c : ℝ) :
    shiftSlope q ((x-m)/D - (c-m)/D) = (D / D^q) * shiftSlope q (x-c) := by
  rw [← sub_div, sub_sub_sub_cancel_right, shiftSlope, shiftSlope, abs_div, abs_of_pos hD,
    Real.div_rpow (abs_nonneg _) hD.le, Real.rpow_sub hD, Real.rpow_two]
  have hp := Real.rpow_pos_of_pos hD q
  field_simp

theorem shiftPair_scale (hD : 0 < D) (q u v x y m c : ℝ) :
    shiftPair q u v ((x-m)/D) ((y-m)/D) ((c-m)/D) = (D^q)⁻¹ * shiftPair q u v x y c := by
  rw [shiftPair, shiftPair, shiftSlope_scale hD, shiftSlope_scale hD, ← sub_div,
    sub_sub_sub_cancel_right]
  have hp := Real.rpow_pos_of_pos hD q
  field_simp

def sectionF (p : X) (r D m : ℝ) (θ : X → ℝ) (x : X) : ℝ :=
  (θ (p + r • x) - m)/D

theorem section_measurable (p : X) (r D m : ℝ) {θ : X → ℝ} (hθ : Measurable θ) :
    Measurable (sectionF p r D m θ) :=
  ((hθ.comp (measurable_const.add (measurable_const_smul r))).sub measurable_const).div_const _

theorem section_bounded (hr : 0 < r) (hD : 0 < D) (p : X) (m : ℝ) {θ : X → ℝ}
    (ht : ∀ᵐ x, |θ x| ≤ B) :
    ∀ᵐ x, |sectionF p r D m θ x| ≤ (B + |m|)/D := by
  filter_upwards [affine_ae p hr ht] with x hx
  rw [sectionF, abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hx le_rfl)) hD.le

theorem section_moment (hr : 0 < r) (hD : 0 < D) (p : X) (m c ℓ q : ℝ) (θ : X → ℝ) :
    shiftMoment volume q (cutoff ℓ) (sectionF p r D m θ) ((c-m)/D) =
      (D / D^q) * ((r^2)⁻¹ *
        shiftMoment volume q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c) := by
  unfold shiftMoment
  rw [← integral_space hr p, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [add_sub_cancel_left, scaleTest_apply hr, sectionF, shiftSlope_scale hD, mul_left_comm]

theorem section_energy (hr : 0 < r) (hD : 0 < D) (p : X) (m c ℓ q : ℝ) (θ : X → ℝ) :
    shiftEnergy volume q (cutoff ℓ) (sectionF p r D m θ) ((c-m)/D) =
      (D^q)⁻¹ * ((r^2)⁻¹ *
        shiftEnergy volume q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c) := by
  unfold shiftEnergy
  rw [← integral_space hr p, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [add_sub_cancel_left, scaleTest_apply hr, sectionF, shiftPower hD, mul_left_comm]

theorem section_center (hr : 0 < r) (hD : 0 < D) (hℓ : 0 < ℓ) (hq : 2 ≤ q) (hB : 0 ≤ B)
    {p : X} {c : ℝ} (m : ℝ) {θ : X → ℝ} (hθ : Measurable θ)
    (ht : ∀ᵐ x, |θ x| ≤ B)
    (hc : shiftMoment volume q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c = 0) :
    center q cutoff (sectionF p r D m θ) ℓ = (c-m)/D := by
  have hχ := entropyCutoff_cutoff hℓ
  have hi := hχ.integrable
  have h₀ := ae_of_all volume hχ.nonneg
  have hm := (sq_pos_of_pos hℓ).trans_le (hχ.mass hℓ)
  have hf := section_measurable p r D m hθ
  have hb := section_bounded hr hD p m ht
  rw [Iteration.center, hχ.shiftMin_restrict]
  apply (shiftMoment_strictAnti hq hi h₀ hm hf hb).injective
  rw [shiftMoment_shiftMin hq hi h₀ hm hf (by positivity) hb, section_moment hr hD, hc]
  simp

theorem section_entropy (hr : 0 < r) (hD : 0 < D) (hℓ : 0 < ℓ) (hq : 2 ≤ q) (hB : 0 ≤ B)
    {p : X} {c : ℝ} (m : ℝ) {θ : X → ℝ} (hθ : Measurable θ)
    (ht : ∀ᵐ x, |θ x| ≤ B)
    (hc : shiftMoment volume q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c = 0) :
    entropy q cutoff (sectionF p r D m θ) ℓ =
      ((D^q)⁻¹ * (r^2)⁻¹) * shiftEnergy volume q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c := by
  rw [entropy, (entropyCutoff_cutoff hℓ).shiftEnergy_restrict,
    section_center hr hD hℓ hq hB m hθ ht hc, section_energy hr hD, mul_assoc]

theorem section_pair_point (hr : 0 < r) (hD : 0 < D) (p : X) (m c ℓ β q : ℝ)
    (θ : X → ℝ) (z : X × X) :
    entropyPairIncr β q (cutoff ℓ) (sectionF p r D m θ) ((c-m)/D) z =
      ((D^q)⁻¹ * (r^2*r^β)) * entropyPairIncr β q
        (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c (p+r • z.1, r • z.2) := by
  simp only [entropyPairIncr, sectionF, add_sub_cancel_left, ← smul_add, add_assoc,
    scaleTest_apply hr, scaled_kernel hr, shiftPair_scale hD]
  have hp : 0 < r^β := by positivity
  field_simp

theorem section_pair (hr : 0 < r) (hD : 0 < D) {p : X} (m : ℝ) {c : ℝ} {θ : X → ℝ}
    (hi : Integrable (entropyPairIncr β q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c)) :
    let A := entropyPairIncr β q (cutoff ℓ) (sectionF p r D m θ) ((c-m)/D)
    Integrable A ∧
      (∫ z, A z) = ((D^q)⁻¹ * (r^2)⁻¹ * r^β) *
        ∫ z, entropyPairIncr β q (fun x => scaleTest r (cutoff ℓ) (x-p)) θ c z := by
  dsimp only
  have he := funext (section_pair_point hr hD p m c ℓ β q θ)
  rw [he]
  refine ⟨(integrable_incr hr p hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_incr hr]
  field_simp

theorem section_adv (hr : 0 < r) (hD : 0 < D) (he : 0 < e) {p : X}
    (m : ℝ) {c : ℝ} {θ : X → ℝ} {v : X → X} {d : X → ℝ} {w : ℝ}
    (hc : Iteration.center q cutoff (sectionF p r D m θ) ℓ = (c-m)/D)
    (hi : Integrable (fun x => d x * |θ x - c|^q))
    (hv : ∀ x, e * fderiv ℝ (cutoff ℓ) x (v x) = w * d (p + r • x)) :
    let A := normAdv q ℓ (sectionF p r D m θ) v
    Integrable A ∧
      e * (∫ x, A x) = ((D^q)⁻¹ * (r^2)⁻¹ * w) * ∫ x, d x * |θ x - c| ^ q := by
  let G (x : X) := d x * |θ x - c| ^ q
  have hA : normAdv q ℓ (sectionF p r D m θ) v =
      fun x => (e⁻¹ * w * (D^q)⁻¹) * G (p + r • x) := by
    funext x
    rw [normAdv, hc, sectionF, shiftPower hD]
    change _ = _ * (d _ * _)
    apply mul_left_cancel₀ he.ne'
    rw [← mul_assoc e, hv]
    field_simp
  dsimp only
  rw [hA]
  refine ⟨(integrable_space hr p hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_space hr p G]
  change _ = _ * ∫ x, G x
  field_simp

end EntropyZoom
end PartialSQG
