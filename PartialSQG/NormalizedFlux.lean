/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.NormalizeEntropy
public import PartialSQG.EntropyCommon

/-!
# Entropy increments on a rescaled moving time interval

The physical coefficient α multiplies the unnormalized singular kernel.
The independent positive parameter ν sets the chart clock. The transport
therefore carries e, and the double integral carries α / (2ν).
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter MeasureTheory Iteration EntropyZoom
variable {α β ν q B r e t ℓ a b s : ℝ}
  {θ : Scalar} {u : Vector} {P V : ℝ → X}

/-- Homogeneous factor converting physical entropy to chart entropy. -/
def entropyScale (β ν q r e : ℝ) : ℝ :=
  ((ν*r^(1-β)*e)^q)⁻¹ * (r^2)⁻¹

theorem entropyScale_pos (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (β q : ℝ) :
    0 < entropyScale β ν q r e := by unfold entropyScale; positivity

theorem MovingEntropySlice.normalized (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hℓ : 0 < ℓ) (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ)) (α : ℝ) (m : ℝ → ℝ)
    (h : MovingEntropySlice β θ u q B (scaleTest r (cutoff ℓ)) P V (stamp β ν r t s)) :
    let τ := stamp β ν r t s
    let χ := scaleTest r (cutoff ℓ)
    let c := movingSelector θ q B χ P τ
    let f := physicalField β ν (1-β) r e t P m θ
    let v := physicalVelocity β ν (1-β) r e t P V u
    Integrable (normAdv q ℓ (f s) (v s)) ∧
    Integrable (entropyPairIncr β q (cutoff ℓ) (f s) (Iteration.center q cutoff (f s) ℓ)) ∧
    entropy q cutoff (f s) ℓ = entropyScale β ν q r e * movingMass θ q χ P c τ ∧
    normFlux α β ν q e ℓ f v s = (entropyScale β ν q r e * (r^β/ν)) *
      movingRHS α β θ u q χ P V c τ := by
  intro τ χ c f v
  let D := ν * r^(1-β) * e
  have hD : 0 < D := by unfold D; positivity
  have hf : f s = sectionF (P τ) r D (m τ) (θ τ) := rfl
  have hc : Iteration.center q cutoff (f s) ℓ = (c - m τ) / D :=
    section_center hr hD hℓ hq hB (m τ) hθ.of_uncurry_left h.bounded h.moment
  have hm : entropy q cutoff (f s) ℓ = entropyScale β ν q r e * movingMass θ q χ P c τ :=
    section_entropy hr hD hℓ hq hB (m τ) hθ.of_uncurry_left h.bounded h.moment
  have hA := section_adv hr hD he (p := P τ) (m τ) (c := c) (θ := θ τ)
    (v := v s) (d := movingDrift u χ P V τ) hc h.transport
    (scaled_drift hr hν he (by ring : 1-β+β = 1) (cutoff_contDiff ℓ) t P V u s)
  have hP := section_pair (β := β) (q := q) (ℓ := ℓ) (p := P τ)
    hr hD (m τ) (c := c) (θ := θ τ) h.pair
  refine ⟨hA.1, ?_, hm, ?_⟩
  · rw [hc]
    exact hP.1
  · rw [normFlux, hc, hf, hP.2, hA.2, movingRHS]
    change _ = ((D^q)⁻¹ * (r^2)⁻¹ * (r^β/ν)) * (_ - (α/2) *
      ∫ z, entropyPairIncr β q (fun x => scaleTest r (cutoff ℓ) (x-P τ)) (θ τ) c z)
    ring

/-- Change of variables for a signed integrable production rate. -/
theorem normalized_cum (hr : 0 < r) (hν : 0 < ν) (hab : a ≤ b) (β t J : ℝ)
    {F G : ℝ → ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Icc a b),
      G s = (J * (r^β/ν)) * F (stamp β ν r t s)) :
    Propagation.cum G a b =
      J * ∫ z in stamp β ν r t a..stamp β ν r t b, F z := by
  rw [Propagation.cum, integral_congr_ae h, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_stamp hr hν β t a b F]
  have hp : 0 < r^β := by positivity
  field_simp

/-- The canonical time set depends only on the actual physical section.
The normalization amplitude and the subtracted reference are absent. -/
def normalizedGood (β ν q B r t ℓ a b : ℝ) (θ : Scalar) (u : Vector) (P V : ℝ → X) : Set ℝ :=
  {s | s ∈ Icc a b ∧
    MovingEntropySlice β θ u q B (scaleTest r (cutoff ℓ)) P V (stamp β ν r t s)}

theorem MovingMinimum.normalized (h : MovingMinimum α β θ u q B (scaleTest r (cutoff ℓ)) P V
      (stamp β ν r t a) (stamp β ν r t b))
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hℓ : 0 < ℓ) (hq : 2 ≤ q)
    (hB : 0 ≤ B) (hθ : Measurable (Function.uncurry θ)) (hab : a ≤ b) (m : ℝ → ℝ) :
    NormalizedEntropy α β ν q e ℓ a b (physicalField β ν (1-β) r e t P m θ)
      (physicalVelocity β ν (1-β) r e t P V u) (normalizedGood β ν q B r t ℓ a b θ u P V) := by
  let G := normalizedGood β ν q B r t ℓ a b θ u P V
  let χ := scaleTest r (cutoff ℓ)
  let c := movingSelector θ q B χ P
  let J := entropyScale β ν q r e
  let F (z : ℝ) := movingRHS α β θ u q χ P V (c z) z
  let τ := stamp β ν r t
  let f := physicalField β ν (1-β) r e t P m θ
  let v := physicalVelocity β ν (1-β) r e t P V u
  have hτ : Monotone τ := (stamp_strictMono hr hν β t).monotone
  have hG : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ G := by
    obtain ⟨S,_,hs,hslice,_⟩ := h.good
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_stamp (R := fun u => u ∈ S) hr hν hs] with s hs' ht
    exact ⟨hs',hslice _ ht⟩
  have hd : ∀ᵐ s ∂volume.restrict (Icc a b),
      normFlux α β ν q e ℓ f v s = J * (r^β/ν) * F (τ s) := by
    filter_upwards [hG] with s hs
    exact (hs.2.normalized hr hν he hℓ hq hB hθ α m).2.2.2
  refine ⟨fun _ hs => hs.1, hG, ?_, ?_, ?_, ?_⟩
  · exact fun _ hs => (hs.2.normalized hr hν he hℓ hq hB hθ α m).1
  · exact fun _ hs => (hs.2.normalized hr hν he hℓ hq hB hθ α m).2.1
  · have hF : IntegrableOn F (Icc (τ a) (τ b)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hτ hab)).mp h.rhs
    exact ((integrable_stamp hr hν hab hF).integrable.const_mul (J * (r^β/ν))).congr (hd.mono fun _ h => h.symm)
  · intro x hx y hy hxy
    have hp : τ x ∈ Icc (τ a) (τ b) := ⟨hτ hx.1.1, hτ hx.1.2⟩
    have hq' : τ y ∈ Icc (τ a) (τ b) := ⟨hτ hy.1.1, hτ hy.1.2⟩
    have hi := h.increment hp hq' (hτ hxy) hx.2.bilateral.1 hy.2.bilateral.2
    have hu := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1.1 hy.1.2) hd
    rw [normalized_cum hr hν hxy β t J (F := F) hu,
      (hy.2.normalized hr hν he hℓ hq hB hθ α m).2.2.1,
      (hx.2.normalized hr hν he hℓ hq hB hθ α m).2.2.1, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hi (entropyScale_pos hr hν he β q).le

/-- A path-independent set of admissible endpoints. It depends on the
physical scalar and clock, and works simultaneously for all spatial tests. -/
def normalizedEndpoint (β ν B r t a b : ℝ) (θ : Scalar) : Set ℝ :=
  {s | s ∈ Icc a b ∧ (∀ᵐ x, |θ (stamp β ν r t s) x| ≤ B) ∧
    EntropyTime.LocalPoint θ (stamp β ν r t s)}

theorem ae_normalizedEndpoint (hr : 0 < r) (hν : 0 < ν) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ))
    (hb : ∀ᵐ z ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)),
      ∀ᵐ x, |θ z x| ≤ B) :
    ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ normalizedEndpoint β ν B r t a b θ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_stamp (R := fun z => ∀ᵐ x, |θ z x| ≤ B) hr hν hb,
    ae_stamp (R := EntropyTime.LocalPoint θ) hr hν
      (EntropyTime.ae_localPoint hθ hB hb)] with s hs ht hl
  exact ⟨hs,ht,hl⟩

theorem scaleTest_cutoff (r ℓ : ℝ) : scaleTest r (cutoff ℓ) = cutoff (r*ℓ) := by
  funext x
  rw [scaleTest, cutoff, cutoff, smul_smul, mul_inv_rev]

theorem physicalField_entropy (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hℓ : 0 < ℓ) (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ))
    (hb : ∀ᵐ z, |θ (stamp β ν r t s) z| ≤ B) (P : ℝ → X) (m : ℝ → ℝ) :
    let τ := stamp β ν r t s
    let χ := scaleTest r (cutoff ℓ)
    let c := movingSelector θ q B χ P τ
    entropy q cutoff (physicalField β ν (1-β) r e t P m θ s) ℓ =
      entropyScale β ν q r e * movingMass θ q χ P c τ := by
  intro τ χ c
  have hχ : EntropyCutoff χ cutoffC (r*ℓ) 0 := by
    rw [show χ = _ from scaleTest_cutoff r ℓ]
    exact entropyCutoff_cutoff (mul_pos hr hℓ)
  have hm := (sq_pos_of_pos (mul_pos hr hℓ)).trans_le (hχ.mass (mul_pos hr hℓ))
  have hc := (movingSelector_optimal hq hB hθ.of_uncurry_left hb hχ.integrable
    hχ.nonneg hm P).1
  exact section_entropy (p := P τ) hr (by positivity : 0 < ν * r^(1-β) * e)
    hℓ hq hB (m τ) hθ.of_uncurry_left hb hc

/-- Entropy increments at all common scalar endpoints. The spatial and
velocity representatives only need to realize the flux almost everywhere. -/
theorem MovingMinimum.normalized_on
    (h : MovingMinimum α β θ u q B (scaleTest r (cutoff ℓ)) P V
      (stamp β ν r t a) (stamp β ν r t b))
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hℓ : 0 < ℓ) (hq : 2 ≤ q)
    (hB : 0 ≤ B) (hθ : Measurable (Function.uncurry θ)) (hab : a ≤ b)
    (hP : ContinuousOn P (Icc (stamp β ν r t a) (stamp β ν r t b))) (m : ℝ → ℝ) :
    NormalizedEntropyOn α β ν q e ℓ a b (physicalField β ν (1-β) r e t P m θ)
      (physicalVelocity β ν (1-β) r e t P V u) (normalizedEndpoint β ν B r t a b θ) := by
  let χ := scaleTest r (cutoff ℓ)
  let c := movingSelector θ q B χ P
  let J := entropyScale β ν q r e
  let F (z : ℝ) := movingRHS α β θ u q χ P V (c z) z
  let τ := stamp β ν r t
  let f := physicalField β ν (1-β) r e t P m θ
  let v := physicalVelocity β ν (1-β) r e t P V u
  have hτ : Monotone τ := (stamp_strictMono hr hν β t).monotone
  have hgood := h.normalized hr hν he hℓ hq hB hθ hab m
  have hb : ∀ᵐ w ∂volume.restrict (Icc (τ a) (τ b)), ∀ᵐ x, |θ w x| ≤ B := by
    obtain ⟨S,_,hs,hslice,_⟩ := h.good
    exact hs.mono fun w hw => (hslice w hw).bounded
  have hd : ∀ᵐ s ∂volume.restrict (Icc a b),
      normFlux α β ν q e ℓ f v s = J * (r^β/ν) * F (τ s) := by
    filter_upwards [hgood.full] with s hs
    exact (hs.2.normalized hr hν he hℓ hq hB hθ α m).2.2.2
  refine ⟨fun _ hs => hs.1,ae_normalizedEndpoint hr hν hB hθ hb,
    hgood.onSet.adv,hgood.onSet.pair,hgood.int,?_⟩
  intro x hx y hy hxy
  have hp : τ x ∈ Icc (τ a) (τ b) := ⟨hτ hx.1.1, hτ hx.1.2⟩
  have hq' : τ y ∈ Icc (τ a) (τ b) := ⟨hτ hy.1.1, hτ hy.1.2⟩
  have hm : 0 < ∫ x, χ x := by
    rw [show χ = _ from scaleTest_cutoff r ℓ]
    exact (sq_pos_of_pos (mul_pos hr hℓ)).trans_le
      ((entropyCutoff_cutoff (mul_pos hr hℓ)).mass (mul_pos hr hℓ))
  have hi := h.increment_local hq hB hθ hP (scaleTest_contDiff r (cutoff_contDiff ℓ))
    (scaleTest_compact hr (cutoff_compact hℓ)) (fun _ => cutoff_nonneg _ _) hm
    hp hq' (hτ hxy) hx.2.1 hy.2.1 hx.2.2 hy.2.2
  have hu := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1.1 hy.1.2) hd
  rw [normalized_cum hr hν hxy β t J (F := F) hu,
    physicalField_entropy hr hν he hℓ hq hB hθ hy.2.1 P m,
    physicalField_entropy hr hν he hℓ hq hB hθ hx.2.1 P m, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hi (entropyScale_pos hr hν he β q).le

/-- Dissipative contribution to the normalized flux. No uniform bound on
the normalized scalar appears in the coefficients. -/
theorem normFlux_add_pair_le {f : Scalar} {v : Vector}
    (hα : 0 ≤ α) (hν : 0 < ν) (hβ : 0 < β) (hβ' : β < 1)
    (hq : 2 ≤ q) (hℓ : 0 < ℓ) (hf : Measurable (f s)) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volume, |f s x| ≤ B)
    (hp : Integrable (entropyPairIncr β q (cutoff ℓ) (f s)
      (Iteration.center q cutoff (f s) ℓ))) :
    let c := Iteration.center q cutoff (f s) ℓ
    normFlux α β ν q e ℓ f v s + α / (2*ν) * entropyGain q * pair β q (f s) 0 ℓ ≤
      e * (∫ x, normAdv q ℓ (f s) (v s) x) + α / (2*ν) *
        (entropyInteriorC β q cutoffC * ℓ ^ (-β) * mass q (f s) 0 (4*ℓ) c +
         entropyExteriorC β q * ℓ * mass (q-1) (f s) 0 (2*ℓ) c * entropyTail β (f s) c 0 ℓ) := by
  have h := (entropyPair_lower_cutoff hβ hβ' hq hℓ hf hB hb hp).2
  dsimp only [normFlux]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ α / (2*ν))]

/-- An integrable upper bound for the three error terms gives both the
integrability of the positive power dissipation and its increment estimate.
The essential bounds on individual time sections can depend on time. -/
theorem NormalizedEntropyOn.dissipation {f : Scalar} {v : Vector} {G : Set ℝ}
    (h : NormalizedEntropyOn α β ν q e ℓ a b f v G)
    (hα : 0 < α) (hν : 0 < ν) (hβ : 0 < β) (hβ' : β < 1)
    (hq : 2 ≤ q) (hℓ : 0 < ℓ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ᵐ s ∂volume.restrict (Icc a b), ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x, |f s x| ≤ B)
    {H : ℝ → ℝ} (hH : IntegrableOn H (Icc a b))
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b),
      let c := Iteration.center q cutoff (f s) ℓ
      e * (∫ x, normAdv q ℓ (f s) (v s) x) + α / (2*ν) *
        (entropyInteriorC β q cutoffC * ℓ ^ (-β) * mass q (f s) 0 (4*ℓ) c +
         entropyExteriorC β q * ℓ * mass (q-1) (f s) 0 (2*ℓ) c * entropyTail β (f s) c 0 ℓ)
        ≤ H s) :
    (∀ᵐ s ∂volume.restrict (Icc a b), finitePair β q (f s) 0 ℓ) ∧
    IntegrableOn (fun s => Iteration.pair β q (f s) 0 ℓ) (Icc a b) ∧
    ∀ x ∈ G, ∀ y ∈ G, x ≤ y →
      entropy q cutoff (f y) ℓ +
        α / (2*ν) * entropyGain q * Propagation.cum (fun s => Iteration.pair β q (f s) 0 ℓ) x y ≤
      entropy q cutoff (f x) ℓ + Propagation.cum H x y := by
  let P := fun s => Iteration.pair β q (f s) 0 ℓ
  let c := α / (2*ν) * entropyGain q
  let F := normFlux α β ν q e ℓ f v
  have hc : 0 < c := mul_pos (by positivity) (entropyGain_pos hq)
  have hi : ∀ᵐ s ∂volume.restrict (Icc a b),
      finitePair β q (f s) 0 ℓ ∧ F s + c * P s ≤ H s := by
    filter_upwards [h.pair,hb,hd] with s hp hs hdom
    obtain ⟨B,hB,hbs⟩ := hs
    exact ⟨(entropyPair_lower_cutoff hβ hβ' hq hℓ hf.of_uncurry_left hB hbs hp).1,
      (normFlux_add_pair_le hα.le hν hβ hβ' hq hℓ hf.of_uncurry_left hB hbs hp).trans hdom⟩
  have hP : IntegrableOn P (Icc a b) := by
    have hPm : Measurable P := measurable_pair hf measurable_const β q ℓ
    refine ((hH.integrable.sub h.int.integrable).div_const c).mono'
      hPm.aestronglyMeasurable ?_
    filter_upwards [hi] with s hs
    change ‖P s‖ ≤ (H s - F s)/c
    rw [Real.norm_of_nonneg (show 0 ≤ P s from pair_nonneg ..), le_div_iff₀ hc]
    linarith only [hs.2]
  refine ⟨hi.mono (fun _ hs => hs.1),hP,?_⟩
  intro x hx y hy hxy
  have hs := Icc_subset_Icc (h.sub hx).1 (h.sub hy).2
  have hFi := (h.int.mono_set hs).integrable
  have hPi := (hP.mono_set hs).integrable.const_mul c
  have hle := integral_mono_ae (hFi.add hPi) (hH.mono_set hs).integrable
    (ae_restrict_of_ae_restrict_of_subset hs (hi.mono fun _ h => h.2))
  simp only [Pi.add_apply, integral_add hFi hPi, integral_const_mul] at hle
  have hx' := h.incr x hx y hy hxy
  unfold Propagation.cum at hx' ⊢
  unfold P c at hle
  linarith only [hx',hle]

end PartialSQG
