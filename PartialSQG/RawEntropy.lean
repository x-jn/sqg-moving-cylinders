/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.RawTail

/-!
# Localized entropy and the spatial errors on small scales

The center is the minimizer for the unsmoothed field. We compare it with
the value of the mollification at the origin and use the same amplitude
for every part of the estimate at a given radius.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter MeasureTheory Metric

variable {β q σ μ ε U A D ℓ c B : ℝ} {f : X → ℝ}

def anchorCost (q A : ℝ) : ℝ := 2^q * (1 + 64*(5*A)^q)
def rawCenterCost (q A : ℝ) : ℝ := 2 * (anchorCost q A) ^ q⁻¹
def rawMassCost (q A : ℝ) : ℝ := 2^q * (anchorCost q A + 64*(rawCenterCost q A)^q)

def rawSpatialCost (β q σ A : ℝ) : ℝ :=
  entropyInteriorC β q cutoffC * rawMassCost q A +
  entropyExteriorC β q * (16+rawMassCost q A) * rawTailCost β σ A (rawCenterCost q A)

private theorem anchor_pos (q : ℝ) (ha : 0 ≤ A) : 0 < anchorCost q A := by
  unfold anchorCost
  positivity

private theorem amp_exists {E : ℝ} (hl : 0 < ℓ) (hq : 0 < q) (hE : 0 ≤ E) :
    ∃ U : ℝ, ℓ ≤ U ∧ ℓ^2 * U^q = ℓ^(q+2) + E := by
  let W := ℓ^q + E / ℓ^2
  have hw : 0 < W := by unfold W; positivity
  have hi := Real.rpow_inv_rpow hw.le hq.ne'
  refine ⟨W^q⁻¹, (Real.rpow_le_rpow_iff hl.le (by positivity) hq).mp ?_, ?_⟩
  · rw [hi]
    exact le_add_of_nonneg_right (by positivity)
  · rw [hi, Real.rpow_add hl, Real.rpow_two]
    unfold W
    field_simp

theorem raw_cutoffData (hl : 0 < ℓ) : cutoffData cutoff ℓ := by
  have hχ := entropyCutoff_cutoff hl
  exact ⟨hχ.measurable,hχ.integrableOn,Eventually.of_forall hχ.nonneg,hχ.inner,
    Eventually.of_forall hχ.le_one⟩

private theorem anchor_mass (hq : 0 < q) (hε : 0 < ε)
    (hμ : μ ≤ ℓ) (hl : 0 < ℓ) (hl' : ℓ ≤ 1)
    (hU : ℓ ≤ U) (hA : 0 ≤ A) (he : mollError q ε f ≤ ℓ^2*U^q)
    (hf : Measurable f) (hb : ∀ᵐ y ∂volume, |f y| ≤ B)
    (hg : ∀ y : X, ‖y‖ ≤ 8 → |mollify ε f y - mollify ε f 0| ≤ A * (‖y‖+μ)) :
    mass q f 0 (4*ℓ) (mollify ε f 0) ≤ anchorCost q A * (ℓ^2*U^q) := by
  have hu := hl.trans_le hU
  have hsub : ball (0:X) (4*ℓ) ⊆ ball 0 8 := ball_subset_ball (by linarith)
  have h₁ := localMoments_of_bounded hq hf hb 0 (4*ℓ) (mollify ε f 0)
  have h₂ := mollify_error_integrable hε hq hf hb 0 8
  have h₃ : IntegrableOn (fun _ => (5*A*U)^q) (ball (0:X) (4*ℓ)) :=
    integrableOn_const measure_ball_ne_top
  have hd := (setIntegral_mono_set h₂
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset).trans he
  have hloc : mass q f 0 (4*ℓ) (mollify ε f 0) ≤
      ∫ y in ball (0:X) (4*ℓ), (2:ℝ)^q * (|f y - mollify ε f y|^q + (5*A*U)^q) := by
    apply integral_mono_ae h₁ (((h₂.mono_set hsub).add h₃).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hm := (hg y (mem_ball_zero_iff.mp (hsub hy)).le).trans
      (show A*(‖y‖+μ) ≤ 5*A*U from by
        linarith only [mul_le_mul_of_nonneg_left
          (show ‖y‖+μ ≤ 5*U by linarith [mem_ball_zero_iff.mp hy]) hA])
    have htri := abs_sub_le (f y) (mollify ε f y) (mollify ε f 0)
    simp only [Pi.add_apply]
    rcases le_total |f y - mollify ε f y| (5*A*U) with h|h
    · apply (Real.rpow_le_rpow (abs_nonneg _) (by linarith : _ ≤ 2*(5*A*U)) hq.le).trans
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · apply (Real.rpow_le_rpow (abs_nonneg _)
        (by linarith : _ ≤ 2*|f y - mollify ε f y|) hq.le).trans
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [integral_const_mul, integral_add (h₂.mono_set hsub) h₃, setIntegral_const,
    smul_eq_mul, volume_ball _ (by positivity), Real.mul_rpow (by positivity : 0 ≤ 5*A) hu.le]
    at hloc
  refine hloc.trans ((mul_le_mul_of_nonneg_left (add_le_add hd le_rfl)
    (by positivity : (0:ℝ) ≤ 2^q)).trans_eq ?_)
  unfold anchorCost
  ring

private theorem center_control (hq : 2 ≤ q) (hl : 0 < ℓ)
    (hU : 0 < U) (hA : 0 ≤ A) (hf : Measurable f)
    (hB : 0 ≤ B) (hb : ∀ᵐ y ∂volume, |f y| ≤ B)
    (hm : mass q f 0 (4*ℓ) c ≤ anchorCost q A * (ℓ^2*U^q)) :
    |center q cutoff f ℓ - c| ≤ rawCenterCost q A * U ∧
      entropy q cutoff f ℓ ≤ anchorCost q A * (ℓ^2*U^q) := by
  have hq' : 0 < q := by linarith
  obtain ⟨_,hi,h₀,h₁,h₂⟩ := raw_cutoffData hl
  have hr := ae_restrict_of_ae (s := ball (0:X) (2*ℓ)) hb
  have hχ := shiftCutoff_mass hl hi h₀ h₁
  have hp := (sq_pos_of_pos hl).trans_le hχ
  have hloc := localMoments_of_bounded hq' hf hb
  have ht : shiftEnergy (volume.restrict (ball 0 (2*ℓ))) q (cutoff ℓ) f c ≤
      anchorCost q A * (ℓ^2*U^q) := by
    refine le_trans ?_ ((mass_mono hloc (ball_subset_ball (by linarith : 2*ℓ ≤ 4*ℓ))).trans hm)
    apply integral_mono_ae (integrable_shiftEnergy hq hi hf hr c) (hloc ..)
    filter_upwards [h₂] with y hy
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hy
  refine ⟨?_,(shiftEnergy_shiftMin_le hq hi h₀ hp hf hB hr c).trans ht⟩
  have ha := anchor_pos q hA
  have hh := (shiftMin_half_pow_bound hq hi h₀ hp hf hB hr c).trans ht
  unfold rawCenterCost
  rw [mul_assoc, mul_comm (2:ℝ), ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hq').mp
  rw [Real.mul_rpow (by positivity) hU.le, Real.rpow_inv_rpow ha.le hq'.ne']
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  unfold center
  exact (mul_le_mul_of_nonneg_right hχ (by positivity)).trans
    (hh.trans_eq (by ring))

private theorem raw_mass (hq : 0 < q) (hl : 0 < ℓ) (hU : 0 < U)
    (hA : 0 ≤ A) (hf : localMoments q f)
    (hm : mass q f 0 (4*ℓ) c ≤ anchorCost q A * (ℓ^2*U^q))
    (hc : |center q cutoff f ℓ - c| ≤ rawCenterCost q A * U) :
    mass q f 0 (4*ℓ) (center q cutoff f ℓ) ≤ rawMassCost q A * (ℓ^2*U^q) := by
  have ha := anchor_pos q hA
  have hd : 0 ≤ rawCenterCost q A := by unfold rawCenterCost; positivity
  have h₁ := Real.rpow_le_rpow (abs_nonneg _) hc hq.le
  rw [Real.mul_rpow hd hU.le] at h₁
  refine (mass_shift hq hf 0 (by positivity : 0 ≤ 4*ℓ) _ c).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hm
      (mul_le_mul_of_nonneg_left h₁ (by positivity))) (by positivity)).trans_eq ?_)
  unfold rawMassCost
  ring

private theorem lower_mass (hq : 1 < q) (hl : 0 < ℓ) (hU : 0 < U)
    (hf : Measurable f) (hb : ∀ᵐ y ∂volume, |f y| ≤ B)
    (hm : mass q f 0 (4*ℓ) c ≤ D * (ℓ^2*U^q)) :
    U * mass (q-1) f 0 (2*ℓ) c ≤ (16+D) * (ℓ^2*U^q) := by
  have hi := localMoments_of_bounded (zero_lt_one.trans hq) hf hb
  have hj := localMoments_of_bounded (sub_pos.mpr hq) hf hb
  have hc : IntegrableOn (fun _ => U^q) (ball (0:X) (2*ℓ)) :=
    integrableOn_const measure_ball_ne_top
  have hp := (mass_mono hi (ball_subset_ball (by linarith : 2*ℓ ≤ 4*ℓ))).trans hm
  have hpoint (a : ℝ) (ha : 0 ≤ a) : U * a^(q-1) ≤ U^q + a^q := by
    rcases le_or_gt a U with hu|hu
    · apply le_add_of_le_of_nonneg _ (by positivity)
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha hu (sub_nonneg.mpr hq.le)) hU.le).trans_eq ?_
      rw [Real.rpow_sub_one hU.ne', mul_div_cancel₀ _ hU.ne']
    · apply le_add_of_nonneg_of_le (by positivity)
      refine (mul_le_mul_of_nonneg_right hu.le (by positivity)).trans_eq ?_
      rw [Real.rpow_sub_one (hU.trans hu).ne', mul_div_cancel₀ _ (hU.trans hu).ne']
  have ht := integral_mono ((hj 0 (2*ℓ) c).const_mul U) (hc.add (hi 0 (2*ℓ) c))
    (fun x => hpoint _ (abs_nonneg _))
  rw [integral_const_mul, integral_add' hc (hi 0 (2*ℓ) c),
    setIntegral_const, smul_eq_mul, volume_ball _ (by positivity)] at ht
  exact ht.trans ((add_le_add le_rfl hp).trans_eq (by ring))

/-- Simultaneous control of the entropy and the two spatial errors in
    the lower bound on the actual power pairing. -/
theorem raw_spatial (hβ : 0 < β) (hu : β < 1) (hq : 2 ≤ q) (hσ : σ < 1)
    (hε : 0 < ε) (hl : 0 < ℓ) (hl' : ℓ ≤ 1) (hμ : μ ≤ ℓ) (hA : 0 ≤ A)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ y ∂volume, |f y| ≤ B)
    (hx : ∀ R : ℝ, 1 ≤ R → mass q f 0 R 0 ≤ R^(2+σ*q))
    (h₀ : |mollify ε f 0| ≤ A)
    (hg : ∀ y : X, ‖y‖ ≤ 8 → |mollify ε f y - mollify ε f 0| ≤ A * (‖y‖+μ)) :
    let m := center q cutoff f ℓ
    entropy q cutoff f ℓ ≤ anchorCost q A * (ℓ^(q+2)+mollError q ε f) ∧
    entropyInteriorC β q cutoffC * ℓ^(-β) * mass q f 0 (4*ℓ) m +
      entropyExteriorC β q * ℓ * mass (q-1) f 0 (2*ℓ) m * entropyTail β f m 0 ℓ ≤
      rawSpatialCost β q σ A * (ℓ^(q+2-β) + ℓ^(-β)*mollError q ε f) := by
  intro m
  have hq' : 0 < q := by linarith
  obtain ⟨U,hU,hid⟩ := amp_exists hl hq' (mollError_nonneg q ε f)
  have hU' := hl.trans_le hU
  have he : mollError q ε f ≤ ℓ^2 * U^q := by
    rw [hid]
    exact le_add_of_nonneg_left (by positivity)
  have hm := anchor_mass hq' hε hμ hl hl' hU hA he hf hb hg
  obtain ⟨hc,hent⟩ := center_control hq hl hU' hA hf hB hb hm
  refine ⟨by rwa [← hid], ?_⟩
  have hm' := raw_mass hq' hl hU' hA (localMoments_of_bounded hq' hf hb) hm hc
  have hlo := lower_mass (by linarith : 1 < q) hl hU' hf hb hm'
  have ha := anchor_pos q hA
  have hd : 0 ≤ rawCenterCost q A := by unfold rawCenterCost; positivity
  have ht := raw_tail_bound hβ (one_le_two.trans hq) hσ hε hl hl' hμ hU
    hA hd hf hb hx h₀ hg hc he
  have ht₀ : 0 ≤ rawTailCost β σ A (rawCenterCost q A) := by
    have := kernelC_pos hβ
    have := cappedTailC_pos hσ
    unfold rawTailCost
    positivity
  have hi := entropyInteriorC_nonneg hu hq (zero_le_one.trans cutoffC_one)
  have hx' := entropyExteriorC_pos hβ hq
  have hid' : ℓ^(q+2-β) + ℓ^(-β)*mollError q ε f = ℓ^(-β) * (ℓ^2*U^q) := by
    rw [hid,sub_eq_add_neg,Real.rpow_add hl]
    ring
  rw [hid', rawSpatialCost]
  have hnear := mul_le_mul_of_nonneg_left hm'
    (show 0 ≤ entropyInteriorC β q cutoffC * ℓ^(-β) by positivity)
  have htail := mul_le_mul_of_nonneg_left ht
    (mul_nonneg hx'.le (mass_nonneg (q-1) f 0 (2*ℓ) m))
  have hlow := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ entropyExteriorC β q * rawTailCost β σ A (rawCenterCost q A) * ℓ^(-β)
      by positivity)
  unfold m at *
  linarith only [hnear,htail,hlow]

end PartialSQG.Iteration
