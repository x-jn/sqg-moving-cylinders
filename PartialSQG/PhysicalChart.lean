/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.NormalizedVelocity
public import PartialSQG.VelocityControl

/-!
# Unabsorbed estimates for the physical initial chart

The entropy inequality and the measurable decomposition of the
normalized velocity give the two finite scale inequalities. The drift
threshold is chosen independently of the chart radius and first time.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration

open Set Filter MeasureTheory Propagation

variable {α β ν q ξ b r η M a : ℝ}

theorem choose_drift_threshold (hα : 0 < α) (hν : 0 < ν) (hβ : 0 < β)
    (hq : 2 < q) (hbq : b*q < 2) :
    ∃ η > (0:ℝ), velocityCost q b * η ≤ driftThreshold α β ν q := by
  have hv := velocityCost_pos hq hbq
  exact ⟨_, div_pos (driftThreshold_pos hα hβ hν hq) hv, (mul_div_cancel₀ _ hv.ne').le⟩

theorem normalizedSteps_of_entropy {f : Scalar} {v : Vector} {G : Set ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hβ : 0 < β) (hβ' : β < 1)
    (hq : 2 < q) (hs : 2/q ≤ β) (hr : 0 < r) (hr1 : r ≤ 1)
    (hξ : ξ ≤ 1) (hb : 0 ≤ b) (hbq : b*q < 2)
    (hη : 0 < η) (hη' : velocityCost q b * η ≤ driftThreshold α β ν q)
    (hM : 0 ≤ M) (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hf : Measurable (Function.uncurry f))
    (hsl : ∀ᵐ s ∂volume.restrict (Icc a 1), Measurable (f s) ∧
      (∀ᵐ y : X, |f s y| ≤ M) ∧ Measurable (v s) ∧
      (∀ i : ℕ, finitePair β q (f s) 0 (dyadic i)) ∧
      ∃ z : X, ‖z‖ ≤ η ∧ ∀ᵐ y : X,
        v s y = (∫ x, relativeTailIntegrand 1 (f s) y x) + z + ∫ x, patchNear 1 (f s) y x)
    (hE : ∀ i, NormalizedEntropyOn α β ν q 1 (dyadic i) a 1 f v G) (ha : a ∈ G) :
    normalizedSteps β q r ξ b (entropyCoeff α ν q) (scalarCoeff α β ν q) (η^q)
      (pairCoeff β q * (velocityCost q b * η)) a f G := by
  intro N _ hd hp
  have hfm := hsl.mono fun _ hs => hs.2.1
  have hv := hsl.mono fun _ hs => hs.2.2.1
  have hsplit := hsl.mono fun _ hs => hs.2.2.2.2
  have hpk := entropyRatio_peak r ξ b hq hM hf hfm
  have hR := dyadic_drift_cap_ae hq hr hr1 hξ hb hbq hM hf hfm hη hsmall hsplit N
  have hE' : ∀ i ≤ N, NormalizedEntropyOn α β ν q 1 (dyadic i) a 1 f v G := fun i _ => hE i
  exact ⟨entropyRatio_hincr r ξ b hE',
    entropyRatio_hstep hα hν hβ hβ' hq hs hr hb hbq.le
      (mul_nonneg (velocityCost_pos hq hbq).le hη.le) (hη'.trans (min_le_left _ _))
      hM hf hfm hv hE' ha hpk hd hp hR⟩

end PartialSQG.Iteration
