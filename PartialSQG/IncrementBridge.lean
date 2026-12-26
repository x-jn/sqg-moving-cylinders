/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.PhysicalIncrement
public import PartialSQG.RawIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform raw increments from a suitable physical solution

The constant of the normalized drift comparison depends on the fixed
unit chart. It does not use the ratio chosen for the next scale. Thus
the same two costs apply to every center, path, radius and amplitude in
the iteration.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter MeasureTheory

variable {I : Set ℝ} {α β ν q γ σ M μ ε e₀ r₀ t : ℝ}
    {θ : Scalar} {u : Vector} {d : ℝ → X} {x : X}

def physicalCost (α β ν q σ : ℝ) : ℝ :=
  rawCost α β ν q σ (coarseGrowthC 33 1 σ + 1)

theorem physicalCost_ge_one (α β ν q σ : ℝ) : 1 ≤ physicalCost α β ν q σ :=
  rawCost_ge_one _ _ _ _ _ _

/-- The uniform raw-increment requirement of the physical descent. -/
theorem incrementsThrough_physical
    (hI : IsOpen I) (hs : suitableLift I β α θ u)
    (hslab : boundedSlab I β θ d) (hg : graph I θ u d)
    (hα : 0 < α) (hν : 0 < ν) (hb : 2/3 ≤ β) (hu : β < 1)
    (hq : q = 4/(2-β)) (hσ : σ < 1)
    (had : admissible β q γ σ (physicalCost α β ν q σ) (entropyCoeff α ν q) M μ ε e₀)
    (hsub : past β ν r₀ t ⊆ I) :
    incrementsThrough β ν (1-β) q σ t r₀ e₀
      (physicalCost α β ν q σ) (entropyCoeff α ν q) μ ε θ (coarse θ d) x := by
  intro r hr hr' e he he' P m hP _ hf
  obtain ⟨hμ,hμ',-,hwin,-,-,hε,hε',hsm,-,htol⟩ := had
  have hsmall := (htol e he he').2.2.1
  have hr₀ := hr.trans_le hr'
  have hsub' := (past_subset hν hr₀ (div_pos hr hr₀) ((div_le_one hr₀).mpr hr')
    (by linarith only [hb] : 0 < β) t).trans hsub
  rw [div_mul_cancel₀ r hr₀.ne'] at hsub'
  obtain ⟨V,hw,hV,hall⟩ := hf.physical_laws hI hs hslab hg hν hr he hb hu hq hσ hsub' hP
  have hgC : 0 ≤ coarseGrowthC 33 1 σ + 1 :=
    add_nonneg (coarseGrowthC_pos (by norm_num) one_pos hσ).le zero_le_one
  have hμp : 0 < μ^β := Real.rpow_pos_of_pos hμ β
  obtain ⟨G,hG⟩ := hall (-3*μ^β) (μ^β*0)
    (by linarith only [hwin]) (by linarith only [hμp]) (by simp)
  refine hf.raw_increment hw hα hν hb hu hq hσ hgC hV ?_ he hμ hμ' hwin hε hε' hsm hsmall
  intro ℓ hℓ
  exact ⟨G,hG ℓ (hμ.trans_le (radii_ge hμ hℓ))⟩

end PartialSQG.Iteration
