/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.SymmetricTest
public import PartialSQG.IncrementBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Geometric regularity from symmetric charts

For every compact physical slab the admissible iteration parameters are
chosen before the smallness of the earlier-slice test. The chart clock is
independent of the coefficient in the weak formulation.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Interval

variable {a b R ρ β α q σ ν ξ b₁ γ : ℝ} {I : Set ℝ} {S : Set Z}
  {θ : Scalar} {u : Vector} {d : ℝ → X}

/-- The backward propagation and relative velocity estimates are discharged
here for the actual solution and the actual smooth tail of its Riesz kernel. -/
theorem coarseTube_of_charts (hb : 2/3 ≤ β) (hu : β < 1)
    (hα : 0 < α) (hν : 0 < ν) (hq : q = 4/(2-β))
    (hg : 1-β < γ) (hgσ : γ < σ) (hσ : σ < 1) (hξ : 0 < ξ) (hb₁ : 0 < b₁)
    (ho : IsOpen I) (hs : suitableLift I β α θ u)
    (hd : Measurable d) (hslab : boundedSlab I β θ d) (hgraph : graph I θ u d)
    (hab : a < b) (hI : Icc a b ⊆ I) (hρ : 0 < ρ)
    (hmargin : thickening ρ S ⊆ Icc a b ×ˢ ball (0:X) R)
    (hsym : ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, symmetricTest β ν q σ ξ b₁ δ r e θ d a b R) :
    coarseTubeEstimate S θ d β ν := by
  have hβ : 0 < β := by linarith only [hb]
  have hq₃ := chart_exponent_ge_three hb hu hq
  have hq₀ : 0 < q := by linarith only [hq₃]
  have hq₁ : 1 ≤ q := by linarith only [hq₃]
  have hq₂ : 2 < q := by linarith only [hq₃]
  have hc := entropyCoeff_pos hα hν hq₂
  have hC := physicalCost_ge_one α β ν q σ
  have hσ₀ : 0 ≤ σ := by linarith only [hu,hg,hgσ]
  obtain ⟨μ,ε,e₀,had⟩ := choose_admissible (V := fun μ => coarseGrowthC 1 μ σ)
    (physicalCost α β ν q σ) (entropyCoeff α ν q) hβ hq₀ hgσ hσ
    (fun _ hμ _ => (coarseGrowthC_pos le_rfl hμ hσ).le)
  have hμ := had.1
  have hμ' : μ ≤ 1 := by linarith only [had.2.1]
  have he₀ := had.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e,he,he',hsmall⟩ := seed_amplitude hq₀ he₀ (1-β) σ μ
  obtain ⟨δ,hδ,hdelt⟩ := hsym e he
  obtain ⟨N,_,hn⟩ := finite_energy_slices hs.1 hslab hab hI
  have hp := pathsThrough_slab hβ hν hs.1 hd hslab hgraph hab hI
  have hm : Tendsto (fun r : ℝ => μ*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul μ)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hμ hr
  intro A _
  refine ⟨ξ,b₁,δ,tubeFactor ν,hξ,hb₁,hδ,tubeFactor_pos hν,tubeFactor_le hν,?_⟩
  filter_upwards [self_mem_nhdsWithin,hdelt,hm.eventually hp,
    tube_margins hβ hν A hρ hmargin (coarse θ d)] with r hr ht hpaths hfit
  refine criterion_of_symmetric hs.1 hβ hu hr hν hg (hgσ.trans hσ) hq hq₂.le hσ₀ hσ.le
    hC hc (coarseGrowthC_pos le_rfl hμ hσ).le had he he' hsmall
    (hn.mono fun _ h => h.1) hfit ?_ ?_ ht
  · intro t hsub P m hfield
    exact hfield.physicalCoarse_bound hs.1 hslab hr hν he hq₁ hσ zero_le_one
      hμ hμ' (hsub.trans hI)
  · intro t hsub x
    exact ⟨hpaths t hsub x _ _,
      incrementsThrough_physical ho hs hslab hgraph hα hν hb hu hq hσ had (hsub.trans hI),
      driftThrough_coarse hs.1 hslab hβ hν hq₁ hσ hμ hμ' (hsub.trans hI)⟩


end PartialSQG.Iteration

namespace PartialSQG
open MeasureTheory Metric Set Filter Iteration
open scoped ENNReal Topology

/-- Every compact subset of the physical time domain has the one-slice
regularity criterion. The chart clock may be any positive real number. -/
theorem coarseTube_of_suitable {β α ν : ℝ} {I : Set ℝ} {F S : Set Z}
    {θ : Scalar} {u : Vector} {d : ℝ → X}
    (hb : 2/3 ≤ β) (hu : β < 1) (hα : 0 < α) (hν : 0 < ν)
    (ho : IsOpen I) (hi : OrdConnected I) (hs : suitableLift I β α θ u)
    (hd : Measurable d) (hslab : boundedSlab I β θ d) (hg : graph I θ u d)
    (hc : IsCompact F) (hsub : F ⊆ I ×ˢ univ) (hSF : S ⊆ F) :
    coarseTubeEstimate S θ d β ν := by
  rcases eq_empty_or_nonempty F with he | hn
  · intro A _
    refine ⟨1,1,1,tubeFactor ν,one_pos,one_pos,one_pos,tubeFactor_pos hν,
      tubeFactor_le hν,Eventually.of_forall fun _ _ => ?_⟩
    exact Eventually.of_forall fun _ _ _ _ _ _ hz => False.elim (he ▸ hSF hz : _ ∈ (∅ : Set Z))
  obtain ⟨a,b,R,ρ,hab,hI,_,hρ,hmargin⟩ := euler_compact_margin ho hi hc hn hsub
  let q := 4/(2-β)
  let b₁ := 1/(2*q)
  have hβ : 0 < β := by linarith only [hb]
  have hq : 3 ≤ q := chart_exponent_ge_three hb hu rfl
  have hq₀ : 0 < q := by linarith only [hq]
  have hq₁ : q ≤ 4 := by
    unfold q
    rw [div_le_iff₀ (by linarith only [hu] : 0 < 2-β)]
    linarith only [hu]
  have hb₁ : 0 < b₁ := by unfold b₁; positivity
  have he : b₁ * q = 1/2 := by unfold b₁; field_simp
  have hbq : b₁ * q < 2 := by linarith only [he]
  have hgrowth : (1+b₁)*q ≤ 2 + (3/4)*q := by linarith only [hq₁,he]
  refine coarseTube_of_charts (q := q) (γ := 1/2) (σ := 3/4) hb hu hα hν rfl
    (by linarith only [hb]) (by norm_num) (by norm_num) (half_pos hβ) hb₁
    ho hs hd hslab hg hab hI hρ ((thickening_subset_of_subset ρ hSF).trans hmargin) ?_
  exact fun _ he' => symmetricTest_of_suitable hα hν hb hu rfl hb₁ hbq hgrowth
    ho hs hslab hg hab hI R he'

/-- Euclidean space-time bounds and simultaneous spatial slice estimates
for suitable lifts of dissipative SQG. -/
theorem lift_theorem : liftTheorem := by
  apply liftTheorem_of_tubes
  intro β α hb hu hα I ho hi θ u hs d hd hslab hg
  refine ⟨1,one_pos,?_⟩
  exact fun _ hc hsub => coarseTube_of_suitable hb hu hα one_pos ho hi hs hd hslab hg
    hc hsub inter_subset_right

theorem dimensionalConclusion_of_suitable {β α : ℝ} {I : Set ℝ} {θ : Scalar} {u : Vector}
    (hb : 2/3 ≤ β) (hu : β < 1) (hα : 0 < α)
    (ho : IsOpen I) (hi : OrdConnected I) (hs : suitableLift I β α θ u) :
    dimensionalConclusion I β θ :=
  lift_theorem β α hb hu hα I ho hi θ u hs

end PartialSQG
