/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CoarseTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint covers of the singular set

The scale loss from the coarse speed is retained explicitly. The same
moving-window estimate controls the times with large spatial sections.
The outer volumes in the slice statement allow nonmeasurable sections.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {β α ν a b R ρ : ℝ} {θ : Scalar} {u : Vector} {d : ℝ → X}
  {I : Set ℝ} {S F : Set Z}

/-- For a bounded set every positive-radius covering number in this limit
is finite. The logarithmic exponent is zero at the lower endpoint. -/
def logCoverBound (β : ℝ) (S : Set Z) : Prop :=
  Tendsto (fun r : ℝ => ((coveringNumber r.toNNReal S).toNat : ℝ) * r ^ (5-3*β) /
    Real.log (Real.exp 1 / r) ^ (3*β-2)) (𝓝[>] 0) (𝓝 0)

/-- The same criterion also tracks exceptional times at each slice exponent. -/
def exceptionalSliceBound (β : ℝ) (S : Set Z) : Prop :=
  ∀ s : ℝ, s < 4-2*β → ∀ᵐ t ∂Measure.hausdorffMeasure ((4-2*β-s)/β),
    Tendsto (fun r => volume (thickening r (trace S t)) / ENNReal.ofReal (r ^ (2-s)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)

theorem logBound_of_coarse (hb : 2/3 ≤ β) (hu : β < 1) (hν : 0 < ν)
    (hθ : Measurable (Function.uncurry θ)) (hd : Measurable d)
    (hs : boundedSlab I β θ d) (hg : graph I θ u d)
    (hab : a < b) (hI : Icc a b ⊆ I) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hmargin : thickening ρ S ⊆ Icc a b ×ˢ ball (0:X) R)
    (hS : S ⊆ singular I β θ) (hbd : Bornology.IsBounded S)
    (ht : coarseTubeEstimate S θ d β ν) :
    logCoverBound β S ∧ exceptionalSliceBound β S := by
  have hβ : 0 < β := by linarith only [hb]
  let J := Icc a b
  let U := ball (0:X) (R+2)
  obtain ⟨M,_,hm,he⟩ := hs a b hab hI
  have hme : ∀ᵐ t ∂volume.restrict J, ∀ᵐ y ∂volume, |θ t y| ≤ M := hm.mono fun _ h => h.2
  have hE := dissipation_finite_of_euclidean β θ J U hβ hθ (he (R+2) (by positivity))
  obtain ⟨A,hA,hB⟩ := coarse_euler_log hθ hd hs hg hab hI hR
  obtain ⟨ξ,η,δ,c,hξ,hη,hδ,hc,hcν,htube⟩ := ht A hA
  have hw := coarse_window_of_slab hβ hν hξ hη hab hρ hmargin hB
  let Bad r := eulerBadAnchors S (coarse θ d r) β ν c r (A * Real.log (Real.exp 1 / r))
  have hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, ∀ T ⊆ Prod.mk t ⁻¹' Bad r,
      failedWindow β ν ξ η δ 1 θ J U r t T := by
    filter_upwards [self_mem_nhdsWithin,hw,htube] with r hr hw' ht'
    exact failedWindow_of_euler hS hν hr hw'.1 ht'
  have hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ S, ∀ w ∈ ball z r, w ∉ Bad r →
      avoidsInTubeApprox (coarse θ d) β c r 0 w z := by
    filter_upwards [self_mem_nhdsWithin,hw] with r hr hw'
    exact avoidance_of_euler hν hr hcν hw'.1
  constructor
  · obtain ⟨k,hk,hnear⟩ := speed_log_anchors_approx hu.le hA le_rfl hc
      (hw.mono fun _ h => h.2) hgood
    have hcst : 0 < 1 * 16 * (16 * 256 / δ ^ 2) * ν := by positivity
    have hwin := failedWindow_bound (U := U) hb hu hν hξ hη hδ one_pos hθ hme
    have ht' := sliceCutoff_tendsto hβ hξ hη
    have hcount := anchor_dissipation_count β θ J U hν hcst ht' hθ hE
      (fun r => interior (Bad r)) (by
        filter_upwards [hf,hwin] with r hf' hwin'
        exact ⟨isOpen_interior.measurableSet,fun t =>
          hwin' t _ (hf' t _ (preimage_mono interior_subset))⟩)
    unfold logCoverBound
    rw [show 3*β-2 = 3-(5-3*β) by ring]
    exact coveringNumber_log_content hbd hk hcount.1 hcount.2
      (hnear.mono fun _ h => interior_maximal h isOpen_thickening)
  · exact (sections_of_failedWindows (fun t => Prod.mk t ⁻¹' S) hb hu hν hξ hη hδ
      one_pos (lt_min one_pos hc) hθ hme hE (by
        filter_upwards [hf,hgood,self_mem_nhdsWithin] with r hf' hg' hr
        exact fun t => hf' t _ (section_subset_of_avoidance hc hr hg' t))).2


theorem logBound_of_suitable (hb : 2/3 ≤ β) (hu : β < 1) (hα : 0 < α)
    (ho : IsOpen I) (hi : OrdConnected I) (hs : suitableLift I β α θ u)
    (hc : IsCompact F) (hsub : F ⊆ I ×ˢ univ) :
    logCoverBound β (singular I β θ ∩ F) ∧ exceptionalSliceBound β (singular I β θ ∩ F) := by
  rcases eq_empty_or_nonempty F with rfl | hn
  · rw [inter_empty]
    constructor
    · simpa only [logCoverBound,coveringNumber_empty,ENat.toNat_zero,Nat.cast_zero,zero_mul,
        zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0))
    · intro s _
      filter_upwards with t
      have h : trace ∅ t = ∅ := by ext; simp [trace]
      simpa only [h,thickening_empty,measure_empty,ENNReal.zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ≥0∞)) (𝓝[>] 0) (𝓝 0))
  obtain ⟨a,b,R,ρ,hab,hI,hR,hρ,hmargin⟩ := euler_compact_margin ho hi hc hn hsub
  obtain ⟨d,hd,hslab,hg⟩ := hs.2.2.1
  exact logBound_of_coarse hb hu one_pos hs.1 hd hslab hg hab hI hR.le hρ
    ((thickening_subset_of_subset ρ inter_subset_right).trans hmargin)
    inter_subset_left (hc.isBounded.subset inter_subset_right)
    (coarseTube_of_suitable hb hu hα one_pos ho hi hs hd hslab hg hc hsub inter_subset_right)

/-- The endpoint bound for all positive radii tending to zero. The
counting convention on infinite covering numbers is immaterial. -/
theorem singular_coveringNumber_log (hb : 2/3 ≤ β) (hu : β < 1) (hα : 0 < α)
    (ho : IsOpen I) (hi : OrdConnected I) (hs : suitableLift I β α θ u)
    (hc : IsCompact F) (hsub : F ⊆ I ×ˢ univ) :
    let K := singular I β θ ∩ F
    (∀ r : ℝ, 0 < r → coveringNumber r.toNNReal K ≠ ⊤) ∧
    Tendsto (fun r : ℝ => ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ (5-3*β) /
      Real.log (Real.exp 1 / r) ^ (3*β-2)) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun _ hr => (coveringNumber_volume (hc.isBounded.subset inter_subset_right) hr).1,
    (logBound_of_suitable hb hu hα ho hi hs hc hsub).1⟩

/-- One Hausdorff-null exceptional set of times suffices simultaneously
for all compact spatial regions at a fixed slice exponent. -/
theorem singular_exceptional_times {s : ℝ} (hb : 2/3 ≤ β) (hu : β < 1) (hα : 0 < α)
    (ho : IsOpen I) (hi : OrdConnected I) (hs : suitableLift I β α θ u)
    (hexp : s < 4-2*β) :
    Measure.hausdorffMeasure ((4-2*β-s)/β)
      {t ∈ I | ∃ K : Set X, IsCompact K ∧ ¬ zeroContentX (trace (singular I β θ) t ∩ K) s} = 0 := by
  obtain ⟨C,hc,hsub,hex⟩ := exists_spaceTime_exhaustion ho
  have h := ae_all_iff.mpr fun n => (logBound_of_suitable hb hu hα ho hi hs
    (hc n) (hsub n)).2 s hexp
  refine measure_mono_null ?_ (ae_iff.mp h)
  rintro t ⟨ht,K,hK,hbad⟩ hgood
  obtain ⟨n,hn⟩ := (hex t ht K hK).exists
  exact hbad (zeroContentX.mono (zero_content_of_ratio (hgood n)) fun _ hx => ⟨hx.1,hn ⟨rfl,hx.2⟩⟩)

end PartialSQG
