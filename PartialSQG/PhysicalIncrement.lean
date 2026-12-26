/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.NormalizedVelocity
public import PartialSQG.NormalizedWeak
public import PartialSQG.NormalizedFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized laws in one physical chart

A single realization of the velocity of the Euler path is used for
the zero-mean equation, the entropy inequality and the drift error.
The entropy endpoints can be chosen simultaneously for all positive
cutoff radii on any closed subinterval of the chart.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter MeasureTheory
open scoped Interval

variable {I : Set ℝ} {α β ν q t r e a b : ℝ}
    {θ : Scalar} {u : Vector} {x : X} {B : ℝ → EulerDrift} {P V : ℝ → X}

theorem chart_exponent_ge_three (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) :
    3 ≤ q := by
  rw [hq, le_div_iff₀ (by linarith only [hu] : 0 < 2-β)]
  linarith only [hb]

/-- The same velocity represents the path on every subinterval. -/
theorem pathAt.chart_velocity (hP : pathAt B β ν (1-β) t r e x P)
    (hr : 0 < r) (hν : 0 < ν) :
    ∃ V : ℝ → X, IntegrableOn V (past β ν r t) ∧
      (∀ s ∈ past β ν r t, ∀ w ∈ past β ν r t, P w = P s + ∫ z in s..w, V z) ∧
      ∀ᵐ τ ∂volume.restrict (past β ν r t), ‖V τ - B r τ (P τ)‖ ≤ ν*r^(1-β)*e := by
  have ht := (stamp_past_lt hν hr β t).le
  obtain ⟨M,hM⟩ := hP.2.2
  obtain ⟨-,V,hV,hY,herr⟩ := hM.subinterval
    (a := stamp β ν r t (-1)) (b := t) (by rw [uIcc_comm])
  have heq : past β ν r t = uIcc (stamp β ν r t (-1)) t := (uIcc_of_le ht).symm
  refine ⟨V, (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hV, ?_, ?_⟩
  · rw [heq]
    intro s hs w hw
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hV.mono_set (uIcc_subset_uIcc_left hs)) (hV.mono_set (uIcc_subset_uIcc hs hw))
    rw [← hY s hs, ← hY w hw] at hsum
    have hdiff : P w - P s = ∫ z in s..w, V z := by
      rw [← sub_sub_sub_cancel_right (P w) (P s) (P (stamp β ν r t (-1))),
        ← hsum, add_sub_cancel_left]
    rw [← hdiff, add_sub_cancel]
  · rw [heq]
    exact herr.mono fun _ h => h.2

private theorem cutoff_integral_positive {L : ℝ} (hL : 0 < L) :
    0 < ∫ x, cutoff L x := by
  simpa only [mollifierMass, show 2 * L / 2 = L by ring, sub_zero] using
    mollifierMass_pos (show 0 < 2*L by positivity) (0:X)

/-- A common scalar bound gives common entropy endpoints, independent
of the radius used for the moving spatial cutoff. -/
theorem pathAt.chart_entropy (hP : pathAt B β ν (1-β) t r e x P)
    (hI : IsOpen I) (hs : suitableLift I β α θ u)
    (hsub : past β ν r t ⊆ I) (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hq : q = 4 / (2-β)) (h3 : 3 ≤ q)
    (hV : IntegrableOn V (past β ν r t))
    (hpath : ∀ s ∈ past β ν r t, ∀ w ∈ past β ν r t, P w = P s + ∫ z in s..w, V z)
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 0) (m : ℝ → ℝ) :
    ∃ G : Set ℝ, ∀ ℓ : ℝ, 0 < ℓ → NormalizedEntropyOn α β ν q e ℓ a b
      (physicalField β ν (1-β) r e t P m θ) (physicalVelocity β ν (1-β) r e t P V u) G := by
  let T := stamp β ν r t
  have hT : StrictMono T := stamp_strictMono hr hν β t
  have hT0 : T 0 = t := by simp [T, stamp]
  have hJ : Icc (T a) (T b) ⊆ past β ν r t :=
    Icc_subset_Icc (hT.monotone ha) ((hT.monotone hb).trans_eq hT0)
  have hint := hJ.trans hsub
  have hY : ∀ w ∈ Icc (T a) (T b), P w = P (T a) + ∫ z in (T a)..w, V z :=
    fun _ hw => hpath _ (hJ (left_mem_Icc.mpr (hT hab).le)) _ (hJ hw)
  have h2 : 2 ≤ q := by linarith only [h3]
  obtain ⟨d,-,hslab,-⟩ := hs.2.2.1
  obtain ⟨A,hA,hbound,-⟩ := hslab _ _ (hT hab) hint
  have hθ : ∀ᵐ s ∂volume.restrict (Icc (T a) (T b)), ∀ᵐ y, |θ s y| ≤ A :=
    hbound.mono (fun _ h => h.2)
  refine ⟨normalizedEndpoint β ν A r t a b θ, ?_⟩
  intro ℓ hℓ
  have hL := mul_pos hr hℓ
  have hmin : MovingMinimum α β θ u q A (scaleTest r (cutoff ℓ)) P V (T a) (T b) := by
    rw [hq, scaleTest_cutoff]
    exact moving_minimum_ac hI (hT hab) hint hs (h3.trans_eq hq)
      (zero_le_one.trans hA) hθ (cutoff_contDiff _) (cutoff_compact hL) (cutoff_nonneg _)
      (cutoff_integral_positive hL) hP.1 (hV.mono_set hJ) hY
  exact hmin.normalized_on hr hν he hℓ h2 (zero_le_one.trans hA) hs.1 hab.le
    ((hP.continuous_past hν hr).mono hJ) m

/-- The two normalized laws share the same drift and velocity field.
The scalar reference need have no time derivative. -/
theorem pathAt.normalized_laws (hP : pathAt B β ν (1-β) t r e x P)
    (hI : IsOpen I) (hs : suitableLift I β α θ u)
    (hsub : past β ν r t ⊆ I) (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) (m : ℝ → ℝ) :
    ∃ V : ℝ → X,
      (∀ᵐ τ ∂volume.restrict (past β ν r t), ‖V τ - B r τ (P τ)‖ ≤ ν*r^(1-β)*e) ∧
      ZeroMeanLaw (Ioo (-1) 0) (α/ν) β e
        (physicalField β ν (1-β) r e t P m θ) (physicalVelocity β ν (1-β) r e t P V u) ∧
      ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 0 → ∃ G : Set ℝ,
        ∀ ℓ : ℝ, 0 < ℓ → NormalizedEntropyOn α β ν q e ℓ a b
          (physicalField β ν (1-β) r e t P m θ)
          (physicalVelocity β ν (1-β) r e t P V u) G := by
  obtain ⟨V,hV,hpath,herr⟩ := hP.chart_velocity hr hν
  refine ⟨V,herr,?_,fun _ _ ha hab hb' =>
    hP.chart_entropy hI hs hsub hr hν he hq (chart_exponent_ge_three hb hu hq)
      hV hpath ha hab hb' m⟩
  have hz : stamp β ν r t 0 = t := by simp [stamp]
  refine zeroMeanLaw_physical hI hs hr hν he (by ring) (by norm_num) ?_ ?_ ?_ m
  · rw [hz]
    exact hsub
  · rw [hz]
    exact hV
  · rw [hz]
    exact hpath _ (left_mem_Icc.mpr (stamp_past_lt hν hr β t).le)

/-- The flux decomposition and both evolution laws in one chart.
The remainder bound is independent of the scalar reference, the path,
the scale and the time interval selected for the entropy inequality. -/
theorem chartSize.physical_laws {σ : ℝ} {d : ℝ → X} {m : ℝ → ℝ}
    (hf : chartSize β q σ 1 0 (physicalField β ν (1-β) r e t P m θ))
    (hI : IsOpen I) (hs : suitableLift I β α θ u)
    (hslab : boundedSlab I β θ d) (hg : graph I θ u d)
    (hν : 0 < ν) (hr : 0 < r) (he : 0 < e)
    (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) (hσ : σ < 1)
    (hsub : past β ν r t ⊆ I) (hP : pathAt (coarse θ d) β ν (1-β) t r e x P) :
    let f := physicalField β ν (1-β) r e t P m θ
    ∃ V : ℝ → X,
      let v := physicalVelocity β ν (1-β) r e t P V u
      ZeroMeanLaw (Ioo (-1) 0) (α/ν) β e f v ∧
      (∀ᵐ s ∂volume.restrict (Icc (-1) 0),
        (∫⁻ y in Metric.ball (0:X) 34, density β f (s,y)) < ⊤ ∧
        ∃ W : X → X, Measurable W ∧
          (∀ y ∈ Metric.ball (0:X) 33, ‖W y‖ ≤ coarseGrowthC 33 1 σ + 1) ∧
          ∀ᵐ y : X, v s y = W y + ∫ z, (f s z - f s y) • smoothNearK 1 (y-z)) ∧
      ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 0 → ∃ G : Set ℝ,
        ∀ ℓ : ℝ, 0 < ℓ → NormalizedEntropyOn α β ν q e ℓ a b f v G := by
  obtain ⟨V,herr,hw,hall⟩ := hP.normalized_laws hI hs hsub hr hν he hb hu hq m
  have hq1 : 1 ≤ q := by linarith only [chart_exponent_ge_three hb hu hq]
  have hz : stamp β ν r t 0 = t := by simp [stamp]
  refine ⟨V,hw,?_,hall⟩
  exact hf.physicalVelocity_bound hs.1 hslab hg hr hν he hq1 hσ le_rfl
    (by rw [hz]; exact hsub) (V := V) (by rw [hz]; exact herr)

end PartialSQG.Iteration
