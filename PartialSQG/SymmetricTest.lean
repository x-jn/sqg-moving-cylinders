/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Tube
public import PartialSQG.PhysicalChart
public import PartialSQG.PhysicalIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A common earlier time yields a symmetric initial chart

The earlier times are physical Lebesgue points of the bounded scalar
with values in local L¹. This set is fixed before any characteristic,
cutoff, or scale-dependent center is selected. The actual characteristic
has zero drift error.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open MeasureTheory Metric Set Filter Propagation
open scoped ENNReal Topology Interval

variable {a a₀ a₁ β α q σ ν b η r t s U M Q e Rmax δ : ℝ} {I : Set ℝ}
  {θ : Scalar} {u : Vector} {d P : ℝ → X}

theorem observation_stamp (hν : 0 < ν) (hr : 0 < r) (hs : s ∈ eulerObservation β ν r t) :
    ∃ a ∈ Icc (-2:ℝ) (-1), stamp β ν r t a = s := by
  have h : 0 < r^β/ν := by positivity
  have hl := hs.1
  rw [mul_div_assoc] at hl
  refine ⟨(s-t)/(r^β/ν),⟨(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_⟩,?_⟩
  · linarith only [hl]
  · linarith only [hs.2]
  · rw [stamp,mul_div_cancel₀ _ h.ne',add_sub_cancel]

theorem initial_time_subset (hν : 0 < ν) (hr : 0 < r) (β t : ℝ)
    (ha : a ∈ Icc (-2:ℝ) (-1)) :
    Icc (stamp β ν r t a) (stamp β ν r t 1) ⊆
    Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r) := by
  have h : 0 ≤ r^β/ν := by positivity
  apply Icc_subset_Icc _ ((symmetric_time_subset hν hr β t)
    (right_mem_Icc.mpr ((stamp_strictMono hr hν β t).monotone (by norm_num)))).2
  rw [eulerSpan,mul_div_assoc,stamp]
  linarith only [mul_le_mul_of_nonneg_left ha.1 h]


/-- The actual characteristic and the physical power entropy law provide
a single family of normalized entropy inequalities on all dyadic balls. -/
theorem initial_normalized_entropy (hν : 0 < ν) (hr : 0 < r)
    (ha : a ∈ Icc (-2:ℝ) (-1)) (hq : q = 4/(2-β)) (hq₃ : 3 ≤ q)
    (ho : IsOpen I) (hs : suitableLift I β α θ u)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t 1) ⊆ I)
    (hU : 0 ≤ U) (hbound : ∀ᵐ τ ∂volume.restrict
      (Icc (stamp β ν r t a) (stamp β ν r t 1)), ∀ᵐ y, |θ τ y| ≤ U)
    (hP : Measurable P) (hp : EulerTrajectory (coarse θ d r)
      (t-eulerSpan β ν r) (t+eulerSpan β ν r) 0 M P) :
    ∀ i : ℕ, NormalizedEntropyOn α β ν q 1 (dyadic i) a 1
      (physicalField β ν (1-β) r 1 t P (fun _ => 0) θ)
      (physicalVelocity β ν (1-β) r 1 t P (fun τ => coarse θ d r τ (P τ)) u)
      (normalizedEndpoint β ν U r t a 1 θ) := by
  let T := stamp β ν r t
  let V := fun τ => coarse θ d r τ (P τ)
  have ha' : a < 1 := by linarith only [ha.2]
  have hT : T a < T 1 := stamp_strictMono hr hν β t ha'
  have hspan : 0 < eulerSpan β ν r := by unfold eulerSpan; positivity
  have hpath := hp.subinterval (a := T a) (b := T 1)
    (by rw [uIcc_of_le hT.le,uIcc_of_le (by linarith only [hspan])]
        exact initial_time_subset hν hr β t ha)
  obtain ⟨hi,he,_⟩ := hpath.exact_velocity
  have hc := hpath.1
  rw [uIcc_of_le hT.le] at he hc
  have hV : IntegrableOn V (Icc (T a) (T 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hi
  have hY (s) (h : s ∈ Icc (T a) (T 1)) : P s = P (T a) + ∫ τ in T a..s, V τ := by
    rw [← he s h,add_sub_cancel]
  intro i
  have hd := dyadic_pos i
  have hL := mul_pos hr hd
  have hm : 0 < ∫ x, cutoff (r*dyadic i) x := by
    simpa only [mollifierMass,show 2*(r*dyadic i)/2 = r*dyadic i by ring,sub_zero] using
      mollifierMass_pos (show 0 < 2*(r*dyadic i) by positivity) (0:X)
  have hmin : MovingMinimum α β θ u q U (scaleTest r (cutoff (dyadic i))) P V (T a) (T 1) := by
    rw [hq,scaleTest_cutoff]
    exact moving_minimum_ac ho hT hI hs (hq₃.trans_eq hq) hU hbound
      (cutoff_contDiff _) (cutoff_compact hL) (cutoff_nonneg _) hm hP hV hY
  exact hmin.normalized_on hr hν one_pos hd (by linarith only [hq₃])
    hU hs.1 ha'.le hc (fun _ => 0)


theorem initial_chart_of_trajectory (hα : 0 < α) (hν : 0 < ν)
    (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) (hb₁ : 0 ≤ b)
    (hbq : b*q < 2) (hgrowth : (1+b)*q ≤ 2+σ*q)
    (hη : 0 < η) (hη' : velocityCost q b * η ≤ driftThreshold α β ν q)
    (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hδ : 0 < δ) (he : 0 < e) (hr : 0 < r)
    (hr' : r ≤ 1/16) (hsmall : U/(ν*r^(1-β)) * r^((3/4:ℝ)*(1-β/2)) ≤ η)
    (hbudget : envelope (startup β q (β/2) b ν U Q (entropyCoeff α ν q) δ r)
      (scalarCoeff α β ν q) (-2) 1 ≤ initialLimit q b (entropyCoeff α ν q) (η^q) e)
    (ha : a ∈ Icc (-2:ℝ) (-1))
    (ho : IsOpen I) (hs : suitableLift I β α θ u)
    (hslab : boundedSlab I β θ d) (hgraph : graph I θ u d)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t 1) ⊆ I)
    (hbound : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t 1)),
      ∀ᵐ y, |θ τ y| ≤ U)
    (hpoint : EntropyTime.LocalPoint θ (stamp β ν r t a))
    (hstart : ∀ᵐ y, |θ (stamp β ν r t a) y| ≤ U)
    (hP : Measurable P) (hp : EulerTrajectory (coarse θ d r)
      (t-eulerSpan β ν r) (t+eulerSpan β ν r) 0 M P)
    (htest : ∀ R : ℝ, 0 < R → meanOscillation q (θ (stamp β ν r t a))
      (closedBall (P (stamp β ν r t a)) (2*R)) < sliceThreshold β (β/2) b δ r R)
    (hbox : boxBudget β q r a Q (physicalField β ν (1-β) r 1 t P (fun _ => 0) θ)) :
    ∃ m : ℝ → ℝ, Measurable m ∧
      chartSize β q σ 1 1 (physicalField β ν (1-β) r e t P m θ) := by
  let f := physicalField β ν (1-β) r 1 t P (fun _ => 0) θ
  let G := normalizedEndpoint β ν U r t a 1 θ
  let V := fun τ => coarse θ d r τ (P τ)
  have hβ : 0 < β := by linarith only [hb]
  have hq₃ := chart_exponent_ge_three hb hu hq
  have hq₂ : 2 < q := by linarith only [hq₃]
  have hqa : 2/q ≤ β := by
    have h := (slice_test_parameters hb hu).1
    rw [← hq,div_le_iff₀ hβ] at h
    rw [div_le_iff₀ (by linarith only [hq₂] : 0 < q),mul_comm]
    exact h
  have hdim : 2 + q*(β/2) = q := by
    have h : 0 < 2-β := by linarith only [hu]
    rw [hq]
    field_simp
    ring
  have hξ : β/2 ≤ 1 := by linarith only [hu]
  have ha' : a < 1 := by linarith only [ha.2]
  have hm : 0 ≤ U/(ν*r^(1-β)) := by positivity
  have hf : Measurable (Function.uncurry f) :=
    measurable_physicalField hs.1 hP measurable_const _ _ _ _ _ _
  have hE := initial_normalized_entropy hν hr ha hq hq₃ ho hs hI hU hbound hP hp
  have hag : a ∈ G := ⟨left_mem_Icc.mpr ha'.le,hstart,hpoint⟩
  have hz : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t 1)),
      ‖V τ-coarse θ d r τ (P τ)‖ ≤ ν*r^(1-β)*η := by
    filter_upwards with τ
    rw [show V τ = _ from rfl,sub_self,norm_zero]
    positivity
  have hsl := physical_initial_slices hs.1 hs.2.1 hslab hgraph hr hν hq₂.le ha' hI hbound hz
  have hsteps := normalizedSteps_of_entropy hα hν hβ hu hq₂ hqa hr
    (by linarith only [hr']) hξ hb₁ hbq hη hη' hm hsmall hf hsl hE hag
  have hpk := entropyRatio_peak r (β/2) b hq₂ hm hf (hsl.mono fun _ h => h.2.1)
  exact initial_chart hν hq₂ hdim hξ hb₁ hgrowth hU hQ (entropyCoeff_pos hα hν hq₂)
    (scalarCoeff_nonneg hα hβ hu hν hq₂) (by positivity) (driftThreshold_absorb hβ hq₂ hη')
    hδ he hr hr' hbudget ha (G := G) (fun _ h => h.1) hag
    (ae_normalizedEndpoint hr hν hU hs.1 hbound) hs.1 rfl hf
    (fun _ h => h.2.1) htest hbox hpk hsteps


/-- The test holds for every sufficiently small radius in a compact slab.
Its time null set is independent of the path, the center, and all the
spatial scales tested at that time. -/
theorem symmetricTest_of_suitable (hα : 0 < α) (hν : 0 < ν) (hb : 2/3 ≤ β) (hu : β < 1)
    (hq : q = 4/(2-β)) (hb₁ : 0 < b) (hbq : b*q < 2) (hgrowth : (1+b)*q ≤ 2+σ*q)
    (ho : IsOpen I) (hs : suitableLift I β α θ u) (hslab : boundedSlab I β θ d)
    (hg : graph I θ u d) (ha : a₀ < a₁) (hI : Icc a₀ a₁ ⊆ I) (Rmax : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      symmetricTest β ν q σ (β/2) b δ r e θ d a₀ a₁ Rmax := by
  have hβ : 0 < β := by linarith only [hb]
  have hq₃ := chart_exponent_ge_three hb hu hq
  have hq₂ : 2 < q := by linarith only [hq₃]
  obtain ⟨U,hU₁,hUbound,_⟩ := hslab a₀ a₁ ha hI
  have hU := zero_le_one.trans hU₁
  have hbound : ∀ᵐ τ ∂volume.restrict (Icc a₀ a₁), ∀ᵐ y, |θ τ y| ≤ U :=
    hUbound.mono fun _ h => h.2
  obtain ⟨Q,hQ,hbox⟩ := exists_physicalPair_budget hν hq₂.le hs.1 hslab ha hI Rmax
  obtain ⟨η,hη,hη'⟩ := choose_drift_threshold hα hν hβ hq₂ hbq
  obtain ⟨δ,hδ,hbudget⟩ := choose_initial_threshold ν U Q (scalarCoeff α β ν q)
    hb hq₃ (half_pos hβ) hb₁ (entropyCoeff_pos hα hν hq₂) (Real.rpow_pos_of_pos hη q) he
  have hl := EntropyTime.ae_localPoint hs.1 hU hbound
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbudget,velocity_small_eventually (U/ν) hb hη] with r hbudget' hsmall
  obtain ⟨hr,hr',hbudget'⟩ := hbudget'
  rw [Real.rpow_neg hr.le,← div_eq_mul_inv,← div_mul_eq_div_div] at hsmall
  intro t hsub
  have hobs := (observation_subset hν hr β t).trans hsub
  filter_upwards [ae_restrict_mem (show MeasurableSet (eulerObservation β ν r t)
    from measurableSet_Icc),ae_restrict_of_ae_restrict_of_subset hobs hl,
    ae_restrict_of_ae_restrict_of_subset hobs hbound] with s hs' hpoint hstart
  obtain ⟨a,ha',hstamp⟩ := observation_stamp hν hr hs'
  subst s
  intro P hP hPbox M hp htest
  have ht := initial_time_subset hν hr β t ha'
  have hslab' := ht.trans hsub
  have hx := hbox a t r P (fun _ => 0) hr (by linarith only [ha'.2])
    hP hslab' (fun s hs'' => hPbox s (ht hs''))
  exact initial_chart_of_trajectory hα hν hb hu hq hb₁.le hbq hgrowth hη hη'
    hU hQ hδ he hr hr' hsmall hbudget' ha' ho hs hslab hg (hslab'.trans hI)
    (ae_restrict_of_ae_restrict_of_subset hslab' hbound) hpoint hstart hP hp htest hx

end PartialSQG.Iteration
