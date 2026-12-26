/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concentration estimates for moving and stationary slices

The density test uses all sufficiently small real radii. The measure can be a
localized dissipation measure, without any doubling assumption. The spatial
estimate at exponent 4/(2-β) is proved directly from the difference kernel.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Filter Topology MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {ℓ d C : ℝ}

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem ediam_four {x : X} {r : ℝ} (_hC : 0 < C) :
    ediam (closedBall x (4 * (C * r))) ≤ ENNReal.ofReal ((8 * C) * r) := by
  apply ediam_closedBall_le.trans
  rw [show (8 * C) * r = 2 * (4 * (C * r)) by ring,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]

/-- A finite-cost estimate at the density exponent itself, with a constant
independent of the ambient dimension. The exceptional set need not be measurable. -/
theorem hausdorff_high_density_le (hℓ : 0 < ℓ) (hC : 0 < C) :
    μH[ℓ] {x | ¬∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x (C*r)) ≤ ENNReal.ofReal (r ^ ℓ)}
      ≤ ENNReal.ofReal ((8 * C) ^ ℓ) * μ univ := by
  classical
  let A : Set X :=
    {x | ¬∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x (C*r)) ≤ ENNReal.ofReal (r ^ ℓ)}
  let bad (δ : ℝ) : Set (X × ℝ) :=
    {p | 0 < p.2 ∧ p.2 ≤ δ ∧ ENNReal.ofReal (p.2 ^ ℓ) < μ (closedBall p.1 (C * p.2))}
  let small (p : X × ℝ) := closedBall p.1 (C * p.2)
  have vitali (δ : ℝ) :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (bad δ)
      Prod.fst (fun p => C * p.2) (C * δ)
      (fun _ hp => mul_le_mul_of_nonneg_left hp.2.1 hC.le) 4 (by norm_num)
  choose u hus hd hcov using vitali
  have count (δ : ℝ) : (u δ).Countable := by
    apply (hd δ).countable_of_nonempty_interior
    intro p hp
    exact ⟨p.1, ball_subset_interior_closedBall
      (mem_ball_self (mul_pos hC (hus δ hp).1))⟩
  have : ∀ δ : ℝ, Countable (u δ) := fun δ => (count δ).to_subtype
  let t (δ : ℝ) (i : u δ) := closedBall i.val.1 (4 * (C * i.val.2))
  let b (δ : ℝ) := ENNReal.ofReal ((8 * C) * δ)
  have hb : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    simpa [b] using ENNReal.tendsto_ofReal
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (show Tendsto (fun δ : ℝ => (8 * C) * δ) (𝓝 0) (𝓝 ((8 * C) * 0)) from
          tendsto_const_nhds.mul tendsto_id))
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ediam (t δ i) ≤ b δ := by
    refine Eventually.of_forall fun δ i => (ediam_four hC).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hus δ i.property).2.1 (by positivity))
  have hc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A ⊆ ⋃ i, t δ i := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    intro x hx
    have hbad : ∃ᶠ r in 𝓝[>] (0 : ℝ),
        ¬μ (closedBall x (C*r)) ≤ ENNReal.ofReal (r ^ ℓ) := by
      exact not_eventually.mp hx
    obtain ⟨r, h, hr, hrs⟩ := (hbad.and_eventually
      (show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 δ from Ioc_mem_nhdsGT hδ)).exists
    obtain ⟨p, hp, hsub⟩ := hcov δ (x, r) ⟨hr, hrs, lt_of_not_ge h⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hsub (mem_closedBall_self (mul_pos hC hr).le)⟩
  apply (Measure.hausdorffMeasure_le_liminf_tsum
    (ι := fun δ => ↥(u δ)) ℓ A b hb t ht hc).trans
  apply liminf_le_of_frequently_le'
  refine (Eventually.of_forall fun δ => ?_).frequently
  calc
    ∑' i : u δ, ediam (t δ i) ^ ℓ ≤
        ∑' i : u δ, ENNReal.ofReal ((8 * C) ^ ℓ) * μ (small i.val) := by
      apply tsum_le_tsum
      intro i
      have hi := hus δ i.property
      have hr := hi.1
      apply (ENNReal.rpow_le_rpow (ediam_four hC) hℓ.le).trans
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hℓ.le,
        Real.mul_rpow (by positivity) hr.le, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right hi.2.2.le _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← measure_biUnion (μ := μ) (f := small)
        (count δ) (hd δ) (fun _ _ => isClosed_closedBall.measurableSet)]
      exact mul_le_mul_right (measure_mono (subset_univ _)) _

variable [IsFiniteMeasure μ]

/-- On a set of full Hausdorff measure of dimension strictly larger than ℓ,
the given power bound holds at every small enough radius, for closed balls. -/
theorem density_bound_closed_ae (hℓ : 0 < ℓ) (hld : ℓ < d) (hC : 0 < C) :
    ∀ᵐ x ∂μH[d], ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (closedBall x (C*r)) ≤ ENNReal.ofReal (r ^ ℓ) := by
  rw [ae_iff]
  apply (Measure.hausdorffMeasure_zero_or_top hld _).resolve_right
  exact ne_of_lt (lt_of_le_of_lt (hausdorff_high_density_le μ hℓ hC)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)))

/-- Density control for open balls with arbitrary fixed enlargement factor. -/
theorem density_bound_ae (hℓ : 0 < ℓ) (hld : ℓ < d) (hC : 0 < C) :
    ∀ᵐ x ∂μH[d], ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (ball x (C*r)) ≤ ENNReal.ofReal (r ^ ℓ) := by
  filter_upwards [density_bound_closed_ae μ hℓ hld hC] with x hx
  exact hx.mono fun _ h => (measure_mono ball_subset_closedBall).trans h

/-- Real-valued version of the density bound used in the local speed estimate. -/
theorem density_bound_real_ae (hℓ : 0 < ℓ) (hld : ℓ < d) (hC : 0 < C) :
    ∀ᵐ x ∂μH[d], ∀ᶠ r in 𝓝[>] (0 : ℝ), μ.real (ball x (C*r)) ≤ r ^ ℓ := by
  filter_upwards [density_bound_ae μ hℓ hld hC] with x hx
  filter_upwards [hx, self_mem_nhdsWithin] with r hr hr'
  have hr0 : 0 < r := hr'
  simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.rpow_nonneg hr0.le ℓ)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hr

section SmallDensities

open Asymptotics

variable {ι : Type*} {l : Filter ι} [l.NeBot] (m : ι → Measure X)

/-- An estimate at the exact target exponent. Here the dominating measure can
be chosen arbitrarily small in total mass. No doubling or differentiation
theorem is needed. Supplying the estimate only below a radius that depends
on the chosen measure is enough. -/
theorem density_vanishing_ae {α z K : ℝ} (hα : 0 < α) (hd : 0 < d) (hC : 0 < C)
    (hK : 0 < K) (hm : Tendsto (fun i => m i univ) l (𝓝 0)) (F : X → ℝ → ℝ)
    (hF : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, ‖F x r‖ ≤
      K * r ^ z * (m i).real (ball x (C * r ^ α))) :
    ∀ᵐ x ∂μH[d], F x =o[𝓝[>] (0 : ℝ)] (fun r => r ^ (z + α * d)) := by
  have hpow : Tendsto (fun r : ℝ => r ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero hα)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Real.rpow_pos_of_pos hr α
  have hb (n : ℕ) : ∀ᵐ x ∂μH[d], ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((n : ℝ) + 1) * ‖F x r‖ ≤ r ^ (z + α * d) := by
    let D : ℝ := ((n : ℝ) + 1) * K
    have hD : 0 < D := by unfold D; positivity
    let M := fun i => ENNReal.ofReal D • m i
    have hM : Tendsto (fun i => M i univ) l (𝓝 0) := by
      simpa only [M, smul_apply, smul_eq_mul, mul_zero] using
        ENNReal.Tendsto.const_mul (a := ENNReal.ofReal D) hm (Or.inr ENNReal.ofReal_ne_top)
    have hlim : Tendsto (fun i => ENNReal.ofReal ((8 * C) ^ d) * M i univ) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (a := ENNReal.ofReal ((8 * C) ^ d)) hM (Or.inr ENNReal.ofReal_ne_top)
    rw [ae_iff]
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' hlim fun i =>
      le_trans (measure_mono ?_) (hausdorff_high_density_le (M i) hd hC)
    intro x hx hgood
    apply hx
    filter_upwards [hpow.eventually hgood, hF i, self_mem_nhdsWithin] with r hr hF' hr'
    have hr0 : 0 < r := hr'
    have hball : D * (m i).real (ball x (C * r ^ α)) ≤ (r ^ α) ^ d := by
      have hu : M i (ball x (C * r ^ α)) ≤ ENNReal.ofReal ((r ^ α) ^ d) :=
        (measure_mono ball_subset_closedBall).trans hr
      have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
      change (M i).real _ ≤ _ at hu'
      rwa [show M i = ENNReal.ofReal D • m i from rfl, measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (by positivity)] at hu'
    calc
      _ ≤ ((n : ℝ) + 1) * (K * r ^ z * (m i).real (ball x (C * r ^ α))) :=
        mul_le_mul_of_nonneg_left (hF' x) (by positivity)
      _ = r ^ z * (D * (m i).real (ball x (C * r ^ α))) := by unfold D; ring
      _ ≤ r ^ z * (r ^ α) ^ d := mul_le_mul_of_nonneg_left hball (by positivity)
      _ = _ := by rw [Real.rpow_add hr0, Real.rpow_mul hr0.le]
  filter_upwards [ae_all_iff.mpr hb] with x hx
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hmul : 1 ≤ ε * ((n : ℝ) + 1) :=
    (inv_le_iff_one_le_mul₀' hε).mp (by linarith)
  filter_upwards [hx n] with r hr
  calc
    ‖F x r‖ ≤ ε * ((n : ℝ) + 1) * ‖F x r‖ := le_mul_of_one_le_left (norm_nonneg _) hmul
    _ ≤ ε * r ^ (z + α * d) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hε.le
    _ ≤ ε * ‖r ^ (z + α * d)‖ := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le

end SmallDensities

section Slices

open Asymptotics

variable {ι : Type*} {l : Filter ι} [l.NeBot] (m : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] {β c K s : ℝ}

private theorem dilate_littleO_ennreal (hc : 0 < c) {G : ℝ → ℝ≥0∞} {p : ℝ}
    (hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), G (c * r) ≠ ∞)
    (h : (fun r => (G (c * r)).toReal) =o[𝓝[>] (0 : ℝ)] (fun r => r ^ p)) :
    Tendsto (fun r => G r / ENNReal.ofReal (r ^ p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ => r / c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [zero_div, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const c
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos hr hc
  have h' : (fun r => (G r).toReal) =o[𝓝[>] (0 : ℝ)] (fun r => r ^ p) := by
    rw [isLittleO_iff]
    intro ε hε
    have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc _
    filter_upwards [hdiv.eventually (h.bound (mul_pos hε hcp)), self_mem_nhdsWithin]
      with r hr hr'
    have hr0 : 0 < r := hr'
    simpa only [mul_div_cancel₀ _ hc.ne', Real.div_rpow hr0.le hc.le, norm_div,
      Real.norm_of_nonneg hcp.le, mul_assoc, mul_div_cancel₀ _ hcp.ne'] using hr
  have hlim := ENNReal.tendsto_ofReal h'.tendsto_div_nhds_zero
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hdiv.eventually hfin, self_mem_nhdsWithin] with r hr hr'
  have hr0 : 0 < r := hr'
  have hrfin : G r ≠ ∞ := by simpa only [mul_div_cancel₀ _ hc.ne'] using hr
  exact (ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr0 p)).trans
    (congrArg (fun y => y / ENNReal.ofReal (r ^ p)) (ENNReal.ofReal_toReal hrfin))

/-- Spatial Minkowski content from the moving time-slice estimate. For each
target dimension s, the exceptional time set is null for the indicated
Hausdorff measure. All neighborhood volumes use extended nonnegative reals. -/
theorem slice_content_ae (hC : 0 < C) (hβ : 0 < β) (hs : s < 4 - 2 * β) (hc : 0 < c)
    (hK : 0 < K) (hm : Tendsto (fun i => m i univ) l (𝓝 0)) (S : ℝ → Set (ℝ × ℝ))
    (hS : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t,
      volume (thickening (c*r) (S t)) ≤
        ENNReal.ofReal (K * r ^ (2 * β - 2)) * m i (ball t (C * r ^ β))) :
    ∀ᵐ t ∂μH[(4 - 2 * β - s) / β],
      Tendsto (fun r => volume (thickening r (S t)) / ENNReal.ofReal (r ^ (2 - s)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let d := (4 - 2 * β - s) / β
  have hd : 0 < d := div_pos (sub_pos.mpr hs) hβ
  let G (t r : ℝ) := volume (thickening r (S t))
  let F (t r : ℝ) := (G t (c * r)).toReal
  have hDom (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t,
      ‖F t r‖ ≤ K * r ^ (2 * β - 2) * (m i).real (ball t (C * r ^ β)) := by
    filter_upwards [hS i, self_mem_nhdsWithin] with r hr hr'
    have hr0 : 0 < r := hr'
    intro t
    have hx := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (m i) _)) (hr t)
    simpa only [F, G, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ K * r ^ (2 * β - 2) by positivity),
      measureReal_def] using hx
  have h := density_vanishing_ae m hβ hd hC hK hm F hDom
  rw [show 2 * β - 2 + β * d = 2 - s by
    dsimp [d]
    rw [mul_div_cancel₀ _ hβ.ne']
    ring] at h
  obtain ⟨i, _⟩ := (show ∀ᶠ _ in l, True from Eventually.of_forall fun _ => trivial).exists
  filter_upwards [h] with t ht
  refine dilate_littleO_ennreal hc (G := G t) ?_ ht
  filter_upwards [hS i] with r hr
  exact ne_of_lt (lt_of_le_of_lt (hr t)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (m i) _)))

/-- At s = 4 - 3β the preceding Hausdorff exceptional measure is Lebesgue measure.
The conclusion covers the endpoint β = 2/3 without excluding any positive scale. -/
theorem slice_content_volume_ae (hC : 0 < C) (hβ : 0 < β) (hc : 0 < c) (hK : 0 < K)
    (hm : Tendsto (fun i => m i univ) l (𝓝 0)) (S : ℝ → Set (ℝ × ℝ))
    (hS : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t,
      volume (thickening (c*r) (S t)) ≤
        ENNReal.ofReal (K * r ^ (2 * β - 2)) * m i (ball t (C * r ^ β))) :
    ∀ᵐ t ∂volume, Tendsto
      (fun r => volume (thickening r (S t)) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := slice_content_ae m hC hβ (s := 4 - 3 * β) (by linarith) hc hK hm S hS
  rwa [show (4 - 2 * β - (4 - 3 * β)) / β = 1 by
    rw [show 4 - 2 * β - (4 - 3 * β) = β by ring, div_self hβ.ne'],
    hausdorffMeasure_real, show 2 - (4 - 3 * β) = 3 * β - 2 by ring] at h

end Slices

section Dissipation

/-- Pairs of points at the same time, using the product distance in space. -/
abbrev DissipationPair := ℝ × (ℝ × ℝ) × (ℝ × ℝ)

/-- Only nonzero spatial differences contribute. This convention also makes
the decreasing family of cuts have empty intersection for arbitrary measures. -/
def dissipationCut (R : ℝ) : Set DissipationPair :=
  {z | 0 < dist z.2.1 z.2.2 ∧ dist z.2.1 z.2.2 ≤ 4 * R}

theorem measurableSet_dissipationCut (R : ℝ) : MeasurableSet (dissipationCut R) := by
  have hm : Measurable (fun z : DissipationPair => dist z.2.1 z.2.2) :=
    measurable_snd.fst.dist measurable_snd.snd
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem dissipationCut_mono : Monotone dissipationCut := by
  intro R S h z hz
  exact ⟨hz.1, hz.2.trans (mul_le_mul_of_nonneg_left h (by norm_num))⟩

theorem dissipationCut_iInter : (⋂ R > (0 : ℝ), dissipationCut R) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hp : 0 < dist z.2.1 z.2.2 :=
    (mem_iInter₂.mp hz (1 : ℝ) zero_lt_one).1
  have hq : dist z.2.1 z.2.2 ≤ 4 * (dist z.2.1 z.2.2 / 8) :=
    (mem_iInter₂.mp hz _ (div_pos hp (by norm_num : (0 : ℝ) < 8))).2
  linarith only [hp, hq]

/-- Push the localized difference energy onto the time variable. -/
def dissipationTime (m : Measure DissipationPair) (R : ℝ) : Measure ℝ :=
  (m.restrict (dissipationCut R)).map Prod.fst

theorem dissipationTime_apply (m : Measure DissipationPair) (R : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    dissipationTime m R A = m ((Prod.fst ⁻¹' A) ∩ dissipationCut R) := by
  rw [dissipationTime, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]

theorem dissipationTime_univ (m : Measure DissipationPair) (R : ℝ) :
    dissipationTime m R univ = m (dissipationCut R) := by
  rw [dissipationTime_apply m R MeasurableSet.univ, preimage_univ, univ_inter]

theorem dissipationTime_mono (m : Measure DissipationPair) : Monotone (dissipationTime m) := by
  intro R S h
  exact Measure.map_mono (Measure.restrict_mono (dissipationCut_mono h) le_rfl) measurable_fst

theorem dissipationTime_finite (m : Measure DissipationPair) [IsFiniteMeasure m] (R : ℝ) :
    IsFiniteMeasure (dissipationTime m R) := by
  constructor
  rw [dissipationTime_univ]
  exact measure_lt_top _ _

theorem dissipationTime_tendsto (m : Measure DissipationPair) [IsFiniteMeasure m] :
    Tendsto (fun R => dissipationTime m R univ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := m) (s := dissipationCut) (a := (0 : ℝ))
    (fun R _ => (measurableSet_dissipationCut R).nullMeasurableSet)
    (fun _ _ _ hij => dissipationCut_mono hij) ⟨1, zero_lt_one, measure_ne_top m _⟩
  simpa only [dissipationCut_iInter, measure_empty, Function.comp_def,
    dissipationTime_univ] using h

variable (β : ℝ) (θ : ℝ → (ℝ × ℝ) → ℝ) (J : Set ℝ) (U : Set (ℝ × ℝ))

/-- Square difference kernel at power β, including its value zero on the diagonal. -/
def dissipationValue (z : DissipationPair) : ℝ≥0∞ :=
  ENNReal.ofReal ((θ z.1 z.2.1 - θ z.1 z.2.2)^2 / dist z.2.1 z.2.2 ^ (2 + β))

theorem measurable_dissipationValue (hθ : Measurable (Function.uncurry θ)) :
    Measurable (dissipationValue β θ) := by
  have ha : Measurable (fun z : DissipationPair => θ z.1 z.2.1) :=
    hθ.comp (measurable_fst.prodMk measurable_snd.fst)
  have hb : Measurable (fun z : DissipationPair => θ z.1 z.2.2) :=
    hθ.comp (measurable_fst.prodMk measurable_snd.snd)
  have hc : Measurable (fun z : DissipationPair => dist z.2.1 z.2.2) :=
    measurable_snd.fst.dist measurable_snd.snd
  exact (((ha.sub hb).pow_const (2 : ℕ)).div (hc.pow_const (2 + β))).ennreal_ofReal

/-- Localized measure of all differences. Only the first spatial input is
restricted to U. Thus a compact lift of a periodic domain uses the same formula. -/
def dissipationMass : Measure DissipationPair :=
  ((volume.restrict J).prod ((volume.restrict U).prod volume)).withDensity
    (dissipationValue β θ)

/-- The spatial integral of truncated differences at a fixed point and time. -/
def dissipationSpatial (R t : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (dissipationCut R).indicator (dissipationValue β θ) (t, x, y)

theorem dissipationSpatial_eq (R t : ℝ) (x : ℝ × ℝ) :
    dissipationSpatial β θ R t x =
      ∫⁻ y in closedBall x (4 * R), dissipationValue β θ (t, x, y) := by
  rw [dissipationSpatial, ← lintegral_indicator isClosed_closedBall.measurableSet]
  apply lintegral_congr
  intro y
  by_cases hxy : x = y
  · subst y
    simp [indicator, dissipationCut, dissipationValue]
  · simp only [indicator, dissipationCut, mem_ofPred_eq, mem_closedBall, dist_comm y x,
      dist_pos.mpr hxy, true_and]

private theorem pair_tonelli {w : DissipationPair → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ z, w z ∂((volume.restrict J).prod ((volume.restrict U).prod volume))) =
      ∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, w (t, x, y) := by
  rw [lintegral_prod w hw.aemeasurable]
  apply lintegral_congr
  intro t
  exact lintegral_prod (fun p => w (t, p))
    (hw.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem dissipationMass_univ (hθ : Measurable (Function.uncurry θ)) :
    dissipationMass β θ J U univ =
      ∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y) := by
  rw [dissipationMass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact pair_tonelli J U (measurable_dissipationValue β θ hθ)

theorem dissipationMass_finite (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞) :
    IsFiniteMeasure (dissipationMass β θ J U) := by
  constructor
  rw [dissipationMass_univ β θ J U hθ]
  exact lt_top_iff_ne_top.mpr hE

/-- Tonelli formula for the time projection, expressed with physical spatial
differences and a time slab. The time test may be any Borel set. -/
theorem dissipationTime_mass_apply (hθ : Measurable (Function.uncurry θ)) (R : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    dissipationTime (dissipationMass β θ J U) R A =
      ∫⁻ t in A ∩ J, ∫⁻ x in U, dissipationSpatial β θ R t x := by
  let ν := (volume.restrict J).prod ((volume.restrict U).prod (volume : Measure (ℝ × ℝ)))
  have hp : MeasurableSet (Prod.fst ⁻¹' A : Set DissipationPair) := measurable_fst hA
  have hc := measurableSet_dissipationCut R
  have hν : ν.restrict (Prod.fst ⁻¹' A) =
      (volume.restrict (A ∩ J)).prod ((volume.restrict U).prod volume) := by
    rw [show (Prod.fst ⁻¹' A : Set DissipationPair) = A ×ˢ univ by
      ext z; simp]
    unfold ν
    rw [← Measure.prod_restrict, Measure.restrict_restrict hA, Measure.restrict_univ]
  rw [dissipationTime_apply _ R hA, dissipationMass, withDensity_apply _ (hp.inter hc),
    inter_comm, ← Measure.restrict_restrict hc, ← lintegral_indicator hc]
  rw [hν]
  exact pair_tonelli (A ∩ J) U ((measurable_dissipationValue β θ hθ).indicator hc)

/-- Vanishing of the truncated local difference energy on the whole slab. -/
theorem dissipationSpatial_tendsto (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞) :
    Tendsto (fun R => ∫⁻ t in J, ∫⁻ x in U, dissipationSpatial β θ R t x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have := dissipationMass_finite β θ J U hθ hE
  have h := dissipationTime_tendsto (dissipationMass β θ J U)
  simpa only [dissipationTime_mass_apply β θ J U hθ _ MeasurableSet.univ, univ_inter] using h

variable {ν c K s : ℝ} {τ : ℝ → ℝ}

private theorem slice_window_subset {r t : ℝ} (hν : 0 < ν) (hr : 0 < r) :
    Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ⊆ ball t ((3 / ν) * r ^ β) := by
  intro u hu
  rw [mem_ball, Real.dist_eq, abs_lt]
  have h : 0 < r ^ β / ν := div_pos (Real.rpow_pos_of_pos hr _) hν
  rw [show 3 / ν * r ^ β = 3 * (r ^ β / ν) by ring]
  have h₁ := hu.1
  rw [mul_div_assoc] at h₁
  constructor <;> linarith only [h₁, hu.2, h]

/-- The time-slice estimate on the physical slab implies the exact upper
Minkowski content bound, with no regularity assumptions on the sections
themselves. The cutoff can shrink arbitrarily slowly. -/
theorem slice_dissipation_ae (hβ : 0 < β) (hν : 0 < ν) (hs : s < 4 - 2 * β)
    (hc : 0 < c) (hK : 0 < K) (hτ : Tendsto τ (𝓝[>] 0) (𝓝 0))
    (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (S : ℝ → Set (ℝ × ℝ))
    (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, volume (thickening (c * r) (S t)) ≤
      ENNReal.ofReal (K * r ^ (2 * β - 2)) *
        ∫⁻ u in Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ∩ J,
          ∫⁻ x in U, dissipationSpatial β θ (τ r) u x) :
    ∀ᵐ t ∂μH[(4 - 2 * β - s) / β],
      Tendsto (fun r => volume (thickening r (S t)) / ENNReal.ofReal (r ^ (2 - s)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let P := dissipationMass β θ J U
  have : IsFiniteMeasure P := dissipationMass_finite β θ J U hθ hE
  let R (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < R n := by unfold R; positivity
  have hR : Tendsto R atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hr⟩
  let m (n : ℕ) := dissipationTime P (R n)
  have : ∀ i, IsFiniteMeasure (m i) := fun i => dissipationTime_finite P (R i)
  have hm : Tendsto (fun i => m i univ) atTop (𝓝 0) :=
    (dissipationTime_tendsto P).comp hR
  refine slice_content_ae m (C := 3 / ν) (by positivity) hβ hs hc hK hm S ?_
  intro i
  filter_upwards [hS, hτ.eventually (gt_mem_nhds (hr i)), self_mem_nhdsWithin]
    with r hSr hr' hr₀
  intro t
  apply (hSr t).trans
  apply mul_le_mul_right
  rw [← dissipationTime_mass_apply β θ J U hθ (τ r) measurableSet_Icc]
  refine (measure_mono (slice_window_subset β hν hr₀)).trans ?_
  exact (Measure.le_iff'.mp (dissipationTime_mono P (le_of_lt hr'))) _

/-- The ordinary almost-everywhere assertion at spatial dimension 4 - 3β. -/
theorem slice_dissipation_volume_ae (hβ : 0 < β) (hν : 0 < ν) (hc : 0 < c)
    (hK : 0 < K) (hτ : Tendsto τ (𝓝[>] 0) (𝓝 0))
    (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (S : ℝ → Set (ℝ × ℝ))
    (hS : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t, volume (thickening (c * r) (S t)) ≤
      ENNReal.ofReal (K * r ^ (2 * β - 2)) *
        ∫⁻ u in Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ∩ J,
          ∫⁻ x in U, dissipationSpatial β θ (τ r) u x) :
    ∀ᵐ t ∂volume, Tendsto
      (fun r => volume (thickening r (S t)) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := slice_dissipation_ae β θ J U hβ hν (s := 4 - 3 * β)
    (by linarith) hc hK hτ hθ hE S hS
  rwa [show (4 - 2 * β - (4 - 3 * β)) / β = 1 by
    rw [show 4 - 2 * β - (4 - 3 * β) = β by ring, div_self hβ.ne'],
    hausdorffMeasure_real, show 2 - (4 - 3 * β) = 3 * β - 2 by ring] at h

theorem integrate_time_window (m : Measure ℝ) [IsFiniteMeasure m] (h : ℝ) :
    (∫⁻ t : ℝ, m (Icc (t - 2 * h) (t - h))) = ENNReal.ofReal h * m univ := by
  let w (t u : ℝ) := (Icc (t - 2 * h) (t - h)).indicator (fun _ => (1 : ℝ≥0∞)) u
  have hw : Measurable (Function.uncurry w) := by
    let P := {p : ℝ × ℝ | p.1 - 2*h ≤ p.2 ∧ p.2 ≤ p.1 - h}
    have hp : MeasurableSet P :=
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.sub measurable_const))
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hp
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ u, w t u ∂m := by
      apply lintegral_congr
      intro t
      exact (lintegral_indicator_one measurableSet_Icc).symm
    _ = ∫⁻ u, ∫⁻ t : ℝ, w t u ∂volume ∂m := lintegral_lintegral_swap hw.aemeasurable
    _ = ∫⁻ _ : ℝ, ENNReal.ofReal h ∂m := by
      apply lintegral_congr
      intro u
      have heq : (fun t => w t u) =
          (Icc (u + h) (u + 2 * h)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext t
        have hm : u ∈ Icc (t - 2 * h) (t - h) ↔ t ∈ Icc (u + h) (u + 2 * h) := by
          simp only [mem_Icc]
          constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
        simp only [w, indicator, hm]
      rw [heq, lintegral_indicator_fun_one measurableSet_Icc, Real.volume_Icc,
        show u + 2 * h - (u + h) = h by ring]
    _ = _ := lintegral_const _

/-- Integrating a time-slice estimate over the anchor times costs exactly the
length of the backward window. The input does not require a family of paths
jointly measurable in the anchor time. -/
theorem volume_of_slice_window (m : Measure ℝ) [IsFiniteMeasure m] (h : ℝ) (A : ℝ≥0∞)
    (hA : A ≠ ∞) {B : Set (ℝ × ℝ × ℝ)} (hB : MeasurableSet B)
    (hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' B) ≤ A * m (Icc (t - 2 * h) (t - h))) :
    volume B ≤ A * (ENNReal.ofReal h * m univ) := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) B ≤ _
  rw [Measure.prod_apply hB, ← integrate_time_window m h, ← lintegral_const_mul' _ _ hA]
  exact lintegral_mono hsec

/-- The time-integrated truncated difference estimate is little-o at the
space-time exponent. Both the upper box proof and the Hausdorff proof use
this same count. -/
theorem anchor_dissipation_count (hν : 0 < ν) (hK : 0 < K)
    (hτ : Tendsto τ (𝓝[>] 0) (𝓝[>] 0)) (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (B : ℝ → Set (ℝ × ℝ × ℝ))
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), MeasurableSet (B r) ∧ ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' B r) ≤ ENNReal.ofReal (K * r ^ (2 * β - 2)) *
        ∫⁻ u in Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ∩ J,
          ∫⁻ x in U, dissipationSpatial β θ (τ r) u x) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), volume (B r) ≠ ∞) ∧
      Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - (5 - 3 * β))) (𝓝[>] 0) (𝓝 0) := by
  let P := dissipationMass β θ J U
  have : IsFiniteMeasure P := dissipationMass_finite β θ J U hθ hE
  let m (r : ℝ) := dissipationTime P (τ r)
  have : ∀ r, IsFiniteMeasure (m r) := fun r => dissipationTime_finite P (τ r)
  have hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (B r) ≤
      ENNReal.ofReal ((K / ν) * r ^ (3 - (5 - 3 * β))) * m r univ := by
    filter_upwards [hB, self_mem_nhdsWithin] with r hr hr'
    have hr0 : 0 < r := hr'
    refine (volume_of_slice_window (m r) (r ^ β / ν) (ENNReal.ofReal (K * r ^ (2 * β - 2)))
      ENNReal.ofReal_ne_top hr.1 ?_).trans_eq ?_
    · intro t
      rw [← mul_div_assoc]
      simpa only [m, P, dissipationTime_mass_apply β θ J U hθ (τ r) measurableSet_Icc] using hr.2 t
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [show 3 - (5 - 3 * β) = (2 * β - 2) + β by ring, Real.rpow_add hr0]
      ring
  constructor
  · exact hc.mono fun r h =>
      ne_of_lt (lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hlim : Tendsto (fun r => m r univ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (dissipationTime_tendsto P).comp hτ
  have hlim' : Tendsto (fun r => (K / ν) * (m r univ).toReal) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ((ENNReal.tendsto_toReal_zero_iff (fun r => measure_ne_top (m r) univ)).mpr hlim).const_mul
        (K / ν)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg measureReal_nonneg (Real.rpow_nonneg (le_of_lt hr) _)
  · filter_upwards [hc, self_mem_nhdsWithin] with r hr hr'
    have hr0 : 0 < r := hr'
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (m r) _)) hr
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at ht
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hr0 _)]
    exact ht.trans_eq (by ring)


private theorem volume_plane_four (x : ℝ × ℝ) (r : ℝ) :
    volume (closedBall x (4 * r)) = 16 * volume (closedBall x r) := by
  rcases x with ⟨a, b⟩
  rw [← closedBall_prod_same, ← closedBall_prod_same, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Measure.prod_prod]
  simp only [Real.volume_closedBall, show 2 * (4 * r) = 4 * (2 * r) by ring,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat]
  ring

/-- Spatial weak estimate at one earlier time. A distortion bound for measurable
covers of the image suffices. Neither S nor its image needs to be measurable.
The choice of radius at each bad center is arbitrary. -/
theorem moving_bad_slice_volume {S : Set (ℝ × ℝ)} {F : (ℝ × ℝ) → (ℝ × ℝ)}
    {L A : ℝ≥0∞} {ρ : ℝ} (m : Measure (ℝ × ℝ))
    (hF : ∀ T, MeasurableSet T → F '' S ⊆ T → volume S ≤ L * volume T)
    (hbad : ∀ x ∈ S, ∃ R : ℝ, 0 < R ∧ R ≤ ρ ∧
      volume (closedBall (F x) (2 * R)) ≤ A * m (closedBall (F x) (2 * R))) :
    volume S ≤ L * (16 * A) * m univ := by
  let b (p : (ℝ × ℝ) × ℝ) := closedBall (F p.1) (2 * p.2)
  let bad : Set ((ℝ × ℝ) × ℝ) :=
    {p | 0 < p.2 ∧ p.2 ≤ ρ ∧ volume (b p) ≤ A * m (b p)}
  obtain ⟨u, hus, hd, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall bad
      (fun p => F p.1) (fun p => 2 * p.2) (2 * ρ)
      (fun _ hp => mul_le_mul_of_nonneg_left hp.2.1 (by norm_num)) 4 (by norm_num)
  have hu : u.Countable := by
    apply hd.countable_of_nonempty_interior
    intro p hp
    exact ⟨F p.1, ball_subset_interior_closedBall
      (mem_ball_self (mul_pos (by norm_num) (hus hp).1))⟩
  have : Countable u := hu.to_subtype
  let B (p : u) := closedBall (F p.val.1) (4 * (2 * p.val.2))
  have hmeas : MeasurableSet (⋃ p : u, B p) :=
    MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet
  have hsub : F '' S ⊆ ⋃ p : u, B p := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨R, hR, hρ, hb⟩ := hbad x hx
    obtain ⟨p, hp, h⟩ := hcov (x, R) ⟨hR, hρ, hb⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, h (mem_closedBall_self (by positivity))⟩
  refine (hF _ hmeas hsub).trans ?_
  rw [mul_assoc L]
  apply mul_le_mul_right
  apply (measure_iUnion_le B).trans
  calc
    _ ≤ ∑' p : u, (16 * A) * m (b p.val) := by
      apply tsum_le_tsum
      intro p
      dsimp only [B]
      rw [volume_plane_four, mul_assoc]
      exact mul_le_mul_right (hus p.property).2.2 _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← measure_biUnion (μ := m) (f := b)
        hu hd (fun _ _ => isClosed_closedBall.measurableSet)]
      exact mul_le_mul_right (measure_mono (subset_univ _)) _

/-- Averages the spatial weak estimate. The factor 16 comes from enlarging
squares by four. The earlier time may select its own map of anchors, and no
joint measurability of the maps is assumed. -/
theorem moving_dissipation_window {S : Set (ℝ × ℝ)} {t r L ρ : ℝ}
    (hν : 0 < ν) (hr : 0 < r) (hL : 0 < L) (hK : 0 < K)
    (hbad : S.Nonempty →
      Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ⊆ J ∧
      ∀ᵐ u ∂volume.restrict (Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν)),
        ∃ F : (ℝ × ℝ) → (ℝ × ℝ),
          (∀ T, MeasurableSet T → F '' S ⊆ T →
            volume S ≤ ENNReal.ofReal L * volume T) ∧
          ∀ x ∈ S, ∃ R : ℝ, 0 < R ∧ R ≤ ρ ∧ closedBall (F x) (2 * R) ⊆ U ∧
            volume (closedBall (F x) (2 * R)) ≤ ENNReal.ofReal (K * r ^ (3 * β - 2)) *
              ∫⁻ y in closedBall (F x) (2 * R), dissipationSpatial β θ ρ u y) :
    volume S ≤ ENNReal.ofReal (L * 16 * K * ν * r ^ (2 * β - 2)) *
      ∫⁻ u in Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ∩ J,
        ∫⁻ y in U, dissipationSpatial β θ ρ u y := by
  rcases eq_empty_or_nonempty S with rfl | hn
  · simp
  let I := Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν)
  let H (u : ℝ) := ∫⁻ y in U, dissipationSpatial β θ ρ u y
  let A := ENNReal.ofReal L * (16 * ENNReal.ofReal (K * r ^ (3 * β - 2)))
  obtain ⟨hI, he⟩ := hbad hn
  have hab : ∀ᵐ u ∂volume.restrict I, volume S ≤ A * H u := by
    filter_upwards [he] with u hu
    obtain ⟨F, hF, hb⟩ := hu
    let m := (volume.restrict U).withDensity (dissipationSpatial β θ ρ u)
    have hm : m univ = H u := by
      unfold m
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← hm]
    refine moving_bad_slice_volume m hF (ρ := ρ)
      (A := ENNReal.ofReal (K * r ^ (3 * β - 2))) ?_
    intro x hx
    obtain ⟨R, hR, hρ, hU, h⟩ := hb x hx
    refine ⟨R, hR, hρ, ?_⟩
    unfold m
    rw [withDensity_apply _ isClosed_closedBall.measurableSet,
      Measure.restrict_restrict_of_subset hU]
    exact h
  have hlen : volume I = ENNReal.ofReal (r ^ β / ν) := by
    unfold I
    rw [Real.volume_Icc, show t - r ^ β / ν - (t - 2 * r ^ β / ν) = r ^ β / ν by ring]
  have hA : A ≠ ∞ := by unfold A; finiteness
  have hc : ENNReal.ofReal (L * 16 * K * ν * r ^ (2 * β - 2)) *
      ENNReal.ofReal (r ^ β / ν) = A := by
    rw [← ENNReal.ofReal_mul (by positivity), show
      L * 16 * K * ν * r ^ (2 * β - 2) * (r ^ β / ν) = L * (16 * (K * r ^ (3 * β - 2))) by
        rw [show 3 * β - 2 = (2 * β - 2) + β by ring, Real.rpow_add hr]
        field_simp]
    rw [ENNReal.ofReal_mul hL.le, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [inter_eq_left.mpr hI]
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_ne_zero_iff.mpr (div_pos (Real.rpow_pos_of_pos hr β) hν))
    ENNReal.ofReal_ne_top).mp
  rw [mul_right_comm (ENNReal.ofReal _), hc]
  rw [← hlen, ← setLIntegral_const, ← lintegral_const_mul' _ _ hA]
  exact lintegral_mono_ae hab

end Dissipation

section CriticalSobolev

/-- The averaged spatial oscillation with the ordinary arithmetic mean. -/
def meanOscillation (q : ℝ) (f : ℝ × ℝ → ℝ) (B : Set (ℝ × ℝ)) : ℝ :=
  ((∫ x in B, |f x - (∫ y in B, f y) / volume.real B| ^ q) / volume.real B) ^ (1 / q)

private theorem volume_plane_real (x : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = (2 * r)^2 := by
  rcases x with ⟨a, b⟩
  rw [← closedBall_prod_same, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_closedBall hr.le, Real.volume_real_closedBall hr.le, pow_two]

private theorem sub_square {c x : ℝ × ℝ} {R r : ℝ} (hr : 0 < r)
    (hle : r ≤ R) (hx : x ∈ closedBall c (2 * R)) :
    ∃ z, closedBall z (r / 2) ⊆ closedBall c (2 * R) ∩ closedBall x r := by
  let a := r / (4 * R)
  have hR : 0 < R := hr.trans_le hle
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hr, hle])
  have he : a * (2 * R) = r / 2 := by unfold a; field_simp; norm_num
  let z := x + a • (c - x)
  have hx' : ‖x - c‖ ≤ 2 * R := by simpa only [mem_closedBall, dist_eq_norm] using hx
  have hzx : dist z x ≤ r / 2 := by
    rw [dist_eq_norm, show z - x = a • (c - x) by simp [z],
      norm_smul, Real.norm_of_nonneg ha.le, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hx' ha.le).trans_eq he
  have hzc : dist z c ≤ 2 * R - r / 2 := by
    rw [dist_eq_norm, show z - c = (1 - a) • (x - c) by unfold z; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha')]
    apply (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ha')).trans_eq
    rw [sub_mul, one_mul, he]
  refine ⟨z, ?_⟩
  intro y hy
  have h := mem_closedBall.mp hy
  exact ⟨mem_closedBall.mpr ((dist_triangle y z c).trans (by linarith only [h, hzc])),
    mem_closedBall.mpr ((dist_triangle y z x).trans (by linarith only [h, hzx]))⟩

private theorem real_to_kernel {β ρ t A d : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hβ : 0 < β)
    (hd : 0 < d) (hρ : d ≤ 4 * ρ) (hsub : S ⊆ closedBall x d) (hA : 0 ≤ A)
    (hD : dissipationSpatial β θ ρ t x ≠ ∞) {f : ℝ × ℝ → ℝ}
    (hi : IntegrableOn f S) (hf : ∀ y ∈ S, f y ≤ A * (θ t x - θ t y) ^ 2) :
    (∫ y in S, f y) ≤ A * d ^ (2 + β) * (dissipationSpatial β θ ρ t x).toReal := by
  have hC : 0 ≤ A * d ^ (2 + β) := by positivity
  have he : ENNReal.ofReal (∫ y in S, f y) ≤ ENNReal.ofReal (A * d ^ (2 + β)) *
      dissipationSpatial β θ ρ t x := by
    have hip := Integrable.pos_part hi
    refine (ENNReal.ofReal_le_ofReal (integral_mono hi hip (fun y => le_max_left _ _))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun y => le_max_right _ _),
      dissipationSpatial_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (hsub.trans (closedBall_subset_closedBall hρ)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with y hy
    rw [dissipationValue, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    refine max_le ((hf y hy).trans ?_) (by positivity)
    by_cases hxy : x = y
    · subst y
      simp
    have hp : 0 < dist x y := dist_pos.mpr hxy
    have hdist : dist x y ≤ d := by rw [dist_comm]; exact mem_closedBall.mp (hsub hy)
    rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    calc
      _ ≤ A * (θ t x - θ t y)^2 * d ^ (2 + β) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hdist (by positivity)) (by positivity)
      _ = _ := by ring
  have ht := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)).mp he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at ht

private theorem power_factor {β q : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (he : 2 + q * (β / 2) = q) (x : ℝ) :
    |x| ^ q = x ^ 2 * (|x| ^ q) ^ (β / 2) := by
  rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x),
    ← Real.rpow_add_of_nonneg (abs_nonneg x) (by norm_num) (by positivity), he]

private theorem power_compare {β q : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (hq' : q ≤ 4) (he : 2 + q * (β / 2) = q) (x y : ℝ) :
    |x| ^ q - 16 * |y| ^ q ≤ 4 * (|x| ^ q) ^ (β / 2) * (x - y) ^ 2 := by
  rcases le_total |x| (2 * |y|) with h | h
  · have h1 := Real.rpow_le_rpow (abs_nonneg _) h hq.le
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
    have h2 : (2 : ℝ) ^ q ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq').trans_eq
        (by norm_num)
    exact le_trans (sub_nonpos.mpr (h1.trans
      (mul_le_mul_of_nonneg_right h2 (by positivity)))) (by positivity)
  · have hs : |x| ≤ 2 * |x - y| := by
      have hm := abs_add_le (x - y) y
      rw [sub_add_cancel] at hm
      linarith only [hm, h]
    have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, mul_pow, sq_abs] at hs'
    calc
      _ ≤ |x| ^ q := sub_le_self _ (by positivity)
      _ = x^2 * (|x| ^ q) ^ (β / 2) := power_factor hβ hq he x
      _ ≤ (2^2 * (x - y)^2) * (|x| ^ q) ^ (β / 2) :=
        mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = _ := by ring

private theorem scale_power {β T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r) :
    (T * r ^ 2) ^ (β / 2) = T ^ (β / 2) * r ^ β := by
  rw [Real.mul_rpow hT (sq_nonneg r), ← Real.rpow_two r,
    ← Real.rpow_mul hr.le, show 2 * (β / 2) = β by ring]

private theorem thirtytwo_power {β Q : ℝ} (hQ : 0 ≤ Q) (hb : β < 1) :
    (32 * Q) ^ (β / 2) ≤ 32 * Q ^ (β / 2) := by
  rw [Real.mul_rpow (by norm_num) hQ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 32)
    (show β / 2 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

variable {β q ρ t R : ℝ} {θ : ℝ → ℝ × ℝ → ℝ} {x c : ℝ × ℝ}

private theorem pointwise_poincare (hβ : 0 < β) (hR : 0 < R) (hρ : R ≤ ρ)
    (hx : x ∈ closedBall c (2 * R)) (hD : dissipationSpatial β θ ρ t x ≠ ∞)
    {w : ℝ × ℝ → ℝ} (hw : ∀ y, w x - w y = θ t x - θ t y)
    (hi : IntegrableOn w (closedBall c (2 * R))) (h0 : ∫ y in closedBall c (2 * R), w y = 0) :
    (w x)^2 ≤ (4 * R)^β * (dissipationSpatial β θ ρ t x).toReal := by
  let B := closedBall c (2 * R)
  have hsub : B ⊆ closedBall x (4 * R) := by
    intro y hy
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    rw [mem_closedBall, dist_comm]
    exact (dist_triangle_right x y c).trans (by linarith only [hx', hy'])
  have hic : IntegrableOn (fun _ => (w x)^2) B := integrableOn_const measure_closedBall_lt_top.ne
  have him := Integrable.const_mul hi (2 * w x)
  have h := real_to_kernel isClosed_closedBall.measurableSet hβ (by positivity)
    (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 4)) hsub zero_le_one hD
    (Integrable.sub hic him) (fun y _ => by
      change (w x)^2 - 2 * w x * w y ≤ 1 * (θ t x - θ t y)^2
      rw [← hw, one_mul]
      nlinarith [sq_nonneg (w y)])
  change (∫ y in closedBall c (2 * R), (w x)^2 - 2 * w x * w y) ≤ _ at h
  rw [integral_sub hic him, setIntegral_const, smul_eq_mul, integral_const_mul, h0,
    mul_zero, sub_zero, one_mul, volume_plane_real c (by positivity),
    show 2 * (2 * R) = 4 * R by ring,
    Real.rpow_add (by positivity : 0 < 4 * R), Real.rpow_two, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (4 * R)^2)).mp h

private theorem small_point {T Q D Z : ℝ} (hb : β < 1) (hβ : 0 < β) (hR : 0 < R)
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hsmall : T * R^2 ≤ 32 * Q)
    (hP : Z^2 ≤ (4 * R)^β * D) (he : T = Z^2 * T^(β/2)) :
    T ≤ 256 * Q^(β/2) * D := by
  have h0 : (4 : ℝ)^β ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hb.le).trans_eq
      (Real.rpow_one _)
  have h1 := (Real.rpow_le_rpow (mul_nonneg hT (sq_nonneg R)) hsmall
    (by positivity : 0 ≤ β/2)).trans (thirtytwo_power hQ hb)
  calc
    _ = Z^2 * T^(β/2) := he
    _ ≤ ((4*R)^β * D) * T^(β/2) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = 4^β * (T * R^2)^(β/2) * D := by
      rw [Real.mul_rpow (by norm_num) hR.le, scale_power hT hR]
      ring
    _ ≤ 4 * (32 * Q^(β/2)) * D := mul_le_mul_of_nonneg_right
      (mul_le_mul h0 h1 (by positivity) (by norm_num)) hD
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hD

private theorem large_point {T Q D r : ℝ} (hb : β < 1) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hr : 0 < r) (he : T * r^2 = 32 * Q)
    (h : r^2 * T - 16 * Q ≤ 4 * T^(β/2) * r^(2 + β) * D) :
    T ≤ 256 * Q^(β/2) * D := by
  apply (mul_le_mul_iff_left₀ (pow_pos hr 2)).mp
  calc
    _ ≤ 8 * (T * r^2)^(β/2) * D * r^2 := by
      rw [scale_power hT hr]
      rw [Real.rpow_add hr, Real.rpow_two] at h
      linarith only [he, h]
    _ ≤ 8 * (32 * Q^(β/2)) * D * r^2 := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (thirtytwo_power hQ hb) (by norm_num)) hD) (sq_nonneg _)
    _ = _ := by ring

private theorem critical_point (hβ : 0 < β) (hb : β < 1) (hq : 0 < q) (hq' : q ≤ 4)
    (he : 2 + q * (β / 2) = q) (hR : 0 < R) (hρ : R ≤ ρ)
    (hx : x ∈ closedBall c (2 * R)) (hD : dissipationSpatial β θ ρ t x ≠ ∞)
    {w : ℝ × ℝ → ℝ} (hw : ∀ y, w x - w y = θ t x - θ t y)
    (hi : IntegrableOn w (closedBall c (2 * R))) (h0 : ∫ y in closedBall c (2 * R), w y = 0)
    (hg : IntegrableOn (fun y => |w y|^q) (closedBall c (2 * R)))
    (hQ : 0 < ∫ y in closedBall c (2 * R), |w y|^q) :
    |w x|^q ≤ 256 * (∫ y in closedBall c (2 * R), |w y|^q)^(β/2) *
      (dissipationSpatial β θ ρ t x).toReal := by
  let T := |w x|^q
  let Q := ∫ y in closedBall c (2 * R), |w y|^q
  rcases le_or_gt (T * R^2) (32 * Q) with h | h
  · exact small_point hb hβ hR (by positivity) hQ.le ENNReal.toReal_nonneg h
      (pointwise_poincare hβ hR hρ hx hD hw hi h0) (power_factor hβ hq he _)
  have hQ0 : 0 < Q := hQ
  have hT : 0 < T := pos_of_mul_pos_left (lt_trans (by positivity) h) (sq_nonneg _)
  let r := Real.sqrt (32 * Q / T)
  have hr : 0 < r := by unfold r; positivity
  have hrsq : r^2 = 32 * Q / T := Real.sq_sqrt (by positivity)
  have hrR : r ≤ R := by
    apply (sq_le_sq₀ hr.le hR.le).mp
    rw [hrsq, div_le_iff₀ hT, mul_comm _ T]
    exact h.le
  have heq : T * r^2 = 32 * Q := by rw [hrsq, mul_div_cancel₀ _ hT.ne']
  obtain ⟨z, hz⟩ := sub_square hr hrR hx
  let B := closedBall z (r / 2)
  have hsub : B ⊆ closedBall c (2 * R) := hz.trans inter_subset_left
  have hsub' : B ⊆ closedBall x r := hz.trans inter_subset_right
  have hqB : (∫ y in B, |w y|^q) ≤ Q :=
    setIntegral_mono_set hg (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)
      (ae_of_all _ fun _ h => hsub h)
  have hic : IntegrableOn (fun _ => T) B := integrableOn_const measure_closedBall_lt_top.ne
  have him := Integrable.const_mul (hg.mono_set hsub) 16
  have h' := real_to_kernel isClosed_closedBall.measurableSet hβ hr
    (by linarith only [hr, hrR, hρ]) hsub' (by positivity : 0 ≤ 4 * T^(β/2)) hD
    (Integrable.sub hic him) (fun y _ => by
      rw [← hw]
      exact power_compare hβ hq hq' he _ _)
  change (∫ y in B, T - 16 * |w y|^q) ≤ _ at h'
  rw [integral_sub hic him, setIntegral_const, smul_eq_mul, integral_const_mul] at h'
  have hvol : volume.real B = r ^ 2 := by
    unfold B
    rw [volume_plane_real z (by positivity), show 2 * (r/2) = r by ring]
  rw [hvol] at h'
  exact large_point hb hT.le hQ0.le ENNReal.toReal_nonneg hr heq
    ((sub_le_sub_left (mul_le_mul_of_nonneg_left hqB (by norm_num : (0 : ℝ) ≤ 16)) _).trans h')

private theorem bound_mean {B : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hfin : volume B < ∞) (hV : 0 < volume.real B) (hf : ∀ᵐ y ∂volume, |f y| ≤ M) :
    |(∫ y in B, f y) / volume.real B| ≤ M := by
  rw [abs_div, abs_of_pos hV, div_le_iff₀ hV]
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae (f := f) (C := M) hfin ?_
  simpa only [Real.norm_eq_abs] using ae_restrict_of_ae (s := B) hf

/-- Uniform bound on the spatial oscillation about the mean. -/
theorem meanOscillation_le_ae {f : ℝ × ℝ → ℝ} {M : ℝ} (hq : 0 < q)
    (hR : 0 < R) (hf : ∀ᵐ y ∂volume, |f y| ≤ M) :
    meanOscillation q f (closedBall x (2 * R)) ≤ 2 * M := by
  let B := closedBall x (2 * R)
  have hfin : volume B < ∞ := measure_closedBall_lt_top
  have hV : 0 < volume.real B := by
    unfold B
    rw [volume_plane_real x (by positivity)]
    positivity
  let a := (∫ y in B, f y) / volume.real B
  have ha : |a| ≤ M := bound_mean hfin hV hf
  have hM := (abs_nonneg a).trans ha
  have h0 : ∀ᵐ y ∂volume, |f y - a| ≤ 2 * M := by
    filter_upwards [hf] with y hy
    exact (abs_sub (f y) a).trans (by linarith only [hy, ha])
  have h1 : (∫ y in B, |f y - a| ^ q) ≤ (2 * M)^q * volume.real B := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae' (f := fun y => |f y - a| ^ q) hfin ?_
    filter_upwards [h0] with y hy
    intro _
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy hq.le
  have h2 : 0 ≤ ∫ y in B, |f y - a| ^ q :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have h3 := Real.rpow_le_rpow (div_nonneg h2 hV.le) ((div_le_iff₀ hV).mpr h1)
    (by positivity : 0 ≤ 1 / q)
  exact h3.trans_eq (by rw [one_div, Real.rpow_rpow_inv (by positivity) hq.ne'])

theorem meanOscillation_le {f : ℝ × ℝ → ℝ} {M : ℝ} (hq : 0 < q)
    (hR : 0 < R) (hf : ∀ y, |f y| ≤ M) :
    meanOscillation q f (closedBall x (2 * R)) ≤ 2 * M :=
  meanOscillation_le_ae hq hR (ae_of_all _ hf)

private theorem oscillation_finish {Q V D : ℝ} (hb : β < 1) (hq : q = 4 / (2 - β))
    (hQ : 0 < Q) (hR : 0 < R) (hV : R^2 ≤ V)
    (h : Q ≤ 256 * Q^(β/2) * D) :
    ((Q / V) ^ (1 / q)) ^ 2 ≤ 256 * R ^ (β - 2) * D := by
  have h2 : 0 < 2 - β := by linarith
  have hV' : 0 < V := (pow_pos hR 2).trans_le hV
  have he : 1 / q * 2 = 1 - β / 2 := by rw [hq]; field_simp; ring
  have hQ' : Q^(1 - β / 2) ≤ 256 * D := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hQ (β / 2))).mp
    rw [← Real.rpow_add hQ, sub_add_cancel, Real.rpow_one]
    exact h.trans_eq (by ring)
  rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : 0 ≤ Q/V), he]
  apply (Real.rpow_le_rpow (by positivity : 0 ≤ Q/V)
    (div_le_div_of_nonneg_left hQ.le (pow_pos hR 2) hV) (by linarith : 0 ≤ 1 - β/2)).trans
  rw [Real.div_rpow hQ.le (sq_nonneg _), ← Real.rpow_two R, ← Real.rpow_mul hR.le,
    div_eq_mul_inv, ← Real.rpow_neg hR.le, show -(2 * (1 - β / 2)) = β - 2 by ring]
  exact (mul_le_mul_of_nonneg_right hQ' (by positivity)).trans_eq (by ring)

private theorem critical_integral (hβ : 0 < β) (hb : β < 1) (hq : 0 < q) (hq' : q ≤ 4)
    (he : 2 + q * (β / 2) = q) (hR : 0 < R) (hρ : R ≤ ρ)
    {w : ℝ × ℝ → ℝ} (hw : ∀ x y, w x - w y = θ t x - θ t y)
    (hi : IntegrableOn w (closedBall c (2 * R))) (h0 : ∫ y in closedBall c (2 * R), w y = 0)
    (hg : IntegrableOn (fun y => |w y|^q) (closedBall c (2 * R)))
    (hQ : 0 < ∫ y in closedBall c (2 * R), |w y|^q) :
    ENNReal.ofReal (∫ y in closedBall c (2 * R), |w y|^q) ≤
      ENNReal.ofReal (256 * (∫ y in closedBall c (2 * R), |w y|^q)^(β/2)) *
        ∫⁻ y in closedBall c (2 * R), dissipationSpatial β θ ρ t y := by
  let Q := ∫ y in closedBall c (2 * R), |w y|^q
  have hC : 0 < 256 * Q^(β/2) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hQ _)
  rw [ofReal_integral_eq_lintegral_ofReal hg
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
  by_cases hD : dissipationSpatial β θ ρ t x = ∞
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)]
    exact le_top
  exact (ENNReal.ofReal_le_ofReal
    (critical_point hβ hb hq hq' he hR hρ hx hD (hw x) hi h0 hg hQ)).trans_eq
      (by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hD])

/-- Local fractional Sobolev inequality at the critical exponent on a square.
The integral uses only pairs at separation at most four times its half scale R.
No smooth extension of the function outside the square is needed. -/
theorem critical_oscillation_bound_ae (β : ℝ) (θ : ℝ → ℝ × ℝ → ℝ) {q R ρ t M : ℝ}
    {x : ℝ × ℝ} (hβ : 0 < β) (hb : β < 1) (hq : q = 4 / (2 - β)) (hR : 0 < R)
    (hρ : R ≤ ρ) (hθ : Measurable (θ t)) (hM : ∀ᵐ y ∂volume, |θ t y| ≤ M) :
    ENNReal.ofReal ((meanOscillation q (θ t) (closedBall x (2 * R)))^2) ≤
      ENNReal.ofReal (256 * R ^ (β - 2)) *
        ∫⁻ y in closedBall x (2 * R), dissipationSpatial β θ ρ t y := by
  let B := closedBall x (2 * R)
  let a := (∫ y in B, θ t y) / volume.real B
  let w (y) := θ t y - a
  let Q := ∫ y in B, |w y|^q
  let D := ∫⁻ y in B, dissipationSpatial β θ ρ t y
  have h2 : 0 < 2 - β := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq4 : q ≤ 4 := by rw [hq, div_le_iff₀ h2]; linarith
  have he : 2 + q * (β / 2) = q := by rw [hq]; field_simp; ring
  have hfin : volume B < ∞ := measure_closedBall_lt_top
  have hV : R^2 ≤ volume.real B := by
    unfold B
    rw [volume_plane_real x (by positivity)]
    exact pow_le_pow_left₀ hR.le (by linarith) 2
  have hV' : 0 < volume.real B := (pow_pos hR _).trans_le hV
  have ha : |a| ≤ M := bound_mean hfin hV' hM
  have hw : ∀ᵐ y ∂volume, |w y| ≤ 2 * M := by
    filter_upwards [hM] with y hy
    unfold w
    exact (abs_sub (θ t y) a).trans (by linarith only [hy, ha])
  have hm : Measurable w := hθ.sub measurable_const
  have hi : IntegrableOn w B :=
    Integrable.mono' (integrableOn_const (C := 2 * M) hfin.ne) hm.aestronglyMeasurable
      (ae_restrict_of_ae hw)
  have hf : IntegrableOn (θ t) B :=
    Integrable.mono' (integrableOn_const (C := M) hfin.ne) hθ.aestronglyMeasurable
      (ae_restrict_of_ae hM)
  have h0 : ∫ y in B, w y = 0 := by
    unfold w a
    rw [integral_sub hf (integrableOn_const hfin.ne), setIntegral_const, smul_eq_mul,
      mul_div_cancel₀ _ hV'.ne', sub_self]
  have hg : IntegrableOn (fun y => |w y|^q) B := by
    have hmg : Measurable (fun y => |w y| ^ q) := by
      simpa only [Real.norm_eq_abs] using hm.norm.pow_const q
    refine Integrable.mono' (integrableOn_const (C := (2 * M)^q) hfin.ne)
      hmg.aestronglyMeasurable (ae_restrict_of_ae ?_)
    filter_upwards [hw] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy hq0.le
  have hQ : 0 ≤ Q := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  change ENNReal.ofReal (((Q / volume.real B) ^ (1 / q)) ^ 2) ≤
    ENNReal.ofReal (256 * R ^ (β - 2)) * D
  rcases hQ.eq_or_lt with hQ0 | hQ0
  · rw [← hQ0, zero_div, Real.zero_rpow (by positivity : (1 : ℝ) / q ≠ 0)]
    simp
  have hC : 0 < 256 * R ^ (β - 2) := by positivity
  by_cases hD : D = ∞
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)]
    exact le_top
  have hu := critical_integral hβ hb hq0 hq4 he hR hρ
    (θ := θ) (t := t) (w := w) (fun y z => by unfold w; ring) hi h0 hg hQ0
  have hv : Q ≤ 256 * Q^(β/2) * D.toReal := by
    have h' := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)).mp hu
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (show 0 ≤ 256 * Q^(β/2) by positivity)] at h'
  exact (ENNReal.ofReal_le_ofReal (oscillation_finish hb hq hQ0 hR hV hv)).trans_eq
    (by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hD])

theorem critical_oscillation_bound (β : ℝ) (θ : ℝ → ℝ × ℝ → ℝ) {q R ρ t M : ℝ}
    {x : ℝ × ℝ} (hβ : 0 < β) (hb : β < 1) (hq : q = 4 / (2 - β)) (hR : 0 < R)
    (hρ : R ≤ ρ) (hθ : Measurable (θ t)) (hM : ∀ y, |θ t y| ≤ M) :
    ENNReal.ofReal ((meanOscillation q (θ t) (closedBall x (2 * R)))^2) ≤
      ENNReal.ofReal (256 * R ^ (β - 2)) *
        ∫⁻ y in closedBall x (2 * R), dissipationSpatial β θ ρ t y :=
  critical_oscillation_bound_ae β θ hβ hb hq hR hρ hθ (ae_of_all _ hM)

end CriticalSobolev


section Comparison

theorem zero_content_of_ratio {S : Set (ℝ × ℝ)} {s : ℝ}
    (h : Tendsto (fun r => volume (thickening r S) / ENNReal.ofReal (r ^ (2 - s)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      volume (thickening r S) ≤ ENNReal.ofReal (ε * r ^ (2 - s)) := by
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)),
    self_mem_nhdsWithin] with r hr hr0
  rw [ENNReal.ofReal_mul hε.le]
  exact (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hr0 _))
    ENNReal.ofReal_ne_top).mp (le_of_lt hr)

private theorem euclidean_length_control {h : ℝ × ℝ} (hh : h ≠ 0) :
    0 < Real.sqrt (h.1^2 + h.2^2) ∧ Real.sqrt (h.1^2 + h.2^2) ≤ 2 * ‖h‖ := by
  constructor
  · rw [Real.sqrt_pos]
    by_contra! h0
    apply hh
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [sq_nonneg h.1, sq_nonneg h.2]
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le h) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le h) 2
    rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
    nlinarith [sq_nonneg ‖h‖]

/-- Comparison with the Euclidean kernel used in the equation. -/
theorem dissipationValue_le_euclidean (β : ℝ) (θ : ℝ → ℝ × ℝ → ℝ)
    (hβ : 0 < β) (t : ℝ) (x h : ℝ × ℝ) :
    dissipationValue β θ (t, x, x + h) ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 + β)) *
      ENNReal.ofReal ((θ t (x + h) - θ t x)^2 *
        Real.sqrt (h.1^2 + h.2^2) ^ (-(2 + β))) := by
  by_cases hh : h = 0
  · subst h
    simp [dissipationValue]
  obtain ⟨hp, hle⟩ := euclidean_length_control hh
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hd : dist x (x + h) = ‖h‖ := by rw [dist_eq_norm]; simp
  have he := Real.rpow_le_rpow hp.le hle (by positivity : 0 ≤ 2 + β)
  rw [Real.mul_rpow (by norm_num) hn.le] at he
  rw [dissipationValue, hd, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg hp.le, ← div_eq_mul_inv, ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hp _)]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq
  ring

/-- Euclidean total difference energy on a slab controls the product-metric
energy used in all counting estimates. -/
theorem dissipation_finite_of_euclidean (β : ℝ) (θ : ℝ → ℝ × ℝ → ℝ)
    (J : Set ℝ) (U : Set (ℝ × ℝ)) (hβ : 0 < β) (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ z in J ×ˢ U, ∫⁻ h : ℝ × ℝ, ENNReal.ofReal
      ((θ z.1 (z.2 + h) - θ z.1 z.2)^2 * Real.sqrt (h.1^2 + h.2^2) ^ (-(2 + β)))) < ⊤) :
    (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞ := by
  let f (z : ℝ × ℝ × ℝ) := ∫⁻ y, dissipationValue β θ (z.1, z.2, y)
  have hmeas : Measurable f :=
    ((measurable_dissipationValue β θ hθ).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  have hprod := setLIntegral_prod (μ := volume) (ν := volume) (s := J) (t := U)
    f hmeas.aemeasurable
  rw [← Measure.volume_eq_prod] at hprod
  change (∫⁻ t in J, ∫⁻ x in U, f (t, x)) ≠ ∞
  rw [← hprod]
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
    (ENNReal.ofReal_lt_top (r := (2 : ℝ) ^ (2 + β))) hE))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  dsimp only [f]
  rw [← lintegral_add_left_eq_self (fun y => dissipationValue β θ (z.1, z.2, y)) z.2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun h => dissipationValue_le_euclidean β θ hβ z.1 z.2 h

end Comparison

end PartialSQG
