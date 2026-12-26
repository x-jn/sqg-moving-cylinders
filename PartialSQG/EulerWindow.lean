/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EulerExact
public import PartialSQG.Cover
public import PartialSQG.Density
public import PartialSQG.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From trajectories and a local oscillation criterion to moving-window counts

A pointwise regularity criterion along exact integral paths suffices for
all geometric conclusions. Derivatives of the velocity are required only
at a fixed positive spatial scale. No choice of paths depending jointly
measurably on space, time and scale appears.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- The failed spatial tests along a family of maps with at most L distortion
of preimage area. The family need not be jointly measurable. -/
def failedWindow (β ν ξ b δ L : ℝ) (θ : ℝ → ℝ × ℝ → ℝ)
    (J : Set ℝ) (U : Set (ℝ × ℝ)) (r t : ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  S.Nonempty →
    Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ⊆ J ∧
    ∀ᵐ u ∂volume.restrict (Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν)),
      ∃ F : (ℝ × ℝ) → (ℝ × ℝ),
        (∀ T, MeasurableSet T → F '' S ⊆ T → volume S ≤ ENNReal.ofReal L * volume T) ∧
        ∀ x ∈ S, closedBall (F x) (2 * r ^ sliceCutoffExponent β ξ b) ⊆ U ∧
          ∃ R : ℝ, 0 < R ∧ sliceThreshold β ξ b δ r R ≤
            meanOscillation (4 / (2 - β)) (θ u) (closedBall (F x) (2 * R))

variable {β ν ξ b δ L M c s : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
  {J : Set ℝ} {U : Set (ℝ × ℝ)} {K : Set (ℝ × ℝ × ℝ)}

/-- The same cutoff handles all radii at every anchor, including β = 2/3. -/
theorem failedWindow_bound (hβ : 2 / 3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (hξ : 0 < ξ) (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L)
    (hθ : Measurable (Function.uncurry θ))
    (hM : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t S, failedWindow β ν ξ b δ L θ J U r t S →
      volume S ≤ ENNReal.ofReal (L * 16 * (16 * 256 / δ ^ 2) * ν * r ^ (2 * β - 2)) *
        ∫⁻ u in Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ∩ J,
          ∫⁻ y in U, dissipationSpatial β θ (r ^ sliceCutoffExponent β ξ b) u y := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hq : 0 < 4 / (2 - β) := div_pos (by norm_num) (by linarith only [hβ'])
  filter_upwards [large_slice_test_excluded hβ hξ hb hδ M, self_mem_nhdsWithin] with r he hr
  intro t S hS
  refine moving_dissipation_window β θ J U hν hr hL
    (show 0 < 16 * 256 / δ ^ 2 by positivity) ?_
  intro hn
  obtain ⟨hIJ, hF⟩ := hS hn
  refine ⟨hIJ, ?_⟩
  filter_upwards [hF, ae_mono (Measure.restrict_mono hIJ le_rfl) hM] with u hFu hMu
  obtain ⟨F, hd, hfail⟩ := hFu
  refine ⟨F, hd, ?_⟩
  intro x hx
  obtain ⟨hu, R, hR, hbad⟩ := hfail x hx
  have hρ := (he R _ hR (meanOscillation_le_ae hq hR hMu) hbad).le
  refine ⟨R, hR, hρ, (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left hρ (by norm_num))).trans hu, ?_⟩
  exact slice_test_charge (F x) hr hR hδ hbad
    (critical_oscillation_bound_ae β θ hβ0 hβ' rfl hR hρ
      (hθ.comp (measurable_prodMk_left (x := u))) hMu)

/-- The anchor family itself need not be measurable. It suffices to charge
its interior, since both kinds of neighborhoods are open. -/
theorem dimensions_of_failedWindows {B : ℝ → Set (ℝ × ℝ × ℝ)}
    (hK : Bornology.IsBounded K) (hβ : 2 / 3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (hξ : 0 < ξ) (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < c)
    (hθ : Measurable (Function.uncurry θ))
    (hM : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M)
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t,
      failedWindow β ν ξ b δ L θ J U r t (Prod.mk t ⁻¹' interior (B r)))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r)
    (hloc : ∀ᵐ x ∂Measure.hausdorffMeasure (5 - 3 * β), x ∈ K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball x (c * r) ⊆ B r) :
    Measure.hausdorffMeasure (5 - 3 * β) K = 0 ∧ upperBoxDim K ≤ 5 - 3 * β ∧
      Tendsto (fun r : ℝ => ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ (5 - 3 * β) /
        Real.log (Real.exp 1 / r) ^ (3 - (5 - 3 * β))) (𝓝[>] 0) (𝓝 0) := by
  have hcst : 0 < L * 16 * (16 * 256 / δ ^ 2) * ν := by positivity
  have hwin := failedWindow_bound (U := U) hβ hβ' hν hξ hb hδ hL hθ hM
  have ht := sliceCutoff_tendsto (by linarith only [hβ] : 0 < β) hξ hb
  have hcoun := anchor_dissipation_count β θ J U hν hcst ht hθ hE
    (fun r => interior (B r)) (by
      filter_upwards [hf, hwin] with r hf' hwin'
      exact ⟨isOpen_interior.measurableSet, fun t => hwin' t _ (hf' t)⟩)
  have hlog' := hlog.mono fun _ h => interior_maximal h isOpen_thickening
  have hd : 0 < 5 - 3 * β := by linarith only [hβ']
  refine ⟨hausdorff_zero_of_local_anchors hK hd hcoun.1 hcoun.2 ?_,
    upperBoxDim_le_of_log_anchors hK hd hc hcoun.1 hcoun.2 hlog',
    coveringNumber_log_content hK hc hcoun.1 hcoun.2 hlog'⟩
  filter_upwards [hloc] with x hx
  intro h
  obtain ⟨c', hc', hm⟩ := hx h
  exact ⟨c', hc', hm.mono fun _ h' => interior_maximal h' isOpen_ball⟩

theorem sections_of_failedWindows (S : ℝ → Set (ℝ × ℝ))
    (hβ : 2 / 3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (hξ : 0 < ξ) (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < c)
    (hθ : Measurable (Function.uncurry θ))
    (hM : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M)
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t,
      failedWindow β ν ξ b δ L θ J U r t (thickening (c * r) (S t))) :
    (∀ᵐ t ∂volume, Tendsto
      (fun r => volume (thickening r (S t)) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      ∀ s : ℝ, s < 4 - 2 * β → ∀ᵐ t ∂Measure.hausdorffMeasure ((4 - 2 * β - s) / β),
        Tendsto (fun r => volume (thickening r (S t)) / ENNReal.ofReal (r ^ (2 - s)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hcst : 0 < L * 16 * (16 * 256 / δ ^ 2) * ν := by positivity
  have hwin := failedWindow_bound (U := U) hβ hβ' hν hξ hb hδ hL hθ hM
  have ht := (sliceCutoff_tendsto hβ0 hξ hb).mono_right nhdsWithin_le_nhds
  have hcount := (hf.and hwin).mono fun _ h t => h.2 t _ (h.1 t)
  exact ⟨slice_dissipation_volume_ae β θ J U hβ0 hν hc hcst ht hθ hE S hcount,
    fun _ hs => slice_dissipation_ae β θ J U hβ0 hν hs hc hcst ht hθ hE S hcount⟩

end PartialSQG

namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {β ν ξ b δ L M c ε C σ D : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
  {J : Set ℝ} {U : Set (ℝ × ℝ)} {K Ω : Set (ℝ × ℝ × ℝ)}
  {B : ℝ → Set (ℝ × ℝ × ℝ)}
  {A : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ × ℝ}

theorem section_subset_of_avoidance {V : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ}
    {r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hgood : ∀ z ∈ K, ∀ w ∈ ball z r, w ∉ B r → avoidsInTubeApprox V β c r ε w z)
    (t : ℝ) :
    thickening (min 1 c * r) (Prod.mk t ⁻¹' K) ⊆ Prod.mk t ⁻¹' B r := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  have hr' : dist x y < r := hxy.trans_le
    ((mul_le_mul_of_nonneg_right (min_le_left 1 c) hr.le).trans_eq (one_mul _))
  have hnear : (t,x) ∈ ball (t,y) r := by
    rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hr, hr'⟩
  by_contra h
  obtain ⟨X, v, hi, _, _, _, _, hsep⟩ := hgood (t,y) hy (t,x) hnear h
    (by change dist t t < c * r ^ β; rw [dist_self]; positivity)
  change X t = x at hi
  change c * r ≤ dist (X t) y at hsep
  rw [hi] at hsep
  exact hxy.not_ge ((mul_le_mul_of_nonneg_right (min_le_right 1 c) hr.le).trans hsep)

/-- Conditional moving-cylinder criterion. The failed tests and good
tube separation are hypotheses, while all volume and covering claims
are conclusions, including the almost-everywhere time sections. -/
theorem geometry_of_moving_tests
    (hK : Bornology.IsBounded K) (hβ : 2 / 3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (hξ : 0 < ξ) (hb : 0 < b) (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < c) (hε : 0 ≤ ε)
    (hθ : Measurable (Function.uncurry θ))
    (hM : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M)
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (htests : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, ∀ S ⊆ Prod.mk t ⁻¹' B r,
      failedWindow β ν ξ b δ L θ J U r t S)
    (hD : 0 ≤ D) (hw : speedWeight D A) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω)
    (hv : IntegrableOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2) Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ))
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hgap : σ < 2 - 2 * β)
    (hspike : ∀ z ∈ K, ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u, y) ∈ ball z (4 * R) →
      ∃ F : ℝ → ℝ × ℝ, F u = speedJump (speedAverage A f) R u y ∧
        (∀ᵐ s ∂volume.restrict (Icc u (u + R)), F s = speedJump (speedAverage A f) R s y) ∧
        ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
          ‖F s - F s'‖ ≤ C * R ^ (-1 - σ) * |s - s'|)
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ K, ∀ᵐ s, ∀ y,
      (s, y) ∈ ball z (4 * r) → ‖speedAverage A f r s y‖ ≤ C * Real.log (Real.exp 1 / r))
    (hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ K, ∀ w ∈ ball z r,
      w ∉ B r → avoidsInTubeApprox (speedAverage A f) β c r ε w z) :
    (Measure.hausdorffMeasure (5 - 3 * β) K = 0 ∧ upperBoxDim K ≤ 5 - 3 * β ∧
      Tendsto (fun r : ℝ => ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ (5 - 3 * β) /
        Real.log (Real.exp 1 / r) ^ (3 - (5 - 3 * β))) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ᵐ t ∂volume, Tendsto
      (fun r => volume (thickening r (Prod.mk t ⁻¹' K)) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ∀ s : ℝ, s < 4 - 2 * β → ∀ᵐ t ∂Measure.hausdorffMeasure ((4 - 2 * β - s) / β),
      Tendsto (fun r => volume (thickening r (Prod.mk t ⁻¹' K)) / ENNReal.ofReal (r ^ (2 - s)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨k, hk, hnear⟩ := speed_log_anchors_approx hβ'.le hC hε hc hlog hgood
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  obtain ⟨ℓ, hℓ, hd⟩ := exists_between
    (show 3 - β + σ < 5 - 3 * β by linarith only [hgap])
  have : IsFiniteMeasure (speedMass (speedDensity β f Ω)) :=
    speedDensity_finite hΩ.measurableSet hp
  have hden := density_bound_ae (speedMass (speedDensity β f Ω))
    (by linarith only [hℓ, hβ', hσ] : 0 < ℓ) hd (by norm_num : (0 : ℝ) < 10)
  constructor
  · refine dimensions_of_failedWindows hK hβ hβ' hν hξ hb hδ hL hk hθ hM hE ?_ hnear ?_
    · filter_upwards [htests] with r ht
      exact fun t => ht t _ (preimage_mono interior_subset)
    · filter_upwards [hden] with z hz
      intro hzK
      obtain ⟨m, hm, hv'⟩ := speed_average_local_at_ae hβ0 hD hw hΩ (hsub hzK)
        hv hp hC hσ hℓ hz (hspike z hzK) (hlog.mono fun _ h => h z hzK)
      exact speed_local_anchors_approx hβ'.le hm hε hc hv'
        (hgood.mono fun _ h => h z hzK)
  · refine sections_of_failedWindows (fun t => Prod.mk t ⁻¹' K) hβ hβ' hν hξ hb hδ hL
      (lt_min zero_lt_one hc) hθ hM hE ?_
    filter_upwards [htests, hgood, self_mem_nhdsWithin] with r ht hg hr
    exact fun t => ht t _ (section_subset_of_avoidance hc hr hg t)

end PartialSQG


namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {β ν ξ b δ c r ε M t : ℝ} {θ : Scalar} {I J : Set ℝ} {U : Set X} {K : Set Z}
  {V : ℝ → EulerDrift} {B : EulerDrift}

/-- The time extent in either direction around an anchor. -/
def eulerSpan (β ν r : ℝ) := 2 * r ^ β / ν

/-- The closed observation interval, with half the length of a half-cylinder. -/
def eulerObservation (β ν r t : ℝ) :=
  Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν)

/-- The admissible anchors for which no exact path avoids all points of K.
No measurability of this set is required. -/
def eulerBadAnchors (K : Set Z) (B : EulerDrift) (β ν c r M : ℝ) : Set Z :=
  {w | w ∈ thickening r K ∧ ¬ ∃ Y : ℝ → X, Y w.1 = w.2 ∧
    EulerTrajectory B (w.1 - eulerSpan β ν r) (w.1 + eulerSpan β ν r) 0 M Y ∧
    ∀ z ∈ K, dist w.1 z.1 < c * r ^ β → c * r ≤ dist (Y z.1) z.2}

/-- Bounds on the prescribed drift at one scale, in a local region
large enough for all anchors at the given time. V is the speed field
used to test the spatial and temporal neighborhoods. -/
def eulerWindowBounds (K : Set Z) (J : Set ℝ) (U : Set X)
    (B : EulerDrift) (V : ℝ → EulerDrift) (β ν ξ b r M ε : ℝ) : Prop :=
  ∀ t : ℝ, (Prod.mk t ⁻¹' thickening r K).Nonempty →
    eulerObservation β ν r t ⊆ J ∧ ∃ (o : X) (R L : ℝ) (D : EulerGradient),
      EulerBounds B D (t - eulerSpan β ν r) (t + eulerSpan β ν r) o R M L ∧
      (∀ x : X, (t,x) ∈ thickening r K → dist x o + M * eulerSpan β ν r < R) ∧
      (∀ y ∈ ball o R, closedBall y (2 * r ^ sliceCutoffExponent β ξ b) ⊆ U) ∧
      ∀ᵐ s ∂volume.restrict (uIcc (t - eulerSpan β ν r) (t + eulerSpan β ν r)),
        ∀ y ∈ ball o R, ‖B s y - V r s y‖ ≤ ε

/-- The analytic implication needed at a single scale. The earlier
observation times are common to all spatial positions and trajectories.
The input tests only the scalar oscillation at the earlier slice. -/
def eulerTubeCriterion (K : Set Z) (θ : Scalar) (B : EulerDrift)
    (β ν ξ b δ c r M : ℝ) : Prop :=
  ∀ t : ℝ, ∀ᵐ u ∂volume.restrict (eulerObservation β ν r t),
    ∀ Y : ℝ → X, (t,Y t) ∈ thickening r K →
      EulerTrajectory B (t - eulerSpan β ν r) (t + eulerSpan β ν r) 0 M Y →
      (∀ R : ℝ, 0 < R → meanOscillation (4 / (2 - β)) (θ u)
        (closedBall (Y u) (2 * R)) < sliceThreshold β ξ b δ r R) →
      ∀ z ∈ K, dist t z.1 < c * r ^ β → dist (Y z.1) z.2 < c * r → holderAt β θ z

private theorem euler_middle (hν : 0 < ν) (hr : 0 < r) :
    t ∈ uIcc (t - eulerSpan β ν r) (t + eulerSpan β ν r) := by
  have h : 0 < eulerSpan β ν r := by unfold eulerSpan; positivity
  exact mem_uIcc.mpr (.inl ⟨sub_le_self _ h.le, le_add_of_nonneg_right h.le⟩)

/-- Every singular anchor set pays for a failed test under the same
area-preserving family of trajectories. -/
theorem failedWindow_of_euler (hK : K ⊆ singular I β θ)
    (hν : 0 < ν) (hr : 0 < r) (he : eulerWindowBounds K J U B V β ν ξ b r M ε)
    (htube : eulerTubeCriterion K θ B β ν ξ b δ c r M)
    (t : ℝ) (S : Set X) (hS : S ⊆ Prod.mk t ⁻¹' eulerBadAnchors K B β ν c r M) :
    failedWindow β ν ξ b δ 1 θ J U r t S := by
  intro hn
  have hnear (x : X) (hx : x ∈ S) : (t,x) ∈ thickening r K := (hS hx).1
  obtain ⟨hJ,o,R,L,D,hB,hroom,hU,_⟩ := he t (hn.mono (fun _ hx => hnear _ hx))
  have hspan : 0 < eulerSpan β ν r := by unfold eulerSpan; positivity
  have ht := euler_middle (t := t) (β := β) hν hr
  obtain ⟨Z,hz,harea⟩ := euler_exact_at hB ht (S := S) (by
    intro x hx
    rw [sub_sub_cancel_left,abs_neg,abs_of_pos hspan]
    exact hroom x (hnear x hx)) (by
    intro x hx
    rw [add_sub_cancel_left,abs_of_pos hspan]
    exact hroom x (hnear x hx))
  refine ⟨hJ,?_⟩
  filter_upwards [htube t,ae_restrict_mem measurableSet_Icc] with u hcrit hu
  have hu' : u ∈ uIcc (t - eulerSpan β ν r) (t + eulerSpan β ν r) :=
    mem_uIcc.mpr (.inl ⟨hu.1,hu.2.trans ((sub_le_self _ (by positivity)).trans
      (le_add_of_nonneg_right hspan.le))⟩)
  refine ⟨fun x => Z x u,?_,?_⟩
  · intro T _ hT
    rw [ENNReal.ofReal_one, one_mul]
    exact (harea u hu' S Subset.rfl).le.trans (measure_mono hT)
  · intro x hx
    obtain ⟨hinit,hY,hin⟩ := hz x hx
    refine ⟨hU _ (hin hu'),?_⟩
    by_contra! hpass
    apply (hS hx).2
    refine ⟨Z x,hinit,hY,?_⟩
    intro z hzK htime
    exact le_of_not_gt fun hdist => (hK hzK).2
      (hcrit (Z x) (by rw [hinit]; exact hnear x hx) hY hpass z hzK htime hdist)

/-- A good anchor yields the separation required by the local speed test.
The two velocity fields may differ uniformly by ε. -/
theorem avoidance_of_euler (hν : 0 < ν) (hr : 0 < r) (hc : c ≤ 2 / ν)
    (he : eulerWindowBounds K J U B V β ν ξ b r M ε)
    (z : Z) (hz : z ∈ K) (w : Z) (hw : w ∈ ball z r)
    (hgood : w ∉ eulerBadAnchors K B β ν c r M) :
    avoidsInTubeApprox V β c r ε w z := by
  have hnear : w ∈ thickening r K := mem_thickening_iff.mpr ⟨z,hz,mem_ball.mp hw⟩
  obtain ⟨_,o,R,L,D,hB,hroom,_,hclose⟩ := he w.1 ⟨w.2,hnear⟩
  obtain ⟨Y,hy,hY,hsep⟩ := not_not.mp (fun hn => hgood ⟨hnear,hn⟩)
  intro htime
  have hlen : dist w.1 z.1 ≤ eulerSpan β ν r := by
    apply htime.le.trans
    unfold eulerSpan
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have ht := euler_middle (t := w.1) (β := β) hν hr
  have hu : z.1 ∈ uIcc (w.1 - eulerSpan β ν r) (w.1 + eulerSpan β ν r) := by
    rw [Real.dist_eq,abs_le] at hlen
    exact mem_uIcc.mpr (.inl (by constructor <;> linarith only [hlen.1,hlen.2]))
  have hsub := uIcc_subset_uIcc ht hu
  have hY' := hY.subinterval hsub
  have hin : MapsTo Y (uIcc w.1 z.1) (ball o R) := by
    apply hY'.inside hB.speed_nonneg
    rw [hy, ← Real.dist_eq,dist_comm z.1 w.1]
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hlen
      hB.speed_nonneg) _) (hroom _ hnear)
  obtain ⟨hi,hi',_⟩ := hY'.exact_velocity
  refine ⟨Y,fun u => B u (Y u),hy,hY'.1,hi,hi',?_,hsep z hz htime⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hclose,
    ae_restrict_mem measurableSet_uIcc] with u hclose' hu'
  exact hclose' _ (hin hu')

variable {C σ D : ℝ} {Ω : Set Z} {W : ℝ → EulerDrift} {N : ℝ → ℝ}
  {A : ℝ → X → X → ℝ} {f : Vector}

/-- Conditional reduction for a bounded piece of the singular set.
The moving-window and speed hypotheses are local analytic bounds.
No covering estimate, non-compression assumption or regularity conclusion
is imposed on the singular set. -/
theorem bounds_of_euler_tubes (hKI : K ⊆ singular I β θ)
    (hK : Bornology.IsBounded K) (hβ : 2 / 3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (hξ : 0 < ξ) (hb : 0 < b) (hδ : 0 < δ) (hc : 0 < c) (hcν : c ≤ 2 / ν) (hε : 0 ≤ ε)
    (hθ : Measurable (Function.uncurry θ))
    (hM : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M)
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t, x, y)) ≠ ∞)
    (hD : 0 ≤ D) (hw : speedWeight D A) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω)
    (hv : IntegrableOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2) Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ))
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hgap : σ < 2 - 2 * β)
    (hspike : ∀ z ∈ K, ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u, y) ∈ ball z (4 * R) →
      ∃ F : ℝ → ℝ × ℝ, F u = speedJump (speedAverage A f) R u y ∧
        (∀ᵐ s ∂volume.restrict (Icc u (u + R)), F s = speedJump (speedAverage A f) R s y) ∧
        ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
          ‖F s - F s'‖ ≤ C * R ^ (-1 - σ) * |s - s'|)
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ K, ∀ᵐ s, ∀ y,
      (s, y) ∈ ball z (4 * r) → ‖speedAverage A f r s y‖ ≤ C * Real.log (Real.exp 1 / r))
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, eulerWindowBounds K J U (W r) (speedAverage A f)
      β ν ξ b r (N r) ε)
    (htube : ∀ᶠ r : ℝ in 𝓝[>] 0, eulerTubeCriterion K θ (W r) β ν ξ b δ c r (N r)) :
    Measure.hausdorffMeasure (5 - 3 * β) K = 0 ∧ upperBoxDim K ≤ 5 - 3 * β ∧
      ∀ᵐ t ∂volume, zeroContentX (trace K t) (4 - 3 * β) := by
  let Bad r := eulerBadAnchors K (W r) β ν c r (N r)
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, ∀ S ⊆ Prod.mk t ⁻¹' Bad r,
      failedWindow β ν ξ b δ 1 θ J U r t S := by
    filter_upwards [self_mem_nhdsWithin,he,htube] with r hr he' ht'
    exact failedWindow_of_euler hKI hν hr he' ht'
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ K, ∀ w ∈ ball z r, w ∉ Bad r →
      avoidsInTubeApprox (speedAverage A f) β c r ε w z := by
    filter_upwards [self_mem_nhdsWithin,he] with r hr he'
    exact avoidance_of_euler hν hr hcν he'
  obtain ⟨⟨hh,hd,_⟩,htime,_⟩ := geometry_of_moving_tests hK hβ hβ' hν hξ hb hδ
    zero_lt_one hc hε hθ hM hE ht hD hw hΩ hsub hv hp hC hσ hgap hspike hlog hg
  refine ⟨hh,hd,?_⟩
  filter_upwards [htime] with t h
  apply zero_content_of_ratio
  rw [show 2 - (4 - 3 * β) = 3 * β - 2 by ring]
  exact h

end PartialSQG
