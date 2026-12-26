/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CoarseSeed
public import PartialSQG.CoarseTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coarse trajectories and interior regularity of a tube

On each compact slab the coarse field has a uniform coefficient of linear
growth in space. A sufficiently short time interval admits an exact path
through every point, including points far outside the original chart.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Interval

variable {a b r r₀ β α q σ ν μ t M e e₀ γ C c ε : ℝ} {I : Set ℝ}
  {θ : Scalar} {u : Vector} {d P : ℝ → X} {x : X} {B : ℝ → EulerDrift}

/-- A measurable extension may be chosen before applying spatial tests.
Only the values on the original closed interval are fixed. -/
theorem EulerTrajectory.extend_measurable {V : EulerDrift} {η : ℝ}
    (h : EulerTrajectory V a b ε M P) (he : ε ≤ η) :
    ∃ Q : ℝ → X, Measurable Q ∧ EqOn Q P (uIcc a b) ∧ EulerTrajectory V a b η M Q := by
  classical
  let J := uIcc a b
  let Q := J.piecewise P 0
  have heq : EqOn Q P J := piecewise_eqOn _ _ _
  have hm : Measurable Q := h.1.measurable_piecewise continuous_zero.continuousOn measurableSet_uIcc
  obtain ⟨hc,v,hv,hp,hb⟩ := h
  refine ⟨Q,hm,heq,hc.congr heq,v,hv,?_,?_⟩
  · intro s hs
    rw [heq hs,heq left_mem_uIcc,hp s hs]
  · filter_upwards [hb,ae_restrict_mem measurableSet_uIcc] with s hs hs'
    rw [heq hs']
    exact ⟨hs.1,hs.2.trans he⟩

namespace Iteration

theorem past_mono (hβ : 0 < β) (hν : 0 < ν) (hr : 0 < r) (hr' : r ≤ r₀) (t : ℝ) :
    past β ν r t ⊆ past β ν r₀ t := by
  apply Icc_subset_Icc _ le_rfl
  unfold stamp
  simp only [mul_neg_one]
  exact add_le_add_right (neg_le_neg (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hr.le hr' hβ.le) hν.le)) _

private theorem choose_path_radius {D G N : ℝ}
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hg : G*D ≤ 1/2) :
    ∃ R : ℝ, 0 ≤ R ∧ (N+G*R)*D < R := by
  let R := 2*(N*D)+1
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨R,hr,?_⟩
  have h := mul_le_mul_of_nonneg_right hg hr
  unfold R at *
  linarith only [h]


/-- Actual paths for every child radius. The radius threshold is uniform
in the spatial anchor and in the requested error tolerance. -/
theorem pathsThrough_slab (hβ : 0 < β) (hν : 0 < ν) (hθ : Measurable (Function.uncurry θ))
    (hd : Measurable d) (hs : boundedSlab I β θ d) (hg : graph I θ u d)
    (hab : a < b) (hI : Icc a b ⊆ I) :
    ∀ᶠ r₀ : ℝ in 𝓝[>] 0, ∀ t, past β ν r₀ t ⊆ Icc a b →
      ∀ x α e₀, pathsThrough β ν α t r₀ e₀ (coarse θ d) x := by
  obtain ⟨M,hM,hb⟩ := coarse_eulerBounds hθ hd hs hg hab hI
  let G := 24 * tailGradC * M
  have hM₀ := zero_le_one.trans hM
  have hG : 0 ≤ G := by unfold G; have := tailGradC_pos; positivity
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz := ((hi.rpow_const_nhds_zero hβ).div_const ν).const_mul G
  rw [zero_div,mul_zero] at hz
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r₀ hr₀ hsmall
  change r₀ < 1 at hr₀
  change G*(r₀^β/ν) < 1/2 at hsmall
  intro t hsub x α e₀ r hr hr' e he _
  have hr1 := hr'.trans hr₀.le
  have hl : 0 ≤ Real.log (4/r) := Real.log_nonneg ((one_le_div hr).mpr (by linarith only [hr1]))
  let N := M + G * ‖x‖ + 24 * M * Real.log (4/r)
  have hn : 0 ≤ N := by unfold N; positivity
  have hg' : G * (r^β/ν) ≤ 1/2 := by
    apply le_trans _ hsmall.le
    gcongr
  obtain ⟨R,hR,hDR⟩ := choose_path_radius (by positivity : 0 ≤ r^β/ν) hn hg'
  let U := M + G * (‖x‖+R) + 24 * M * Real.log (4/r)
  have hu : U = N+G*R := by unfold U N; ring
  have hs' : uIcc t (stamp β ν r t (-1)) ⊆ uIcc a b := by
    rw [uIcc_of_ge (stamp_past_lt hν hr β t).le,uIcc_of_le hab.le]
    exact (past_mono hβ hν hr hr' t).trans hsub
  have hv : ∀ y ∈ ({x} : Set X),
      dist y x + U * |stamp β ν r t (-1) - t| < R := by
    rintro _ rfl
    rw [dist_self,zero_add,hu,stamp,add_sub_cancel_left,mul_neg_one,abs_neg,
      abs_of_pos (by positivity : 0 < r^β/ν)]
    exact hDR
  obtain ⟨_,_,hpath⟩ := euler_exact_lower ((hb r hr hr1 x R hR).subinterval hs') hv
  obtain ⟨P,hP,_,hp⟩ := hpath x (mem_singleton x)
  obtain ⟨Q,hQ,heq,hq⟩ := hp.extend_measurable (by positivity : 0 ≤ ν*r^α*e)
  exact ⟨Q,hQ,(heq left_mem_uIcc).trans hP,U,hq⟩


/-- The terminal point belongs to an open interior of the moving chart.
The product metric supplies a single radius in both physical variables. -/
theorem tube_interior {z : Z} (hr : 0 < r) (hν : 0 < ν)
    (hP : EulerTrajectory (B r) (stamp β ν r t (-1)) (stamp β ν r t 1) 0 M P)
    (ht : |z.1-t| < (r^β/ν)/2) (hx : ‖z.2-P z.1‖ < r/2) :
    ∃ R : ℝ, 0 < R ∧ ball z.1 R ⊆ Icc (stamp β ν r t (-1)) (stamp β ν r t 1) ∧
      ∀ τ ∈ ball z.1 R, |τ-t| ≤ (r^β/ν)/2 ∧ ∀ x ∈ ball z.2 R, ‖x-P τ‖ ≤ r/2 := by
  have hD : 0 < r^β/ν := by positivity
  have hsub {s : ℝ} (hs : |s-t| < (r^β/ν)/2) :
      s ∈ Ioo (stamp β ν r t (-1)) (stamp β ν r t 1) := by
    unfold stamp
    constructor <;> linarith only [(abs_lt.mp hs).1,(abs_lt.mp hs).2,hD]
  have hpc := hP.1
  rw [uIcc_of_le ((stamp_strictMono hr hν β t).monotone (by norm_num : (-1:ℝ) ≤ 1))] at hpc
  have hp : ContinuousAt P z.1 :=
    hpc.continuousAt (Icc_mem_nhds (hsub ht).1 (hsub ht).2)
  have h₁ : ContinuousAt (fun w : Z => |w.1-t|) z := by fun_prop
  have h₂ : ContinuousAt (fun w : Z => ‖w.2-P w.1‖) z :=
    (continuousAt_snd.sub (hp.comp continuousAt_fst)).norm
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (h₁ (gt_mem_nhds ht)) (h₂ (gt_mem_nhds hx)))
  have hu (τ : ℝ) (hs : τ ∈ ball z.1 R) (x : X) (hy : x ∈ ball z.2 R) :
      |τ-t| < (r^β/ν)/2 ∧ ‖x-P τ‖ < r/2 := by
    exact hball (show (τ,x) ∈ ball z R by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (mem_ball.mp hs) (mem_ball.mp hy))
  refine ⟨R,hR,fun τ hs => Ioo_subset_Icc_self (hsub (hu τ hs z.2 (mem_ball_self hR)).1),?_⟩
  exact fun τ hs => ⟨(hu τ hs z.2 (mem_ball_self hR)).1.le,fun x hy => (hu τ hs x hy).2.le⟩

/-- A regular tube obtained by seeding the actual physical iteration at
each interior space-time anchor. -/
theorem holderAt_of_symmetric_chart {U N : ℝ} {m : ℝ → ℝ} {z : Z}
    (hθ : Measurable (Function.uncurry θ))
    (hβ : 0 < β) (hr : 0 < r) (hν : 0 < ν) (ha : 0 ≤ α) (hα : α+β = 1)
    (hag : α < γ) (hg1 : γ < 1) (hq : 2 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hC : 1 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (had : admissible β q γ σ C c M μ ε e₀)
    (he : 0 < e) (he' : e ≤ e₀)
    (hsmall : (e/(μ^α*e₀))^q * (μ^2)⁻¹ * 2^(2+σ*q) ≤ 1)
    (hmp : Measurable P) (hm : Measurable m)
    (hP : EulerTrajectory (B r) (stamp β ν r t (-1)) (stamp β ν r t 1) 0 U P)
    (hfield : chartSize β q σ 1 1 (physicalField β ν α r e t P m θ))
    (ht : |z.1-t| < (r^β/ν)/2) (hx : ‖z.2-P z.1‖ < r/2)
    (hbounded : ∀ᵐ s ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t 1)),
      ∀ᵐ y ∂volume, |θ s y| ≤ N)
    (hv : ∀ᵐ s ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t 1)),
      ∀ y : X, ‖y-P s‖ < r → ‖B (μ*r) s y-B r s (P s)‖ ≤ ν*r^α*e*M)
    (hdata : ∀ τ, past β ν (μ*r) τ ⊆ Icc (stamp β ν r t (-1)) (stamp β ν r t 1) →
      ∀ y : X, pathsThrough β ν α τ (μ*r) e₀ B y ∧
      incrementsThrough β ν α q σ τ (μ*r) e₀ C c μ ε θ B y ∧
      driftThrough β ν α q σ γ τ (μ*r) e₀ M μ θ B y) :
    holderAt β θ z := by
  obtain ⟨R,hR,hsub,hnear⟩ := tube_interior hr hν hP ht hx
  have hμ := had.1
  have hw : μ^β ≤ 1/2 := by linarith only [had.2.2.2.1]
  apply holderAt_of_seeds hθ hβ hν ha hα hag hg1 hq hσ hσ' hC hc hM had
    hR (mul_pos hμ hr) (he.trans_le he') le_rfl
    (ae_restrict_of_ae_restrict_of_subset hsub hbounded)
  filter_upwards [ae_restrict_mem measurableSet_ball] with τ hτ
  intro y hy
  obtain ⟨hτ',hxy⟩ := hnear τ hτ
  obtain ⟨hpaths,hinc,hdrift⟩ := hdata τ (interior_past hμ hr hν hw hτ') y
  refine ⟨hpaths,hinc,hdrift,?_⟩
  exact seed_of_symmetric_chart hr hν ha hα (by linarith only [hq]) hσ hM had he he'
    hsmall hmp hm hP hfield hτ' (hxy y hy) hpaths hv


/-- A fixed slab and ball suffice for all trajectories launched near a
compact set, including the entire observation interval. -/
theorem tube_margins {S : Set Z} {ρ R : ℝ} (hβ : 0 < β) (hν : 0 < ν) (A : ℝ)
    (hρ : 0 < ρ) (hmargin : thickening ρ S ⊆ Icc a b ×ˢ ball (0:X) R)
    (B : ℝ → EulerDrift) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, ∀ P : ℝ → X, (t,P t) ∈ thickening r S →
      EulerTrajectory (B r) (t-eulerSpan β ν r) (t+eulerSpan β ν r)
        0 (A*Real.log (Real.exp 1/r)) P →
      ∀ s ∈ Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r),
        s ∈ Icc a b ∧ P s ∈ ball (0:X) R := by
  have hh : 0 < ρ/2 := half_pos hρ
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hh),
    (eulerSpan_tendsto hβ ν).eventually (gt_mem_nhds hh),
    (euler_motion_tendsto hβ ν A).eventually (gt_mem_nhds hh)]
    with r hr hr' hspan hmotion
  change 0 < r at hr
  change r < ρ/2 at hr'
  change eulerSpan β ν r < ρ/2 at hspan
  change A*Real.log (Real.exp 1/r)*eulerSpan β ν r < ρ/2 at hmotion
  intro t P ht hp s hs
  have hpos : 0 < eulerSpan β ν r := by unfold eulerSpan; positivity
  have hst : |s-t| ≤ eulerSpan β ν r :=
    abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp ht
  have hi : uIcc t s ⊆ uIcc (t-eulerSpan β ν r) (t+eulerSpan β ν r) := by
    rw [uIcc_of_le (by linarith : t-eulerSpan β ν r ≤ t+eulerSpan β ν r)]
    exact uIcc_subset_Icc ⟨sub_le_self _ hpos.le,le_add_of_nonneg_right hpos.le⟩ hs
  have hspace := (hp.subinterval hi).displacement
  have hx : dist (P s) (P t) < ρ/2 := by
    by_cases hM : 0 ≤ A*Real.log (Real.exp 1/r)
    · exact hspace.trans_lt ((mul_le_mul_of_nonneg_left hst hM).trans_lt hmotion)
    · exact hspace.trans_lt ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hM)
        (abs_nonneg _)).trans_lt hh)
  have hd : dist (s,P s) (t,P t) < ρ/2 := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hst.trans_lt hspan) hx
  exact hmargin (mem_thickening_iff.mpr
    ⟨z,hz,(dist_triangle (s,P s) (t,P t) z).trans_lt (by linarith only [hd,hz',hr'])⟩)

theorem symmetric_time_subset (hν : 0 < ν) (hr : 0 < r) (β t : ℝ) :
    Icc (stamp β ν r t (-1)) (stamp β ν r t 1) ⊆
      Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r) := by
  have h : 0 ≤ r^β/ν := by positivity
  unfold stamp eulerSpan
  rw [mul_div_assoc]
  apply Icc_subset_Icc <;> linarith only [h]

theorem observation_subset (hν : 0 < ν) (hr : 0 < r) (β t : ℝ) :
    eulerObservation β ν r t ⊆ Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r) := by
  have h : 0 ≤ r^β/ν := by positivity
  unfold eulerObservation eulerSpan
  rw [mul_div_assoc]
  exact Icc_subset_Icc le_rfl (by linarith only [h])


/-- The earlier observation is chosen outside a common null set before
the path is fixed. Both the path and the tested region lie in one box. -/
def symmetricTest (β ν q σ ξ b δ r e : ℝ) (θ : Scalar) (d : ℝ → X)
    (a₀ a₁ Rmax : ℝ) : Prop :=
  ∀ t : ℝ, Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r) ⊆ Icc a₀ a₁ →
    ∀ᵐ s ∂volume.restrict (eulerObservation β ν r t),
      ∀ P : ℝ → X, Measurable P →
        (∀ τ ∈ Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r), ‖P τ‖ ≤ Rmax) →
        ∀ U : ℝ, EulerTrajectory (coarse θ d r) (t-eulerSpan β ν r)
          (t+eulerSpan β ν r) 0 U P →
        (∀ R : ℝ, 0 < R → meanOscillation q (θ s) (closedBall (P s) (2*R)) <
          sliceThreshold β ξ b δ r R) →
        ∃ m : ℝ → ℝ, Measurable m ∧
          chartSize β q σ 1 1 (physicalField β ν (1-β) r e t P m θ)


def tubeFactor (ν : ℝ) : ℝ := min (1/(2*ν)) (1/2)

theorem tubeFactor_pos (hν : 0 < ν) : 0 < tubeFactor ν := by
  unfold tubeFactor
  positivity

theorem tubeFactor_le (hν : 0 < ν) : tubeFactor ν ≤ 2/ν := by
  refine (min_le_left _ _).trans ?_
  rw [div_le_div_iff₀ (by positivity) hν]
  linarith

theorem tubeFactor_time (ν : ℝ) (hr : 0 < r) (β : ℝ) :
    tubeFactor ν * r^β ≤ (r^β/ν)/2 :=
  (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ r^β)).trans_eq
    (by ring)

/-- A single symmetric-chart implication gives the precise geometric
criterion, including the order of the almost-everywhere quantifiers. -/
theorem criterion_of_symmetric {S : Set Z} {ξ b₁ δ U N Rmax : ℝ}
    (hθ : Measurable (Function.uncurry θ)) (hβ : 0 < β) (hβ' : β < 1)
    (hr : 0 < r) (hν : 0 < ν) (hag : 1-β < γ) (hg1 : γ < 1)
    (hq : q = 4/(2-β)) (hq' : 2 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hC : 1 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (had : admissible β q γ σ C c M μ ε e₀)
    (he : 0 < e) (he' : e ≤ e₀)
    (hsmall : (e/(μ^(1-β)*e₀))^q * (μ^2)⁻¹ * 2^(2+σ*q) ≤ 1)
    (hbounded : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume, |θ s y| ≤ N)
    (hmargin : ∀ t : ℝ, ∀ P : ℝ → X, (t,P t) ∈ thickening r S →
      EulerTrajectory (coarse θ d r) (t-eulerSpan β ν r) (t+eulerSpan β ν r) 0 U P →
      ∀ s ∈ Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r),
        s ∈ Icc a b ∧ P s ∈ ball (0:X) Rmax)
    (hvel : ∀ t : ℝ, Icc (stamp β ν r t (-1)) (stamp β ν r t 1) ⊆ Icc a b →
      ∀ P : ℝ → X, ∀ m : ℝ → ℝ, chartSize β q σ 1 1 (physicalField β ν (1-β) r e t P m θ) →
      ∀ᵐ s ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t 1)),
        ∀ y : X, ‖y-P s‖ < r →
        ‖coarse θ d (μ*r) s y-coarse θ d r s (P s)‖ ≤ ν*r^(1-β)*e*M)
    (hdata : ∀ τ, past β ν (μ*r) τ ⊆ Icc a b →
      ∀ y : X, pathsThrough β ν (1-β) τ (μ*r) e₀ (coarse θ d) y ∧
      incrementsThrough β ν (1-β) q σ τ (μ*r) e₀ C c μ ε θ (coarse θ d) y ∧
      driftThrough β ν (1-β) q σ γ τ (μ*r) e₀ M μ θ (coarse θ d) y)
    (hsym : symmetricTest β ν q σ ξ b₁ δ r e θ d a b Rmax) :
    eulerTubeCriterion S θ (coarse θ d r) β ν ξ b₁ δ (tubeFactor ν) r U := by
  intro t
  let J := Icc (t-eulerSpan β ν r) (t+eulerSpan β ν r)
  by_cases hj : J ⊆ Icc a b
  case neg =>
    exact Eventually.of_forall fun _ Y hy hp => False.elim (hj fun s hs => (hmargin t Y hy hp s hs).1)
  have hd := (symmetric_time_subset hν hr β t).trans hj
  have hz : 0 < eulerSpan β ν r := by unfold eulerSpan; positivity
  have hj' : uIcc (t-eulerSpan β ν r) (t+eulerSpan β ν r) = J :=
    uIcc_of_le (by linarith only [hz])
  filter_upwards [hsym t hj,ae_restrict_mem (show MeasurableSet (eulerObservation β ν r t)
    from measurableSet_Icc)] with s hs hsobs
  intro Y hy hp hosc z _ ht hx
  have hbound := hmargin t Y hy hp
  obtain ⟨P,hmp,heq,hP⟩ := hp.extend_measurable le_rfl
  rw [hj'] at heq
  have hbox : ∀ τ ∈ J, ‖P τ‖ ≤ Rmax := by
    intro τ hτ
    rw [heq hτ]
    exact (mem_ball_zero_iff.mp (hbound τ hτ).2).le
  have ht' : |z.1-t| < (r^β/ν)/2 := by
    rw [← Real.dist_eq,dist_comm]
    exact ht.trans_le (tubeFactor_time ν hr β)
  have ht₀ : z.1 ∈ J := by
    unfold J eulerSpan
    rw [mul_div_assoc]
    constructor <;> linarith only [(abs_lt.mp ht').1,(abs_lt.mp ht').2,show 0 < r^β/ν by positivity]
  have hx' : ‖z.2-P z.1‖ < r/2 := by
    rw [heq ht₀,← dist_eq_norm,dist_comm]
    exact hx.trans_le ((mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by ring))

  obtain ⟨m,hm,hfield⟩ := hs P hmp hbox U hP (by
    rw [heq (observation_subset hν hr β t hsobs),hq]
    exact hosc)
  have hp' := hP.subinterval (a := stamp β ν r t (-1)) (b := stamp β ν r t 1)
    (by rw [hj',uIcc_of_le ((stamp_strictMono hr hν β t).monotone (by norm_num))]
        exact symmetric_time_subset hν hr β t)
  exact holderAt_of_symmetric_chart hθ hβ hr hν (sub_nonneg.mpr hβ'.le)
    (sub_add_cancel 1 β) hag hg1 hq' hσ hσ' hC hc hM had he he' hsmall hmp hm hp' hfield
    ht' hx' (ae_restrict_of_ae_restrict_of_subset hd hbounded) (hvel t hd P m hfield)
    (fun τ hτ => hdata τ (hτ.trans hd))

end Iteration
end PartialSQG
