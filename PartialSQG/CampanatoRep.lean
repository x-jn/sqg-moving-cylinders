/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Spec
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A measurable representative from shrinking spatial averages

The averaging sequence starts at a fixed positive radius. Differentiation
identifies its limit on each integrable slice. For the regular representative
we retain a Borel set of good times and set the function to zero elsewhere.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Campanato
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

def radius (r : ℝ) (n : ℕ) := r * (1 / 2 : ℝ) ^ n

theorem radius_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < radius r n := by
  unfold radius
  positivity

theorem radius_le {r : ℝ} (hr : 0 < r) (n : ℕ) : radius r n ≤ r :=
  mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem radius_succ (r : ℝ) (n : ℕ) : radius r (n + 1) = radius r n / 2 := by
  rw [radius, radius, pow_succ, ← mul_assoc, mul_one_div]

theorem radius_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (radius r) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (radius_pos hr)⟩
  unfold radius
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul r

/-- Closed squares in the product metric have side length twice the radius. -/
theorem volume_closed_square (x : X) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = (2 * r)^2 := by
  rcases x with ⟨a, b⟩
  rw [← closedBall_prod_same, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_closedBall hr.le, Real.volume_real_closedBall hr.le, pow_two]

theorem volume_open_square (x : X) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = (2 * r)^2 := by
  rcases x with ⟨a, b⟩
  rw [← ball_prod_same, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_ball hr.le, Real.volume_real_ball hr.le, pow_two]

def mean (f : X → ℝ) (x : X) (r : ℝ) := ⨍ y in closedBall x r, f y

/-- Using limsup gives a Borel function even before convergence is established.
Every use as a representative is accompanied by a limit theorem. -/
def rep (r : ℝ) (f : X → ℝ) (x : X) := limsup (fun n => mean f x (radius r n)) atTop

theorem measurable_mean {θ : Scalar} (hθ : Measurable (Function.uncurry θ)) {r : ℝ}
    (hr : 0 < r) : Measurable (fun z : Z => mean (θ z.1) z.2 r) := by
  let A : Set (Z × X) := {p | dist p.2 p.1.2 ≤ r}
  let F (p : Z × X) := θ p.1.1 p.2
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_snd.dist measurable_fst.snd) measurable_const
  have hF : Measurable F := hθ.comp (measurable_fst.fst.prodMk measurable_snd)
  have hi : Measurable (fun z : Z => ∫ y, A.indicator F (z, y)) :=
    (hF.indicator hA).stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun z : Z => mean (θ z.1) z.2 r) =
      (fun z : Z => ((2 * r)^2)⁻¹ * ∫ y, A.indicator F (z, y)) := by
    funext z
    dsimp only [mean]
    rw [setAverage_eq, volume_closed_square _ hr, smul_eq_mul]
    congr 1
    exact (integral_indicator isClosed_closedBall.measurableSet).symm
  rw [he]
  exact measurable_const.mul hi

theorem measurable_rep {θ : Scalar} (hθ : Measurable (Function.uncurry θ)) {r : ℝ}
    (hr : 0 < r) : Measurable (fun z : Z => rep r (θ z.1) z.2) :=
  Measurable.limsup (fun n => measurable_mean hθ (radius_pos hr n))

/-- Spatial differentiation for a single slice, with only local integrability. -/
theorem rep_eq_ae {f : X → ℝ} {c : X} {R r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball c R)) :
    ∀ᵐ x ∂volume.restrict (ball c R), rep r f x = f x := by
  let g := (ball c R).indicator f
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_ball).mpr hf
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average volume hg.locallyIntegrable 1
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem measurableSet_ball] with x hx hxB
  have hl : Tendsto (fun n => mean g x (radius r n)) atTop (𝓝 (g x)) :=
    hx (fun _ : ℕ => x) (radius r) (radius_tendsto hr)
      (Eventually.of_forall fun n => mem_closedBall_self (mul_pos one_pos (radius_pos hr n)).le)
  have hsmall : 0 < R - dist x c := sub_pos.mpr (mem_ball.mp hxB)
  have he : (fun n => mean g x (radius r n)) =ᶠ[atTop] (fun n => mean f x (radius r n)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp (radius_tendsto hr)).1.eventually
      (gt_mem_nhds hsmall)] with n hn
    have hn' : radius r n < R - dist x c := hn
    dsimp only [mean]
    rw [setAverage_eq, setAverage_eq]
    congr 1
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro y hy
    have hy' := mem_closedBall.mp hy
    have hyB : y ∈ ball c R :=
      mem_ball.mpr ((dist_triangle y x c).trans_lt (by linarith only [hy', hn']))
    exact indicator_of_mem hyB f
  exact (hl.congr' he).limsup_eq.trans (indicator_of_mem hxB f)

private theorem borel_good_times (μ : Measure ℝ) {p : ℝ → Prop} (h : ∀ᵐ t ∂μ, p t) :
    ∃ T : Set ℝ, MeasurableSet T ∧ (∀ᵐ t ∂μ, t ∈ T) ∧ ∀ t ∈ T, p t := by
  let N := {t | ¬ p t}
  refine ⟨(toMeasurable μ N)ᶜ, (measurableSet_toMeasurable μ N).compl, ?_, ?_⟩
  · rw [ae_iff]
    change μ ((toMeasurable μ N)ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp h
  · intro t ht
    by_contra hbad
    exact ht (subset_toMeasurable μ N hbad)

/-- Promote almost-every-time, all-space estimates for the representative to
the full definition of regularity. The good times can be chosen Borel without
assuming measurability of the predicate involving all spatial centers. -/
theorem holderAt_of_ae_rep {β γ C R r : ℝ} {θ : Scalar} {P : Z}
    (hθ : Measurable (Function.uncurry θ)) (hbg : 1 - β < γ) (hg1 : γ < 1)
    (hC : 0 ≤ C) (hR : 0 < R) (hr : 0 < r)
    (h : ∀ᵐ t ∂volume.restrict (ball P.1 R),
      IntegrableOn (θ t) (ball P.2 R) ∧
      ∀ x ∈ ball P.2 R, ∀ y ∈ ball P.2 R,
        |rep r (θ t) x - rep r (θ t) y| ≤ C * dist x y ^ γ) :
    holderAt β θ P := by
  obtain ⟨T, hT, ht, hgood⟩ := borel_good_times _ h
  let A := T ×ˢ ball P.2 R
  let F (z : Z) := rep r (θ z.1) z.2
  let u : Scalar := fun t x => A.indicator F (t, x)
  have hh : Measurable (Function.uncurry u) :=
    (measurable_rep hθ hr).indicator (hT.prod measurableSet_ball)
  have hu {t : ℝ} {x : X} (ht' : t ∈ T) (hx : x ∈ ball P.2 R) :
      u t x = rep r (θ t) x :=
    indicator_of_mem (show (t, x) ∈ A from ⟨ht', hx⟩) F
  refine ⟨R, γ, C, hR, hbg, hg1, hC, u, hh, ?_, ?_⟩
  · filter_upwards [ht] with t ht'
    filter_upwards [ae_restrict_mem measurableSet_ball, rep_eq_ae hr (hgood t ht').1]
      with x hx he
    exact (hu ht' hx).trans he
  · intro t _ x hx y hy
    by_cases htime : t ∈ T
    · rw [hu htime hx, hu htime hy]
      exact (hgood t htime).2 x hx y hy
    · have hz (z : X) : u t z = 0 :=
        indicator_of_notMem (show (t, z) ∉ A from fun ha => htime ha.1) F
      rw [hz, hz, sub_zero, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)

end PartialSQG.Campanato
