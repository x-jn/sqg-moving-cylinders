/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Measure.Real
public import PartialSQG.Spec
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product-metric neighborhoods and covers in space-time -/

@[expose] public section

noncomputable section
namespace PartialSQG
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology Function

variable {K : Set (ℝ × ℝ × ℝ)} {r d : ℝ}

/-- In the sup metric a ball of radius half the length is a cube. -/
theorem volume_ball_half (x : ℝ × ℝ × ℝ) (hr : 0 ≤ r) :
    volume.real (ball x (r / 2)) = r ^ 3 := by
  rcases x with ⟨x, y, z⟩
  have hr2 : 0 ≤ r / 2 := by positivity
  rw [← ball_prod_same, ← ball_prod_same, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    measureReal_prod_prod, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_ball hr2, Real.volume_real_ball hr2,
    Real.volume_real_ball hr2]
  ring

/-- A bounded set has finite packing number at every positive scale. -/
theorem packingNumber_finite (hK : Bornology.IsBounded K) (hr : 0 < r) :
    packingNumber r.toNNReal K ≠ ⊤ := by
  have hpos : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr
  obtain ⟨C, _, hC, hcover⟩ := exists_finite_isCover_of_isCompact_closure
    (show r.toNNReal / 2 ≠ 0 from (half_pos hpos).ne') hK.isCompact_closure
  have h := (packingNumber_two_mul_le_externalCoveringNumber (r.toNNReal / 2) K).trans
    hcover.externalCoveringNumber_le_encard
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at h
  exact (h.trans_lt hC.encard_lt_top).ne

/-- Disjoint balls from any separated family. The statement allows a
nonmeasurable center set. -/
theorem disjoint_half_balls {S : Set (ℝ × ℝ × ℝ)} (hr : 0 < r)
    (hsep : Metric.IsSeparated r.toNNReal S) :
    Pairwise (Disjoint on fun x : S => ball (x : ℝ × ℝ × ℝ) (r / 2)) := by
  intro x y hxy
  have h := hsep x.property y.property (fun h => hxy (Subtype.ext h))
  change (↑r.toNNReal : ℝ≥0∞) < edist x.val y.val at h
  rw [edist_dist, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hr.le,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le] at h
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  rw [dist_comm] at hx'
  exact h.not_ge ((dist_triangle x.val z y.val).trans (by linarith))

/-- The packing estimate uses the open neighborhood, regardless of the
measurability of the center set. -/
theorem packingNumber_volume (hK : Bornology.IsBounded K) (hr : 0 < r) :
    ((packingNumber r.toNNReal K).toNat : ℝ) * r ^ 3 ≤
      volume.real (thickening r K) := by
  obtain ⟨S, hSK, hFin, hsep, hcard⟩ :=
    exists_set_encard_eq_packingNumber (packingNumber_finite hK hr)
  let : Fintype S := hFin.fintype
  let B := fun x : S => ball x.val (r / 2)
  have hsub : (⋃ x, B x) ⊆ thickening r K := by
    refine iUnion_subset fun x => ?_
    exact (ball_subset_ball (half_lt_self hr).le).trans (ball_subset_thickening (hSK x.property) r)
  have hvol : volume.real (⋃ x, B x) = ∑ x, volume.real (B x) :=
    measureReal_iUnion_fintype (disjoint_half_balls hr hsep)
      (fun _ => measurableSet_ball) (fun _ => isBounded_ball.measure_lt_top.ne)
  rw [← hcard, ← Set.ncard_def, ← Set.fintypeCard_eq_ncard S]
  calc
    _ = ∑ _x : S, r ^ 3 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = volume.real (⋃ x, B x) := by
      rw [hvol]
      exact Finset.sum_congr rfl fun x _ => (volume_ball_half x.val hr.le).symm
    _ ≤ _ := measureReal_mono hsub hK.thickening.measure_lt_top.ne

/-- Finite covering numbers and their volume bound, at all positive radii. -/
theorem coveringNumber_volume (hK : Bornology.IsBounded K) (hr : 0 < r) :
    coveringNumber r.toNNReal K ≠ ⊤ ∧
    ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ 3 ≤
      volume.real (thickening r K) := by
  have hf := packingNumber_finite hK hr
  have hle := coveringNumber_le_packingNumber r.toNNReal K
  exact ⟨(hle.trans_lt hf.lt_top).ne, (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (ENat.toNat_le_toNat hle hf)) (pow_nonneg hr.le 3)).trans
    (packingNumber_volume hK hr)⟩

/-- At positive radius the logarithm in the dimension formula has
strictly positive input for every nonempty bounded set. -/
theorem coveringNumber_toNat_pos (hK : Bornology.IsBounded K) (hne : K.Nonempty)
    (hr : 0 < r) : 0 < (coveringNumber r.toNNReal K).toNat :=
  ENat.toNat_pos (coveringNumber_pos_iff.mpr hne).ne' (coveringNumber_volume hK hr).1

/-- At each scale the power-weighted count is bounded by the neighborhood
volume with its matching normalization. -/
theorem coveringNumber_content_le (hK : Bornology.IsBounded K) (hr : 0 < r) (d : ℝ) :
    ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ d ≤
      volume.real (thickening r K) / r ^ (3 - d) := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hr _), mul_assoc, ← Real.rpow_add hr,
    show d + (3 - d) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (coveringNumber_volume hK hr).2

/-- Positivity and boundedness avoid the value assigned to infinite
cardinals by conversion to natural numbers. -/
theorem coveringNumber_content_tendsto {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hK : Bornology.IsBounded K) (hpos : ∀ᶠ i in l, 0 < R i)
    (h : Tendsto (fun i => volume.real (thickening (R i) K) / (R i) ^ (3 - d)) l (𝓝 0)) :
    Tendsto (fun i => ((coveringNumber (R i).toNNReal K).toNat : ℝ) * (R i) ^ d)
      l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact hpos.mono fun _ hi => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hi.le _)
  · exact hpos.mono fun _ hi => coveringNumber_content_le hK hi d

private theorem ball_ediam_bound (x : ℝ × ℝ × ℝ) (R : ℝ) :
    ediam (closedBall x R) ≤ ENNReal.ofReal (2 * R) := by
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    show ENNReal.ofReal 2 = 2 by norm_num]
  exact ediam_closedBall_le

/-- The Hausdorff conclusion only needs some sequence of good radii.
We allow an arbitrary nontrivial indexing filter. -/
theorem hausdorff_zero_of_volume_along {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → ℝ}
    (hK : Bornology.IsBounded K) (hd : 0 < d)
    (hpos : ∀ᶠ i in l, 0 < R i) (hR : Tendsto R l (𝓝 0))
    (h : Tendsto (fun i => volume.real (thickening (R i) K) / (R i) ^ (3 - d)) l (𝓝 0)) :
    Measure.hausdorffMeasure d K = 0 := by
  let C i := minimalCover (R i).toNNReal K
  let : ∀ i, Fintype (C i) := fun _ => finite_minimalCover.fintype
  let B (i : ι) (x : C i) := closedBall x.val (R i)
  have hlim : Tendsto (fun i => ENNReal.ofReal (2 * R i)) l (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hR.const_mul 2)
  have hc : ∀ᶠ i in l, K ⊆ ⋃ x, B i x := by
    filter_upwards [hpos] with i hi
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (isCover_minimalCover (coveringNumber_volume hK hi).1) hx
    change edist x y ≤ (↑(R i).toNNReal : ℝ≥0∞) at hxy
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hi.le, edist_le_ofReal hi.le] at hxy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_closedBall.mpr hxy⟩
  have hcost : Tendsto (fun i => ENNReal.ofReal
      (2 ^ d * (((coveringNumber (R i).toNNReal K).toNat : ℝ) * (R i) ^ d)))
      l (𝓝 0) := by
    have hcount := coveringNumber_content_tendsto hK hpos h
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hcount.const_mul ((2 : ℝ) ^ d))
  refine le_antisymm ?_ bot_le
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι := fun i => ↥(C i)) d K _ hlim B
    (Eventually.of_forall fun i x => ball_ediam_bound x.val (R i)) hc).trans ?_
  refine le_trans ?_ hcost.liminf_eq.le
  refine liminf_le_liminf ?_
  filter_upwards [hpos] with i hi
  have he : Fintype.card (C i) = (coveringNumber (R i).toNNReal K).toNat := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_def]
    exact congrArg ENat.toNat (encard_minimalCover (coveringNumber_volume hK hi).1)
  calc
    ∑ x : C i, ediam (B i x) ^ d ≤ ∑ _x : C i, ENNReal.ofReal (2 * R i) ^ d :=
      Finset.sum_le_sum fun x _ => ENNReal.rpow_le_rpow (ball_ediam_bound x.val (R i)) hd.le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        Real.mul_rpow (by norm_num) hi.le]
      congr 1
      ring

/-- In particular, zero upper Minkowski content in dimension d implies
zero Hausdorff measure in that same dimension. -/
theorem hausdorff_zero_of_volume (hK : Bornology.IsBounded K) (hd : 0 < d)
    (h : Tendsto (fun r : ℝ => volume.real (thickening r K) / r ^ (3 - d))
      (𝓝[>] 0) (𝓝 0)) :
    Measure.hausdorffMeasure d K = 0 :=
  hausdorff_zero_of_volume_along (l := 𝓝[>] (0 : ℝ)) (R := id) hK hd self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) h

/-- The upper box dimension on bounded subsets of three-dimensional
space-time. The empty set is assigned dimension zero. We use internal covers
by closed balls for the product sup metric. -/
def upperBoxDim (K : Set (ℝ × ℝ × ℝ)) : ℝ :=
  limsup (fun r : ℝ => Real.log ((coveringNumber r.toNNReal K).toNat : ℝ) /
    Real.log (1 / r)) (𝓝[>] 0)

@[simp]
theorem upperBoxDim_empty : upperBoxDim ∅ = 0 := by
  simp [upperBoxDim, limsup_const]

private theorem eventually_pos_lt_one :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 :=
  (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)

private theorem eventually_box_nonneg (K : Set (ℝ × ℝ × ℝ)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ Real.log ((coveringNumber r.toNNReal K).toNat : ℝ) /
      Real.log (1 / r) := by
  filter_upwards [eventually_pos_lt_one] with r hr
  exact div_nonneg (Real.log_natCast_nonneg _)
    (Real.log_nonneg (one_lt_one_div hr.1 hr.2).le)

private theorem box_ratio_le {n : ℕ} (hr : 0 < r) (h1 : r < 1) (hd : 0 < d)
    (hc : (n : ℝ) * r ^ d ≤ 1) :
    Real.log (n : ℝ) / Real.log (1 / r) ≤ d := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hd.le
  have hden := Real.log_pos (one_lt_one_div hr h1)
  rw [div_le_iff₀ hden, ← Real.log_rpow (one_div_pos.mpr hr)]
  apply Real.log_le_log (by positivity)
  rw [Real.div_rpow zero_le_one hr.le, Real.one_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  exact hc

/-- The volume hypothesis first controls the actual ratios at all
sufficiently small scales, independently of the limsup operation. -/
theorem eventually_box_le_of_volume (hK : Bornology.IsBounded K) (hd : 0 < d)
    (h : Tendsto (fun r : ℝ => volume.real (thickening r K) / r ^ (3 - d))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Real.log ((coveringNumber r.toNNReal K).toNat : ℝ) /
      Real.log (1 / r) ≤ d := by
  filter_upwards [eventually_pos_lt_one, h.eventually_lt_const zero_lt_one] with r hr hv
  exact box_ratio_le hr.1 hr.2 hd ((coveringNumber_content_le hK hr.1 d).trans hv.le)

/-- The upper box bound, including the endpoint, from super-endpoint small
neighborhood estimates. No uniformity in the exponent is required. -/
theorem upperBoxDim_le_of_volume (hK : Bornology.IsBounded K) (hd : 0 < d)
    (h : ∀ s : ℝ, d < s → Tendsto (fun r : ℝ =>
      volume.real (thickening r K) / r ^ (3 - s)) (𝓝[>] 0) (𝓝 0)) :
    upperBoxDim K ≤ d := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (eventually_box_nonneg K))
    (eventually_box_le_of_volume hK (hd.trans hs) (h s hs))

private theorem volume_above_three (hK : Bornology.IsBounded K) (hd : 3 < d) :
    Tendsto (fun r : ℝ => volume.real (thickening r K) / r ^ (3 - d))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => volume.real (thickening 1 K) * r ^ (d - 3))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.rpow_const_nhds_zero (sub_pos.mpr hd)).const_mul
      (volume.real (thickening 1 K))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_pos_lt_one] with r hr
    exact div_nonneg measureReal_nonneg (Real.rpow_nonneg hr.1.le _)
  · filter_upwards [eventually_pos_lt_one] with r hr
    rw [div_eq_mul_inv, ← Real.rpow_neg hr.1.le, neg_sub]
    exact mul_le_mul_of_nonneg_right
      (measureReal_mono (thickening_mono hr.2.le K) hK.thickening.measure_lt_top.ne)
      (Real.rpow_nonneg hr.1.le _)

/-- On bounded sets the ratios defining upper box dimension are eventually
bounded from both sides, so their real limsup does not invoke a default
for an unbounded family. -/
theorem box_ratio_bounds (hK : Bornology.IsBounded K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Real.log ((coveringNumber r.toNNReal K).toNat : ℝ) / Real.log (1 / r) ∈ Icc (0 : ℝ) 4 :=
  (eventually_box_nonneg K).and
    (eventually_box_le_of_volume hK (by norm_num : (0 : ℝ) < 4)
      (volume_above_three hK (by norm_num)))

theorem upperBoxDim_bounds (hK : Bornology.IsBounded K) : upperBoxDim K ∈ Icc (0 : ℝ) 3 := by
  refine ⟨?_, upperBoxDim_le_of_volume hK (by norm_num) (fun _ => volume_above_three hK)⟩
  refine le_limsup_of_le (isBoundedUnder_of_eventually_le
    ((box_ratio_bounds hK).mono fun _ h => h.2)) fun _ hb => ?_
  obtain ⟨_, h0, h1⟩ := ((eventually_box_nonneg K).and hb).exists
  exact h0.trans h1

/-- Countable layering for the Hausdorff endpoint. Each layer can have
its own rate and its own sequence of good radii. -/
theorem hausdorff_zero_of_volume_layers {ι : Type*} [Countable ι] {A : Set (ℝ × ℝ × ℝ)}
    {S : ι → Set (ℝ × ℝ × ℝ)} (hd : 0 < d)
    (hexc : Measure.hausdorffMeasure d (A \ ⋃ i, S i) = 0)
    (hK : ∀ i, Bornology.IsBounded (S i))
    (h : ∀ i, ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧ Tendsto R atTop (𝓝 0) ∧
      Tendsto (fun n => volume.real (thickening (R n) (S i)) / (R n) ^ (3 - d)) atTop (𝓝 0)) :
    Measure.hausdorffMeasure d A = 0 := by
  have hu : Measure.hausdorffMeasure d (⋃ i, S i) = 0 := by
    apply measure_iUnion_null
    intro i
    obtain ⟨R, hpos, ht, hv⟩ := h i
    exact hausdorff_zero_of_volume_along (hK i) hd (Eventually.of_forall hpos) ht hv
  refine measure_mono_null ?_ (measure_union_null hexc hu)
  intro x hx
  by_cases hmem : x ∈ ⋃ i, S i
  · exact Or.inr hmem
  · exact Or.inl ⟨hx, hmem⟩

section Anchors

variable {B : ℝ → Set (ℝ × ℝ × ℝ)} {c : ℝ}

/-- A logarithmic loss in the radius can be absorbed by any strictly
positive loss in the exponent. -/
theorem log_radius_dominates_power {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ c * r ^ a / Real.log (Real.exp 1 / r ^ a) := by
  have he := sub_pos.mpr ha1
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => r ^ (1 - a) - a * (Real.log r * r ^ (1 - a)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using (ht.rpow_const_nhds_zero he).sub
      ((tendsto_log_mul_rpow_nhdsGT_zero he).const_mul a)
  filter_upwards [eventually_pos_lt_one, hlim.eventually_lt_const hc] with r hr h
  have hra := Real.rpow_pos_of_pos hr.1 a
  rw [Real.log_div (Real.exp_pos _).ne' hra.ne', Real.log_exp, Real.log_rpow hr.1]
  have hp := mul_nonpos_of_nonneg_of_nonpos ha.le (Real.log_nonpos hr.1.le hr.2.le)
  rw [le_div_iff₀ (show 0 < 1 - a * Real.log r by linarith)]
  have heq : r ^ (1 - a) * r ^ a = r := by
    rw [← Real.rpow_add hr.1, sub_add_cancel, Real.rpow_one]
  calc
    _ = (r ^ (1 - a) - a * (Real.log r * r ^ (1 - a))) * r ^ a := by
      calc
        _ = r ^ (1 - a) * r ^ a * (1 - a * Real.log r) := by rw [heq]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.le hra.le

/-- A bad-anchor count controls the upper box dimension even if uniform
speed is available only with one logarithm. -/
theorem upperBoxDim_le_of_log_anchors (hK : Bornology.IsBounded K) (hd : 0 < d)
    (hc : 0 < c) (hB : ∀ᶠ r : ℝ in 𝓝[>] 0, volume (B r) ≠ ∞)
    (hV : Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - d)) (𝓝[>] 0) (𝓝 0))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r) :
    upperBoxDim K ≤ d := by
  refine upperBoxDim_le_of_volume hK hd fun s hs => ?_
  obtain ⟨η, hη, hη'⟩ := exists_between
    (lt_min zero_lt_one (show 0 < (s-d) / 3 by linarith))
  let a := 1 - η
  have ha : 0 < a := sub_pos.mpr (lt_min_iff.mp hη').1
  have ha1 : a < 1 := sub_lt_self 1 hη
  have hgap : 0 < a * (3 - d) - (3 - s) := by
    dsimp [a]
    nlinarith [(lt_min_iff.mp hη').2, mul_pos hη hd]
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun r : ℝ => r ^ a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.rpow_const_nhds_zero ha, ?_⟩
    filter_upwards [eventually_pos_lt_one] with r hr
    exact Real.rpow_pos_of_pos hr.1 a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.rpow_const_nhds_zero hgap) ?_ ?_
  · filter_upwards [eventually_pos_lt_one] with r hr
    exact div_nonneg measureReal_nonneg (Real.rpow_nonneg hr.1.le _)
  · filter_upwards [eventually_pos_lt_one, log_radius_dominates_power ha ha1 hc,
      hpow.eventually hB, hpow.eventually hlog,
      hpow.eventually (hV.eventually_lt_const zero_lt_one)] with r hr hrd hf hsub hv
    have hvol : volume.real (B (r ^ a)) < (r ^ a) ^ (3 - d) := by
      rwa [div_lt_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr.1 _) _), one_mul] at hv
    rw [Real.rpow_sub hr.1 (a * (3 - d)) (3 - s), Real.rpow_mul hr.1.le]
    exact div_le_div_of_nonneg_right
      ((measureReal_mono ((thickening_mono hrd K).trans hsub) hf).trans hvol.le)
      (Real.rpow_nonneg hr.1.le _)

private theorem log_scale_ge_one {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    1 ≤ Real.log (Real.exp 1 / r) := by
  rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp]
  linarith only [Real.log_nonpos hr.le hr'.le]

/-- An explicit count at the endpoint with its logarithmic cost. There
is no assertion of zero ordinary upper Minkowski content on the whole
set unless the logarithmic exponent vanishes or the hypotheses improve. -/
theorem coveringNumber_log_content (hK : Bornology.IsBounded K) (hc : 0 < c)
    (hB : ∀ᶠ r : ℝ in 𝓝[>] 0, volume (B r) ≠ ∞)
    (hV : Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - d)) (𝓝[>] 0) (𝓝 0))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r) :
    Tendsto (fun r : ℝ => ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ d /
      Real.log (Real.exp 1 / r) ^ (3 - d)) (𝓝[>] 0) (𝓝 0) := by
  let a := 1 + c⁻¹
  let L (r : ℝ) := Real.log (Real.exp 1 / r)
  let R (r : ℝ) := a * (r * L r)
  have ha : 0 < a := by unfold a; positivity
  have ha' : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hca : 1 ≤ c * a := by
    unfold a
    rw [mul_add, mul_one, mul_inv_cancel₀ hc.ne']
    exact le_add_of_nonneg_left hc.le
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto R (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      simp only [Real.rpow_one] at h
      have hs := (ht.sub h).const_mul a
      rw [sub_zero, mul_zero] at hs
      refine hs.congr' ?_
      filter_upwards [eventually_pos_lt_one] with r hr
      unfold R L
      rw [Real.log_div (Real.exp_pos _).ne' hr.1.ne', Real.log_exp]
      ring
    · filter_upwards [eventually_pos_lt_one] with r hr
      exact mul_pos ha (mul_pos hr.1 (zero_lt_one.trans_le (log_scale_ge_one hr.1 hr.2)))
  have hv : Tendsto (fun r : ℝ => volume.real (B (R r)) / R r ^ (3 - d) * a ^ (3 - d))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using (hV.comp hR).mul_const (a ^ (3 - d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [eventually_pos_lt_one] with r hr
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hr.1.le _))
      (Real.rpow_nonneg (zero_le_one.trans (log_scale_ge_one hr.1 hr.2)) _)
  · filter_upwards [eventually_pos_lt_one, hR.eventually eventually_pos_lt_one,
      hR.eventually hB, hR.eventually hlog] with r hr hr' hf hs
    have hl : 1 ≤ L r := log_scale_ge_one hr.1 hr.2
    have hl' : 0 < L (R r) := zero_lt_one.trans_le (log_scale_ge_one hr'.1 hr'.2)
    have hrl : 0 < r * L r := mul_pos hr.1 (zero_lt_one.trans_le hl)
    have hrr : r ≤ R r :=
      (le_mul_of_one_le_right hr.1.le hl).trans (le_mul_of_one_le_left hrl.le ha')
    have hsub : r ≤ c * R r / L (R r) := by
      rw [le_div_iff₀ hl']
      calc
        _ ≤ r * L r := mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos (Real.exp_pos _) hr'.1)
            (div_le_div_of_nonneg_left (Real.exp_pos _).le hr.1 hrr)) hr.1.le
        _ ≤ c * a * (r * L r) := le_mul_of_one_le_left hrl.le hca
        _ = _ := mul_assoc _ _ _
    have hm := measureReal_mono ((thickening_mono hsub K).trans hs) hf
    calc
      _ ≤ volume.real (B (R r)) / r ^ (3 - d) / L r ^ (3 - d) :=
        div_le_div_of_nonneg_right
          ((coveringNumber_content_le hK hr.1 d).trans
            (div_le_div_of_nonneg_right hm (Real.rpow_nonneg hr.1.le _)))
          (Real.rpow_nonneg (zero_le_one.trans hl) _)
      _ = _ := by
        rw [show R r = a * (r * L r) by rfl, Real.mul_rpow ha.le hrl.le,
          div_mul_eq_div_div_swap, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne',
          Real.mul_rpow hr.1.le (zero_le_one.trans hl), div_mul_eq_div_div]

/-- Uniform radius at this layer. Both the count and its finiteness are
needed because the real-valued measure forgets an infinite value. -/
theorem hausdorff_zero_of_uniform_anchors (hK : Bornology.IsBounded K) (hd : 0 < d)
    (hc : 0 < c) (hB : ∀ᶠ r : ℝ in 𝓝[>] 0, volume (B r) ≠ ∞)
    (hV : Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - d)) (𝓝[>] 0) (𝓝 0))
    (hsub : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r) K ⊆ B r) :
    Measure.hausdorffMeasure d K = 0 := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul c
  have hlim : Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - d) / c ^ (3 - d))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hV.div_const (c ^ (3 - d))
  refine hausdorff_zero_of_volume_along hK hd ?_ hr ?_
  · filter_upwards [eventually_pos_lt_one] with r h
    exact mul_pos hc h.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_pos_lt_one] with r h
      exact div_nonneg measureReal_nonneg (Real.rpow_nonneg (mul_pos hc h.1).le _)
    · filter_upwards [eventually_pos_lt_one, hB, hsub] with r h hf hs
      rw [Real.mul_rpow hc.le h.1.le, div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (measureReal_mono hs hf) (Real.rpow_nonneg h.1.le _))
        (Real.rpow_nonneg hc.le _)

/-- The uniform radius condition may hold only almost everywhere for
Hausdorff measure, with arbitrary point-dependent constants. This is
converted into a countable union, without a measurability assumption on
the constants or on the layers. -/
theorem hausdorff_zero_of_local_anchors (hK : Bornology.IsBounded K) (hd : 0 < d)
    (hB : ∀ᶠ r : ℝ in 𝓝[>] 0, volume (B r) ≠ ∞)
    (hV : Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - d)) (𝓝[>] 0) (𝓝 0))
    (hloc : ∀ᵐ x ∂Measure.hausdorffMeasure d, x ∈ K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball x (c * r) ⊆ B r) :
    Measure.hausdorffMeasure d K = 0 := by
  let a (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let S (n : ℕ) := {x ∈ K | ∀ r : ℝ, 0 < r → r < a n → ball x (a n * r) ⊆ B r}
  have hS (n : ℕ) : Measure.hausdorffMeasure d (S n) = 0 := by
    have hsub : S n ⊆ K := fun _ hx => hx.1
    refine hausdorff_zero_of_uniform_anchors (hK.subset hsub) hd (ha n) hB hV ?_
    filter_upwards [Ioo_mem_nhdsGT (ha n)] with r hr
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp hy
    exact hx.2 r hr.1 hr.2 (mem_ball.mpr hxy)
  have hexc : Measure.hausdorffMeasure d (K \ ⋃ n, S n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hloc)
    intro x hx
    change ¬ (x ∈ K → ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball x (c * r) ⊆ B r)
    intro h
    obtain ⟨c, hc, hgood⟩ := h hx.1
    obtain ⟨u, hu, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgood
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hc (mem_Ioi.mp hu))
    obtain ⟨hnc, hnu⟩ := lt_min_iff.mp hn
    refine hx.2 (mem_iUnion.mpr ⟨n, hx.1, ?_⟩)
    intro r hr hrn
    have hg : ball x (c * r) ⊆ B r := hsmall ⟨hr, hrn.trans hnu⟩
    exact (ball_subset_ball (mul_le_mul_of_nonneg_right hnc.le hr.le)).trans hg
  refine measure_mono_null ?_ (measure_union_null hexc (measure_iUnion_null hS))
  intro x hx
  by_cases hmem : x ∈ ⋃ n, S n
  · exact Or.inr hmem
  · exact Or.inl ⟨hx, hmem⟩

/-- Geometric conclusion of the moving-cylinder argument from the count
of bad anchors and the uniform and pointwise inclusions. -/
theorem dimensions_of_bad_anchors (hK : Bornology.IsBounded K) (hd : 0 < d)
    (hc : 0 < c) (hB : ∀ᶠ r : ℝ in 𝓝[>] 0, volume (B r) ≠ ∞)
    (hV : Tendsto (fun r : ℝ => volume.real (B r) / r ^ (3 - d)) (𝓝[>] 0) (𝓝 0))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r)
    (hloc : ∀ᵐ x ∂Measure.hausdorffMeasure d, x ∈ K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball x (c * r) ⊆ B r) :
    Measure.hausdorffMeasure d K = 0 ∧ upperBoxDim K ≤ d :=
  ⟨hausdorff_zero_of_local_anchors hK hd hB hV hloc,
    upperBoxDim_le_of_log_anchors hK hd hc hB hV hlog⟩

/-- The exponents used in the SQG count. The count here takes values
in the extended nonnegative reals. Thus eventual finiteness follows
from the given limit rather than being implicit in a real coercion. -/
theorem dimensions_of_sqg_anchor_count {β : ℝ} (hK : Bornology.IsBounded K)
    (hβ : β < 1) (hc : 0 < c)
    (hV : Tendsto (fun r : ℝ => volume (B r) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] 0) (𝓝 0))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r)
    (hloc : ∀ᵐ x ∂Measure.hausdorffMeasure (5 - 3 * β), x ∈ K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball x (c * r) ⊆ B r) :
    Measure.hausdorffMeasure (5 - 3 * β) K = 0 ∧ upperBoxDim K ≤ 5 - 3 * β := by
  refine dimensions_of_bad_anchors hK (by linarith) hc ?_ ?_ hlog hloc
  · filter_upwards [hV.eventually_lt_const ENNReal.zero_lt_top] with r hr
    intro hinf
    exact hr.ne (ENNReal.div_eq_top_iff.mpr (by simp [hinf]))
  · have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hV
    rw [ENNReal.toReal_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_pos_lt_one] with r hr
    rw [Function.comp_apply, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.1.le _),
      show 3 - (5 - 3 * β) = 3 * β - 2 by ring, measureReal_def]

/-- At and above β = 2/3, mere inclusion of the singular points among
the bad anchors implies zero space-time volume. -/
theorem volume_zero_of_sqg_anchor_count {β : ℝ} (hβ : 2 / 3 ≤ β)
    (hV : Tendsto (fun r : ℝ => volume (B r) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] 0) (𝓝 0))
    (hbad : ∀ᶠ r : ℝ in 𝓝[>] 0, K ⊆ B r) : volume K = 0 := by
  refine le_antisymm (ge_of_tendsto hV ?_) bot_le
  filter_upwards [eventually_pos_lt_one, hbad] with r hr hsub
  have hle : ENNReal.ofReal (r ^ (3 * β - 2)) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_one hr.1.le hr.2.le (by linarith only [hβ]))).trans_eq ENNReal.ofReal_one
  simpa only [div_one] using ENNReal.div_le_div (measure_mono hsub) hle

/-- At β = 2/3 the logarithmic inclusion alone also gives zero
three-dimensional Hausdorff measure, independently of the speed layers. -/
theorem hausdorff_three_of_log_anchors (hK : Bornology.IsBounded K) (hc : 0 < c)
    (hV : Tendsto (fun r : ℝ => volume (B r)) (𝓝[>] 0) (𝓝 0))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r) :
    Measure.hausdorffMeasure 3 K = 0 := by
  let R (r : ℝ) := c * r / Real.log (Real.exp 1 / r)
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < R r := by
    filter_upwards [eventually_pos_lt_one] with r hr
    exact div_pos (mul_pos hc hr.1) (zero_lt_one.trans_le (log_scale_ge_one hr.1 hr.2))
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul c
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hp.mono fun _ h => h.le) ?_
    filter_upwards [eventually_pos_lt_one] with r hr
    exact div_le_self (mul_pos hc hr.1).le (log_scale_ge_one hr.1 hr.2)
  refine hausdorff_zero_of_volume_along hK (by norm_num) hp hR ?_
  simp only [sub_self, Real.rpow_zero, div_one]
  have hm := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hV
  rw [ENNReal.toReal_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hlog, hV.eventually_lt_const ENNReal.zero_lt_top] with r hs hf
  exact measureReal_mono hs hf.ne

end Anchors

section Moving

/-- Normalized earlier-time window in the moving chart. Its length is one. -/
def earlierWindow : Measure ℝ := volume.restrict (Ioo (-2 : ℝ) (-1))

theorem earlierWindow_univ : earlierWindow univ = 1 := by
  rw [earlierWindow, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

instance : IsProbabilityMeasure earlierWindow := ⟨earlierWindow_univ⟩

private theorem measure_bad_anchors_le_prod {Z : Type*} [MeasureSpace Z]
    [SFinite (volume : Measure Z)] {A : Set Z} {S : Set (ℝ × Z)}
    (hs : MeasurableSet S)
    (hbad : ∀ z ∈ A, ∀ᵐ s ∂earlierWindow, (s, z) ∈ S) :
    volume A ≤ (earlierWindow.prod volume) S := by
  rw [Measure.prod_apply_symm hs]
  refine meas_le_lintegral₀ (measurable_measure_prodMk_right
    (μ := earlierWindow) hs).aemeasurable ?_
  intro z hz
  rw [← earlierWindow_univ]
  apply measure_mono_ae
  filter_upwards [hbad z hz] with s hs'
  exact fun _ => hs'

/-- Bad anchors are charged by integrating over the moving chart. Neither
the anchors nor the target set have to be measurable. -/
theorem measure_bad_anchors_le {Z Y : Type*} [MeasureSpace Z] [MeasureSpace Y]
    [SFinite (volume : Measure Z)] {A : Set Z} {N : Set Y} {F : ℝ → Z → Y}
    (hF : Measurable (Function.uncurry F))
    (hp : ∀ᵐ s ∂earlierWindow, MeasurePreserving (F s) volume volume)
    (hbad : ∀ z ∈ A, ∀ᵐ s ∂earlierWindow, F s z ∈ N) :
    volume A ≤ volume N := by
  let S := Function.uncurry F ⁻¹' toMeasurable volume N
  have hs : MeasurableSet S := hF (measurableSet_toMeasurable _ _)
  calc
    volume A ≤ (earlierWindow.prod volume) S :=
      measure_bad_anchors_le_prod hs fun z hz =>
        (hbad z hz).mono fun _ h => subset_toMeasurable volume N h
    _ ≤ ∫⁻ _s : ℝ, volume N ∂earlierWindow := by
      rw [Measure.prod_apply hs]
      refine lintegral_mono_ae ?_
      filter_upwards [hp] with s hs'
      exact (hs'.measure_preimage (measurableSet_toMeasurable volume N).nullMeasurableSet).le.trans
        (measure_toMeasurable (μ := volume) N).le
    _ = _ := by rw [lintegral_const, earlierWindow_univ, mul_one]

variable {E : Type*} [MeasureSpace E] [SFinite (volume : Measure E)]
  {τ : ℝ} {X : ℝ → ℝ → E → E} {N A : Set (ℝ × E)}

/-- Transport from the anchor to normalized time s. The spatial maps
can depend on the time coordinate of the anchor. -/
def movingChart {E : Type*} (τ : ℝ) (X : ℝ → ℝ → E → E) (s : ℝ) (z : ℝ × E) : ℝ × E :=
  (z.1 + τ * s, X s z.1 z.2)

omit [SFinite (volume : Measure E)] in
theorem movingChart_measurable (τ : ℝ)
    (hX : Measurable (fun u : ℝ × ℝ × E => X u.1 u.2.1 u.2.2)) :
    Measurable (Function.uncurry (movingChart τ X)) :=
  ((measurable_fst.comp measurable_snd).add (measurable_const.mul measurable_fst)).prodMk hX

/-- Time translation followed by area preservation in each fiber preserves
space-time volume. -/
theorem movingChart_preserving (τ : ℝ)
    (hX : Measurable (fun u : ℝ × ℝ × E => X u.1 u.2.1 u.2.2))
    (hp : ∀ᵐ s ∂earlierWindow, ∀ᵐ t ∂(volume : Measure ℝ),
      MeasurePreserving (X s t) volume volume) :
    ∀ᵐ s ∂earlierWindow, MeasurePreserving (movingChart τ X s) volume volume := by
  filter_upwards [hp] with s hs
  have hg : Measurable (Function.uncurry (X s)) :=
    hX.comp (measurable_prodMk_left (x := s))
  exact (measurePreserving_add_right (volume : Measure ℝ) (τ * s)).skew_product hg
    (hs.mono fun _ h => h.map_eq)

/-- The bad-anchor estimate for a time-dependent, area-preserving family. -/
theorem volume_moving_anchors_le
    (hX : Measurable (fun u : ℝ × ℝ × E => X u.1 u.2.1 u.2.2))
    (hp : ∀ᵐ s ∂earlierWindow, ∀ᵐ t ∂(volume : Measure ℝ),
      MeasurePreserving (X s t) volume volume)
    (hbad : ∀ z ∈ A, ∀ᵐ s ∂earlierWindow, movingChart τ X s z ∈ N) :
    volume A ≤ volume N :=
  measure_bad_anchors_le (movingChart_measurable τ hX) (movingChart_preserving τ hX hp) hbad

omit [MeasureSpace E] [SFinite (volume : Measure E)] in
/-- A good normalized time can be chosen from a common set of full
measure in physical time, regardless of the initial anchor. -/
theorem exists_good_earlier_time {z : ℝ × E} {T : Set ℝ} (hτ : τ ≠ 0)
    (hT : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ T)
    (hgood : ¬ ∀ᵐ s ∂earlierWindow, movingChart τ X s z ∈ N) :
    ∃ s ∈ Ioo (-2 : ℝ) (-1), z.1 + τ * s ∈ T ∧ movingChart τ X s z ∉ N := by
  have ht : ∀ᵐ s ∂(volume : Measure ℝ), z.1 + τ * s ∈ T := by
    rw [ae_iff]
    change volume ((τ * ·) ⁻¹' ((z.1 + ·) ⁻¹' {u | u ∉ T})) = 0
    rw [Real.volume_preimage_mul_left hτ, measure_preimage_add, ae_iff.mp hT, mul_zero]
  by_contra! h
  apply hgood
  unfold earlierWindow
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ht] with s hs ht'
  exact h s hs ht'

/-- At a bad anchor the moving slice fails for almost every normalized
time in the unit window. The chart starts at the physical anchor time. -/
def badAnchors (τ : ℝ) (X : ℝ → ℝ → E → E) (N : Set (ℝ × E)) : Set (ℝ × E) :=
  {z | ∀ᵐ s ∂earlierWindow, movingChart τ X s z ∈ N}

omit [SFinite (volume : Measure E)] in
/-- Equivalence with the time average of the indicator in the count. -/
theorem mem_badAnchors_iff_average (z : ℝ × E)
    (hX : Measurable (fun u : ℝ × ℝ × E => X u.1 u.2.1 u.2.2))
    (hN : MeasurableSet N) :
    z ∈ badAnchors τ X N ↔
      (∫⁻ s in Ioo (-2 : ℝ) (-1), N.indicator (fun _ => (1 : ℝ≥0∞))
        (movingChart τ X s z)) = 1 := by
  let T := (fun s : ℝ => movingChart τ X s z) ⁻¹' N
  have hT : MeasurableSet T :=
    (movingChart_measurable τ hX).comp (measurable_prodMk_right (y := z)) hN
  have heq : (fun s : ℝ => N.indicator (fun _ => (1 : ℝ≥0∞)) (movingChart τ X s z)) =
      T.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext s
    by_cases h : movingChart τ X s z ∈ N
    · rw [indicator_of_mem h, indicator_of_mem (show s ∈ T from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show s ∉ T from h)]
  rw [heq, lintegral_indicator_fun_one hT]
  change (∀ᵐ s ∂earlierWindow, s ∈ T) ↔ earlierWindow T = 1
  rw [ae_mem_iff_measure_eq hT.nullMeasurableSet, earlierWindow_univ]

omit [SFinite (volume : Measure E)] in
theorem measurableSet_badAnchors
    (hX : Measurable (fun u : ℝ × ℝ × E => X u.1 u.2.1 u.2.2))
    (hN : MeasurableSet N) : MeasurableSet (badAnchors τ X N) := by
  let S := Function.uncurry (movingChart τ X) ⁻¹' N
  have hs : MeasurableSet S := movingChart_measurable τ hX hN
  have heq : badAnchors τ X N =
      {z | earlierWindow ((fun s => (s, z)) ⁻¹' S) = earlierWindow univ} := by
    ext z
    exact ae_mem_iff_measure_eq ((measurable_prodMk_right (y := z)) hs).nullMeasurableSet
  rw [heq]
  exact measurableSet_eq_fun (measurable_measure_prodMk_right hs) measurable_const

theorem volume_badAnchors_le
    (hX : Measurable (fun u : ℝ × ℝ × E => X u.1 u.2.1 u.2.2))
    (hp : ∀ᵐ s ∂earlierWindow, ∀ᵐ t ∂(volume : Measure ℝ),
      MeasurePreserving (X s t) volume volume) :
    volume (badAnchors τ X N) ≤ volume N :=
  volume_moving_anchors_le (τ := τ) hX hp (fun _ hz => hz)

private theorem volume_affine_preimage (t : ℝ) (hτ : 0 < τ) (T : Set ℝ) :
    volume ((fun s => t + τ * s) ⁻¹' T) = ENNReal.ofReal τ⁻¹ * volume T := by
  change volume ((τ * ·) ⁻¹' ((t + ·) ⁻¹' T)) = _
  rw [Real.volume_preimage_mul_left hτ.ne', measure_preimage_add, abs_of_pos (inv_pos.mpr hτ)]

/-- Counting anchors at one physical time uses a change of scale in time.
Only measurability and area preservation for the single family based at
that time are needed. The target and the anchors can be arbitrary sets. -/
theorem volume_moving_slice_le {t : ℝ} {Y : ℝ → E → E} {S : Set E}
    (hτ : 0 < τ) (hY : Measurable (Function.uncurry Y))
    (hp : ∀ᵐ s ∂earlierWindow, MeasurePreserving (Y s) volume volume)
    (hbad : ∀ x ∈ S, ∀ᵐ s ∂earlierWindow, (t + τ * s, Y s x) ∈ N) :
    volume S ≤ ENNReal.ofReal τ⁻¹ *
      volume (N ∩ (Icc (t - 2 * τ) (t - τ) ×ˢ univ)) := by
  let P := N ∩ (Icc (t - 2 * τ) (t - τ) ×ˢ univ)
  let Q := toMeasurable volume P
  let A := (fun p : ℝ × E => (t + τ * p.1, Y p.1 p.2)) ⁻¹' Q
  let B := (fun p : ℝ × E => (t + τ * p.1, p.2)) ⁻¹' Q
  have hQ : MeasurableSet Q := measurableSet_toMeasurable _ _
  have hT : Measurable (fun p : ℝ × E => t + τ * p.1) :=
    measurable_const.add (measurable_const.mul measurable_fst)
  have hA : MeasurableSet A := (hT.prodMk hY) hQ
  have hB : MeasurableSet B := (hT.prodMk measurable_snd) hQ
  calc
    volume S ≤ (earlierWindow.prod volume) A := by
      apply measure_bad_anchors_le_prod hA
      intro x hx
      have hI : ∀ᵐ s ∂earlierWindow, s ∈ Ioo (-2 : ℝ) (-1) :=
        ae_restrict_mem measurableSet_Ioo
      filter_upwards [hbad x hx, hI]
        with s hs hs'
      apply subset_toMeasurable volume P
      refine ⟨hs, ⟨?_, ?_⟩, mem_univ _⟩
      · linarith only [mul_lt_mul_of_pos_left hs'.1 hτ]
      · linarith only [mul_lt_mul_of_pos_left hs'.2 hτ]
    _ ≤ (earlierWindow.prod volume) B := by
      rw [Measure.prod_apply hA, Measure.prod_apply hB]
      refine lintegral_mono_ae ?_
      filter_upwards [hp] with s hs
      exact (hs.measure_preimage ((measurable_prodMk_left (x := s) hB).nullMeasurableSet)).le
    _ ≤ ENNReal.ofReal τ⁻¹ * (volume.prod volume) Q := by
      rw [Measure.prod_apply_symm hB, Measure.prod_apply_symm hQ,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      refine le_trans ((Measure.le_iff'.mp Measure.restrict_le_self)
        ((fun s => (s, x)) ⁻¹' B)) ?_
      exact (volume_affine_preimage t hτ ((fun u => (u, x)) ⁻¹' Q)).le
    _ = _ := congrArg (ENNReal.ofReal τ⁻¹ * ·) (measure_toMeasurable (μ := volume) P)

/-- The factor from the change of time cancels one power of the
dissipative time scale. Here M can be any nonnegative integral over the
physical window, including a sum of truncated difference energies. -/
theorem volume_moving_sqg_slice_le {t r ν β C : ℝ} {M : ℝ≥0∞} {Y : ℝ → E → E}
    {S : Set E} (hr : 0 < r) (hν : 0 < ν) (hY : Measurable (Function.uncurry Y))
    (hp : ∀ᵐ s ∂earlierWindow, MeasurePreserving (Y s) volume volume)
    (hbad : ∀ x ∈ S, ∀ᵐ s ∂earlierWindow, (t + r ^ β / ν * s, Y s x) ∈ N)
    (hN : volume (N ∩ (Icc (t - 2 * r ^ β / ν) (t - r ^ β / ν) ×ˢ univ)) ≤
      ENNReal.ofReal (C * r ^ (3 * β - 2)) * M) :
    volume S ≤ ENNReal.ofReal (ν * C * r ^ (2 * β - 2)) * M := by
  have hτ : 0 < r ^ β / ν := by positivity
  rw [mul_div_assoc 2] at hN
  refine (volume_moving_slice_le hτ hY hp hbad).trans ?_
  calc
    _ ≤ ENNReal.ofReal (r ^ β / ν)⁻¹ * (ENNReal.ofReal (C * r ^ (3 * β - 2)) * M) :=
      mul_le_mul_right hN _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hτ).le]
      congr 2
      rw [show 3 * β - 2 = (2 * β - 2) + β by ring, Real.rpow_add hr, inv_div]
      calc
        _ = ν * C * r ^ (2 * β - 2) * (r ^ β / r ^ β) := by ring
        _ = _ := by rw [div_self (Real.rpow_pos_of_pos hr _).ne', mul_one]

end Moving

/-- The moving count combined with the two neighborhood inclusions.
The only volume estimate required concerns the failed tests at their
own times. The flow is allowed to vary with the scale. -/
theorem dimensions_of_moving_count {K : Set (ℝ × ℝ × ℝ)} {c β : ℝ}
    {N B : ℝ → Set (ℝ × ℝ × ℝ)} {τ : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ}
    (hK : Bornology.IsBounded K) (hβ : β < 1) (hc : 0 < c)
    (hN : Tendsto (fun r : ℝ => volume (N r) / ENNReal.ofReal (r ^ (3 * β - 2)))
      (𝓝[>] 0) (𝓝 0))
    (hX : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Measurable (fun u : ℝ × ℝ × ℝ × ℝ => X r u.1 u.2.1 u.2.2))
    (hp : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ s ∂earlierWindow, ∀ᵐ t ∂(volume : Measure ℝ),
      MeasurePreserving (X r s t) volume volume)
    (hbad : ∀ᶠ r : ℝ in 𝓝[>] 0, B r ⊆ badAnchors (τ r) (X r) (N r))
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, thickening (c * r / Real.log (Real.exp 1 / r)) K ⊆ B r)
    (hloc : ∀ᵐ x ∂Measure.hausdorffMeasure (5 - 3 * β), x ∈ K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball x (c * r) ⊆ B r) :
    Measure.hausdorffMeasure (5 - 3 * β) K = 0 ∧ upperBoxDim K ≤ 5 - 3 * β := by
  refine dimensions_of_sqg_anchor_count hK hβ hc ?_ hlog hloc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hX, hp, hbad] with r hXr hpr hbr
  exact ENNReal.div_le_div_right
    ((measure_mono hbr).trans (volume_badAnchors_le hXr hpr)) _

section SliceTest

variable {β ξ b δ C R O : ℝ}

/-- Power of the single cutoff used for all failing test radii. -/
def sliceCutoffExponent (β ξ b : ℝ) : ℝ := ξ * b / (2 * (β / 2 + b))

/-- The oscillation threshold in physical coordinates. -/
def sliceThreshold (β ξ b δ r R : ℝ) : ℝ :=
  δ * r ^ (1 - β) * (R / r) ^ (β / 2) * max 1 ((R / r ^ ξ) ^ b)

/-- The chosen Sobolev exponent meets the earlier-time test, including
its lower endpoint. The remaining entries give explicit admissible
choices of the two weight parameters. -/
theorem slice_test_parameters (hβ : 2 / 3 ≤ β) (hβ' : β < 1) :
    let q := 4 / (2 - β)
    2 / β ≤ q ∧ 1 - 2 / q = β / 2 ∧
      0 < 1 / (2 * q) ∧ 1 / (2 * q) < 2 / q ∧ 0 < β / 2 ∧ β / 2 < β := by
  dsimp only
  have hp : 0 < β := by linarith only [hβ]
  have hs : 0 < 2 - β := by linarith only [hβ']
  have hq : 0 < 4 / (2 - β) := by positivity
  refine ⟨(div_le_div_iff₀ hp hs).mpr (by linarith only [hβ]), ?_, by positivity, ?_,
    half_pos hp, half_lt_self hp⟩
  · rw [div_div_eq_mul_div]
    ring
  · rw [div_mul_eq_div_div]
    exact div_lt_div_of_pos_right (by norm_num) hq

theorem sliceThreshold_multiple {L : ℝ} (hr : 0 < r) :
    sliceThreshold β ξ b δ r (r * L) =
      δ * r ^ (1 - β) * L ^ (β / 2) * max 1 ((r * L / r ^ ξ) ^ b) := by
  rw [sliceThreshold, mul_div_cancel_left₀ _ hr.ne']

theorem sliceCutoffExponent_pos (hβ : 0 < β) (hξ : 0 < ξ) (hb : 0 < b) :
    0 < sliceCutoffExponent β ξ b := by
  unfold sliceCutoffExponent
  positivity

theorem sliceCutoff_tendsto (hβ : 0 < β) (hξ : 0 < ξ) (hb : 0 < b) :
    Tendsto (fun r : ℝ => r ^ sliceCutoffExponent β ξ b) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr
    ⟨ht.rpow_const_nhds_zero (sliceCutoffExponent_pos hβ hξ hb), ?_⟩
  filter_upwards [eventually_pos_lt_one] with r hr
  exact Real.rpow_pos_of_pos hr.1 _

private theorem sliceThreshold_large (hβ : 0 < β) (hb : 0 < b) (hδ : 0 < δ)
    (hr : 0 < r) (hR : r ^ sliceCutoffExponent β ξ b ≤ R) :
    δ * r ^ (1 - 3 * β / 2 - ξ * b / 2) ≤ sliceThreshold β ξ b δ r R := by
  let κ := sliceCutoffExponent β ξ b
  have hk : κ * (β / 2 + b) = ξ * b / 2 := by
    unfold κ sliceCutoffExponent
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
  have hpow : 1 - 3 * β / 2 - ξ * b / 2 =
      (1 - β) + (κ - 1) * (β / 2) + (κ - ξ) * b := by
    linarith only [hk]
  calc
    _ = δ * r ^ (1 - β) * (r ^ κ / r) ^ (β / 2) * (r ^ κ / r ^ ξ) ^ b := by
      rw [hpow, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_mul hr.le (κ - 1),
        Real.rpow_mul hr.le (κ - ξ), Real.rpow_sub_one hr.ne', Real.rpow_sub hr κ ξ]
      ring
    _ ≤ _ := by
      unfold sliceThreshold
      have hR' := (Real.rpow_pos_of_pos hr κ).trans_le hR
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hR hr.le)
            (half_pos hβ).le) (by positivity)
      · exact (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hR (Real.rpow_nonneg hr.le _)) hb.le).trans
            (le_max_right _ _)

/-- The far-field weight forces every failed test below a single shrinking
cutoff. This remains true at β = 2/3. The radius need not be dyadic. -/
theorem large_slice_test_excluded (hβ : 2 / 3 ≤ β) (hξ : 0 < ξ) (hb : 0 < b)
    (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R O : ℝ, 0 < R → O ≤ 2 * M →
      sliceThreshold β ξ b δ r R ≤ O → R < r ^ sliceCutoffExponent β ξ b := by
  have he : 1 - 3 * β / 2 - ξ * b / 2 < 0 := by
    linarith only [hβ, mul_pos hξ hb]
  have ht := (tendsto_const_mul_atTop_of_pos hδ).mpr (tendsto_rpow_neg_nhdsGT_zero he)
  filter_upwards [eventually_pos_lt_one, ht.eventually (eventually_gt_atTop (2 * M))]
    with r hr h
  intro R O _ hO hbad
  by_contra! hR
  exact h.not_ge ((sliceThreshold_large (by linarith only [hβ]) hb hδ hr.1 hR).trans
    (hbad.trans hO))

private theorem sliceCharge_cancel (hr : 0 < r) (hR : 0 < R) (hδ : 0 < δ) (β : ℝ) :
    (16 / δ ^ 2 * r ^ (3 * β - 2) * R ^ (2 - β)) *
      (δ * r ^ (1 - β) * (R / r) ^ (β / 2)) ^ 2 = 16 * R ^ 2 := by
  have hbase : δ * r ^ (1 - β) * (R / r) ^ (β / 2) =
      δ * r ^ (1 - β - β / 2) * R ^ (β / 2) := by
    rw [Real.div_rpow hR.le hr.le, Real.rpow_sub hr (1 - β)]
    ring
  rw [hbase, mul_pow _ (R ^ (β / 2)), mul_pow δ, ← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_mul_natCast hR.le]
  calc
    _ = 16 * (δ ^ 2 / δ ^ 2) *
        (r ^ (3 * β - 2) * r ^ ((1 - β - β / 2) * ((2 : ℕ) : ℝ))) *
        (R ^ (2 - β) * R ^ (β / 2 * ((2 : ℕ) : ℝ))) := by ring
    _ = _ := by
      rw [div_self (by positivity : δ ^ 2 ≠ 0), ← Real.rpow_add hr, ← Real.rpow_add hR,
        show 3 * β - 2 + (1 - β - β / 2) * ((2 : ℕ) : ℝ) = 0 by norm_num; ring,
        show 2 - β + β / 2 * ((2 : ℕ) : ℝ) = 2 by norm_num,
        Real.rpow_zero, Real.rpow_two, mul_one, mul_one]

private theorem volume_closedBall_two (x : ℝ × ℝ) (hR : 0 < R) :
    volume (closedBall x (2 * R)) = ENNReal.ofReal (16 * R ^ 2) := by
  rcases x with ⟨x, y⟩
  rw [← closedBall_prod_same, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- A failed test charges a fixed multiple of the truncated energy in the
test ball. No real-valued conversion of a possibly infinite integral is
made. The coefficient 16 is the area of the sup ball of radius 2. -/
theorem slice_test_charge {I : ℝ≥0∞} (x : ℝ × ℝ) (hr : 0 < r) (hR : 0 < R)
    (hδ : 0 < δ) (hbad : sliceThreshold β ξ b δ r R ≤ O)
    (hSob : ENNReal.ofReal (O ^ 2) ≤ ENNReal.ofReal (C * R ^ (β - 2)) * I) :
    volume (closedBall x (2 * R)) ≤ ENNReal.ofReal (16 * C / δ ^ 2 * r ^ (3 * β - 2)) * I := by
  let A := 16 / δ ^ 2 * r ^ (3 * β - 2) * R ^ (2 - β)
  have hA : 0 ≤ A := by unfold A; positivity
  have hO : δ * r ^ (1 - β) * (R / r) ^ (β / 2) ≤ O :=
    (le_mul_of_one_le_right (by positivity) (le_max_left _ _)).trans hbad
  have he : A * (C * R ^ (β - 2)) = 16 * C / δ ^ 2 * r ^ (3 * β - 2) := by
    calc
      _ = 16 * C / δ ^ 2 * r ^ (3 * β - 2) * (R ^ (2 - β) * R ^ (β - 2)) := by
        unfold A
        ring
      _ = _ := by
        rw [← Real.rpow_add hR, show 2 - β + (β - 2) = 0 by ring, Real.rpow_zero, mul_one]
  rw [volume_closedBall_two x hR, ← sliceCharge_cancel hr hR hδ β, ENNReal.ofReal_mul hA]
  refine (mul_le_mul_right ((ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) hO 2)).trans hSob) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA, he]

end SliceTest

section Specification

private theorem count_le_one_of_log_le (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (h : Real.log (n : ℝ) / Real.log (1 / r) ≤ d) :
    (n : ℝ) * r ^ d ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [div_le_iff₀ (Real.log_pos (one_lt_one_div hr hr')),
    ← Real.log_rpow (one_div_pos.mpr hr),
    Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (one_div_pos.mpr hr) _),
    Real.div_rpow zero_le_one hr.le, Real.one_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hr _)] at h
  exact h

private theorem half_scale_limits {s t : ℝ} (ht' : t < s) :
    Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun r : ℝ => (2 : ℝ) ^ t * r ^ (s - t)) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.div_const 2, ?_⟩
    filter_upwards [eventually_pos_lt_one] with r hr
    exact half_pos hr.1
  have hcost : Tendsto (fun r : ℝ => (2 : ℝ) ^ t * r ^ (s - t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hi.rpow_const_nhds_zero (sub_pos.mpr ht')).const_mul (2 ^ t)
  exact ⟨hhalf, hcost⟩

private theorem count_at_half_scale {m n : ℕ} {s t : ℝ} (hr : 0 < r) (hmn : m ≤ n)
    (hn : (n : ℝ) * (r / 2) ^ t ≤ 1) (hc : (2 : ℝ) ^ t * r ^ (s - t) ≤ 1) :
    (m : ℝ) * r ^ s ≤ 1 := by
  calc
    _ ≤ (n : ℝ) * r ^ s :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (Real.rpow_nonneg hr.le _)
    _ = (n : ℝ) * (r / 2) ^ t * (2 ^ t * r ^ (s - t)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, mul_assoc _
          (r ^ t / 2 ^ t), div_mul_cancel₀ _ (by positivity), mul_assoc,
          ← Real.rpow_add hr, add_sub_cancel]
    _ ≤ 1 := (mul_le_of_le_one_left (mul_nonneg
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t) (Real.rpow_nonneg hr.le _))
          hn).trans hc

/-- Transfer from the usual logarithmic definition to the independent
specification, which uses finite open covers at all sufficiently small radii. -/
theorem upperBoxLE_of_upperBoxDim (hK : Bornology.IsBounded K) (hd : upperBoxDim K ≤ d) :
    upperBoxLE K d := by
  classical
  intro s hs
  obtain ⟨t, ht, ht'⟩ := exists_between hs
  have hratio := eventually_lt_of_limsup_lt (hd.trans_lt ht)
    (isBoundedUnder_of_eventually_le ((box_ratio_bounds hK).mono fun _ h => h.2))
  obtain ⟨hhalf, hcost⟩ := half_scale_limits ht'
  filter_upwards [eventually_pos_lt_one, hhalf.eventually hratio, hcost.eventually_lt_const zero_lt_one]
    with r hr hr' hcost'
  have hp := half_pos hr.1
  have hf := (coveringNumber_volume hK hp).1
  let S := minimalCover (r / 2).toNNReal K
  have hfin : S.Finite := finite_minimalCover
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_minimalCover hf hx
    change edist x y ≤ (↑(r / 2).toNNReal : ℝ≥0∞) at hxy
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hp.le, edist_le_ofReal hp.le] at hxy
    exact mem_iUnion₂.mpr
      ⟨y, hfin.mem_toFinset.mpr hy, mem_ball.mpr (hxy.trans_lt (half_lt_self hr.1))⟩
  · rw [← Set.ncard_eq_toFinset_card S hfin, Set.ncard_def, show
      S.encard = coveringNumber (r / 2).toNNReal K from encard_minimalCover hf]
    have hn := count_le_one_of_log_le _ hp ((half_lt_self hr.1).trans hr.2) hr'.le
    exact count_at_half_scale hr.1 le_rfl hn hcost'.le

/-- Conversely the open covers in the specification control the logarithmic
dimension. The centers may be external. Using half the scale prevents
any assumption about attainment on boundaries. -/
theorem upperBoxDim_le_of_upperBoxLE (hd : 0 ≤ d) (h : upperBoxLE K d) :
    upperBoxDim K ≤ d := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  obtain ⟨t, ht, ht'⟩ := exists_between hs
  obtain ⟨hhalf, hcost⟩ := half_scale_limits ht'
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (eventually_box_nonneg K)) ?_
  filter_upwards [eventually_pos_lt_one, hhalf.eventually (h t ht), hcost.eventually_lt_const
    zero_lt_one] with r hr hr' hcost'
  obtain ⟨F, hsub, hF⟩ := hr'
  have hp := half_pos hr.1
  have hcover : Metric.IsCover (r / 2).toNNReal K (F : Set Z) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hsub hx)
    exact ⟨y, hy, show edist x y ≤ (↑(r / 2).toNNReal : ℝ≥0∞) from by
      rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hp.le, edist_le_ofReal hp.le]
      exact (mem_ball.mp hxy).le⟩
  have he : (2 : ℝ≥0) * (r / 2).toNNReal = r.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hp.le,
      Real.coe_toNNReal _ hr.1.le, mul_div_cancel₀ _ (by norm_num)]
  have hle := (packingNumber_two_mul_le_externalCoveringNumber (r / 2).toNNReal K).trans
    hcover.externalCoveringNumber_le_encard
  rw [he, Set.encard_coe_eq_coe_finsetCard] at hle
  have hn : (coveringNumber r.toNNReal K).toNat ≤ F.card := by
    simpa using ENat.toNat_le_toNat
      ((coveringNumber_le_packingNumber r.toNNReal K).trans hle) (by simp)
  exact box_ratio_le hr.1 hr.2 (hd.trans_lt hs)
    (count_at_half_scale hr.1 hn hF hcost'.le)

theorem upperBoxLE_iff (hK : Bornology.IsBounded K) (hd : 0 ≤ d) :
    upperBoxLE K d ↔ upperBoxDim K ≤ d :=
  ⟨upperBoxDim_le_of_upperBoxLE hd, upperBoxLE_of_upperBoxDim hK⟩

/-- Spatial upper content is monotone without a measurability assumption. -/
theorem zeroContentX.mono {S T : Set X} (hT : zeroContentX T d) (hST : S ⊆ T) :
    zeroContentX S d := by
  intro ε hε
  filter_upwards [hT ε hε] with r hr
  exact (measure_mono (thickening_subset_of_subset r hST)).trans hr

/-- Compact boxes may exhaust an arbitrary open time set. For each fixed
time in the set, the boxes contain every compact spatial section eventually. -/
theorem exists_spaceTime_exhaustion {I : Set ℝ} (hI : IsOpen I) :
    ∃ C : ℕ → Set Z, (∀ n, IsCompact (C n)) ∧ (∀ n, C n ⊆ I ×ˢ univ) ∧
      ∀ t ∈ I, ∀ S : Set X, IsCompact S → ∀ᶠ n in atTop, {t} ×ˢ S ⊆ C n := by
  obtain ⟨F, hF, hFI, hcov, hmono⟩ := hI.exists_iUnion_isClosed
  let C (n : ℕ) := (F n ∩ closedBall (0 : ℝ) n) ×ˢ closedBall (0 : X) n
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    exact ((isCompact_closedBall (0 : ℝ) n).inter_left (hF n)).prod (isCompact_closedBall _ _)
  · exact fun n _ hz => ⟨hFI n hz.1.1, mem_univ _⟩
  · intro t ht S hS
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show t ∈ ⋃ n, F n by rwa [hcov])
    obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : X)
    filter_upwards [eventually_ge_atTop n, tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (dist t (0 : ℝ))), tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop R)] with j hj hjt hjR
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    change u = t at hu
    subst u
    exact ⟨⟨hmono hj hn, mem_closedBall.mpr hjt⟩, closedBall_subset_closedBall hjR (hR hx)⟩

/-- One common null set of times works for every compact spatial set.
The compact estimates may start at scales depending on the compact set. -/
theorem dimensionalConclusion_of_compacts {I : Set ℝ} {β : ℝ} {θ : Scalar}
    (hI : IsOpen I)
    (h : ∀ C : Set Z, IsCompact C → C ⊆ I ×ˢ univ →
      Measure.hausdorffMeasure (5 - 3 * β) (singular I β θ ∩ C) = 0 ∧
      upperBoxDim (singular I β θ ∩ C) ≤ 5 - 3 * β ∧
      ∀ᵐ t ∂volume, zeroContentX (trace (singular I β θ ∩ C) t) (4 - 3 * β)) :
    dimensionalConclusion I β θ := by
  obtain ⟨C, hc, hsub, hex⟩ := exists_spaceTime_exhaustion hI
  have hC (n) := h (C n) (hc n) (hsub n)
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun n => (hC n).1)
    intro z hz
    obtain ⟨n, hn⟩ := (hex z.1 hz.1 {z.2} isCompact_singleton).exists
    exact mem_iUnion.mpr ⟨n, hz, hn ⟨rfl,rfl⟩⟩
  · intro S hs hs'
    exact upperBoxLE_of_upperBoxDim (hs.isBounded.subset inter_subset_right) (h S hs hs').2.1
  · have ha := ae_all_iff.mpr fun n => (hC n).2.2
    filter_upwards [ae_restrict_mem hI.measurableSet, ae_restrict_of_ae ha] with t ht ht'
    intro S hs
    obtain ⟨n, hn⟩ := (hex t ht S hs).exists
    exact (ht' n).mono fun _ hx => ⟨hx.1, hn ⟨rfl, hx.2⟩⟩

end Specification

end PartialSQG
