/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EntropyLift
import PartialSQG.MovingLaw
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Common initial and terminal times for moving entropies

Spatial sections are viewed in L¹ on each member of a countable exhaustion.
The resulting Lebesgue times can be chosen before the path, cutoff, exponent
or scale. Only the two one-sided limits that face the interval are used.
-/

@[expose] public section
open Set Filter Topology MeasureTheory IsUnifLocDoublingMeasure Metric
open scoped ContDiff
noncomputable section
namespace PartialSQG
namespace EntropyTime

/-- A local L¹ Lebesgue point of the physical scalar, defined without
reference to any spatial test, path, truncation level or scale. -/
def LocalPoint (θ : Scalar) (s : ℝ) : Prop :=
  ∀ n : ℕ,
    let e := fun t => ∫ x in ball (0:X) (n:ℝ), |θ t x - θ s x|
    Tendsto (fun h => ⨍ t in Icc s (s+h), e t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun h => ⨍ t in Icc (s-h) s, e t) (𝓝[>] (0:ℝ)) (𝓝 0)

private theorem measurable_of_distances {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ → E}
    (h : ∀ z : E, Measurable (fun t => dist (f t) z)) :
    Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  choose r hr hs using fun z : U => Metric.isOpen_iff.mp hU z.1 z.2
  have hu : U = ⋃ z : U, ball z.1 (r z) := by
    refine Subset.antisymm ?_ (iUnion_subset hs)
    exact fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩
  obtain ⟨T,ht,ht'⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : U => ball z.1 (r z)) (fun _ => isOpen_ball)
  rw [hu,← ht']
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion ht fun z _ => h z.1 measurableSet_Iio

private theorem vector_bilateral {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hi : LocallyIntegrable f volume) :
    ∀ᵐ s : ℝ,
      Tendsto (fun h => ⨍ t in Icc s (s+h), dist (f t) (f s)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun h => ⨍ t in Icc (s-h) s, dist (f t) (f s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average_norm_sub hi] with s hs
  simp only [dist_eq_norm]
  constructor
  · apply (hs.comp s.tendsto_Icc_vitaliFamily_right).comp
      (show Tendsto (fun h => s+h) (𝓝[>] (0:ℝ)) (𝓝[>] s) from ?_)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((show Continuous (fun h : ℝ => s+h) by fun_prop).tendsto' 0 s
      (by simp)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right _ hh
  · apply (hs.comp s.tendsto_Icc_vitaliFamily_left).comp
      (show Tendsto (fun h => s-h) (𝓝[>] (0:ℝ)) (𝓝[<] s) from ?_)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((show Continuous (fun h : ℝ => s-h) by fun_prop).tendsto' 0 s
      (by simp)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact sub_lt_self _ hh

private theorem local_bounded {θ : Scalar} {B : ℝ} (hθ : Measurable (Function.uncurry θ))
    (hb : ∀ t x, |θ t x| ≤ B) : ∀ᵐ s : ℝ, LocalPoint θ s := by
  unfold LocalPoint
  rw [ae_all_iff]
  intro n
  let μ : Measure X := volume.restrict (ball (0:X) (n:ℝ))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  let : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let : MeasurableSpace (X →₁[μ] ℝ) := borel _
  let : BorelSpace (X →₁[μ] ℝ) := ⟨rfl⟩
  have hi (t : ℝ) : Integrable (θ t) μ :=
    Integrable.of_bound hθ.of_uncurry_left.aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb t x)
  let F := fun t => (hi t).toL1 (θ t)
  have hF (t : ℝ) (z : X →₁[μ] ℝ) :
      dist (F t) z = ∫ x, dist (θ t x) (z x) ∂μ := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hi t).coeFn_toL1] with x hx
    exact congrArg (fun y => dist y (z x)) hx
  have hm : Measurable F := by
    apply measurable_of_distances
    intro z
    simp_rw [hF]
    have h : Measurable (fun p : Z => dist (θ p.1 p.2) (z p.2)) :=
      hθ.dist ((Lp.stronglyMeasurable z).measurable.comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hloc : LocallyIntegrable F volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    apply IntegrableOn.of_bound hK.measure_lt_top hm.aestronglyMeasurable (∫ _ : X, B ∂μ)
    refine ae_of_all _ fun t => ?_
    rw [show ‖F t‖ = _ from L1.norm_of_fun_eq_integral_norm (hi t)]
    apply integral_mono (hi t).norm (integrable_const B)
    exact fun x => by simpa only [Real.norm_eq_abs] using hb t x
  have he (s t : ℝ) : dist (F t) (F s) = ∫ x in ball (0:X) (n:ℝ), |θ t x - θ s x| := by
    rw [hF]
    apply integral_congr_ae
    filter_upwards [(hi s).coeFn_toL1] with x hx
    change dist (θ t x) ((hi s).toL1 (θ s) x) = _
    rw [hx,Real.dist_eq]
  filter_upwards [vector_bilateral hloc] with s hs
  simp_rw [he] at hs
  exact hs

variable {θ : Scalar} {a d B : ℝ}

/-- The full-measure set is independent of all paths and spatial tests.
The cutoff for exceptional rows occurs only in the proof. -/
theorem ae_localPoint (hθ : Measurable (Function.uncurry θ)) (hB : 0 ≤ B)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc a d), LocalPoint θ t := by
  let g : Scalar := fun t x => max (-B) (Min.min B (θ t x))
  have hg : Measurable (Function.uncurry g) :=
    measurable_const.max (measurable_const.min hθ)
  have hgb (t : ℝ) (x : X) : |g t x| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩
  have he : ∀ᵐ t ∂volume.restrict (Icc a d), g t =ᵐ[volume] θ t := by
    filter_upwards [hb] with t ht
    filter_upwards [ht] with x hx
    simp only [g,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  have ha : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff,measure_singleton]
  have hd : ∀ᵐ s : ℝ, s ≠ d := by simp [ae_iff,measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [local_bounded hg hgb,(ae_restrict_iff' measurableSet_Icc).mp he,
      ha,hd] with s hs hs' hsa hsd hm
  intro n
  have eqavg {J : Set ℝ} (hJ : J ⊆ Icc a d) :
      (⨍ t in J, ∫ x in ball (0:X) (n:ℝ), |g t x-g s x|) =
      ⨍ t in J, ∫ x in ball (0:X) (n:ℝ), |θ t x-θ s x| := by
    rw [average_eq,average_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ he] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae (hs' hm)] with x hx hy
    rw [hx,hy]
  have h₁ := lt_of_le_of_ne hm.1 hsa.symm
  have h₂ := lt_of_le_of_ne hm.2 hsd
  constructor
  · apply (hs n).1.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h₂))] with h hh
    exact eqavg (Icc_subset_Icc hm.1 (by linarith [show h < d-s from hh]))
  · apply (hs n).2.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h₁))] with h hh
    exact eqavg (Icc_subset_Icc (by linarith [show h < s-a from hh]) hm.2)

open scoped NNReal
variable {q : ℝ} {φ : X → ℝ} {Y : ℝ → X}

private theorem pointwise_bound {d w z u v M L p : ℝ} (hq : 2 ≤ q)
    (hw : |w| ≤ M) (hd : |w-z| ≤ L * d) (hu : |u| ≤ B) (hv : |v| ≤ B)
    (hp : |p| ≤ B) :
    |w * |u-p| ^ q - z * |v-p| ^ q| ≤
      M * (q * (2*B) ^ (q-1)) * |u-v| + (L * (2*B)^q) * d := by
  have h₁ : |u-p| ≤ 2*B := (abs_sub _ _).trans (by linarith)
  have h₂ : |v-p| ≤ 2*B := (abs_sub _ _).trans (by linarith)
  have h₃ := shiftPower_lipschitz hq h₁ h₂
  rw [sub_sub_sub_cancel_right] at h₃
  have h₄ := Real.rpow_le_rpow (abs_nonneg _) h₂ (show 0 ≤ q by linarith)
  rw [show w * |u-p| ^ q - z * |v-p| ^ q =
    w * (|u-p| ^ q - |v-p| ^ q) + (w-z) * |v-p| ^ q by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    mul_assoc M, mul_right_comm L]
  exact add_le_add (mul_le_mul hw h₃ (abs_nonneg _) ((abs_nonneg w).trans hw))
    (mul_le_mul hd h₄ (Real.rpow_nonneg (abs_nonneg _) _) ((abs_nonneg _).trans hd))

/-- Two changes at a time slice are controlled separately. One is a local
L¹ difference of the scalar and the other is the translation of the test. -/
theorem moving_minimum_stability (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ)) (hY : ContinuousOn Y (Icc a d))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x) :
    ∃ (n : ℕ) (C D : ℝ), ∀ t ∈ Icc a d, ∀ s ∈ Icc a d,
      (∀ᵐ x, |θ t x| ≤ B) → (∀ᵐ x, |θ s x| ≤ B) →
      |movingMass θ q φ Y (movingSelector θ q B φ Y t) t -
        movingMass θ q φ Y (movingSelector θ q B φ Y s) s| ≤
      C * (∫ x in ball (0:X) (n:ℝ), |θ t x-θ s x|) + D * dist (Y t) (Y s) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  obtain ⟨S,hS⟩ := (show IsCompact (tsupport φ) from hc).exists_bound_of_continuousOn
    (continuous_id : Continuous (id : X → X)).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (S+R)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  let J := ball (0:X) (n:ℝ)
  let C := M * (q * (2*B) ^ (q-1))
  let D := (L:ℝ) * (2*B)^q
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hi' (t : ℝ) : Integrable (fun x => φ (x-Y t)) :=
    (measurePreserving_sub_right volume (Y t)).integrable_comp_of_integrable hi
  have hvol : volume J < ⊤ := isBounded_ball.measure_lt_top
  have he (t : ℝ) (ht : t ∈ Icc a d) (p : ℝ) :
      movingMass θ q φ Y p t = ∫ x in J, φ (x-Y t) * |θ t x-p| ^ q := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    refine mul_eq_zero_of_left ?_ _
    by_contra h
    have h₁ : ‖x-Y t‖ ≤ S := hS _ (subset_tsupport φ h)
    exact hx (mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le x (Y t),hR t ht]))
  refine ⟨n,C,volume.real J * D,?_⟩
  intro t ht s hs htB hsB
  have hf (p : ℝ) (hp : |p| ≤ B) :
      |movingMass θ q φ Y p t - movingMass θ q φ Y p s| ≤
        C * (∫ x in J, |θ t x-θ s x|) + volume.real J * D * dist (Y t) (Y s) := by
    have hi₁ := (integrable_shiftEnergy hq (hi' t) hθ.of_uncurry_left htB p).integrableOn
      (s := J)
    have hi₂ := (integrable_shiftEnergy hq (hi' s) hθ.of_uncurry_left hsB p).integrableOn
      (s := J)
    have hga : IntegrableOn (fun x => |θ t x-θ s x|) J := by
      apply IntegrableOn.of_bound hvol
        ((show Measurable (θ t) from hθ.of_uncurry_left).sub
          (show Measurable (θ s) from hθ.of_uncurry_left)).norm.aestronglyMeasurable (2*B)
      filter_upwards [ae_restrict_of_ae htB,ae_restrict_of_ae hsB] with x hx hy
      change ‖|θ t x-θ s x|‖ ≤ 2*B
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (by linarith)
    have hgb : IntegrableOn (fun _ : X => D * dist (Y t) (Y s)) J :=
      integrableOn_const hvol.ne
    rw [he t ht,he s hs,← integral_sub hi₁ hi₂,← Real.norm_eq_abs,
      ← integral_const_mul,mul_assoc (volume.real J),← smul_eq_mul,← setIntegral_const,
      ← integral_add (hga.integrable.const_mul C) hgb]
    apply norm_integral_le_of_norm_le ((hga.integrable.const_mul C).add hgb.integrable)
    filter_upwards [ae_restrict_of_ae htB,ae_restrict_of_ae hsB] with x hx hy
    rw [Real.norm_eq_abs]
    have hw := hM (x-Y t)
    rw [Real.norm_eq_abs] at hw
    have hd := hL.dist_le_mul (x-Y t) (x-Y s)
    rw [Real.dist_eq,dist_sub_left] at hd
    exact pointwise_bound hq hw hd hx hy hp
  have h₁ := movingSelector_optimal hq hB hθ.of_uncurry_left htB hi h₀ hm Y
  have h₂ := movingSelector_optimal hq hB hθ.of_uncurry_left hsB hi h₀ hm Y
  have hbound (z : ℝ) (hz : ∀ᵐ x, |θ z x| ≤ B) : |movingSelector θ q B φ Y z| ≤ B := by
    rw [movingSelector_eq hz]
    have hm' : 0 < ∫ x, φ (x-Y z) := by rw [integral_sub_right_eq_self]; exact hm
    exact abs_shiftMin_le hq (hi' z) (ae_of_all _ fun _ => h₀ _) hm' hθ.of_uncurry_left hB hz
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(abs_le.mp (hf _ (hbound t htB))).1,
      h₂.2.1 (movingSelector θ q B φ Y t)]
  · linarith only [(abs_le.mp (hf _ (hbound s hsB))).2,
      h₁.2.1 (movingSelector θ q B φ Y s)]

private theorem average_domination {F E W : ℝ → ℝ} {s C : ℝ} (hs : s ∈ Icc a d)
    (hf : IntegrableOn F (Icc a d)) (he : IntegrableOn E (Icc a d))
    (hw : ContinuousOn W (Icc a d)) (hw₀ : W s = 0)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), |F t-F s| ≤ C * E t + W t)
    {J : ℝ → Set ℝ}
    (hJ : ∀ᶠ r in 𝓝[>] (0:ℝ), J r ⊆ Icc a d ∧ MeasurableSet (J r) ∧
      volume (J r) ≠ 0 ∧ ∀ t ∈ J r, dist t s ≤ r)
    (hl : Tendsto (fun r => ⨍ t in J r, E t) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun r => ⨍ t in J r, |F t-F s|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp (hw s hs) (ε/2) (half_pos hε)
  have hsmall := (hl.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε/2 by simpa using half_pos hε))
  filter_upwards [hJ,hsmall,nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hr' hδ'
  obtain ⟨hsub,hmeas,hpos,hdist⟩ := hr
  have hfin : volume (J r) < ⊤ := (measure_mono hsub).trans_lt measure_Icc_lt_top
  have hfn := ENNReal.toReal_pos hpos hfin.ne
  have hi := ((hf.mono_set hsub).integrable.sub
    (integrableOn_const (C := F s) hfin.ne).integrable).abs
  have hj := (he.mono_set hsub).integrable.const_mul C
  have hk := (integrableOn_const (C := ε/2) hfin.ne).integrable
  have h₁ : (∫ t in J r, |F t-F s|) ≤ ∫ t in J r, C * E t + ε/2 := by
    apply integral_mono_ae hi (hj.add hk)
    filter_upwards [ae_restrict_mem hmeas,
      ae_restrict_of_ae_restrict_of_subset hsub hb] with t ht hbt
    have h₀ := hc (hsub ht) ((hdist t ht).trans_lt hδ')
    rw [Real.dist_eq,hw₀,sub_zero] at h₀
    exact hbt.trans (add_le_add le_rfl ((le_abs_self _).trans h₀.le))
  rw [integral_add hj hk,integral_const_mul,setIntegral_const,smul_eq_mul] at h₁
  have hne : 0 < volume.real (J r) := hfn
  have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hne.le)
  rw [mul_add,inv_mul_cancel_left₀ hne.ne',mul_left_comm _ C] at h₂
  change C * (⨍ t in J r, E t) < ε/2 at hr'
  rw [setAverage_eq,smul_eq_mul] at hr'
  rw [Real.dist_eq,sub_zero,setAverage_eq,smul_eq_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hne.le) (integral_nonneg fun _ => abs_nonneg _))]
  exact h₂.trans_lt (by linarith only [hr'])

private theorem spatial_difference_integrable {s : ℝ} (n : ℕ)
    (hθ : Measurable (Function.uncurry θ)) (hs : ∀ᵐ x, |θ s x| ≤ B)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B) :
    IntegrableOn (fun t => ∫ x in ball (0:X) (n:ℝ), |θ t x-θ s x|) (Icc a d) := by
  let J := ball (0:X) (n:ℝ)
  have hvol : volume J < ⊤ := isBounded_ball.measure_lt_top
  have h : Measurable (fun z : Z => |θ z.1 z.2-θ s z.2|) :=
    (hθ.sub ((show Measurable (θ s) from hθ.of_uncurry_left).comp measurable_snd)).norm
  have hm : Measurable (fun t => ∫ x in J, |θ t x-θ s x|) :=
    h.stronglyMeasurable.integral_prod_right'.measurable
  apply IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable (∫ _ in J, 2*B)
  filter_upwards [hb] with t ht
  apply norm_integral_le_of_norm_le (integrableOn_const hvol.ne).integrable
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae hs] with x hx hy
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (by linarith)

/-- A common local L¹ point works for every moving minimum. The limits are
one-sided at the ends of the physical interval. -/
theorem LocalPoint.moving {s : ℝ} (hl : LocalPoint θ s) (hs : s ∈ Icc a d)
    (hbs : ∀ᵐ x, |θ s x| ≤ B) (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ)) (hY : ContinuousOn Y (Icc a d))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B)
    (hf : IntervalIntegrable
      (fun t => movingMass θ q φ Y (movingSelector θ q B φ Y t) t) volume a d) :
    let F := fun t => movingMass θ q φ Y (movingSelector θ q B φ Y t) t
    (s < d → Tendsto (fun h => ⨍ t in Icc s (s+h), |F t-F s|) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    (a < s → Tendsto (fun h => ⨍ t in Icc (s-h) s, |F t-F s|) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  let F := fun t => movingMass θ q φ Y (movingSelector θ q B φ Y t) t
  obtain ⟨n,C,D,hbound⟩ := moving_minimum_stability hq hB hθ hY hφ hc h₀ hm
  let E (t : ℝ) := ∫ x in ball (0:X) (n:ℝ), |θ t x-θ s x|
  let W (t : ℝ) := D * dist (Y t) (Y s)
  have hW : ContinuousOn W (Icc a d) :=
    continuousOn_const.mul (continuous_dist.comp_continuousOn (hY.prodMk continuousOn_const))
  have hW₀ : W s = 0 := by simp [W]
  have hF := (intervalIntegrable_iff_integrableOn_Icc_of_le (hs.1.trans hs.2)).mp hf
  have hE := spatial_difference_integrable n hθ hbs hb
  have hd : ∀ᵐ t ∂volume.restrict (Icc a d), |F t-F s| ≤ C * E t + W t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hb] with t ht hbt
    exact hbound t ht s hs hbt hbs
  constructor
  · intro hsd
    refine average_domination (J := fun h => Icc s (s+h)) hs hF hE hW hW₀ hd ?_ (hl n).1
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hsd))] with r hr hr'
    have hp : 0 < r := hr
    have hl' : r < d-s := hr'
    refine ⟨Icc_subset_Icc hs.1 (by linarith),measurableSet_Icc,?_,?_⟩
    · rw [Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    · intro t ht
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2]
  · intro has
    refine average_domination (J := fun h => Icc (s-h) s) hs hF hE hW hW₀ hd ?_ (hl n).2
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr has))] with r hr hr'
    have hp : 0 < r := hr
    have hl' : r < s-a := hr'
    refine ⟨Icc_subset_Icc (by linarith) hs.2,measurableSet_Icc,?_,?_⟩
    · rw [Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    · intro t ht
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2]

end EntropyTime

variable {α β q B a d : ℝ} {θ : Scalar} {u : Vector} {φ : X → ℝ} {Y v : ℝ → X}

/-- Increments at common physical endpoints. Neither endpoint has to be
a good slice for the drift or for the dissipation pair. -/
theorem MovingMinimum.increment_local (h : MovingMinimum α β θ u q B φ Y v a d)
    (hq : 2 ≤ q) (hB : 0 ≤ B) (hθ : Measurable (Function.uncurry θ))
    (hY : ContinuousOn Y (Icc a d)) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x)
    {x y : ℝ} (hx : x ∈ Icc a d) (hy : y ∈ Icc a d) (hxy : x ≤ y)
    (hxb : ∀ᵐ z, |θ x z| ≤ B) (hyb : ∀ᵐ z, |θ y z| ≤ B)
    (hxl : EntropyTime.LocalPoint θ x) (hyl : EntropyTime.LocalPoint θ y) :
    movingMass θ q φ Y (movingSelector θ q B φ Y y) y -
      movingMass θ q φ Y (movingSelector θ q B φ Y x) x ≤
      ∫ t in x..y, movingRHS α β θ u q φ Y v (movingSelector θ q B φ Y t) t := by
  rcases hxy.eq_or_lt with hxy|hxy
  · simp [hxy]
  obtain ⟨S,_,hs,hslice,_⟩ := h.good
  have hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ z, |θ t z| ≤ B :=
    hs.mono fun t ht => (hslice t ht).bounded
  exact h.increment hx hy hxy.le
    ((hxl.moving hx hxb hq hB hθ hY hφ hc h₀ hm hb h.mass).1 (hxy.trans_le hy.2))
    ((hyl.moving hy hyb hq hB hθ hY hφ hc h₀ hm hb h.mass).2 (hx.1.trans_lt hxy))


/-- A different representative of the path derivative gives the same
conclusion. It is enough for the two velocities to agree almost everywhere
on this particular interval. -/
theorem MovingMinimum.congr_velocity (h : MovingMinimum α β θ u q B φ Y v a d)
    (had : a ≤ d) {w : ℝ → X} (he : v =ᵐ[volume.restrict (Icc a d)] w) :
    MovingMinimum α β θ u q B φ Y w a d := by
  have hG : (fun t => movingRHS α β θ u q φ Y v (movingSelector θ q B φ Y t) t)
      =ᵐ[volume.restrict (Icc a d)]
      (fun t => movingRHS α β θ u q φ Y w (movingSelector θ q B φ Y t) t) := by
    filter_upwards [he] with t ht
    simp only [movingRHS,movingDrift,ht]
  obtain ⟨S,hs,hfull,hS,hinc⟩ := h.good
  refine ⟨h.selector,h.range,h.mass,h.rhs.congr_ae
    (ae_restrict_of_ae_restrict_of_subset (by rw [uIoc_of_le had]; exact Ioc_subset_Icc_self) hG),
    S ∩ {t | v t = w t},inter_subset_left.trans hs,hfull.and he,?_,?_⟩
  · rintro t ⟨ht,he'⟩
    change v t = w t at he'
    have hh := hS t ht
    refine ⟨hh.bounded,hh.selector_eq,hh.moment_integrable,hh.moment,hh.mass_integrable,
      hh.min,hh.mass_le,?_,?_,hh.pair,hh.bilateral⟩
    · have hd : movingDrift u φ Y v t = movingDrift u φ Y w t := by
        funext x
        simp only [movingDrift,he']
      exact hd ▸ hh.drift
    · simpa only [movingDrift,he'] using hh.transport
  · intro x hx y hy hxy
    refine (hinc x hx.1 y hy.1 hxy).trans_eq ?_
    apply intervalIntegral.integral_congr_ae_restrict
    apply ae_restrict_of_ae_restrict_of_subset _ hG
    exact uIoc_subset_uIcc.trans (uIcc_subset_Icc (hs hx.1) (hs hy.1))

variable {I : Set ℝ}

private theorem entropy_path_continuous (had : a ≤ d)
    (hv : IntegrableOn v (Icc a d)) (hY : ∀ t ∈ Icc a d, Y t = Y a + ∫ s in a..t, v s) :
    ContinuousOn Y (Icc a d) := by
  have hp := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Icc_of_le had).mpr hv) left_mem_uIcc
  rw [uIcc_of_le had] at hp
  exact (continuousOn_const.add hp).congr hY

/-- The minimum entropy estimate from the original suitable-lift laws
along an absolutely continuous path. The velocity is only required to
be integrable on the slab and need not be a globally measurable choice. -/
theorem moving_minimum_ac (hI : IsOpen I) (had : a < d) (hsub : Icc a d ⊆ I)
    (hs : suitableLift I β α θ u) (hq : 3 ≤ 4 / (2 - β)) (hB : 0 ≤ B)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x)
    (hYm : Measurable Y) (hv : IntegrableOn v (Icc a d))
    (hY : ∀ t ∈ Icc a d, Y t = Y a + ∫ s in a..t, v s) :
    MovingMinimum α β θ u (4 / (2 - β)) B φ Y v a d := by
  have hq' : 2 ≤ 4 / (2 - β) := by linarith
  let w := hv.aestronglyMeasurable.mk v
  have he : v =ᵐ[volume.restrict (Icc a d)] w := hv.aestronglyMeasurable.ae_eq_mk
  have hw : IntegrableOn w (Icc a d) := hv.integrable.congr he
  have hwm : Measurable w := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hYw (t : ℝ) (ht : t ∈ Icc a d) : Y t = Y a + ∫ s in a..t, w s := by
    rw [hY t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans
      (uIcc_subset_Icc (left_mem_Icc.mpr had.le) ht)) he
  have hYc := entropy_path_continuous had.le hv hY
  have hc' := moving_control hI had hsub hs hφ hc hYc hw
  have ht := moving_entropy_ac hI had hsub hs hφ hc h₀ hq' hw hYw
  exact (ht.minimize hc' had.le hq hB hs.1 hs.2.1 hYm hwm hφ
    (hφ.continuous.integrable_of_hasCompactSupport hc) h₀ hm hb).congr_velocity had.le he.symm

/-- A single physical set of times suffices for all absolutely continuous
paths and all smooth nonnegative spatial cutoffs of positive mass.
The entropy shift is the true minimizer on the common set. The flux is
integrable and evaluated at the measurable representative elsewhere. -/
theorem suitableLift.entropy_common (hs : suitableLift I β α θ u) (hI : IsOpen I)
    (hβ₀ : 2/3 ≤ β) (hβ₁ : β < 1) (had : a < d) (hsub : Icc a d ⊆ I) :
    let q := 4 / (2 - β)
    ∃ B : ℝ, 1 ≤ B ∧ ∃ S : Set ℝ, S ⊆ Icc a d ∧
      (∀ᵐ t ∂volume.restrict (Icc a d), t ∈ S) ∧
      (∀ t ∈ S, (∀ᵐ x, |θ t x| ≤ B) ∧ EntropyTime.LocalPoint θ t) ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y →
      ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ z, 0 ≤ φ z) → (0 < ∫ z, φ z) →
      ∀ Y v : ℝ → X, Measurable Y → IntegrableOn v (Icc x y) →
      (∀ t ∈ Icc x y, Y t = Y x + ∫ s in x..t, v s) →
      MovingMinimum α β θ u q B φ Y v x y ∧
      movingMass θ q φ Y (movingSelector θ q B φ Y y) y -
        movingMass θ q φ Y (movingSelector θ q B φ Y x) x ≤
        ∫ t in x..y, movingRHS α β θ u q φ Y v (movingSelector θ q B φ Y t) t := by
  obtain ⟨b,_,hslab,_⟩ := hs.2.2.1
  obtain ⟨B,hB,hbound,_⟩ := hslab a d had hsub
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B :=
    hbound.mono fun _ ht => ht.2
  have hq : 3 ≤ 4 / (2 - β) := (le_div_iff₀ (by linarith : 0 < 2-β)).mpr (by linarith)
  let S := {t | t ∈ Icc a d ∧ (∀ᵐ x, |θ t x| ≤ B) ∧ EntropyTime.LocalPoint θ t}
  refine ⟨B,hB,S,fun _ ht => ht.1,?_,fun _ ht => ht.2,?_⟩
  · exact (ae_restrict_mem measurableSet_Icc).and
      (hb.and (EntropyTime.ae_localPoint hs.1 hB₀ hb))
  intro x hx y hy hxy φ hφ hc h₀ hm Y v hYm hv hY
  have hi : Icc x y ⊆ Icc a d := Icc_subset_Icc hx.1.1 hy.1.2
  have h := moving_minimum_ac hI hxy (hi.trans hsub) hs hq hB₀
    (ae_restrict_of_ae_restrict_of_subset hi hb) hφ hc h₀ hm hYm hv hY
  exact ⟨h,h.increment_local (by linarith) hB₀ hs.1 (entropy_path_continuous hxy.le hv hY)
    hφ hc h₀ hm (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy.le
    hx.2.1 hy.2.1 hx.2.2 hy.2.2⟩

end PartialSQG
