/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EntropyLipschitz

/-!
# Time inequality for the spatially minimized moving entropy

The good times are shared by all shifts, using one-sided averages of the
mass for only countably many shifts. Both endpoints of the inequality
belong to this same set. An arbitrary modification at exceptional times
is never evaluated as a boundary value.
-/

@[expose] public section
open Set Filter Topology MeasureTheory IsUnifLocDoublingMeasure
open scoped ContDiff
noncomputable section
namespace PartialSQG

namespace EntropyTime

def Bilateral (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun h => ⨍ t in Icc x (x+h), |f t-f x|) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
  Tendsto (fun h => ⨍ t in Icc (x-h) x, |f t-f x|) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem ae_bilateral {a d : ℝ} {f : ℝ → ℝ} (h : IntegrableOn f (Icc a d)) :
    ∀ᵐ x : ℝ, x ∈ Icc a d → Bilateral f x := by
  let g := (Icc a d).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr h
  have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hd : ∀ᵐ x : ℝ, x ≠ d := by simp [ae_iff, measure_singleton]
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average_norm_sub hg.locallyIntegrable,
    ha,hd] with x hx h₁ h₂ hmem
  have hxa : a < x := lt_of_le_of_ne hmem.1 h₁.symm
  have hxd : x < d := lt_of_le_of_ne hmem.2 h₂
  have he {J : Set ℝ} (hm : MeasurableSet J) (hs : J ⊆ Icc a d) :
      (⨍ t in J, ‖g t-g x‖) = ⨍ t in J, |f t-f x| := by
    apply setAverage_congr_fun hm
    exact ae_of_all _ fun t ht => by
      simp only [g,indicator_of_mem (hs ht),indicator_of_mem hmem,Real.norm_eq_abs]
  constructor
  · have h' : Tendsto (fun h => x+h) (𝓝[>] (0:ℝ)) (𝓝[>] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((show Continuous (fun h : ℝ => x+h) by fun_prop).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_add_of_pos_right _ ht
    apply (hx.comp (x.tendsto_Icc_vitaliFamily_right.comp h')).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hxd))] with h hh
    exact he measurableSet_Icc (Icc_subset_Icc hmem.1 (by linarith [show h < d-x from hh]))
  · have h' : Tendsto (fun h => x-h) (𝓝[>] (0:ℝ)) (𝓝[<] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((show Continuous (fun h : ℝ => x-h) by fun_prop).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self _ ht
    apply (hx.comp (x.tendsto_Icc_vitaliFamily_left.comp h')).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hxa))] with h hh
    exact he measurableSet_Icc (Icc_subset_Icc (by linarith [show h < x-a from hh]) hmem.2)

/-- Simultaneous extraction of good endpoints for the time estimate.
The interval can then be restricted to any two of these endpoints. -/
theorem exists_segments {a d B K : ℝ} {I G : ℝ → ℝ → ℝ} {b L : ℝ → ℝ}
    (had : a ≤ d) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hbm : Measurable b) (hbr : ∀ t, b t ∈ Icc (-B) B)
    (hmin : ∀ᵐ t ∂volume.restrict (Icc a d),
      ∀ r ∈ Icc (-B) B, I (b t) t ≤ I r t)
    (hI : ∀ r ∈ Icc (-B) B, IntervalIntegrable (I r) volume a d)
    (hG : ∀ r ∈ Icc (-B) B, IntervalIntegrable (G r) volume a d)
    (hL : IntervalIntegrable L volume a d)
    (hGm : Measurable (Function.uncurry G))
    (hil : ∀ᵐ t ∂volume.restrict (Icc a d),
      ∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |I r t-I p t| ≤ |r-p| * K)
    (hgl : ∀ᵐ t ∂volume.restrict (Icc a d), 0 ≤ L t ∧
      ∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |G r t-G p t| ≤ |r-p| * L t)
    (hw : ∀ r ∈ Icc (-B) B, ∀ x ∈ Icc a d, ∀ y ∈ Icc a d, x < y →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Icc x y → (∀ t, 0 ≤ ψ t) →
        0 ≤ (∫ t in x..y, I r t * deriv ψ t) + ∫ t in x..y, G r t * ψ t) :
    ∃ S : Set ℝ, S ⊆ Icc a d ∧ (∀ᵐ t ∂volume.restrict (Icc a d), t ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≤ y → EntropyTime I G b L B x y (S ∩ Icc x y) := by
  obtain ⟨Z,hzc,hzs,hzd⟩ := nets B
  let S := {t | t ∈ Icc a d ∧ (∀ r ∈ Icc (-B) B, I (b t) t ≤ I r t) ∧
    (∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |I r t-I p t| ≤ |r-p| * K) ∧
    ∀ r ∈ Z, Bilateral (I r) t}
  have hleb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ r ∈ Z, Bilateral (I r) t := by
    rw [ae_ball_iff hzc]
    intro r hr
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_bilateral ((intervalIntegrable_iff_integrableOn_Icc_of_le had).mp (hI r (hzs hr)))
  have hfull : ∀ᵐ t ∂volume.restrict (Icc a d), t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hmin,hil,hleb] with t ht hm hl hb
    exact ⟨ht,hm,hl,hb⟩
  have zone {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : uIcc x y ⊆ uIcc a d := by
    rw [uIcc_of_le had]
    exact uIcc_subset_Icc hx.1 hy.1
  have lip {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
      ∀ᵐ t : ℝ, t ∈ Icc x y → 0 ≤ L t ∧
        ∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |G r t-G p t| ≤ |r-p| * L t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgl] with t ht ht'
    exact ht (Icc_subset_Icc hx.1.1 hy.1.2 ht')
  refine ⟨S,fun _ ht => ht.1,hfull,?_⟩
  intro x hx y hy hxy
  refine ⟨hB,⟨hx,left_mem_Icc.mpr hxy⟩,⟨hy,right_mem_Icc.mpr hxy⟩,
    inter_subset_right,?_,hbm,fun t _ => hbr t,fun _ ht => ht.1.2.1,hGm,
    fun r hr => (hG r hr).mono_set (zone hx hy),hL.mono_set (zone hx hy),lip hx hy,?_⟩
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hfull] with t ht ht'
    exact ⟨ht (Icc_subset_Icc hx.1.1 hy.1.2 ht'),ht'⟩
  · intro r hr s hs t ht hst
    rcases hst.eq_or_lt with hst|hst
    · simp [hst]
    have hz := zone hs.1 ht.1
    refine fixed_of_dense (I := I) (G := G) hst.le hK hzs hzd
      hs.1.2.2.1 ht.1.2.2.1 (fun p hp => (hG p hp).mono_set hz)
      (hL.mono_set hz) ((lip hs.1 ht.1).mono fun _ hh hi => (hh hi).2) ?_ r hr
    intro p hp
    exact weak_increment hst ((hI p (hzs hp)).mono_set hz) ((hG p (hzs hp)).mono_set hz)
      (hw p (hzs hp) s hs.1.1 t ht.1.1 hst)
      (hs.1.2.2.2 p hp).1 (ht.1.2.2.2 p hp).2

/-- Integrability including exceptional boundary times. -/
theorem diagonal_integrable {F : ℝ → ℝ → ℝ} {b L : ℝ → ℝ} {B a d : ℝ}
    (had : a ≤ d) (hB : 0 ≤ B)
    (hbm : Measurable b) (hbr : ∀ t, |b t| ≤ B)
    (hF : Measurable (Function.uncurry F)) (hf : IntervalIntegrable (F 0) volume a d)
    (hL : IntegrableOn L (Icc a d))
    (hlip : ∀ᵐ t ∂volume.restrict (Icc a d), 0 ≤ L t ∧
      ∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |F r t-F p t| ≤ |r-p| * L t) :
    IntervalIntegrable (fun t => F (b t) t) volume a d := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le had] at hf ⊢
  have hm : Measurable (fun t => F (b t) t) := hF.comp (hbm.prodMk measurable_id)
  apply Integrable.mono' (hf.integrable.abs.add (hL.integrable.const_mul B))
    hm.aestronglyMeasurable
  filter_upwards [hlip] with t ht
  have h := ht.2 _ (abs_le.mp (hbr t)) 0 ⟨neg_nonpos.mpr hB,hB⟩
  rw [sub_zero] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (hbr t) ht.1)
  change ‖F (b t) t‖ ≤ |F 0 t| + B * L t
  rw [Real.norm_eq_abs,← sub_add_cancel (F (b t) t) (F 0 t),add_comm (F (b t) t-F 0 t)]
  exact (abs_add_le _ _).trans (add_le_add le_rfl h')

end EntropyTime

/-- Pointwise information retained on the common set of endpoints. -/
structure MovingEntropySlice (β : ℝ) (θ : Scalar) (u : Vector) (q B : ℝ)
    (φ : X → ℝ) (Y v : ℝ → X) (t : ℝ) : Prop where
  bounded : ∀ᵐ x, |θ t x| ≤ B
  selector_eq : movingSelector θ q B φ Y t =
    shiftMin volume q (fun x => φ (x-Y t)) (θ t)
  moment_integrable : Integrable (fun x =>
    φ (x-Y t) * shiftSlope q (θ t x - movingSelector θ q B φ Y t))
  moment : shiftMoment volume q (fun x => φ (x-Y t)) (θ t) (movingSelector θ q B φ Y t) = 0
  mass_integrable : ∀ p, Integrable (fun x => φ (x-Y t) * |θ t x - p| ^ q)
  min : ∀ p, movingMass θ q φ Y (movingSelector θ q B φ Y t) t ≤ movingMass θ q φ Y p t
  mass_le : movingMass θ q φ Y (movingSelector θ q B φ Y t) t ≤ (∫ x, φ x) * B ^ q
  drift : Integrable (movingDrift u φ Y v t)
  transport : Integrable (fun x => movingDrift u φ Y v t x *
    |θ t x - movingSelector θ q B φ Y t| ^ q)
  pair : Integrable (fun z : X × X =>
    shiftPair q (φ (z.1 - Y t)) (φ (z.1 + z.2 - Y t))
      (θ t z.1) (θ t (z.1 + z.2)) (movingSelector θ q B φ Y t) * len z.2 ^ (-(2+β)))
  bilateral : EntropyTime.Bilateral (fun r => movingMass θ q φ Y (movingSelector θ q B φ Y r) r) t

/-- Time and space conclusions for the minimum of a moving entropy. -/
structure MovingMinimum (α β : ℝ) (θ : Scalar) (u : Vector) (q B : ℝ)
    (φ : X → ℝ) (Y v : ℝ → X) (a d : ℝ) : Prop where
  selector : Measurable (movingSelector θ q B φ Y)
  range : ∀ t, |movingSelector θ q B φ Y t| ≤ B
  mass : IntervalIntegrable (fun t => movingMass θ q φ Y (movingSelector θ q B φ Y t) t) volume a d
  rhs : IntervalIntegrable (fun t =>
    movingRHS α β θ u q φ Y v (movingSelector θ q B φ Y t) t) volume a d
  good : ∃ S : Set ℝ, S ⊆ Icc a d ∧ (∀ᵐ t ∂volume.restrict (Icc a d), t ∈ S) ∧
    (∀ t ∈ S, MovingEntropySlice β θ u q B φ Y v t) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      movingMass θ q φ Y (movingSelector θ q B φ Y y) y -
        movingMass θ q φ Y (movingSelector θ q B φ Y x) x ≤
      ∫ t in x..y, movingRHS α β θ u q φ Y v (movingSelector θ q B φ Y t) t

variable {α β q B a d : ℝ} {θ : Scalar} {u : Vector} {φ : X → ℝ} {Y v : ℝ → X}

/-- The moving cutoff entropy inequality at the measurable minimum.
Only constant scalar translates of the distributional law are tested. -/
theorem MovingBalance.minimize (h : MovingBalance α β θ u q φ Y v a d)
    (hc : MovingControl β θ u φ Y v a d) (had : a ≤ d) (hq : 3 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ)) (hu : Measurable (Function.uncurry u))
    (hY : Measurable Y) (hv : Measurable v) (hφ : ContDiff ℝ ∞ φ)
    (hi : Integrable φ) (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B) :
    MovingMinimum α β θ u q B φ Y v a d := by
  have hq' : 2 ≤ q := by linarith
  let b := movingSelector θ q B φ Y
  let I := movingMass θ q φ Y
  let G := movingRHS α β θ u q φ Y v
  let L := movingLip α β θ u q B φ Y v
  let K := (∫ x, φ x) * (q * (B+B) ^ (q-1))
  have hK : 0 ≤ K := mul_nonneg hm.le (mul_nonneg (by linarith)
    (Real.rpow_nonneg (add_nonneg hB hB) _))
  obtain ⟨hbm,hbr⟩ := movingSelector_measurable_bound hq' hB hθ hY
    hφ.continuous.measurable hi h₀ hm
  have hIm : Measurable (Function.uncurry I) := movingMass_measurable hθ hφ.continuous hY
  have hGm : Measurable (Function.uncurry G) := movingRHS_measurable hθ hu hφ hY hv
  have hmin : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ r ∈ Icc (-B) B, I (b t) t ≤ I r t := by
    filter_upwards [hb] with t ht
    exact fun r _ => (movingSelector_optimal hq' hB hθ.of_uncurry_left ht hi h₀ hm Y).2.1 r
  have hil : ∀ᵐ t ∂volume.restrict (Icc a d),
      ∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |I r t-I p t| ≤ |r-p| * K := by
    filter_upwards [hb] with t ht
    exact movingMass_lipschitz hq' hθ.of_uncurry_left ht hi h₀ Y
  have hsp := hc.ae_lip α hq hθ hφ.continuous.measurable hb
  have hgl : ∀ᵐ t ∂volume.restrict (Icc a d), 0 ≤ L t ∧
      ∀ r ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |G r t-G p t| ≤ |r-p| * L t :=
    hsp.mono fun _ ht => ht.2.2
  have hiL := hc.integrable_lip α q B
  have hiI := EntropyTime.diagonal_integrable had hB hbm hbr hIm (h.mass 0)
    (integrableOn_const (C := K) measure_Icc_lt_top.ne) (hil.mono fun _ ht => ⟨hK,ht⟩)
  have hiG := EntropyTime.diagonal_integrable had hB hbm hbr hGm (h.rhs 0) hiL hgl
  obtain ⟨S,hs,hfull,hseg⟩ := EntropyTime.exists_segments (I := I) (G := G) had hB hK
    hbm (fun t => abs_le.mp (hbr t)) hmin (fun r _ => h.mass r) (fun r _ => h.rhs r)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le had).mpr hiL) hGm hil hgl
    (fun r _ => h.distrib r)
  let A := {t | MovingEntropySlice β θ u q B φ Y v t}
  refine ⟨hbm,hbr,hiI,hiG,S ∩ A,inter_subset_left.trans hs,?_,fun _ ht => ht.2,
    fun x hx y hy hxy => (hseg x hx.1 y hy.1 hxy).increment⟩
  have hleb := EntropyTime.ae_bilateral ((intervalIntegrable_iff_integrableOn_Icc_of_le had).mp hiI)
  filter_upwards [hfull,hb,hsp,(ae_restrict_iff' measurableSet_Icc).mpr hleb] with t ht hbt hst hl
  have hi' : Integrable (fun x => φ (x-Y t)) :=
    (measurePreserving_sub_right volume (Y t)).integrable_comp_of_integrable hi
  have ho := movingSelector_optimal hq' hB hθ.of_uncurry_left hbt hi h₀ hm Y
  have hp := hst.2.1 _ (abs_le.mp (hbr t))
  exact ⟨ht,hbt,movingSelector_eq hbt q φ Y,
    integrable_shiftMoment hq' hi' hθ.of_uncurry_left hbt _,ho.1,
    integrable_shiftEnergy hq' hi' hθ.of_uncurry_left hbt,ho.2.1,ho.2.2,hst.1,hp.1,hp.2,hl⟩

namespace EntropyTime

private theorem close_value {a d s t : ℝ} {S : Set ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc a d)) (hS : ∀ᵐ z ∂volume.restrict (Icc a d), z ∈ S)
    (hst : s < t) (hs : Icc s t ⊆ Icc a d) (c : ℝ) :
    ∃ z ∈ S, z ∈ Icc s t ∧ |F z-c| ≤ ⨍ w in Icc s t, |F w-c| := by
  have hi : IntegrableOn (fun w => |F w-c|) (Icc s t) :=
    ((hF.mono_set hs).integrable.sub
      (integrableOn_const (C := c) measure_Icc_lt_top.ne).integrable).abs
  have hpos : volume (Icc s t) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne'
  have hμ := measure_le_setAverage_pos hpos measure_Icc_lt_top.ne hi
  obtain ⟨z,hz,hzs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ.ne'
    (ae_restrict_of_ae_restrict_of_subset (fun w hw => hs hw.1) hS)
  exact ⟨z,hzs,hz⟩

/-- The inequality on a full-measure set retains arbitrary endpoints with
the appropriate one-sided Lebesgue values, including the initial time. -/
theorem increment_of_ae {F G : ℝ → ℝ} {S : Set ℝ} {x y : ℝ}
    (hf : IntervalIntegrable F volume a d) (hg : IntervalIntegrable G volume a d)
    (hS : ∀ᵐ z ∂volume.restrict (Icc a d), z ∈ S)
    (h : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → F t-F s ≤ ∫ r in s..t, G r)
    (hx : x ∈ Icc a d) (hy : y ∈ Icc a d) (hxy : x ≤ y)
    (hl : Tendsto (fun h => ⨍ t in Icc x (x+h), |F t-F x|) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hr : Tendsto (fun h => ⨍ t in Icc (y-h) y, |F t-F y|) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    F y-F x ≤ ∫ r in x..y, G r := by
  rcases hxy.eq_or_lt with hxy|hxy
  · simp [hxy]
  have had := hx.1.trans hx.2
  have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le had).mp hf
  let W (z : ℝ) := ∫ r in a..z, G r
  have hc : ContinuousOn W (Icc a d) := by
    rw [← uIcc_of_le had]
    exact intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  have int {z : ℝ} (hz : z ∈ Icc a d) : IntervalIntegrable G volume a z :=
    hg.mono_set (by rw [uIcc_of_le had,uIcc_of_le hz.1]; exact Icc_subset_Icc le_rfl hz.2)
  have hw {u w : ℝ} (hu : u ∈ Icc a d) (hw : w ∈ Icc a d) :
      (∫ r in u..w, G r) = W w-W u :=
    (intervalIntegral.integral_interval_sub_left (int hw) (int hu)).symm
  apply le_of_forall_pos_le_add
  intro ε hε
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,h₁⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) (ε/4) h4
  obtain ⟨ρ,hρ,h₂⟩ := Metric.continuousWithinAt_iff.mp (hc y hy) (ε/4) h4
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < δ ∧ h < ρ ∧ h < (y-x)/2 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hδ),
      nhdsWithin_le_nhds (Iio_mem_nhds hρ),
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (sub_pos.mpr hxy)))] with h h₀ h₁ h₂ h₃
    exact ⟨h₀,h₁,h₂,h₃⟩
  obtain ⟨r,⟨h₀,hrδ,hrρ,hxy'⟩,hA,hB⟩ :=
    (hsmall.and ((hl.eventually (gt_mem_nhds h4)).and (hr.eventually (gt_mem_nhds h4)))).exists
  have ha : Icc x (x+r) ⊆ Icc a d := Icc_subset_Icc hx.1 (by linarith [hy.2])
  have hb : Icc (y-r) y ⊆ Icc a d := Icc_subset_Icc (by linarith [hx.1]) hy.2
  obtain ⟨s,hs,hs',hfs⟩ := close_value hfi hS (lt_add_of_pos_right _ h₀) ha (F x)
  obtain ⟨t,ht,ht',hft⟩ := close_value hfi hS (sub_lt_self _ h₀) hb (F y)
  have hxs := h₁ (ha hs') (by rw [Real.dist_eq,abs_lt]; constructor <;>
    linarith [hs'.1,hs'.2])
  have hyt := h₂ (hb ht') (by rw [Real.dist_eq,abs_lt]; constructor <;>
    linarith [ht'.1,ht'.2])
  have hst := h s hs t ht (by linarith [hs'.2,ht'.1])
  rw [hw (ha hs') (hb ht')] at hst
  rw [hw hx hy]
  rw [Real.dist_eq, abs_lt] at hxs hyt
  linarith only [hst,hxs.1,hyt.2,(abs_lt.mp (hfs.trans_lt hA)).2,
    (abs_lt.mp (hft.trans_lt hB)).1]

end EntropyTime

theorem MovingMinimum.increment (h : MovingMinimum α β θ u q B φ Y v a d)
    {x y : ℝ} (hx : x ∈ Icc a d) (hy : y ∈ Icc a d) (hxy : x ≤ y)
    (hl : Tendsto (fun h => ⨍ t in Icc x (x+h),
      |movingMass θ q φ Y (movingSelector θ q B φ Y t) t -
       movingMass θ q φ Y (movingSelector θ q B φ Y x) x|) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hr : Tendsto (fun h => ⨍ t in Icc (y-h) y,
      |movingMass θ q φ Y (movingSelector θ q B φ Y t) t -
       movingMass θ q φ Y (movingSelector θ q B φ Y y) y|) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    movingMass θ q φ Y (movingSelector θ q B φ Y y) y -
      movingMass θ q φ Y (movingSelector θ q B φ Y x) x ≤
      ∫ t in x..y, movingRHS α β θ u q φ Y v (movingSelector θ q B φ Y t) t := by
  obtain ⟨S,_,hs,_,hi⟩ := h.good
  exact EntropyTime.increment_of_ae h.mass h.rhs hs hi hx hy hxy hl hr

end PartialSQG
