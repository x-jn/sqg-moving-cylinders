/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Spec
public import PartialSQG.EntropyLift
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Recovering continuous representatives from distributional time derivatives

The weak equation uses test functions on the ambient line. The primitive
recovers a representative on a closed time slab, including both endpoints.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace PartialSQG

/-- Distributional time derivative tested against compactly supported smooth functions. -/
def WeakTimeDerivative (I : Set ℝ) (f q : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn f I ∧ LocallyIntegrableOn q I ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
    (∫ t, f t * deriv φ t) = -(∫ t, q t * φ t)

namespace WeakTimeDerivative

variable {I : Set ℝ} {f q : ℝ → ℝ}

private theorem pairing_restrict {φ : ℝ → ℝ} (f : ℝ → ℝ) (hφ : tsupport φ ⊆ I) :
    (∫ t, f t * φ t) = ∫ t in I, f t * φ t := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (mt (@hφ t) ht), mul_zero]

/-- Representatives of both functions may be changed on exceptional times. -/
theorem congr {f' q' : ℝ → ℝ} (h : WeakTimeDerivative I f q)
    (hf : f =ᵐ[volume.restrict I] f') (hq : q =ᵐ[volume.restrict I] q') :
    WeakTimeDerivative I f' q' := by
  refine ⟨h.1.congr hf, h.2.1.congr hq, ?_⟩
  intro φ hφ hc hs
  have hds := tsupport_deriv_subset.trans hs
  have e := h.2.2 φ hφ hc hs
  rw [pairing_restrict f hds, pairing_restrict q hs] at e
  rw [pairing_restrict f' hds, pairing_restrict q' hs]
  refine Eq.trans (integral_congr_ae ?_) (e.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hf] with t ht using congrArg (· * deriv φ t) ht.symm
  · filter_upwards [hq] with t ht using congrArg (· * φ t) ht

/-- At two specified Lebesgue points the weak equation determines the exact
increment. No continuity has been assumed in time. -/
theorem increment {x y : ℝ} (h : WeakTimeDerivative I f q) (hxy : x < y)
    (hs : Icc x y ⊆ I) (hx : EntropyTime.Bilateral f x) (hy : EntropyTime.Bilateral f y) :
    f y - f x = ∫ t in x..y, q t := by
  have hf := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy.le).mpr
    (h.1.integrableOn_compact_subset hs isCompact_Icc)
  have hq := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy.le).mpr
    (h.2.1.integrableOn_compact_subset hs isCompact_Icc)
  have hw (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ Icc x y) :
      (∫ t in x..y, f t * deriv φ t) + (∫ t in x..y, q t * φ t) = 0 := by
    have he := h.2.2 φ hφ (isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) ht)
      (ht.trans hs)
    rw [pairing_restrict f (tsupport_deriv_subset.trans ht), pairing_restrict q ht] at he
    simp only [intervalIntegral.integral_of_le hxy.le, ← integral_Icc_eq_integral_Ioc,
      he, neg_add_cancel]
  apply le_antisymm (EntropyTime.weak_increment hxy hf hq
    (fun φ hφ ht _ => (hw φ hφ ht).ge) hx.1 hy.2)
  have hn := EntropyTime.weak_increment hxy hf.neg hq.neg
    (fun φ hφ ht _ => by
      simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]
      linarith [hw φ hφ ht])
    (by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (f x)] using hx.1)
    (by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (f y)] using hy.2)
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hn
  linarith

/-- A primitive extending up to the endpoints. Only the *interior* of the
slab must be contained in the testing domain when integrability up to the
endpoints is known separately. -/
theorem exists_rep_of_integrable {a b : ℝ} (h : WeakTimeDerivative I f q)
    (hab : a < b) (hi : Ioo a b ⊆ I) (hf : IntegrableOn f (Icc a b))
    (hq : IntegrableOn q (Icc a b)) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc a b) ∧ F =ᵐ[volume.restrict (Icc a b)] f ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ r in s..t, q r := by
  have hg : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b ∧ EntropyTime.Bilateral f t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [ha, hb, EntropyTime.ae_bilateral hf] with t hta htb ht ht'
    exact ⟨⟨lt_of_le_of_ne ht'.1 hta.symm, lt_of_le_of_ne ht'.2 htb⟩, ht ht'⟩
  have hvol : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨c, hc, hci, hcf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hg
  have hqi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hq
  have hsub (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable q volume c t := by
    apply hqi.mono_set
    rw [uIcc_of_le hab.le]
    exact uIcc_subset_Icc hc ht
  refine ⟨fun t => f c + ∫ r in c..t, q r, continuousOn_const.add ?_, ?_, ?_⟩
  · rw [← uIcc_of_le hab.le] at hc ⊢
    exact intervalIntegral.continuousOn_primitive_interval' hqi hc
  · filter_upwards [hg] with t ht
    rcases lt_trichotomy c t with hct|hct|htc
    · have e := h.increment hct (fun r hr => hi ⟨hci.1.trans_le hr.1,
        hr.2.trans_lt ht.1.2⟩) hcf ht.2
      linarith
    · simp [hct]
    · have e := h.increment htc (fun r hr => hi ⟨ht.1.1.trans_le hr.1,
        hr.2.trans_lt hci.2⟩) ht.2 hcf
      rw [intervalIntegral.integral_symm]
      linarith
  · intro s hs t ht
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hsub t ht) (hsub s hs)]

/-- Every compact nondegenerate slab in the testing domain admits a continuous
representative with the exact integral law, even across exceptional times. -/
theorem exists_rep {a b : ℝ} (h : WeakTimeDerivative I f q)
    (hab : a < b) (hi : Icc a b ⊆ I) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc a b) ∧ F =ᵐ[volume.restrict (Icc a b)] f ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ r in s..t, q r :=
  h.exists_rep_of_integrable hab (Ioo_subset_Icc_self.trans hi)
    (h.1.integrableOn_compact_subset hi isCompact_Icc)
    (h.2.1.integrableOn_compact_subset hi isCompact_Icc)

/-- The exact integral law also gives absolute continuity. -/
theorem absolutelyContinuous_of_primitive {a b : ℝ} {H : ℝ → ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Icc a b))
    (hp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, H t - H s = ∫ r in s..t, q r) :
    AbsolutelyContinuousOnInterval H a b := by
  have hqi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hq
  have hconst : AbsolutelyContinuousOnInterval (fun _ => H a) a b :=
    (LipschitzWith.const (H a)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.add (hqi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  rw [Pi.add_apply, ← hp a (left_mem_Icc.mpr hab) t ht, add_sub_cancel]

/-- An a.e. residual bound gives a time-integrated inequality at arbitrary
endpoints for the continuous representative. -/
theorem integrated_residual_le {a b E : ℝ} {H D : ℝ → ℝ}
    (hqi : IntegrableOn q (Icc a b))
    (hp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, H t - H s = ∫ r in s..t, q r)
    (hd : ContinuousOn D (Icc a b))
    (he : ∀ᵐ r ∂volume.restrict (Icc a b), |q r + D r| ≤ E)
    (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |H t - H s + ∫ r in s..t, D r| ≤ E * (t-s) := by
  have hsub := Icc_subset_Icc hs.1 ht.2
  have hq := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    (hqi.mono_set hsub)
  have hd' : IntervalIntegrable D volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (hd.mono hsub).integrableOn_Icc
  rw [hp s hs t ht, ← intervalIntegral.integral_add hq hd', ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  rw [uIoc_of_le hst]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he] with r hr hrs
  rw [Real.norm_eq_abs]
  exact hr (hsub (Ioc_subset_Icc_self hrs))

private theorem le_of_ae_le {a b C : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hc : ContinuousOn u (Icc a b))
    (he : ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ C) :
    ∀ t ∈ Icc a b, u t ≤ C := by
  have he' : (fun t => min (u t) C) =ᵐ[volume.restrict (Icc a b)] u :=
    he.mono fun _ ht => min_eq_left ht
  have h := Measure.eqOn_Icc_of_ae_eq volume hab.ne he'
    ((continuous_id.min (continuous_const (y := C))).comp_continuousOn hc) hc
  exact fun _ ht => min_eq_left_iff.mp (h ht)

variable {Y : Type*} [MetricSpace Y] {K a b : ℝ}

private theorem continuous_of_bound {v : Y → ℝ} (hK : 0 ≤ K)
    (hl : ∀ x y, |v x - v y| ≤ K * dist x y) : Continuous v := by
  suffices LipschitzWith ⟨_, hK⟩ v from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [Real.dist_eq]
  exact hl x y

private theorem joint {H : ℝ → Y → ℝ}
    (hc : ∀ x, ContinuousOn (fun t => H t x) (Icc a b))
    (hl : ∀ t ∈ Icc a b, ∀ x y, |H t x - H t y| ≤ K * dist x y) :
    ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ) := by
  intro z hz
  have ht : ContinuousOn (fun w : ℝ × Y => H w.1 z.2) (Icc a b ×ˢ univ) :=
    (hc z.2).comp continuous_fst.continuousOn (fun _ hw => hw.1)
  have he : ContinuousOn (fun w : ℝ × Y =>
      K * dist w.2 z.2 + dist (H w.1 z.2) (H z.1 z.2)) (Icc a b ×ˢ univ) :=
    (continuousOn_const.mul ((continuous_snd.dist continuous_const).continuousOn)).add
      ((continuous_id.dist (continuous_const (y := H z.1 z.2))).comp_continuousOn ht)
  have hlim := he z hz
  simp only [ContinuousWithinAt, dist_self, mul_zero, add_zero] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with w hw
  refine (dist_triangle _ (H w.1 z.2) _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq]
  exact hl _ hw.1 w.2 z.2

/-- The exceptional times are independent of the parameter, even though
the distributional time derivative is given separately at each parameter.
The spatial estimates survive at every time, including both endpoints. -/
theorem exists_family_of_integrable [SecondCountableTopology Y] [Nonempty Y]
    {F Q : ℝ → Y → ℝ} (hab : a < b) (hi : Ioo a b ⊆ I) (hK : 0 ≤ K)
    (hf : ∀ x, IntegrableOn (fun t => F t x) (Icc a b))
    (hq : ∀ x, IntegrableOn (fun t => Q t x) (Icc a b))
    (h : ∀ x, WeakTimeDerivative I (fun t => F t x) (fun t => Q t x))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ x, |F t x| ≤ K) ∧ (∀ x y, |F t x - F t y| ≤ K * dist x y)) :
    ∃ H : ℝ → Y → ℝ, ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, H t x = F t x) ∧
      (∀ t ∈ Icc a b, (∀ x, |H t x| ≤ K) ∧
        (∀ x y, |H t x - H t y| ≤ K * dist x y)) ∧
      ∀ x, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, H t x - H s x = ∫ r in s..t, Q r x := by
  choose G hc he hp using fun x => (h x).exists_rep_of_integrable hab hi (hf x) (hq x)
  let H : ℝ → Y → ℝ := fun t x => G x t
  have hbd (t : ℝ) (ht : t ∈ Icc a b) (x : Y) : |H t x| ≤ K := by
    refine le_of_ae_le hab (hc x).abs ?_ t ht
    filter_upwards [hb, he x] with r hr hx
    exact (congrArg abs hx).le.trans (hr.1 x)
  have hl (t : ℝ) (ht : t ∈ Icc a b) (x y : Y) : |H t x - H t y| ≤ K * dist x y := by
    refine le_of_ae_le hab ((hc x).sub (hc y)).abs ?_ t ht
    filter_upwards [hb, he x, he y] with r hr hx hy
    rw [Pi.sub_apply, hx, hy]
    exact hr.2 x y
  refine ⟨H, joint hc hl, ?_, fun t ht => ⟨hbd t ht, hl t ht⟩, hp⟩
  have hseq : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n : ℕ,
      H t (TopologicalSpace.denseSeq Y n) = F t (TopologicalSpace.denseSeq Y n) :=
    ae_all_iff.mpr fun n => he (TopologicalSpace.denseSeq Y n)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hb, hseq] with t ht ht' hseq'
  exact congrFun ((TopologicalSpace.denseRange_denseSeq Y).equalizer
    (continuous_of_bound hK (hl t ht)) (continuous_of_bound hK ht'.2) (funext hseq'))

/-- Compact-slab version requiring no separate integrability estimates. -/
theorem exists_family [SecondCountableTopology Y] [Nonempty Y]
    {F Q : ℝ → Y → ℝ} (hab : a < b) (hi : Icc a b ⊆ I) (hK : 0 ≤ K)
    (h : ∀ x, WeakTimeDerivative I (fun t => F t x) (fun t => Q t x))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b),
      (∀ x, |F t x| ≤ K) ∧ (∀ x y, |F t x - F t y| ≤ K * dist x y)) :
    ∃ H : ℝ → Y → ℝ, ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, H t x = F t x) ∧
      (∀ t ∈ Icc a b, (∀ x, |H t x| ≤ K) ∧
        (∀ x y, |H t x - H t y| ≤ K * dist x y)) ∧
      ∀ x, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, H t x - H s x = ∫ r in s..t, Q r x := by
  exact exists_family_of_integrable hab (Ioo_subset_Icc_self.trans hi) hK
    (fun x => (h x).1.integrableOn_compact_subset hi isCompact_Icc)
    (fun x => (h x).2.1.integrableOn_compact_subset hi isCompact_Icc) h hb

end WeakTimeDerivative
end PartialSQG
