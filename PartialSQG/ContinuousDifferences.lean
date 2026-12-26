/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.MollifiedLaw
public import PartialSQG.BarrierMax
public import PartialSQG.CappedTail
public import PartialSQG.DifferenceFlux

/-!
# Continuous representatives of the true mollified differences

Both the spatial base point and the displacement can vary. A single full
measure set of times works for all their values. The normalized scalar bound
is used only to construct the representatives, and does not enter the
maximum principle constant.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {I : Set ℝ} {α β e ε B M E b : ℝ} {f : Scalar} {v : Vector}

/-- Joint continuity in time, displacement and base point. For each
displacement the representative satisfies the integrated equation at
arbitrary endpoints as soon as the local flux is bounded. -/
theorem ZeroMeanLaw.mollDiff_exists_continuous_family
    (hw : ZeroMeanLaw I α β e f v) (hb : 0 < β) (hu : β < 1) (hε : 0 < ε)
    (hab : -(3/4) < b) (hi : Icc (-(3/4)) b ⊆ I)
    (hf : ∀ᵐ t ∂volume.restrict I, Measurable (f t) ∧ ∀ᵐ y : X, |f t y| ≤ B) :
    ∃ H : ℝ → X × X → ℝ,
      ContinuousOn (Function.uncurry H) (Icc (-(3/4)) b ×ˢ univ) ∧
      (∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b), ∀ h x, H t (h,x) = mollDiff ε (f t) h x) ∧
      ∀ h : X,
        (∀ x, AbsolutelyContinuousOnInterval (fun t => H t (h,x)) (-(3/4)) b) ∧
        ∀ E : ℝ, (∀ x ∈ ball (0:X) 24, ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b),
          |differenceFlux e ε (f t) (v t) h x| ≤ E) →
          Barrier.Representative α β b E (fun t => mollify ε (f t)) h (fun t x => H t (h,x)) := by
  let F : ℝ → X × X → ℝ := fun t p => mollDiff ε (f t) p.1 p.2
  let Q : ℝ → X × X → ℝ := fun t p => differenceFlux e ε (f t) (v t) p.1 p.2 -
    α * capDiff β (mollDiff ε (f t) p.1) p.2
  let K := max (2*B) (mollDiffLip ε B)
  have hK : 0 ≤ K := (mollDiffLip_nonneg ε B).trans (le_max_right _ _)
  have hd (p : X × X) : WeakTimeDerivative I (fun t => F t p) (fun t => Q t p) :=
    hw.mollified hb hu hε (hf.mono fun _ ht => ⟨ht.1, B, ht.2⟩) p.1 p.2
  have hq (p : X × X) : IntegrableOn (fun t => Q t p) (Icc (-(3/4)) b) :=
    (hd p).2.1.integrableOn_compact_subset hi isCompact_Icc
  have hl : ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b),
      (∀ p, |F t p| ≤ K) ∧ (∀ p r, |F t p - F t r| ≤ K * dist p r) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hi hf] with t ht
    refine ⟨fun p => (mollDiff_abs_le hε ht.1 ht.2 p.1 p.2).trans (le_max_left _ _), ?_⟩
    intro p r
    exact (mollDiff_lip hε ht.1 ht.2 p.1 p.2 r.1 r.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨H, hc, heq, hsp, hp⟩ := WeakTimeDerivative.exists_family hab hi hK hd hl
  refine ⟨H, hc, heq.mono (fun _ ht h x => ht (h,x)), ?_⟩
  intro h
  let U : Scalar := fun t x => H t (h,x)
  have hc' : ContinuousOn (Function.uncurry U) (Icc (-(3/4)) b ×ˢ univ) :=
    hc.comp (continuous_fst.continuousOn.prodMk
      ((continuousOn_const (c := h)).prodMk continuous_snd.continuousOn))
      (fun _ ht => ⟨ht.1, mem_univ _⟩)
  have hsp' (t : ℝ) (ht : t ∈ Icc (-(3/4)) b) :
      (∀ x, |U t x| ≤ K) ∧ (∀ x y, |U t x - U t y| ≤ K * ‖x-y‖) := by
    refine ⟨fun x => (hsp t ht).1 (h,x), ?_⟩
    intro x y
    have hxy := (hsp t ht).2 (h,x) (h,y)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at hxy
    exact hxy
  have hL := capDiff_continuousOn_time hb hu hK hc' hsp'
  refine ⟨fun x => WeakTimeDerivative.absolutelyContinuous_of_primitive hab.le
    (hq (h,x)) (hp (h,x)), ?_⟩
  intro E hE
  refine ⟨hc', heq.mono (fun _ ht x => ht (h,x)), ⟨K, hK, hsp'⟩, hL, ?_⟩
  intro x hx
  refine WeakTimeDerivative.integrated_residual_le (H := fun t => U t x)
    (hq (h,x)) (hp (h,x)) (continuousOn_const.mul (hL x)) ?_
  filter_upwards [heq, hE x hx] with t ht ht'
  have he : (fun y => H t (h,y)) = mollDiff ε (f t) h := funext fun y => ht (h,y)
  simp only [Q, he, sub_add_cancel]
  exact ht'

/-- Fixed-displacement interface to the maximum principle. -/
theorem ZeroMeanLaw.mollDiff_exists_continuous
    (hw : ZeroMeanLaw I α β e f v) (hb : 0 < β) (hu : β < 1) (hε : 0 < ε)
    (hab : -(3/4) < b) (hi : Icc (-(3/4)) b ⊆ I)
    (hf : ∀ᵐ t ∂volume.restrict I, Measurable (f t) ∧ ∀ᵐ y : X, |f t y| ≤ B)
    (h : X) (hforce : ∀ x ∈ ball (0:X) 24, ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b),
      |differenceFlux e ε (f t) (v t) h x| ≤ E) :
    ∃ H, Barrier.Representative α β b E (fun t => mollify ε (f t)) h H := by
  obtain ⟨H, _, _, hu'⟩ := hw.mollDiff_exists_continuous_family hb hu hε hab hi hf
  exact ⟨fun t x => H t (h,x), (hu' h).2 E hforce⟩

/-- Exhausting the right endpoint requires only countably many subintervals.
No value of the original scalar at the endpoint is prescribed. -/
theorem ae_Icc_of_right_exhaustion {a b : ℝ} {P : ℝ → Prop}
    (h : ∀ c, a < c → c < b → ∀ᵐ t ∂volume.restrict (Icc a c), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P t := by
  have hQ : ∀ᵐ t : ℝ, ∀ c : ℚ, a < (c:ℝ) → (c:ℝ) < b → t ∈ Icc a c → P t := by
    rw [ae_all_iff]
    intro c
    by_cases hc : a < (c:ℝ) ∧ (c:ℝ) < b
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (h _ hc.1 hc.2)] with t ht
      exact fun _ _ => ht
    · exact ae_of_all _ fun _ h₁ h₂ => (hc ⟨h₁,h₂⟩).elim
  rw [ae_restrict_iff' measurableSet_Icc]
  have hn : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hQ, hn] with t ht ht' hmem
  obtain ⟨c, htc, hcb⟩ := exists_rat_btwn (lt_of_le_of_ne hmem.2 ht')
  exact ht c (hmem.1.trans_lt htc) hcb ⟨hmem.1, htc.le⟩

/-- The true mollified scalar has the required spatial increments for a
common full measure set of times on the whole interior slab. -/
theorem ZeroMeanLaw.mollDiff_increment
    (hw : ZeroMeanLaw (Ioo (-1) b) α β e f v)
    (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1) (hε : 0 < ε)
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hf : ∀ᵐ t ∂volume.restrict (Icc (-1) b), Measurable (f t) ∧ ∀ᵐ y : X, |f t y| ≤ B)
    (hg : Barrier.Weighted M b (fun t => mollify ε (f t)))
    (hforce : ∀ h : X, ‖h‖ ≤ 8 → ∀ x ∈ ball (0:X) 24,
      ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b), |differenceFlux e ε (f t) (v t) h x| ≤ E) :
    ∀ᵐ t ∂volume.restrict (Icc (-(1/2)) b), ∀ y : X, ‖y‖ ≤ 16 →
      ∀ h : X, ‖h‖ ≤ 8 →
        |mollify ε (f t) (y+h) - mollify ε (f t) y| ≤ Barrier.constant α β M * (‖h‖ + E) := by
  apply ae_Icc_of_right_exhaustion
  intro c hc hcb
  have hi : Icc (-(3/4)) c ⊆ Ioo (-1) b :=
    fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt hcb⟩
  have hs : Icc (-(3/4)) c ⊆ Icc (-(3/4)) b := Icc_subset_Icc le_rfl hcb.le
  have hf' := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hf
  have hg' : Barrier.Weighted M c (fun t => mollify ε (f t)) :=
    ae_restrict_of_ae_restrict_of_subset hs hg
  apply Barrier.increment_ae ha hb hu hM hE hg'
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hi hf'] with t ht
    exact mollify_continuous hε ht.1 ht.2
  · intro h hh
    exact hw.mollDiff_exists_continuous (by linarith) hu hε (by linarith) hi hf' h
      (fun x hx => ae_restrict_of_ae_restrict_of_subset hs (hforce h hh x hx))

namespace Iteration

variable {q σ P : ℝ} {K : X → X}

/-- Uniform moment used by the maximum principle. -/
def mollTail (σ : ℝ) : ℝ := (4+1) * (2:ℝ)^(2+σ) * cappedTailC σ

theorem mollTail_pos (hσ : σ < 1) : 0 < mollTail σ := by
  have := cappedTailC_pos hσ
  unfold mollTail
  positivity

theorem chartSize.mollify_weighted (hf : chartSize β q σ 1 b f)
    (hσ : σ < 1) (hq : 1 ≤ q) (hε : 0 < ε) (hε' : ε ≤ 1) :
    Barrier.Weighted (mollTail σ) b (fun t => mollify ε (f t)) := by
  obtain ⟨A, _, hA⟩ := hf.2.1
  have hs : Icc (-(3/4)) b ⊆ Icc (-1) b := Icc_subset_Icc (by norm_num) le_rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hA,
    ae_restrict_of_ae_restrict_of_subset hs hf.2.2.1] with t ht hm
  have hft : Measurable (f t) := hf.1.of_uncurry_left
  refine ⟨(mollify_continuous hε hft ht).measurable, ⟨A, mollify_abs_le hε hft ht⟩,
    capped_tail_mollify (A := 1) hσ hq hε hε' hft ht ?_⟩
  intro R hR
  simpa only [mass, sub_zero, Real.one_rpow, mul_comm q σ] using hm.2 R hR

/-- No global bound of the individual normalization enters the final
estimate. In particular all constants are uniform as the scales vary. -/
theorem chartSize.mollDiff_increment (hf : chartSize β q σ 1 b f)
    (hw : ZeroMeanLaw (Ioo (-1) b) α β e f v)
    (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1) (hq : 2 ≤ q) (hσ : σ < 1)
    (hK : NearKernel K) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • K (y-z))
    (he : 0 ≤ e) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Icc (-(1/2)) b), ∀ y : X, ‖y‖ ≤ 16 → ∀ h : X, ‖h‖ ≤ 8 →
      |mollify ε (f t) (y+h) - mollify ε (f t) y| ≤
        Barrier.constant α β (mollTail σ) * (‖h‖ + fluxCost q σ P * e / ε ^ 4) := by
  obtain ⟨A, _, hA⟩ := hf.2.1
  have hn := fluxCost_nonneg q σ hP
  exact hw.mollDiff_increment ha hb hu hε (mollTail_pos hσ).le (by positivity)
    (hA.mono fun _ ht => ⟨hf.1.of_uncurry_left, ht⟩)
    (hf.mollify_weighted hσ (one_le_two.trans hq) hε hε')
    (hf.mollDiff_forcing (by linarith) hq hK hP hV he hε hε')

/-- A uniform cost with the fixed transport coefficient absorbed. -/
def mollDiffCost (α β q σ P : ℝ) : ℝ :=
  Barrier.constant α β (mollTail σ) * (1 + fluxCost q σ P)

theorem mollDiffCost_pos (ha : 0 < α) (hb : 0 < β) (hu : β < 1) (q : ℝ)
    (hσ : σ < 1) (hP : 0 ≤ P) : 0 < mollDiffCost α β q σ P :=
  mul_pos (Barrier.constant_pos ha hb hu (mollTail_pos hσ).le)
    (add_pos_of_pos_of_nonneg zero_lt_one (fluxCost_nonneg q σ hP))

theorem chartSize.mollDiff_small {μ : ℝ} (hf : chartSize β q σ 1 b f)
    (hw : ZeroMeanLaw (Ioo (-1) b) α β e f v)
    (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1) (hq : 2 ≤ q) (hσ : σ < 1)
    (hK : NearKernel K) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • K (y-z))
    (he : 0 ≤ e) (hε : 0 < ε) (hε' : ε ≤ 1) (heμ : e ≤ μ * ε ^ 4) :
    ∀ᵐ t ∂volume.restrict (Icc (-(1/2)) b), ∀ y : X, ‖y‖ ≤ 16 → ∀ h : X, ‖h‖ ≤ 8 →
      |mollify ε (f t) (y+h) - mollify ε (f t) y| ≤
        mollDiffCost α β q σ P * (‖h‖ + μ) := by
  have hμ : 0 ≤ μ := nonneg_of_mul_nonneg_left (he.trans heμ) (pow_pos hε 4)
  have hn := fluxCost_nonneg q σ hP
  have he' : fluxCost q σ P * e / ε ^ 4 ≤ fluxCost q σ P * μ := by
    rw [div_le_iff₀ (pow_pos hε 4), mul_assoc]
    exact mul_le_mul_of_nonneg_left heμ hn
  filter_upwards [hf.mollDiff_increment hw ha hb hu hq hσ hK hP hV he hε hε'] with t ht
  intro y hy h hh
  refine (ht y hy h hh).trans ?_
  rw [mollDiffCost, mul_assoc]
  apply mul_le_mul_of_nonneg_left _
    (Barrier.constant_pos ha (by linarith) hu (mollTail_pos hσ).le).le
  linarith only [he', hμ, mul_nonneg hn (norm_nonneg h)]

def mollOriginCost (α β q σ P : ℝ) : ℝ :=
  fluxMoment q σ 2 / 4 + 2 * mollDiffCost α β q σ P

theorem mollOriginCost_pos (ha : 0 < α) (hb : 0 < β) (hu : β < 1) (q : ℝ)
    (hσ : σ < 1) (hP : 0 ≤ P) : 0 < mollOriginCost α β q σ P := by
  have := mollDiffCost_pos ha hb hu q hσ hP
  have := fluxMoment_nonneg q σ (by norm_num : (0:ℝ) ≤ 2)
  unfold mollOriginCost
  positivity

/-- Comparison with every point of the unit square bounds the value of
the mollified scalar at the origin without using its normalization bound. -/
theorem chartSize.mollify_origin {μ : ℝ} (hf : chartSize β q σ 1 b f)
    (hw : ZeroMeanLaw (Ioo (-1) b) α β e f v)
    (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1) (hq : 2 ≤ q) (hσ : σ < 1)
    (hK : NearKernel K) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • K (y-z))
    (he : 0 ≤ e) (hε : 0 < ε) (hε' : ε ≤ 1) (heμ : e ≤ μ * ε ^ 4) (hμ : μ ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Icc (-(1/2)) b),
      |mollify ε (f t) 0| ≤ mollOriginCost α β q σ P := by
  obtain ⟨A, _, hA⟩ := hf.2.1
  have hs : Icc (-(1/2)) b ⊆ Icc (-1) b := Icc_subset_Icc (by norm_num) le_rfl
  have hm := hf.lower_moment zero_lt_one (one_le_two.trans hq) (by norm_num : (1:ℝ) ≤ 2)
  have hC := mollDiffCost_pos ha (by linarith) hu q hσ hP
  filter_upwards [hf.mollDiff_small hw ha hb hu hq hσ hK hP hV he hε hε' heμ,
    ae_restrict_of_ae_restrict_of_subset hs hA,
    ae_restrict_of_ae_restrict_of_subset hs hm] with t ht htA htm
  have hft : Measurable (f t) := hf.1.of_uncurry_left
  let g := mollify ε (f t)
  let C := mollDiffCost α β q σ P
  have hgi : IntegrableOn (fun x => |g x|) (ball (0:X) 1) := by
    refine Measure.integrableOn_of_bounded (M := A) measure_ball_ne_top
      (mollify_continuous hε hft htA).abs.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_abs] using mollify_abs_le hε hft htA x
  have hbd : (∫ _ in ball (0:X) 1, |g 0| - 2*C) ≤ fluxMoment q σ 2 := by
    refine (setIntegral_mono_on (integrableOn_const measure_ball_ne_top) hgi
      measurableSet_ball ?_).trans ((mollify_integral_abs_le hε hε' hft htA).trans ?_)
    · intro x hx
      have hx' := mem_ball_zero_iff.mp hx
      have hd := ht 0 (by simp) x (by linarith)
      rw [zero_add, abs_sub_comm] at hd
      have hle : |g 0| - |g x| ≤ C * (‖x‖ + μ) :=
        (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans hd)
      linarith only [hle, mul_le_mul_of_nonneg_left
        (show ‖x‖ + μ ≤ 2 by linarith) hC.le]
    · simpa only [mass, sub_zero, Real.rpow_one, mul_one] using htm
  rw [setIntegral_const, volume_ball _ zero_le_one, smul_eq_mul] at hbd
  change |g 0| ≤ fluxMoment q σ 2 / 4 + 2*C
  linarith only [hbd]

end Iteration

/-- A direct application to the unscaled suitable lift. The local forcing
constant may depend on the slab, but works for every mollification radius. -/
theorem suitableLift.mollDiff_representatives {c : ℝ} (hs : suitableLift I β α f v)
    (hI : IsOpen I) (hslab : -(3/4) < c) (hsub : Icc (-1) c ⊆ I) (hb : 0 < β) (hu : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, -(3/4) < b → b < c →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ h : X, ‖h‖ ≤ 8 →
        ∃ H, Barrier.Representative α β b (C / ε ^ 4) (fun t => mollify ε (f t)) h H := by
  have hc : -1 < c := by linarith
  obtain ⟨C, hC, he⟩ := hs.differenceFlux_bound hc hsub hb
  obtain ⟨d, _, hd, _⟩ := hs.2.2.1
  obtain ⟨N, _, hN, _⟩ := hd _ _ hc hsub
  refine ⟨C, hC, ?_⟩
  intro b ha hbc ε hε hε' h hh
  have hi : Icc (-(3/4)) b ⊆ Ioo (-1) c :=
    fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt hbc⟩
  refine (hs.zeroMeanLaw hI hc hsub).mollDiff_exists_continuous hb hu hε ha hi
    ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN).mono
      fun _ ht => ⟨hs.1.of_uncurry_left, ht.2⟩) h ?_
  intro x hx
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hi.trans Ioo_subset_Icc_self) he]
    with t ht using (ht ε hε hε' h hh x (mem_ball_zero_iff.mp hx).le).2

end PartialSQG
