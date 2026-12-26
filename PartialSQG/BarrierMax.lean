/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Barrier
public import PartialSQG.CapSplit
public import PartialSQG.Capped

/-!
# The finite difference estimate for a continuous representative

The bound uses only the forcing size and one weighted integral of the
underlying scalar. Bounds at a single normalization enter the convergence
arguments, but do not enter the final constant.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Barrier
open Set Filter Topology MeasureTheory Metric

variable {α β b M E r B : ℝ} {H g : Scalar} {x h y : X}

def rate (α β : ℝ) : ℝ :=
  min (1/2) (min ((1/4)/(24*kernelC (1-β))) ((α/48)^2))

theorem rate_pos (ha : 0 < α) (hu : β < 1) : 0 < rate α β := by
  have := kernelC_pos (sub_pos.mpr hu)
  unfold rate
  positivity

/-- Uniform in the global bound and Lipschitz constant of the representative. -/
def constant (α β M : ℝ) : ℝ :=
  8192 * (1 + α * (cappedC β * M)) / (α * (rate α β)^3)

theorem constant_pos (ha : 0 < α) (hb : 0 < β) (hu : β < 1) (hM : 0 ≤ M) :
    0 < constant α β M := by
  have := rate_pos ha hu
  have := cappedC_pos hb
  unfold constant
  positivity

private theorem rate_bounds (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1) :
    rate α β ≤ 1/2 ∧ 24*kernelC (1-β)*rate α β ≤ 1/4 ∧
      12*(rate α β)^β ≤ α/4 := by
  have h₁ : rate α β ≤ 1/2 := min_le_left _ _
  have h₂ : rate α β ≤ (1/4)/(24*kernelC (1-β)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : rate α β ≤ (α/48)^2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hK := kernelC_pos (sub_pos.mpr hu)
  refine ⟨h₁, by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h₂, ?_⟩
  have hp : (rate α β)^β ≤ α/48 := by
    apply (Real.rpow_le_rpow_of_exponent_ge (rate_pos ha hu) (by linarith) hb).trans
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨by positivity, h₃⟩
  linarith

private theorem extend_le {a c : ℝ} {F : ℝ → ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (h : ∀ᵐ t ∂volume.restrict (Icc a b), F t ≤ c) :
    ∀ t ∈ Icc a b, F t ≤ c := by
  have he : (fun t => min (F t) c) =ᵐ[volume.restrict (Icc a b)] F :=
    h.mono fun _ ht => min_eq_left ht
  intro t ht
  exact (min_eq_left_iff.mp
    (Measure.eqOn_Icc_of_ae_eq volume hab.ne he
      ((continuous_fst.min continuous_snd).comp_continuousOn
        (hF.prodMk (continuousOn_const (c := c)))) hF ht))

private theorem slice {a t : ℝ}
    (hc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) : Continuous (H t) :=
  continuousOn_univ.mp (hc.comp ((continuousOn_const (c := t)).prodMk continuousOn_id)
    (fun _ _ => ⟨ht, mem_univ _⟩))

def Weighted (M b : ℝ) (g : Scalar) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b), Measurable (g t) ∧
    (∃ A : ℝ, ∀ y, |g t y| ≤ A) ∧ (∫ y, |g t y| * (max 1 ‖y‖)^(-3:ℝ)) ≤ M

private def CappedBound (β b R : ℝ) (H : Scalar) : Prop :=
  ∀ t ∈ Icc (-(3/4)) b, ∀ x ∈ ball (0:X) 24, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
    ℓ^3 * (ℓ^β * |∫ z, capped β ℓ z * H t (x-z)|) ≤ R

private theorem cap_bound (hb : 0 < β) (hab : -(3/4) < b) (hh : ‖h‖ ≤ 8)
    (hg : Weighted M b g)
    (hc : ContinuousOn (Function.uncurry H) (Icc (-(3/4)) b ×ˢ univ))
    (heq : ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b), ∀ x, H t x = g t (x+h) - g t x)
    (hB : ∀ t ∈ Icc (-(3/4)) b, ∀ y, |H t y| ≤ B) :
    CappedBound β b (cappedC β * M * ‖h‖) H := by
  intro t ht x hx ℓ hl hl'
  have hK := cappedC_pos hb
  have hc' : ContinuousOn (fun s => ∫ z, capped β ℓ z * H s (x-z)) (Icc (-(3/4)) b) := by
    refine continuousOn_of_dominated (F := fun s z => capped β ℓ z * H s (x-z))
      (fun s hs => ((measurable_capped β ℓ).mul
        ((slice hc hs).measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (fun s hs => Eventually.of_forall fun z => ?_)
      ((capped_integrable hb hl).mul_const B) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (capped_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hB s hs _) (capped_nonneg _ _ _)
    · exact continuousOn_const.mul
        (hc.comp (continuousOn_id.prodMk (continuousOn_const (c := x-z)))
          (fun _ h => ⟨h,mem_univ _⟩))
  refine extend_le hab
    ((continuousOn_const (c := ℓ^3)).mul
      ((continuousOn_const (c := ℓ^β)).mul hc'.abs)) ?_ t ht
  rw [mem_ball, dist_zero_right] at hx
  unfold Weighted at hg
  filter_upwards [hg,heq] with s hs hs'
  change ℓ^3 * (ℓ^β * |∫ z, capped β ℓ z * H s (x-z)|) ≤ _
  simp only [hs']
  have h₁ := capped_difference_le hb hl hl' hx.le hh hs.1 hs.2.1
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hs.2.2 (by positivity))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (Real.rpow_pos_of_pos hl β).le) (pow_pos hl 3).le).trans
  rw [Real.rpow_neg hl.le, Real.rpow_add hl, Real.rpow_ofNat]
  exact le_of_eq (by field_simp)

private theorem absorb {D F L U : ℝ}
    (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1)
    (hD : 0 < D) (hD₁ : D ≤ 1) (hF : 0 < F) (hE : 0 ≤ E)
    (ht : D^β * (α * L - E) ≤ 12*F)
    (hs : F - (24 * kernelC (1-β)) * (rate α β * D / D) * F - U ≤
      (rate α β * D)^β * L) :
    α * F / 2 ≤ E + α * U := by
  obtain ⟨h₁,h₂,h₃⟩ := rate_bounds ha hb hu
  have hr := rate_pos ha hu
  have hl := mul_pos hr hD
  have hl' : rate α β * D ≤ 1 := (mul_le_of_le_one_right hr.le hD₁).trans (by linarith)
  have hp := Real.rpow_le_one hl.le hl' (show 0 ≤ β by linarith)
  rw [mul_div_cancel_right₀ _ hD.ne', Real.mul_rpow hr.le hD.le] at hs
  rw [Real.mul_rpow hr.le hD.le] at hp
  linarith only [mul_le_mul_of_nonneg_left hs ha.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hF.le) ha.le,
    mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos hr β).le,
    mul_le_mul_of_nonneg_right h₃ hF.le, mul_le_mul_of_nonneg_right hp hE]

private theorem bound_at_contact {D F G U : ℝ}
    (ha : 0 < α) (hb : 0 < β) (hu : β < 1) (hM : 0 ≤ M)
    (hE : 0 ≤ E) (hD : 0 < D) (hD₁ : D ≤ 1)
    (hcomp : G ≤ 4096*(D^3*F)) (habs : α * F / 2 ≤ E + α * U)
    (hcap : (rate α β * D)^3 * U ≤ cappedC β * M * ‖h‖) :
    G ≤ constant α β M * (‖h‖ + E) := by
  have hK := cappedC_pos hb
  have hr := rate_pos ha hu
  have hr' := (show rate α β ≤ 1/2 from min_le_left _ _)
  have hl := mul_pos hr hD
  have hl' : rate α β * D ≤ 1 := (mul_le_of_le_one_right hr.le hD₁).trans (by linarith)
  have he := mul_le_of_le_one_left hE (show (rate α β * D)^3 ≤ 1 from pow_le_one₀ hl.le hl')
  unfold constant
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hcomp (mul_pos ha (pow_pos hr 3)).le,
    mul_le_mul_of_nonneg_left habs (pow_pos hl 3).le, he,
    mul_le_mul_of_nonneg_left hcap ha.le, norm_nonneg h,
    show 0 ≤ α * (cappedC β * M) * E by positivity]

private theorem upper_bound
    (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hc : ContinuousOn (Function.uncurry H) (Icc (-(3/4)) b ×ˢ univ))
    (hsp : ∀ t ∈ Icc (-(3/4)) b, (∀ x, |H t x| ≤ B) ∧
      (∀ x y, |H t x - H t y| ≤ B * ‖x-y‖))
    (hL : ∀ x, ContinuousOn (fun t => capDiff β (H t) x) (Icc (-(3/4)) b))
    (he : ∀ x ∈ ball (0:X) 24, ∀ s ∈ Icc (-(3/4)) b, ∀ t ∈ Icc (-(3/4)) b, s ≤ t →
      H t x - H s x + (∫ u in s..t, α * capDiff β (H u) x) ≤ E * (t-s))
    (hcap : CappedBound β b (cappedC β * M * ‖h‖) H)
    (hr : r ∈ Icc (-(1/2)) b) (hy : ‖y‖ ≤ 16) :
    H r y ≤ constant α β M * (‖h‖ + E) := by
  have hb' : 0 < β := by linarith
  by_cases hp : 0 < H r y
  · obtain ⟨t,ht,x,hx,D,hD,hD₁,hF,hcomp,htime,hspace⟩ :=
      maximum (L := fun t x => α * capDiff β (H t) x) hb hc
        (fun x _ => continuousOn_const.mul (hL x)) he hr hy hp
    have hl := mul_pos (rate_pos ha hu) hD
    have hl' : 2 * (rate α β * D) ≤ D := by
      linarith only [mul_le_mul_of_nonneg_right (rate_bounds ha hb hu).1 hD.le]
    have hi := capDiff_integrable hb' hu (slice hc ht).measurable
      (hsp t ht).1 (hsp t ht).2 x
    have hs := capDiff_lower hb' hu hl hl' hF.le
      (fun z hz => hspace z (by linarith)) hi
    exact bound_at_contact ha hb' hu hM hE hD hD₁ hcomp
      (absorb ha hb hu hD hD₁ hF hE htime hs)
      (hcap t ht x hx _ hl (by linarith))
  · exact (le_of_not_gt hp).trans (mul_nonneg (constant_pos ha hb' hu hM).le (by positivity))

/-- The integrated equation for a fixed difference, with a common time
    representative in all of space. -/
def Representative (α β b E : ℝ) (g : Scalar) (h : X) (H : Scalar) : Prop :=
  ContinuousOn (Function.uncurry H) (Icc (-(3/4)) b ×ˢ univ) ∧
  (∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b), ∀ x, H t x = g t (x+h) - g t x) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (-(3/4)) b, (∀ x, |H t x| ≤ B) ∧
      (∀ x y, |H t x - H t y| ≤ B * ‖x-y‖)) ∧
  (∀ x, ContinuousOn (fun t => capDiff β (H t) x) (Icc (-(3/4)) b)) ∧
  (∀ x ∈ ball (0:X) 24, ∀ s ∈ Icc (-(3/4)) b, ∀ t ∈ Icc (-(3/4)) b, s ≤ t →
    |H t x - H s x + (∫ u in s..t, α * capDiff β (H u) x)| ≤ E * (t-s))

private theorem diff_neg (F : X → ℝ) (x : X) :
    capDiff β (fun y => -F y) x = -capDiff β F x := by
  unfold capDiff
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by ring

/-- The finite difference estimate at every interior point of the representative. -/
theorem increment (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hh : ‖h‖ ≤ 8) (hg : Weighted M b g)
    (hrep : Representative α β b E g h H) (hr : r ∈ Icc (-(1/2)) b) (hy : ‖y‖ ≤ 16) :
    |H r y| ≤ constant α β M * (‖h‖ + E) := by
  obtain ⟨hc, heq, ⟨B,_,hsp⟩, hL, he⟩ := hrep
  have hcap := cap_bound (by linarith : 0 < β) (by linarith [hr.1, hr.2]) hh hg hc heq
    (fun t ht => (hsp t ht).1)
  refine abs_le.mpr ⟨neg_le.mp ?_, upper_bound ha hb hu hM hE hc hsp hL
    (fun x hx s hs t ht hst => (le_abs_self _).trans (he x hx s hs t ht hst)) hcap hr hy⟩
  refine upper_bound (H := fun t x => -H t x) (B := B) ha hb hu hM hE hc.neg ?_ ?_ ?_ ?_ hr hy
  · intro t ht
    refine ⟨fun x => by simpa using (hsp t ht).1 x, ?_⟩
    intro x z
    rw [← neg_sub', abs_neg]
    exact (hsp t ht).2 x z
  · intro x
    simp only [diff_neg]
    exact (hL x).neg
  · intro x hx s hs t ht hst
    simp only [diff_neg, mul_neg, intervalIntegral.integral_neg]
    linarith only [(abs_le.mp (he x hx s hs t ht hst)).1]
  · intro t ht x hx ℓ hl hl'
    simpa only [mul_neg, integral_neg, abs_neg] using hcap t ht x hx ℓ hl hl'

/-- The exceptional set in time is independent of both the center and
    displacement. No joint choice of representatives in the displacement
    is required. -/
theorem increment_ae (ha : 0 < α) (hb : 1/2 ≤ β) (hu : β < 1)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hg : Weighted M b g)
    (hgc : ∀ᵐ t ∂volume.restrict (Icc (-(3/4)) b), Continuous (g t))
    (hrep : ∀ h : X, ‖h‖ ≤ 8 → ∃ H, Representative α β b E g h H) :
    ∀ᵐ r ∂volume.restrict (Icc (-(1/2)) b), ∀ y : X, ‖y‖ ≤ 16 →
      ∀ h : X, ‖h‖ ≤ 8 → |g r (y+h) - g r y| ≤ constant α β M * (‖h‖ + E) := by
  let A := {h : X // ‖h‖ ≤ 8}
  let _ : Nonempty A := ⟨⟨0, by simp⟩⟩
  let d := TopologicalSpace.denseSeq A
  have hsub : Icc (-(1/2)) b ⊆ Icc (-(3/4)) b :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hn : ∀ᵐ r ∂volume.restrict (Icc (-(1/2)) b), ∀ n : ℕ, ∀ y : X, ‖y‖ ≤ 16 →
      |g r (y+(d n).val) - g r y| ≤ constant α β M * (‖(d n).val‖ + E) := by
    refine ae_all_iff.mpr fun n => ?_
    obtain ⟨H,hH⟩ := hrep _ (d n).property
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hH.2.1,
      ae_restrict_mem measurableSet_Icc] with r heq hr
    intro y hy
    rw [← heq y]
    exact increment ha hb hu hM hE (d n).property hg hH hr hy
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hgc,hn] with r hc hr
  intro y hy h hh
  refine (TopologicalSpace.denseRange_denseSeq A).induction_on
    (p := fun z : A => |g r (y+z.val) - g r y| ≤ constant α β M * (‖z.val‖ + E))
    ⟨h, hh⟩ ?_ (fun n => hr n y hy)
  exact isClosed_le (((hc.comp (continuous_const.add continuous_subtypeVal)).sub
    continuous_const).abs) (continuous_const.mul
      (continuous_subtypeVal.norm.add continuous_const))

end PartialSQG.Barrier
