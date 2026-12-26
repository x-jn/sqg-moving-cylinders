/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CoarseTest
public import PartialSQG.MovingLaw
public import PartialSQG.MollifiedLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Time regularity of annular velocity increments

We retain the logarithmic bound on the time derivative until the final
small-scale estimate. A common set of times for all centers is obtained
from a countable family of tests and spatial continuity of the coarse field.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ContDiff Interval

variable {r t β α a b R L σ : ℝ} {θ : Scalar} {u : Vector} {d : ℝ → X}
  {I : Set ℝ} {S : Set Z}

/-- Signed coordinate test. Its representative has no exceptional endpoints. -/
theorem coarseTest_time (hb : 0 < β) (hb' : β < 1) (hα : 0 < α)
    (hs : suitableLift I β α θ u) (ho : IsOpen I) (hab : a < b) (hI : Icc a b ⊆ I)
    (hR : 0 < R) (j : X →L[ℝ] ℝ) (d : ℝ → X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ ball (0:X) R,
      ∃ F : ℝ → ℝ, ContinuousOn F (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), F t = j (speedJump (coarse θ d) r t x)) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |F s - F t| ≤ C * coarseTestRate r * |s-t| := by
  obtain ⟨C,hC,hv⟩ := coarseTest_rhs hb hb' hα hs hab hI hR j
  obtain ⟨d₀,_,hd,_⟩ := hs.2.2.1
  obtain ⟨M,hM,hm⟩ := finite_energy_slices hs.1 hd hab hI
  refine ⟨C,hC,?_⟩
  intro r hr hr1 x hx
  have hw := moving_weak_smooth ho hab hI hs (coarseTest_smooth j hr x)
    (coarseTest_compact j hr x) (contDiff_const (c := (0:X)))
  change MovingWeakBalance _ _ _ _ _ (0 : ℝ → X) (deriv (0 : ℝ → X)) _ _ at hw
  rw [deriv_zero] at hw
  obtain ⟨F,hF,he,hp⟩ := (hw.weakTimeDerivative hab).exists_rep_of_integrable hab
    Subset.rfl ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hw.mass)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hw.rhs)
  refine ⟨F,hF,?_,?_⟩
  · filter_upwards [he,hm] with t ht htm
    exact ht.trans (coarseTest_mass j hr (hs.1.comp (measurable_prodMk_left (x := t)))
      htm.1 (zero_le_one.trans hM) d x)
  · intro s hs' t ht
    rw [hp t ht s hs',← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [ae_imp_of_ae_restrict hv] with v hv'
    intro hvts
    rw [Real.norm_eq_abs]
    exact hv' (uIcc_subset_Icc ht hs' (uIoc_subset_uIcc hvts)) r hr hr1 x hx

/-- A countable dense family suffices despite the uncountably many test centers.
The functions supplied by the weak law are continuous only in time. -/
theorem coarse_common_times {Y : Type} [TopologicalSpace Y] [TopologicalSpace.SeparableSpace Y]
    [Nonempty Y] {g : ℝ → Y → X} (hc : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (g t))
    (h : ∀ y, ∃ F : ℝ → X, ContinuousOn F (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), F t = g t y) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖F s - F t‖ ≤ L * |s-t|) :
    ∃ F : Y → ℝ → X, (∀ᵐ t ∂volume.restrict (Icc a b), ∀ y, F y t = g t y) ∧
      ∀ y, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖F y s - F y t‖ ≤ L * |s-t| := by
  choose F hF he hl using h
  let D := TopologicalSpace.denseSeq Y
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq Y
  have hgood : ∀ᵐ t ∂volume.restrict (Icc a b),
      t ∈ Ioo a b ∧ Continuous (g t) ∧ ∀ n, F (D n) t = g t (D n) := by
    have hi : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff,measure_singleton]
      have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff,measure_singleton]
      filter_upwards [ha,hb] with t hta htb ht
      exact ⟨lt_of_le_of_ne ht.1 hta.symm,lt_of_le_of_ne ht.2 htb⟩
    exact hi.and (hc.and (ae_all_iff.mpr fun n => he (D n)))
  refine ⟨F,?_,hl⟩
  filter_upwards [hgood] with t ht
  intro y
  have htz : ∀ᵐ s ∂volume.restrict (Icc a b), ‖g t y - F y s‖ ≤ L * |t-s| := by
    filter_upwards [hgood,he y] with s hs hsy
    rw [hsy]
    have hcl : IsClosed {y | ‖g t y - g s y‖ ≤ L * |t-s|} :=
      isClosed_le (ht.2.1.sub hs.2.1).norm continuous_const
    refine closure_minimal (s := range D) ?_ hcl (hD y)
    rintro _ ⟨n,rfl⟩
    simp only [mem_ofPred_eq,← ht.2.2 n,← hs.2.2 n]
    exact hl (D n) t (Ioo_subset_Icc_self ht.1) s (Ioo_subset_Icc_self hs.1)
  have hut := Icc_mem_nhds ht.1.1 ht.1.2
  have h₀ : ‖g t y - F y t‖ ≤ L * |t-t| := by
    by_contra! he'
    have h1 : ContinuousAt (fun s => L * |t-s|) t := by fun_prop
    have h2 : ContinuousAt (fun s => ‖g t y - F y s‖) t :=
      (continuousAt_const.sub ((hF y).continuousAt hut)).norm
    have hn := inter_mem hut (h1.eventually_lt h2 he')
    obtain ⟨s,hs,heq⟩ := mem_closure_iff_nhds.mp (Measure.dense_of_ae
      (ae_imp_of_ae_restrict htz) t) _ hn
    exact not_lt_of_ge (heq hs.1) hs.2
  simpa [sub_eq_zero,eq_comm] using h₀

/-- Time-Lipschitz representatives on a slab. One null set works for all
spatial centers at each fixed radius. -/
theorem coarse_jump_time (hb : 0 < β) (hb' : β < 1) (hα : 0 < α)
    (hs : suitableLift I β α θ u) (ho : IsOpen I) (hab : a < b) (hI : Icc a b ⊆ I)
    (hR : 0 < R) (d : ℝ → X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ F : (ball (0:X) R) → ℝ → X,
        (∀ᵐ t ∂volume.restrict (Icc a b), ∀ y, F y t = speedJump (coarse θ d) r t y) ∧
        ∀ y, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖F y s - F y t‖ ≤ C * coarseTestRate r * |s-t| := by
  obtain ⟨C₁,hC₁,h₁⟩ := coarseTest_time hb hb' hα hs ho hab hI hR (ContinuousLinearMap.fst ℝ ℝ ℝ) d
  obtain ⟨C₂,hC₂,h₂⟩ := coarseTest_time hb hb' hα hs ho hab hI hR (ContinuousLinearMap.snd ℝ ℝ ℝ) d
  obtain ⟨d₀,_,hd,_⟩ := hs.2.2.1
  obtain ⟨M,hM,hm⟩ := finite_energy_slices hs.1 hd hab hI
  have : Nonempty (ball (0:X) R) := ⟨⟨0,mem_ball_self hR⟩⟩
  refine ⟨max C₁ C₂,le_max_of_le_left hC₁,?_⟩
  intro r hr hr1
  apply coarse_common_times (g := fun t (y : ball (0:X) R) => speedJump (coarse θ d) r t y)
  · filter_upwards [hm] with t ht
    have hc (ρ : ℝ) (hρ : 0 < ρ) : Continuous (coarse θ d ρ t) :=
      continuous_iff_continuousAt.mpr fun x =>
        (coarse_hasFDerivAt hρ (hs.1.comp (measurable_prodMk_left (x := t)))
          (zero_le_one.trans hM) ht.1 d x).continuousAt
    exact ((hc r hr).sub (hc (2*r) (by positivity))).comp continuous_subtypeVal
  · intro y
    obtain ⟨F,hF,hfe,hf⟩ := h₁ r hr hr1 y y.property
    obtain ⟨G,hG,hge,hg⟩ := h₂ r hr hr1 y y.property
    refine ⟨fun t => (F t,G t),hF.prodMk hG,?_,?_⟩
    · filter_upwards [hfe,hge] with t ht ht'
      rw [ht,ht']
      rfl
    · intro s hs' t ht
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
      have hnn := coarseTestRate_nonneg hr hr1
      apply max_le
      · exact (hf s hs' t ht).trans (by gcongr; exact le_max_left _ _)
      · exact (hg s hs' t ht).trans (by gcongr; exact le_max_right _ _)


theorem coarseTestRate_small (hσ : 0 < σ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, coarseTestRate r ≤ r ^ (-1-σ) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((hi.rpow_const_nhds_zero hσ).const_mul (1 + Real.log 2)).sub
    (tendsto_log_mul_rpow_nhdsGT_zero hσ)
  rw [mul_zero,sub_zero] at h
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds zero_lt_one)] with r hr h'
  change 0 < r at hr
  rw [coarseTestRate,div_le_iff₀ hr,← Real.rpow_add_one hr.ne',
    show -1-σ+1 = -σ by ring,Real.rpow_neg hr.le,← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hr _),
    show (1:ℝ)/(r/2) = 2/r by field_simp,Real.log_div (by norm_num) hr.ne']
  change (1 + Real.log 2) * r ^ σ - Real.log r * r ^ σ < 1 at h'
  linarith only [h']

/-- No external time hypothesis is needed for the coarse velocity in the
geometric theorem. The entire range of strictly supercritical exponents
is covered by this temporal estimate. -/
theorem coarseTime_of_suitable {F : Set Z} (hb : 0 < β) (hb' : β < 1) (hα : 0 < α)
    (hs : suitableLift I β α θ u) (ho : IsOpen I) (hi : OrdConnected I)
    (hc : IsCompact F) (hsub : F ⊆ I ×ˢ univ) (hSF : S ⊆ F) (d : ℝ → X) :
    coarseTimeEstimate S θ d β := by
  have hσ := sub_pos.mpr hb'
  have hgap : 1-β < 2-2*β := by linarith only [hb']
  rcases eq_empty_or_nonempty F with he | hn
  · exact ⟨0,1-β,le_rfl,hσ.le,hgap,fun _ hz => False.elim (he ▸ hSF hz : _ ∈ (∅ : Set Z))⟩
  obtain ⟨a,b,R,ρ,hab,hI,hR,hρ,hmargin⟩ := euler_compact_margin ho hi hc hn hsub
  obtain ⟨C,hC,hj⟩ := coarse_jump_time hb hb' hα hs ho hab hI hR d
  refine ⟨C,1-β,hC,hσ.le,hgap,?_⟩
  intro z hz
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < ρ/5)),coarseTestRate_small hσ]
    with r hr hr1 hrρ hrate
  change 0 < r at hr
  change r < 1 at hr1
  change r < ρ/5 at hrρ
  obtain ⟨G,he,hl⟩ := hj r hr hr1.le
  filter_upwards [ae_imp_of_ae_restrict he] with t ht
  intro y hy
  have ht' := hmargin (mem_thickening_iff.mpr
    ⟨z,hSF hz,(mem_ball.mp hy).trans (by linarith only [hrρ,hρ])⟩)
  have hJ : Icc t (t+r) ⊆ Icc a b := by
    intro s hs'
    have hd : dist (s,y) (t,y) ≤ r := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq]
      exact max_le (abs_le.mpr ⟨by linarith [hs'.1],by linarith [hs'.2]⟩) hr.le
    exact (hmargin (mem_thickening_iff.mpr
      ⟨z,hSF hz,(dist_triangle (s,y) (t,y) z).trans_lt
        (by linarith only [hd,mem_ball.mp hy,hrρ])⟩)).1
  let p : ball (0:X) R := ⟨y,ht'.2⟩
  refine ⟨G p,ht ht'.1 p,?_,?_⟩
  · exact (ae_restrict_of_ae_restrict_of_subset hJ he).mono fun _ hs' => hs' p
  · intro s hs' s' hs''
    exact (hl p s (hJ hs') s' (hJ hs'')).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrate hC) (abs_nonneg _))

/-- Only the one-slice regularity criterion remains to obtain the full
dimensional conclusion from the definition of a suitable lift. -/
theorem liftTheorem_of_tubes
    (h : ∀ β α : ℝ, (2 : ℝ) / 3 ≤ β → β < 1 → 0 < α →
      ∀ I : Set ℝ, IsOpen I → OrdConnected I →
      ∀ θ : Scalar, ∀ u : Vector, suitableLift I β α θ u →
      ∀ d : ℝ → X, Measurable d → boundedSlab I β θ d → graph I θ u d →
      ∃ ν : ℝ, 0 < ν ∧ ∀ F : Set Z, IsCompact F → F ⊆ I ×ˢ univ →
        coarseTubeEstimate (singular I β θ ∩ F) θ d β ν) :
    liftTheorem := by
  apply liftTheorem_of_coarse
  intro β α hβ hβ' hα I ho hi θ u hu d hd hs hg
  obtain ⟨ν,hν,ht⟩ := h β α hβ hβ' hα I ho hi θ u hu d hd hs hg
  refine ⟨ν,hν,fun F hc hsub => ⟨?_,ht F hc hsub⟩⟩
  exact coarseTime_of_suitable (by linarith only [hβ]) hβ' hα hu ho hi hc hsub
    inter_subset_right d

end PartialSQG
