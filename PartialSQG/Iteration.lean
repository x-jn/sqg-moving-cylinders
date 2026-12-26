/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Propagation
public import PartialSQG.RieszNear
public import PartialSQG.Minimizer
public import PartialSQG.EulerPath
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# Time selection, spatial comparison and scaling of moving cylinders

The time variable is the parent time. The child has relative radius μ.
The upper end can be 0 for a backward chart or μ^β for a symmetric
chart. The arguments never require the upper endpoint to be a good time.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PartialSQG
namespace Iteration
open Propagation

section Time

variable {a b s t w q β μ ε e c C ℓ : ℝ} {G : Set ℝ}

lemma cum_subinterval {f : ℝ → ℝ} (hG : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ G)
    (hf : IntegrableOn f (Icc a b)) (hn : ∀ t ∈ G, 0 ≤ f t)
    (has : a ≤ s) (htb : t ≤ b) :
    cum f s t ≤ cum f a b := by
  apply setIntegral_mono_set hf _ (Icc_subset_Icc has htb).eventuallySubset
  filter_upwards [hG] with x hx
  exact hn x hx

/-- One initial time works for every tested radius. The full measure
hypothesis is on the ambient interval, including both possible geometries. -/
theorem choose_start {E : ℝ → ℝ} {D : ℝ} (hw : 0 < w) (hb : 0 ≤ b) (hD : 0 < D)
    (hG : ∀ᵐ u ∂volume.restrict (Icc (-3*w) b), u ∈ G)
    (hE : IntegrableOn E (Icc (-3*w) b)) (hn : ∀ u ∈ G, 0 ≤ E u)
    (hcost : cum E (-3*w) b ≤ D) :
    ∃ s ∈ Ioo (-3*w) (-2*w), s ∈ G ∧ E s ≤ 2*D/w := by
  let J := Ioo (-3*w) (-2*w)
  have hsub : J ⊆ Icc (-3*w) b :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith))
  by_contra! h
  have hmajor : 2*D ≤ ∫ x in J, E x := by
    have hm : (∫ _ in J, 2*D/w) ≤ ∫ x in J, E x := by
      apply setIntegral_mono_ae_restrict (integrableOn_const (by unfold J; finiteness))
        (hE.mono_set hsub)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG,
        ae_restrict_mem measurableSet_Ioo] with x hx hx'
      exact (h x hx' hx).le
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith : -3*w ≤ -2*w),
      smul_eq_mul, show -2*w - -3*w = w by ring, mul_div_cancel₀ _ hw.ne'] at hm
    exact hm
  have hminor : (∫ x in J, E x) ≤ D := by
    refine le_trans (setIntegral_mono_set hE ?_ hsub.eventuallySubset) hcost
    filter_upwards [hG] with x hx
    exact hn x hx
  linarith

/-- A common good time propagates all powers without a radius-dependent
constant. The three terms in the increment are kept separate. -/
lemma one_radius (hμ : 0 < μ) (hβ : 0 < β) (hq : 0 < q) (hC : 1 ≤ C)
    (he : 0 ≤ e) (he' : e ≤ μ^(q+3)) (hε : 0 < ε) (hε' : ε^β ≤ μ^(q+2+β))
    (hℓ : μ ≤ ℓ) (hs : -3*μ^β ≤ s) (ht : t ≤ μ^β)
    {A₀ A₁ P E₀ E F : ℝ}
    (hE₀ : E₀ ≤ 2*(C*ε^β)/μ^β) (hE : E ≤ C*ε^β) (hF : F ≤ C)
    (hi : A₀ ≤ C*(ℓ^(q+2)+E₀))
    (hstep : A₁ + P ≤ A₀ + C*((t-s)*ℓ^(q+2-β) + ℓ^(-β)*E + (e/ℓ)*F)) :
    A₁ + P ≤ 16*C^2*ℓ^(q+2) := by
  have hCp : 0 < C := by linarith
  have hℓp := hμ.trans_le hℓ
  have hq' : 0 ≤ q+2 := by linarith
  have hpow : μ^(q+2) ≤ ℓ^(q+2) := Real.rpow_le_rpow hμ.le hℓ hq'
  have hprod : ε^β ≤ ℓ^(q+2) * μ^β := by
    rw [Real.rpow_add hμ] at hε'
    exact hε'.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hi' : E₀ ≤ 2*C*ℓ^(q+2) := by
    refine hE₀.trans ((div_le_iff₀ (by positivity : 0 < μ^β)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*C by positivity)]
  have hterm₁ : (t-s)*ℓ^(q+2-β) ≤ 4*ℓ^(q+2) := by
    calc
      _ ≤ 4*ℓ^β * ℓ^(q+2-β) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.rpow_le_rpow hμ.le hℓ hβ.le])
          (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hℓp, show β + (q+2-β) = q+2 by ring]
  have hterm₂ : ℓ^(-β) * E ≤ C * ℓ^(q+2) := by
    calc
      _ ≤ ℓ^(-β) * (C * ε^β) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ μ^(-β) * (C * ε^β) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hμ hℓ (by linarith)) (by positivity)
      _ ≤ μ^(-β) * (C * (ℓ^(q+2) * μ^β)) := by gcongr
      _ = C * ℓ^(q+2) := by
        rw [Real.rpow_neg hμ.le]
        have hμp : 0 < μ^β := by positivity
        field_simp
  have hterm₃ : (e/ℓ)*F ≤ C * ℓ^(q+2) := by
    have heℓ : e/ℓ ≤ ℓ^(q+2) := by
      rw [div_le_iff₀ hℓp, ← Real.rpow_add_one hℓp.ne', show q+2+1 = q+3 by ring]
      exact he'.trans (Real.rpow_le_rpow hμ.le hℓ (by linarith))
    calc
      _ ≤ e/ℓ*C := mul_le_mul_of_nonneg_left hF (by positivity)
      _ ≤ ℓ^(q+2)*C := mul_le_mul_of_nonneg_right heℓ hCp.le
      _ = _ := mul_comm _ _
  have hbase := mul_le_mul_of_nonneg_left hi' hCp.le
  have h1 := mul_le_mul_of_nonneg_left hterm₁ hCp.le
  have h2 := mul_le_mul_of_nonneg_left hterm₂ hCp.le
  have h3 := mul_le_mul_of_nonneg_left hterm₃ hCp.le
  have h4 := mul_le_mul_of_nonneg_left hC (show 0 ≤ C*ℓ^(q+2) by positivity)
  have h5 : 0 ≤ C^2*ℓ^(q+2) := by positivity
  linarith only [hi,hstep,hbase,h1,h2,h3,h4,h5]

/-- All radii and the two-sided or backward window. `A` is the localized
entropy, `p` the pair dissipation, `E` the q-th power of the smoothing error
and `F` the time density for the transport term. The hypotheses are the
single-time comparison and the raw integral increment. -/
theorem all_radii {S : Set ℝ} {A p : ℝ → ℝ → ℝ} {E F : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hq : 0 < q) (hC : 1 ≤ C) (hc : 0 < c)
    (he : 0 ≤ e) (he' : e ≤ μ^(q+3)) (hε : 0 < ε) (hε' : ε^β ≤ μ^(q+2+β))
    (hS : ∀ ℓ ∈ S, μ ≤ ℓ) (hb : 0 ≤ b) (hb' : b ≤ μ^β)
    (hg : G ⊆ Icc (-3*μ^β) b)
    (hG : ∀ᵐ u ∂volume.restrict (Icc (-3*μ^β) b), u ∈ G)
    (hE : IntegrableOn E (Icc (-3*μ^β) b)) (hEn : ∀ u ∈ G, 0 ≤ E u)
    (hE' : cum E (-3*μ^β) b ≤ C*ε^β)
    (hF : IntegrableOn F (Icc (-3*μ^β) b)) (hFn : ∀ u ∈ G, 0 ≤ F u)
    (hF' : cum F (-3*μ^β) b ≤ C)
    (hp : ∀ ℓ ∈ S, IntegrableOn (p ℓ) (Icc (-3*μ^β) b) ∧ ∀ u ∈ G, 0 ≤ p ℓ u)
    (hA : ∀ ℓ ∈ S, ∀ u ∈ G, 0 ≤ A ℓ u ∧ A ℓ u ≤ C*(ℓ^(q+2)+E u))
    (hstep : ∀ ℓ ∈ S, ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
      A ℓ t + c*cum (p ℓ) s t ≤ A ℓ s +
        C*((t-s)*ℓ^(q+2-β) + ℓ^(-β)*cum E s t + (e/ℓ)*cum F s t)) :
    (∀ ℓ ∈ S, ∀ t ∈ G, -(μ^β) ≤ t → A ℓ t ≤ 16*C^2*ℓ^(q+2)) ∧
    (∀ ℓ ∈ S, c * cum (p ℓ) (-(μ^β)) b ≤ 16*C^2*ℓ^(q+2)) := by
  have hCp : 0 < C := by linarith
  have hw : 0 < μ^β := by positivity
  obtain ⟨s,hs,hsg,hEs⟩ := choose_start hw hb (by positivity : 0 < C*ε^β) hG hE hEn hE'
  have hsw : s ≤ -(μ^β) := by linarith [hs.2]
  have hu : Icc (-(μ^β)) b ⊆ Icc (-3*μ^β) b := Icc_subset_Icc (by linarith) le_rfl
  have hmain (ℓ : ℝ) (hℓ : ℓ ∈ S) (t : ℝ) (ht : t ∈ G) (hwt : -(μ^β) ≤ t) :
      A ℓ t + c*cum (p ℓ) (-(μ^β)) t ≤ 16*C^2*ℓ^(q+2) := by
    have hst := hsw.trans hwt
    have hbnd := one_radius hμ hβ hq hC he he' hε hε' (hS ℓ hℓ)
      hs.1.le ((hg ht).2.trans hb') hEs
      ((cum_subinterval hG hE hEn hs.1.le (hg ht).2).trans hE')
      ((cum_subinterval hG hF hFn hs.1.le (hg ht).2).trans hF')
      (hA ℓ hℓ s hsg).2 (hstep ℓ hℓ s hsg t ht hst)
    have hut : Icc s t ⊆ Icc (-3*μ^β) b := Icc_subset_Icc hs.1.le (hg ht).2
    have hcmp := cum_subinterval (ae_restrict_of_ae_restrict_of_subset hut hG)
      ((hp ℓ hℓ).1.mono_set hut) (hp ℓ hℓ).2 hsw le_rfl
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hcmp hc.le) _).trans hbnd
  have hG' := ae_restrict_of_ae_restrict_of_subset hu hG
  constructor
  · intro ℓ hℓ t ht hwt
    have hn := cum_nonneg hG' (hp ℓ hℓ).2 (hg ht).2
    exact (le_add_of_nonneg_right (mul_nonneg hc.le hn)).trans (hmain ℓ hℓ t ht hwt)
  · intro ℓ hℓ
    have hg' : ∀ᵐ t ∂volume.restrict (Icc (-(μ^β)) b), t ∈ G ∩ Icc (-(μ^β)) b :=
      hG'.and (ae_restrict_mem measurableSet_Icc)
    have hcont : ContinuousOn (cum (p ℓ) (-(μ^β))) (Icc (-(μ^β)) b) :=
      intervalIntegral.continuousOn_primitive_Icc ((hp ℓ hℓ).1.mono_set hu)
    apply bound_at_end (f := fun t => c * cum (p ℓ) (-(μ^β)) t) (by linarith) hg'
      (continuousOn_const.mul hcont)
    intro t ht
    exact (le_add_of_nonneg_left (hA ℓ hℓ t ht.1).1).trans (hmain ℓ hℓ t ht.1 ht.2.1)

end Time



section Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a b s D B A μ β e α M : ℝ}

private lemma abs_sub_lt_of_mem {s t x : ℝ} (hx : x ∈ uIcc s t) (hne : x ≠ t) :
    |x-s| < |t-s| := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_lt_sub_right (lt_of_le_of_ne hx.2 hne) _
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr h)]
    exact neg_lt_neg (sub_lt_sub_right (lt_of_le_of_ne hx.1 hne.symm) _)

/-- Prevent escape from the unit ball for an absolutely continuous path.
The speed bound is needed only while the path is in the ball. The anchor
can be on either side or in the interior of the time interval. -/
theorem no_exit {Y v : ℝ → V} (hs : s ∈ Icc a b)
    (hY : ContinuousOn Y (Icc a b)) (hanchor : ‖Y s‖ ≤ B)
    (hint : ∀ t ∈ Icc a b, Y t - Y s = ∫ x in s..t, v x)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a b), ‖Y t‖ < 1 → ‖v t‖ ≤ A)
    (hA : 0 ≤ A) (hD : ∀ t ∈ Icc a b, |t-s| ≤ D)
    (hsmall : B + A*D < 1) : ∀ t ∈ Icc a b, ‖Y t‖ ≤ B + A*D := by
  let S := {t ∈ Icc a b | 1 ≤ ‖Y t‖}
  have hcmp (t : ℝ) (ht : t ∈ Icc a b)
      (hpre : ∀ x ∈ uIcc s t, x ≠ t → ‖Y x‖ < 1) : ‖Y t‖ ≤ B + A*D := by
    have hi : ‖Y t - Y s‖ ≤ A*|t-s| := by
      rw [hint t ht]
      apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
      filter_upwards [ae_imp_of_ae_restrict hv, volume.ae_ne t] with x hx hxt
      intro hu
      have hx' := uIoc_subset_uIcc hu
      exact hx (uIcc_subset_Icc hs ht hx') (hpre x hx' hxt)
    have hlt := hi.trans (mul_le_mul_of_nonneg_left (hD t ht) hA)
    calc
      _ ≤ ‖Y s‖ + ‖Y t - Y s‖ := by
        simpa only [add_sub_cancel] using norm_add_le (Y s) (Y t - Y s)
      _ ≤ _ := add_le_add hanchor hlt
  have hinside : ∀ t ∈ Icc a b, ‖Y t‖ < 1 := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := h
    have hS : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hY.norm
    have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hS (fun x hx => hx.1)
    obtain ⟨u,hu,hmin⟩ := hcomp.exists_isMinOn ⟨t,ht,ht'⟩
      (f := fun x => |x-s|) (continuous_id.sub continuous_const).abs.continuousOn
    have hbound := hcmp u hu.1 (by
      intro x hx hx'
      by_contra! hbad
      exact not_lt_of_ge (hmin (show x ∈ S from ⟨uIcc_subset_Icc hs hu.1 hx,hbad⟩))
        (abs_sub_lt_of_mem hx hx'))
    exact (not_lt_of_ge hu.2) (hbound.trans_lt hsmall)
  exact fun t ht => hcmp t ht (fun x hx _ => hinside x (uIcc_subset_Icc hs ht hx))

omit [NormedSpace ℝ V] in
/-- Relative velocity bound in parent coordinates. The parent error costs
`e` and the child error costs `e μ^α`. Both are present. -/
lemma relative_velocity {v w U W : V} (he : 0 ≤ e)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hα : 0 ≤ α)
    (hv : ‖v-U‖ ≤ e*μ^α) (hw : ‖w-W‖ ≤ e) (hV : ‖U-W‖ ≤ e*M) :
    ‖v-w‖ ≤ e*(M+2) := by
  have hchild : ‖v-U‖ ≤ e :=
    hv.trans (mul_le_of_le_one_right he (Real.rpow_le_one hμ.le hμ' hα))
  rw [← dist_eq_norm] at hchild hw hV ⊢
  rw [dist_comm w W] at hw
  linarith [dist_triangle v U w, dist_triangle U W w]

/-- Sufficient choice on the child time interval with both path errors.
This statement is unchanged for the backward half interval. -/
theorem child_path {Y v w U W : ℝ → V}
    (hμ : 0 < μ) (hμ' : μ < 1) (hβ : 0 < β) (hα : 0 ≤ α)
    (hb : 0 ≤ b) (hb' : b ≤ μ^β) (he : 0 ≤ e)
    (hsmall : e * (M+2) ≤ μ)
    (hY : ContinuousOn Y (Icc (-(μ^β)) b)) (hzero : Y 0 = 0)
    (hint : ∀ t ∈ Icc (-(μ^β)) b, Y t - Y 0 = ∫ x in (0:ℝ)..t, v x - w x)
    (hv : ∀ᵐ t ∂volume.restrict (Icc (-(μ^β)) b), ‖Y t‖ < 1 →
      ‖v t-U t‖ ≤ e*μ^α ∧ ‖w t-W t‖ ≤ e ∧ ‖U t-W t‖ ≤ e*M) :
    ∀ t ∈ Icc (-(μ^β)) b, ‖Y t‖ ≤ μ := by
  have hsize : μ^β ≤ 1 := Real.rpow_le_one hμ.le hμ'.le hβ.le
  have hvel : ∀ᵐ t ∂volume.restrict (Icc (-(μ^β)) b), ‖Y t‖ < 1 → ‖v t-w t‖ ≤ μ := by
    filter_upwards [hv] with t ht
    intro ht'
    obtain ⟨hv',hw',hV⟩ := ht ht'
    exact (relative_velocity he hμ hμ'.le hα hv' hw' hV).trans hsmall
  have ht : ∀ t ∈ Icc (-(μ^β)) b, |t-0| ≤ 1 := by
    intro t h
    rw [sub_zero, abs_le]
    constructor <;> linarith [h.1,h.2]
  have hy := no_exit (B := 0) (A := μ) (D := 1) (s := 0) (v := fun x => v x - w x)
    (show (0:ℝ) ∈ Icc (-(μ^β)) b from ⟨neg_nonpos.mpr (by positivity),hb⟩)
    hY (by rw [hzero,norm_zero]) hint hvel hμ.le ht (by simpa using hμ')
  simpa using hy

end Paths



section Parameters

variable {α β q γ σ μ ε e M C : ℝ}

/-- A dyadic ratio chosen before the smoothing and path tolerances. The
same gain absorbs both the tail estimate (σ) and the pair estimate (1). -/
theorem choose_ratio (hβ : 0 < β) (hq : 0 < q) (hg : γ < σ) (hσ : σ < 1)
    (hC : 1 ≤ C) :
    ∃ μ : ℝ, (∃ n : ℕ, μ = (1/2 : ℝ)^n) ∧ 0 < μ ∧ μ < 1/64 ∧
      3*μ^β < 1/2 ∧ C*μ^(q*(σ-γ)) ≤ 1 ∧ C*μ^(q*(1-γ)) ≤ 1 := by
  have hCp : 0 < C := by linarith
  let d := q*(σ-γ)
  have hd : 0 < d := mul_pos hq (sub_pos.mpr hg)
  let R := min (1/64 : ℝ) (min ((1/8 : ℝ)^(1/β)) ((1/C)^(1/d)))
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).eventually (gt_mem_nhds hR) |>.exists
  let μ := (1/2 : ℝ)^n
  have hμ : 0 < μ := by unfold μ; positivity
  have hlt : μ < R := hn
  obtain ⟨hsmall, hsmall'⟩ := lt_min_iff.mp hlt
  obtain ⟨hsize, hgain⟩ := lt_min_iff.mp hsmall'
  have hβ' := Real.rpow_lt_rpow hμ.le hsize hβ
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at hβ'
  have hd' := Real.rpow_lt_rpow hμ.le hgain hd
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one] at hd'
  have hgain' : C * μ^d ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hCp).mp hd').le
  refine ⟨μ,⟨n,rfl⟩,hμ,hsmall,by linarith,hgain',?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hμ (by linarith : μ ≤ 1)
      (show d ≤ q*(1-γ) from mul_le_mul_of_nonneg_left (sub_le_sub_right hσ.le γ) hq.le))
    hCp.le) hgain'

/-- The spatial smoothing length is then fixed, followed by a strictly
positive uniform tolerance. No restriction on the initial data enters. -/
theorem choose_smoothing (hμ : 0 < μ) (hμ' : μ < 1/64)
    (hq : 0 < q) (hβ : 0 < β) (hM : 0 ≤ M) :
    ∃ ε > (0 : ℝ), ε < 1/4 ∧ ε^β ≤ μ^(q+2+β) ∧
      ∃ e₀ > (0 : ℝ), ∀ e, 0 < e → e ≤ e₀ → e ≤ 1 ∧
        e ≤ μ^(q+3) ∧ e ≤ ε^5 ∧ e * (M+2) ≤ μ := by
  let ε := μ^((q+2+β)/β)
  have hp : 0 < ε := by unfold ε; positivity
  have hεμ : ε ≤ μ := by
    calc
      _ ≤ μ^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hμ (by linarith)
        ((le_div_iff₀ hβ).mpr (by linarith))
      _ = μ := Real.rpow_one _
  have hε : ε^β = μ^(q+2+β) := by
    rw [show ε = μ^((q+2+β)/β) from rfl, ← Real.rpow_mul hμ.le, div_mul_cancel₀ _ hβ.ne']
  let e₀ := min 1 (min (μ^(q+3)) (min (ε^5) (μ / (M+2))))
  refine ⟨ε,hp,by linarith,hε.le,e₀,by unfold e₀; positivity,?_⟩
  intro e _ he
  obtain ⟨h1,h2⟩ := le_min_iff.mp he
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  obtain ⟨h5,h6⟩ := le_min_iff.mp h4
  exact ⟨h1,h3,h5,(le_div_iff₀ (by positivity : 0 < M+2)).mp h6⟩

/-- The update for one relative scale with a prescribed positive upper
bound `e` even if the actual oscillation vanishes. -/
def nextSize (μ α γ e : ℝ) := e * μ^(γ-α)

lemma nextSize_pos (hμ : 0 < μ) (he : 0 < e) : 0 < nextSize μ α γ e := by
  unfold nextSize
  positivity

lemma nextSize_le (hμ : 0 < μ) (hμ' : μ ≤ 1) (hag : α ≤ γ) (he : 0 ≤ e) :
    nextSize μ α γ e ≤ e :=
  mul_le_of_le_one_right he (Real.rpow_le_one hμ.le hμ' (sub_nonneg.mpr hag))

/-- The geometric scaling factor `μ⁻²` and amplitude factor `(e μ⁻ᵅ)^q`
convert each power estimate to a bound by the next prescribed size. -/
lemma scale_cost {s X D : ℝ} (hμ : 0 < μ) (he : 0 ≤ e) (hD : 0 ≤ D)
    (hgain : C*μ^(q*(s-γ)) ≤ 1) (hX : X ≤ C*μ^(2+s*q)*D) :
    (e*μ^(-α))^q * (μ^2)⁻¹ * X ≤ (nextSize μ α γ e)^q * D := by
  have hcoeff : 0 ≤ (e*μ^(-α))^q * (μ^2)⁻¹ := by positivity
  calc
    _ ≤ (e*μ^(-α))^q * (μ^2)⁻¹ * (C*μ^(2+s*q)*D) :=
      mul_le_mul_of_nonneg_left hX hcoeff
    _ = (nextSize μ α γ e)^q * D * (C*μ^(q*(s-γ))) := by
      unfold nextSize
      rw [Real.mul_rpow he (by positivity), Real.mul_rpow he (by positivity),
        ← Real.rpow_mul hμ.le, ← Real.rpow_mul hμ.le, ← Real.rpow_two, ← Real.rpow_neg hμ.le]
      have hident : μ^(-α*q) * μ^(-(2:ℝ)) * μ^(2+s*q) =
          μ^((γ-α)*q)*μ^(q*(s-γ)) := by
        rw [← Real.rpow_add hμ, ← Real.rpow_add hμ, ← Real.rpow_add hμ]
        congr 1
        ring
      linear_combination (e^q*C*D) * hident
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (by
      unfold nextSize; positivity) _) hD) hgain

end Parameters



section Spatial

open Metric

variable {q μ R ℓ D K M σ : ℝ} {f : X → ℝ} {Y : X} {m : ℝ → ℝ}

/-- Radius family used for the localized comparison after smoothing. -/
def radii (μ : ℝ) : Set ℝ := {ℓ | (∃ j : ℕ, ℓ = 2^j * μ) ∧ ℓ ≤ 1}

lemma radii_ge (hμ : 0 < μ) (hℓ : ℓ ∈ radii μ) : μ ≤ ℓ := by
  obtain ⟨⟨j,rfl⟩,_⟩ := hℓ
  exact le_mul_of_one_le_left hμ.le (one_le_pow₀ (by norm_num))

lemma one_mem_radii (hdy : ∃ n : ℕ, μ = (1/2 : ℝ)^n) : (1:ℝ) ∈ radii μ := by
  obtain ⟨n,hn⟩ := hdy
  exact ⟨⟨n,by rw [hn, ← mul_pow]; norm_num⟩,le_rfl⟩

lemma thirtyTwo_mem_radii (hμ : μ ≤ 1/64) : 32*μ ∈ radii μ :=
  ⟨⟨5,by norm_num⟩,by linarith⟩

lemma enclosing_radius (hμ : 0 < μ) (hR : 1 ≤ R) (hsmall : 4*(μ*R) ≤ 1) :
    ∃ D ∈ radii μ, 2*(μ*R) ≤ D ∧ D ≤ 4*(μ*R) := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ 2*R by linarith) (show (1:ℝ) < 2 by norm_num)
  have hu : 2^(j+1)*μ ≤ 4*(μ*R) := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hj hμ.le]
  have hl : 2*(μ*R) ≤ 2^(j+1)*μ := by
    linarith only [mul_le_mul_of_nonneg_right hj'.le hμ.le]
  exact ⟨_,⟨⟨j+1,rfl⟩,hu.trans hsmall⟩,hl,hu⟩

/-- Unnormalized q-th oscillation about a reference constant on a ball. -/
def mass (q : ℝ) (f : X → ℝ) (Y : X) (R b : ℝ) : ℝ :=
  ∫ x in ball Y R, |f x-b|^q

/-- Explicit integrability condition used in every comparison of masses. -/
def localMoments (q : ℝ) (f : X → ℝ) : Prop :=
  ∀ Y : X, ∀ R b : ℝ, IntegrableOn (fun x => |f x-b|^q) (ball Y R)

lemma localMoments_of_bounded (hq : 0 < q) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ M) : localMoments q f := by
  intro Y R b
  refine Measure.integrableOn_of_bounded (M := (M+|b|)^q) measure_ball_ne_top
    (((continuous_abs.measurable.comp (hf.sub_const b)).pow_const q).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (by gcongr)) hq.le

lemma mass_nonneg (q : ℝ) (f : X → ℝ) (Y : X) (R b : ℝ) : 0 ≤ mass q f Y R b :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

lemma mass_mono {Z : X} {b : ℝ} (hf : localMoments q f) (h : ball Y R ⊆ ball Z D) :
    mass q f Y R b ≤ mass q f Z D b :=
  setIntegral_mono_set (hf Z D b)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) h.eventuallySubset

lemma volume_ball (Y : X) (hR : 0 ≤ R) : volume.real (ball Y R) = 4*R^2 := by
  rcases Y with ⟨x,y⟩
  rw [← ball_prod_same, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_ball hR, Real.volume_real_ball hR]
  ring

private lemma shift_pointwise (hq : 0 < q) (x b c : ℝ) :
    |x-b|^q ≤ 2^q*(|x-c|^q+|b-c|^q) := by
  have hm : |x-b| ≤ 2 * max |x-c| |b-c| := by
    have hu := abs_sub_le x c b
    rw [abs_sub_comm c b] at hu
    linarith [le_max_left |x-c| |b-c|, le_max_right |x-c| |b-c|]
  have hn : 0 ≤ max |x-c| |b-c| := (abs_nonneg _).trans (le_max_left _ _)
  calc
    _ ≤ (2 * max |x-c| |b-c|)^q := Real.rpow_le_rpow (abs_nonneg _) hm hq.le
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hn]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total |x-c| |b-c| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)

lemma mass_shift (hq : 0 < q) (hf : localMoments q f) (Y : X)
    (hR : 0 ≤ R) (b c : ℝ) :
    mass q f Y R b ≤ 2^q * (mass q f Y R c + 4*R^2*|b-c|^q) := by
  have hconst : IntegrableOn (fun _ => |b-c|^q) (ball Y R) :=
    integrableOn_const measure_ball_ne_top
  have hint := ((hf Y R c).add hconst).const_mul ((2:ℝ)^q)
  unfold mass
  have h := integral_mono (hf Y R b) hint
    (fun x => shift_pointwise hq (f x) b c)
  simp only [Pi.add_apply, integral_const_mul, integral_add (hf Y R c) hconst,
    setIntegral_const, smul_eq_mul, volume_ball _ hR] at h
  exact h

/-- The common comparison for adjacent centers is the last inequality
of the weighted minimizing-constant estimate. The enlargement is exactly
from radius `ℓ` to `2ℓ`. -/
def centerTest (q μ : ℝ) (f : X → ℝ) (m : ℝ → ℝ) : Prop :=
  ∀ ℓ ∈ radii μ, ∀ b, |m ℓ - b| ≤
    2*ℓ^(-2/q) * (mass q f 0 (2*ℓ) b)^(1/q)

def jumpCost (q K : ℝ) : ℝ := 2*(K*2^(q+2))^(1/q)

lemma jumpCost_nonneg (q : ℝ) (hK : 0 ≤ K) : 0 ≤ jumpCost q K := by
  unfold jumpCost
  positivity

lemma jump_bound (hq : 0 < q) (hK : 0 ≤ K) (hμ : 0 < μ)
    (hcmp : centerTest q μ f m)
    (hm : ∀ D ∈ radii μ, mass q f 0 D (m D) ≤ K*D^(q+2))
    (hℓ : ℓ ∈ radii μ) (h2ℓ : 2*ℓ ∈ radii μ) :
    |m ℓ - m (2*ℓ)| ≤ jumpCost q K * ℓ := by
  have hp := hμ.trans_le (radii_ge hμ hℓ)
  calc
    _ ≤ 2*ℓ^(-2/q)*(mass q f 0 (2*ℓ) (m (2*ℓ)))^(1/q) :=
      hcmp ℓ hℓ _
    _ ≤ 2*ℓ^(-2/q)*(K*(2*ℓ)^(q+2))^(1/q) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mass_nonneg ..) (hm _ h2ℓ) (by positivity)) (by positivity)
    _ = jumpCost q K * ℓ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, ← mul_assoc K,
        Real.mul_rpow (by positivity : 0 ≤ K*2^(q+2)) (by positivity), ← Real.rpow_mul hp.le]
      have hident : ℓ^(-2/q) * ℓ^((q+2)*(1/q)) = ℓ := by
        rw [← Real.rpow_add hp, show -2/q + (q+2)*(1/q) = 1 by field_simp; ring,
          Real.rpow_one]
      unfold jumpCost
      linear_combination 2*(K*2^(q+2))^(1/q)*hident

/-- Telescoping incurs a factor at the largest tested scale alone. -/
theorem centers_bound (hq : 0 < q) (hK : 0 ≤ K) (hμ : 0 < μ)
    (hcmp : centerTest q μ f m)
    (hm : ∀ D ∈ radii μ, mass q f 0 D (m D) ≤ K*D^(q+2))
    (hD : D ∈ radii μ) : |m μ - m D| ≤ jumpCost q K * D := by
  obtain ⟨⟨j,rfl⟩,hD⟩ := hD
  induction j with
  | zero =>
    rw [pow_zero,one_mul,sub_self,abs_zero]
    exact mul_nonneg (jumpCost_nonneg _ hK) hμ.le
  | succ j ih =>
    let ℓ := (2:ℝ)^j * μ
    have hl : 0 < ℓ := by unfold ℓ; positivity
    have hdouble : (2:ℝ)^(j+1)*μ = 2*ℓ := by
      unfold ℓ
      rw [pow_succ]
      ring
    rw [hdouble] at hD ⊢
    have hℓ : ℓ ≤ 1 := by linarith
    have hpart : ℓ ∈ radii μ := ⟨⟨j,rfl⟩,hℓ⟩
    have hfull : 2*ℓ ∈ radii μ := ⟨⟨j+1,hdouble.symm⟩,hD⟩
    have hhalf : |m μ - m ℓ| ≤ jumpCost q K * ℓ := ih hℓ
    have hjump := jump_bound hq hK hμ hcmp hm hpart hfull
    linarith only [abs_sub_le (m μ) (m ℓ) (m (2*ℓ)),hhalf,hjump]



def meanCost (q σ K : ℝ) : ℝ := jumpCost q K + 2*(2^(2+σ*q) : ℝ)^(1/q)

lemma meanCost_nonneg (q σ : ℝ) (hK : 0 ≤ K) : 0 ≤ meanCost q σ K :=
  add_nonneg (jumpCost_nonneg _ hK) (by positivity)

theorem base_center_bound (hq : 0 < q) (hK : 0 ≤ K) (hμ : 0 < μ)
    (hdy : ∃ n : ℕ, μ = (1/2:ℝ)^n)
    (hcmp : centerTest q μ f m)
    (hm : ∀ D ∈ radii μ, mass q f 0 D (m D) ≤ K*D^(q+2))
    (hX : ∀ R : ℝ, 1 ≤ R → mass q f 0 R 0 ≤ R^(2+σ*q)) :
    |m μ| ≤ meanCost q σ K := by
  have h1 := one_mem_radii hdy
  have ha := centers_bound hq hK hμ hcmp hm h1
  have hb := hcmp 1 h1 0
  rw [mul_one] at ha
  rw [sub_zero,Real.one_rpow,mul_one] at hb
  have hc := Real.rpow_le_rpow (mass_nonneg ..) (hX 2 (by norm_num))
    (show 0 ≤ 1/q by positivity)
  have hd := abs_sub_le (m μ) (m 1) 0
  rw [sub_zero,sub_zero] at hd
  unfold meanCost
  linarith only [ha,hb,hc,hd]

lemma displaced_subset (hY : ‖Y‖ ≤ μ) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hD : 2*(μ*R) ≤ D) : ball Y (μ*R) ⊆ ball (0 : X) D := by
  intro x hx
  apply mem_ball.mpr
  have hdist := dist_triangle x Y 0
  rw [dist_zero_right Y] at hdist
  linarith only [hdist,hY,hD,mem_ball.mp hx,mul_le_mul_of_nonneg_left hR hμ.le]

def innerCost (q K : ℝ) : ℝ := 2^q * (K+4*(jumpCost q K)^q) * 4^(q+2)
def outerCost (q σ K : ℝ) : ℝ := 2^q * (1+4*(meanCost q σ K)^q) * 4^(2+σ*q)
def scalarCost (q σ K : ℝ) : ℝ := max (innerCost q K) (outerCost q σ K)

private lemma inner_bound (hq : 0 < q) (hK : 0 ≤ K) (hσ : σ ≤ 1) (hμ : 0 < μ)
    (hf : localMoments q f) (hY : ‖Y‖ ≤ μ) (hR : 1 ≤ R)
    (hcmp : centerTest q μ f m)
    (hm : ∀ D ∈ radii μ, mass q f 0 D (m D) ≤ K*D^(q+2))
    (hsmall : 4*(μ*R) ≤ 1) :
    mass q f Y (μ*R) (m μ) ≤ innerCost q K * (μ*R)^(2+σ*q) := by
  have hRp : 0 < R := by linarith
  obtain ⟨D,hD,hD₁,hD₂⟩ := enclosing_radius hμ hR hsmall
  have hDp := hμ.trans_le (radii_ge hμ hD)
  have hJ := jumpCost_nonneg q hK
  have hshift := centers_bound hq hK hμ hcmp hm hD
  have he : D^(q+2) ≤ 4^(q+2)*(μ*R)^(2+σ*q) := by
    calc
      _ ≤ (4*(μ*R))^(q+2) := Real.rpow_le_rpow hDp.le hD₂ (by positivity)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith)
            (by linarith [mul_le_mul_of_nonneg_right hσ hq.le])) (by positivity)
  calc
    _ ≤ mass q f 0 D (m μ) := mass_mono hf (displaced_subset hY hμ hR hD₁)
    _ ≤ 2^q*(mass q f 0 D (m D) + 4*D^2 * |m μ-m D|^q) :=
      mass_shift hq hf _ hDp.le _ _
    _ ≤ 2^q*(K*D^(q+2) + 4*D^2 * (jumpCost q K*D)^q) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (hm D hD)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hshift hq.le)
          (by positivity))) (by positivity)
    _ = 2^q * (K+4*(jumpCost q K)^q) * D^(q+2) := by
      rw [Real.mul_rpow hJ hDp.le, Real.rpow_add hDp, Real.rpow_two]
      ring
    _ ≤ _ := by
      unfold innerCost
      rw [mul_assoc _ (4^(q+2)) _]
      exact mul_le_mul_of_nonneg_left he (by positivity)

private lemma outer_bound (hq : 0 < q) (hσ : 0 ≤ σ) (hμ : 0 < μ)
    (hf : localMoments q f) (hY : ‖Y‖ ≤ μ) (hR : 1 ≤ R)
    (hcenter : |m μ| ≤ meanCost q σ K)
    (hX : ∀ R : ℝ, 1 ≤ R → mass q f 0 R 0 ≤ R^(2+σ*q))
    (hlarge : 1 ≤ 4*(μ*R)) :
    mass q f Y (μ*R) (m μ) ≤ outerCost q σ K * (μ*R)^(2+σ*q) := by
  let D := 4*(μ*R)
  have hp : 0 < D := lt_of_lt_of_le zero_lt_one hlarge
  have harea : D^2 ≤ D^(2+σ*q) := by
    rw [← Real.rpow_two D]
    exact Real.rpow_le_rpow_of_exponent_le hlarge (le_add_of_nonneg_right (by positivity))
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hcenter hq.le
  have hRp : 0 < R := by linarith
  calc
    _ ≤ mass q f 0 D (m μ) :=
      mass_mono hf (displaced_subset hY hμ hR (by unfold D; linarith))
    _ ≤ 2^q*(mass q f 0 D 0 + 4*D^2 * |m μ-0|^q) := mass_shift hq hf _ hp.le _ _
    _ ≤ 2^q*(D^(2+σ*q) + 4*D^(2+σ*q) * (meanCost q σ K)^q) := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (add_le_add (hX D hlarge)
        (mul_le_mul (mul_le_mul_of_nonneg_left harea (by norm_num)) hpow
          (by positivity) (by positivity))) (by positivity)
    _ = _ := by
      unfold outerCost D
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
      ring

/-- Every translated ball is controlled at its own physical radius.
The center `m μ` is independent of the ball tested in the child. -/
theorem spatial_bound (hq : 0 < q) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hμ : 0 < μ) (hdy : ∃ n : ℕ, μ = (1/2:ℝ)^n)
    (hf : localMoments q f) (hY : ‖Y‖ ≤ μ)
    (hcmp : centerTest q μ f m)
    (hm : ∀ D ∈ radii μ, mass q f 0 D (m D) ≤ K*D^(q+2))
    (hX : ∀ R : ℝ, 1 ≤ R → mass q f 0 R 0 ≤ R^(2+σ*q))
    (hR : 1 ≤ R) :
    mass q f Y (μ*R) (m μ) ≤ scalarCost q σ K * (μ*R)^(2+σ*q) := by
  have hRp : 0 < R := by linarith
  rcases le_total (4*(μ*R)) 1 with h | h
  · exact (inner_bound hq hK hσ' hμ hf hY hR hcmp hm h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (outer_bound hq hσ hμ hf hY hR
      (base_center_bound hq hK hμ hdy hcmp hm hX) hX h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))



/-- At radius `ℓ` the cutoff equals one on the inner ball and is supported
in the closed doubled ball. We restrict the integral to the doubled ball. -/
def cutoffData (χ : ℝ → X → ℝ) (ℓ : ℝ) : Prop :=
  Measurable (χ ℓ) ∧ IntegrableOn (χ ℓ) (ball 0 (2*ℓ)) ∧
  (∀ᵐ x ∂volume.restrict (ball 0 (2*ℓ)), 0 ≤ χ ℓ x) ∧
  (∀ x ∈ ball 0 ℓ, χ ℓ x = 1) ∧
  (∀ᵐ x ∂volume.restrict (ball 0 (2*ℓ)), χ ℓ x ≤ 1)

def center (q : ℝ) (χ : ℝ → X → ℝ) (f : X → ℝ) (ℓ : ℝ) : ℝ :=
  shiftMin (volume.restrict (ball 0 (2*ℓ))) q (χ ℓ) f

def entropy (q : ℝ) (χ : ℝ → X → ℝ) (f : X → ℝ) (ℓ : ℝ) : ℝ :=
  shiftEnergy (volume.restrict (ball 0 (2*ℓ))) q (χ ℓ) f (center q χ f ℓ)

variable {χ : ℝ → X → ℝ}

lemma mass_le_entropy (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : cutoffData χ ℓ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ M) :
    mass q f 0 ℓ (center q χ f ℓ) ≤ entropy q χ f ℓ := by
  obtain ⟨_,hi,h₀,h₁,_⟩ := hχ
  let b := center q χ f ℓ
  have hint := integrable_shiftEnergy hq hi hf (ae_restrict_of_ae hb) b
  have hsub : ball (0:X) ℓ ⊆ ball 0 (2*ℓ) := ball_subset_ball (by linarith)
  have hn : 0 ≤ᵐ[volume.restrict (ball (0:X) (2*ℓ))]
      (fun x => χ ℓ x * |f x-b|^q) := by
    filter_upwards [h₀] with x hx
    exact mul_nonneg hx (Real.rpow_nonneg (abs_nonneg _) _)
  refine le_trans ?_ (setIntegral_mono_set hint hn hsub.eventuallySubset)
  exact le_of_eq (setIntegral_congr_fun measurableSet_ball fun x hx => by rw [h₁ x hx,one_mul])

theorem centerTest_of_cutoff (hq : 2 ≤ q) (hμ : 0 < μ)
    (hχ : ∀ ℓ ∈ radii μ, cutoffData χ ℓ)
    (hf : Measurable f) (hM : 0 ≤ M) (hb : ∀ᵐ x ∂volume, |f x| ≤ M) :
    centerTest q μ f (center q χ f) := by
  intro ℓ hℓ
  obtain ⟨_,hi,h₀,h₁,h₂⟩ := hχ ℓ hℓ
  exact (shiftMin_ball hq (hμ.trans_le (radii_ge hμ hℓ)) hi h₀ h₁ h₂ hf hM
    (ae_restrict_of_ae hb)).2.2.2

theorem spatial_entropy (hq : 2 ≤ q) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hμ : 0 < μ) (hdy : ∃ n : ℕ, μ = (1/2:ℝ)^n)
    (hχ : ∀ ℓ ∈ radii μ, cutoffData χ ℓ)
    (hf : Measurable f) (hM : 0 ≤ M) (hb : ∀ᵐ x ∂volume, |f x| ≤ M)
    (hY : ‖Y‖ ≤ μ)
    (hA : ∀ ℓ ∈ radii μ, entropy q χ f ℓ ≤ K*ℓ^(q+2))
    (hX : ∀ R : ℝ, 1 ≤ R → mass q f 0 R 0 ≤ R^(2+σ*q))
    (hR : 1 ≤ R) :
    mass q f Y (μ*R) (center q χ f μ) ≤ scalarCost q σ K * (μ*R)^(2+σ*q) := by
  have hqp : 0 < q := by linarith
  refine spatial_bound hqp hK hσ hσ' hμ hdy (localMoments_of_bounded hqp hf hb)
    hY (centerTest_of_cutoff hq hμ hχ hf hM hb) ?_ hX hR
  exact fun D hD => (mass_le_entropy hq (hμ.trans_le (radii_ge hμ hD)) (hχ D hD) hf hb).trans
    (hA D hD)

end Spatial

section Affine

open Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [FiniteDimensional ℝ V]
    {μ R : ℝ} {F : V → ℝ} {Y : V}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
private lemma affine_indicator (F : V → ℝ) (Y : V) (R : ℝ) (hμ : 0 < μ) :
    (ball (0:V) R).indicator (fun x => F (Y + μ • x)) =
      (fun x => (ball Y (μ*R)).indicator F (Y + μ • x)) := by
  funext x
  have hmem : Y + μ • x ∈ ball Y (μ*R) ↔ x ∈ ball (0:V) R := by
    rw [mem_ball,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hμ.le,dist_zero_right,mul_lt_mul_iff_right₀ hμ]
  by_cases hx : x ∈ ball (0:V) R
  · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (hmem.not.mpr hx)]

variable (ν : Measure V) [Measure.IsAddHaarMeasure ν]

lemma affine_ball (F : V → ℝ) (Y : V) (R : ℝ) (hμ : 0 < μ) :
    (∫ x in ball (0:V) R, F (Y + μ • x) ∂ν) =
      (μ ^ Module.finrank ℝ V)⁻¹ * ∫ x in ball Y (μ*R), F x ∂ν := by
  let g := (ball Y (μ*R)).indicator F
  rw [← integral_indicator measurableSet_ball, affine_indicator F Y R hμ,
    Measure.integral_comp_smul_of_nonneg ν (fun x => g (Y+x)) μ (hR := hμ.le),
    smul_eq_mul, integral_add_left_eq_self, integral_indicator measurableSet_ball]

lemma affine_ball_integrable (hμ : 0 < μ)
    (hi : IntegrableOn F (ball Y (μ*R)) ν) :
    IntegrableOn (fun x => F (Y + μ • x)) (ball (0:V) R) ν := by
  rw [← integrable_indicator_iff measurableSet_ball, affine_indicator F Y R hμ]
  exact ((hi.integrable_indicator measurableSet_ball).comp_add_left Y).comp_smul hμ.ne'

end Affine

section Rescale

open Metric

variable {μ A R β q b : ℝ} {Y : X} {f : X → ℝ}

/-- One translated and rescaled scalar section. -/
def sectionAt (μ A : ℝ) (Y : X) (b : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  A * (f (Y + μ • x) - b)

/-- Real pair integral in the product metric, with Euclidean jump kernel. -/
def pair (β q : ℝ) (f : X → ℝ) (Y : X) (R : ℝ) : ℝ :=
  ∫ z in ball (Y,Y) R, Function.uncurry (powerJump β q f) z

def finitePair (β q : ℝ) (f : X → ℝ) (Y : X) (R : ℝ) : Prop :=
  IntegrableOn (Function.uncurry (powerJump β q f)) (ball (Y,Y) R)

lemma pair_nonneg (β q : ℝ) (f : X → ℝ) (Y : X) (R : ℝ) : 0 ≤ pair β q f Y R :=
  integral_nonneg fun z => powerJump_nonneg β q f z.1 z.2

lemma pair_eq_iterated (hi : finitePair β q f Y R) :
    pair β q f Y R = ∫ x in ball Y R, ∫ y in ball Y R, powerJump β q f x y := by
  unfold finitePair IntegrableOn at hi
  unfold pair
  rw [← ball_prod_same, Measure.volume_eq_prod X X, ← Measure.prod_restrict] at hi ⊢
  exact integral_prod _ hi

lemma finitePair.mono {Z : X} {D : ℝ} (hi : finitePair β q f Z D)
    (hs : ball Y R ⊆ ball Z D) : finitePair β q f Y R := by
  apply IntegrableOn.mono_set hi
  rw [← ball_prod_same Y Y R, ← ball_prod_same Z Z D]
  exact Set.prod_mono hs hs

lemma pair_mono {Z : X} {D : ℝ} (hi : finitePair β q f Z D)
    (hs : ball Y R ⊆ ball Z D) : pair β q f Y R ≤ pair β q f Z D := by
  apply setIntegral_mono_set hi
    (Eventually.of_forall fun z => powerJump_nonneg β q f z.1 z.2)
  have h : ball (Y,Y) R ⊆ ball (Z,Z) D := by
    rw [← ball_prod_same Y Y R, ← ball_prod_same Z Z D]
    exact Set.prod_mono hs hs
  exact h.eventuallySubset

lemma mass_rescale (hμ : 0 < μ) (hA : 0 ≤ A) (f : X → ℝ) (q R b : ℝ) (Y : X) :
    mass q (sectionAt μ A Y b f) 0 R 0 =
      A^q * (μ^2)⁻¹ * mass q f Y (μ*R) b := by
  have hd : Module.finrank ℝ X = 2 := by simp [X, Module.finrank_prod]
  unfold mass
  simp only [sectionAt, sub_zero, abs_mul, abs_of_nonneg hA,
    Real.mul_rpow hA (abs_nonneg _)]
  rw [integral_const_mul, affine_ball volume (fun x => |f x-b|^q) Y R hμ, hd, mul_assoc]

private lemma jump_rescale (hμ : 0 < μ) (hA : 0 ≤ A)
    (f : X → ℝ) (β q b : ℝ) (Y : X) :
    Function.uncurry (powerJump β q (sectionAt μ A Y b f)) =
      (fun z : X × X => (A^q*μ^(2+β)) *
        Function.uncurry (powerJump β q f) ((Y,Y) + μ • z)) := by
  funext z
  rcases z with ⟨x,y⟩
  change powerJump β q (sectionAt μ A Y b f) x y =
    (A^q*μ^(2+β)) * powerJump β q f (Y + μ • x) (Y + μ • y)
  unfold powerJump sectionAt
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hA,
    Real.mul_rpow hA (abs_nonneg _), add_sub_add_left_eq_sub, ← smul_sub, len_smul,
    abs_of_nonneg hμ.le, Real.mul_rpow hμ.le (len_nonneg _), Real.rpow_neg hμ.le]
  have hp : 0 < μ^(2+β) := by positivity
  field_simp

local instance pairHaar : Measure.IsAddHaarMeasure (volume : Measure (X × X)) := by
  rw [Measure.volume_eq_prod X X]
  infer_instance

lemma finitePair_rescale (hμ : 0 < μ) (hA : 0 ≤ A)
    (hi : finitePair β q f Y (μ*R)) (b : ℝ) :
    finitePair β q (sectionAt μ A Y b f) 0 R := by
  unfold finitePair
  rw [jump_rescale hμ hA]
  exact (affine_ball_integrable volume hμ hi).const_mul _

lemma pair_rescale (hμ : 0 < μ) (hA : 0 ≤ A) (f : X → ℝ)
    (β q R b : ℝ) (Y : X) :
    pair β q (sectionAt μ A Y b f) 0 R =
      A^q * (μ^2)⁻¹ * μ^β * pair β q f Y (μ*R) := by
  have hd : Module.finrank ℝ (X × X) = 4 := by simp [X, Module.finrank_prod]
  unfold pair
  rw [jump_rescale hμ hA, integral_const_mul,
    show ((0:X),(0:X)) = (0:X × X) from rfl, affine_ball volume (Function.uncurry (powerJump β q f)) (Y,Y) R hμ, hd,
    Real.rpow_add hμ,Real.rpow_two]
  field_simp



lemma measurable_pair {f : Scalar} {Y : ℝ → X} (hf : Measurable (Function.uncurry f))
    (hY : Measurable Y) (β q R : ℝ) :
    Measurable (fun t => pair β q (f t) (Y t) R) := by
  let S := {z : ℝ × X × X | z.2 ∈ ball (Y z.1, Y z.1) R}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_snd.dist ((hY.comp measurable_fst).prodMk (hY.comp measurable_fst)))
    measurable_const
  let F (z : ℝ × X × X) := powerJump β q (f z.1) z.2.1 z.2.2
  have hF : Measurable F :=
    ((continuous_abs.measurable.comp
      ((hf.comp (measurable_fst.prodMk measurable_snd.snd)).sub
        (hf.comp (measurable_fst.prodMk measurable_snd.fst)))).pow_const q).mul
      ((measurable_len.comp (measurable_snd.fst.sub measurable_snd.snd)).pow_const (-(2+β)))
  have hI : Measurable (fun t => ∫ z : X × X, S.indicator F (t,z)) :=
    (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  convert hI using 1
  funext t
  rw [pair, ← integral_indicator measurableSet_ball]
  rfl

/-- Child field centered separately at each parent time. -/
def pull (β μ A : ℝ) (Y : ℝ → X) (m : ℝ → ℝ) (f : Scalar) : Scalar :=
  fun s => sectionAt μ A (Y (μ^β*s)) (m (μ^β*s)) (f (μ^β*s))

lemma measurable_pull {f : Scalar} {Y : ℝ → X} {m : ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hY : Measurable Y)
    (hm : Measurable m) (β μ A : ℝ) :
    Measurable (Function.uncurry (pull β μ A Y m f)) := by
  have hs : Measurable (fun z : ℝ × X => μ^β*z.1) := measurable_const.mul measurable_fst
  have hx : Measurable (fun z : ℝ × X => μ • z.2) := (measurable_const_smul μ).comp measurable_snd
  exact measurable_const.mul
    ((hf.comp (hs.prodMk ((hY.comp hs).add hx))).sub
      (hm.comp hs))

lemma ae_dilate {w a : ℝ} {P : ℝ → Prop} (hw : 0 < w)
    (hP : ∀ᵐ t ∂volume.restrict (Icc (w*a) (w*b)), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), P (w*t) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hw.ne').ae
    (ae_imp_of_ae_restrict hP)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hs] with t ht
  intro h
  exact ht ⟨mul_le_mul_of_nonneg_left h.1 hw.le, mul_le_mul_of_nonneg_left h.2 hw.le⟩

lemma cum_dilate {w a : ℝ} (hw : 0 < w) (hab : a ≤ b) (F : ℝ → ℝ) :
    cum (fun t => F (w*t)) a b = w⁻¹ * cum F (w*a) (w*b) := by
  have h' := mul_le_mul_of_nonneg_left hab hw.le
  simp only [cum, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le h', intervalIntegral.integral_comp_mul_left F hw.ne',
    smul_eq_mul]

lemma integrable_dilate {w a : ℝ} {F : ℝ → ℝ} (hw : 0 < w) (hab : a ≤ b)
    (hi : IntegrableOn F (Icc (w*a) (w*b))) :
    IntegrableOn (fun t => F (w*t)) (Icc a b) := by
  have h' := mul_le_mul_of_nonneg_left hab hw.le
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le h').2 hi
  have hcomp := hint.comp_mul_left (c := w)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
  simpa only [mul_div_cancel_left₀ _ hw.ne'] using hcomp

/-- Full geometric change of variables for the pair integral. The factor
`μ^β` in the spatial calculation cancels with the time Jacobian. -/
lemma cum_pair_pull {a : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (hab : a ≤ b)
    (f : Scalar) (Y : ℝ → X) (m : ℝ → ℝ) (β q R : ℝ) :
    cum (fun s => pair β q (pull β μ A Y m f s) 0 R) a b =
      A^q * (μ^2)⁻¹ * cum (fun t => pair β q (f t) (Y t) (μ*R)) (μ^β*a) (μ^β*b) := by
  let G (t : ℝ) := pair β q (f t) (Y t) (μ*R)
  have hw : 0 < μ^β := by positivity
  have heq : (fun s => pair β q (pull β μ A Y m f s) 0 R) =
      (fun s => A^q * (μ^2)⁻¹ * μ^β * G (μ^β*s)) := by
    funext s
    exact pair_rescale hμ hA _ _ _ _ _ _
  rw [heq]
  change (∫ x in Icc a b, A^q * (μ^2)⁻¹ * μ^β * G (μ^β*x)) =
    A^q * (μ^2)⁻¹ * cum G (μ^β*a) (μ^β*b)
  rw [integral_const_mul]
  change A^q * (μ^2)⁻¹ * μ^β * cum (fun t => G (μ^β*t)) a b = _
  rw [cum_dilate hw hab]
  field_simp

lemma integrable_pair_pull {a : ℝ} {f : Scalar} {Y : ℝ → X} (m : ℝ → ℝ)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hab : a ≤ b)
    (hi : IntegrableOn (fun t => pair β q (f t) (Y t) (μ*R)) (Icc (μ^β*a) (μ^β*b))) :
    IntegrableOn (fun s => pair β q (pull β μ A Y m f s) 0 R) (Icc a b) := by
  simp only [pull, pair_rescale hμ hA]
  exact (integrable_dilate (by positivity) hab hi).const_mul _

end Rescale



section Chart

open Metric

variable {a b b₀ β q σ e μ M R C c γ α A : ℝ} {f : Scalar} {Y : ℝ → X}

/-- Direct chart size for a centered field. A fixed positive upper bound
can be used also when the actual chart size is zero. The first two
conditions ensure the oscillation integrals exist, and the last three
conditions include explicit spatial and temporal pair integrability. -/
def chartSize (β q σ e b : ℝ) (f : Scalar) : Prop :=
  Measurable (Function.uncurry f) ∧
  (∃ M ≥ (0:ℝ), ∀ᵐ t ∂volume.restrict (Icc (-1) b),
    ∀ᵐ x ∂volume, |f t x| ≤ M) ∧
  (∀ᵐ t ∂volume.restrict (Icc (-1) b), finitePair β q (f t) 0 16 ∧
    ∀ R : ℝ, 1 ≤ R → mass q (f t) 0 R 0 ≤ e^q * R^(2+σ*q)) ∧
  IntegrableOn (fun t => pair β q (f t) 0 16) (Icc (-1) b) ∧
  cum (fun t => pair β q (f t) 0 16) (-1) b ≤ e^q

lemma chartSize.localMoments_ae (hf : chartSize β q σ e b f) (hq : 0 < q) :
    ∀ᵐ t ∂volume.restrict (Icc (-1) b), localMoments q (f t) := by
  obtain ⟨M,_,hM⟩ := hf.2.1
  filter_upwards [hM] with t ht
  exact localMoments_of_bounded hq hf.1.of_uncurry_left ht

lemma chartSize.integrable_pair (hf : chartSize β q σ e b₀ f)
    (hsub : Icc a b ⊆ Icc (-1) b₀) (hY : Measurable Y)
    (hR : ∀ t ∈ Icc a b, ball (Y t) R ⊆ ball 0 16) :
    IntegrableOn (fun t => pair β q (f t) (Y t) R) (Icc a b) := by
  refine Integrable.mono' (hf.2.2.2.1.mono_set hsub)
    (measurable_pair hf.1 hY β q R).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.1,
    ae_restrict_mem measurableSet_Icc] with t ht ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (pair_nonneg ..)]
  exact pair_mono ht.1 (hR t ht')

lemma chartSize.pair_at_origin (hf : chartSize β q σ e b₀ f)
    (hsub : Icc a b ⊆ Icc (-1) b₀) (hR : R ≤ 16) :
    IntegrableOn (fun t => pair β q (f t) 0 R) (Icc a b) :=
  hf.integrable_pair (Y := fun _ => 0) hsub measurable_const
    (fun _ _ => ball_subset_ball hR)

lemma affine_ae {P : X → Prop} (Y : X) (hμ : 0 < μ) (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (Y + μ • x) := by
  have ha := (measurePreserving_add_left (volume : Measure X) Y).quasiMeasurePreserving.ae h
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure X) hμ.ne').ae ha

lemma pull_bounded {m : ℝ → ℝ} (hμ : 0 < μ) (hA : 0 ≤ A)
    (hm : ∀ t, |m t| ≤ M)
    (hf : ∀ᵐ t ∂volume.restrict (Icc (μ^β*a) (μ^β*b)), ∀ᵐ x ∂volume, |f t x| ≤ M) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ x ∂volume,
      |pull β μ A Y m f t x| ≤ A*(2*M) := by
  filter_upwards [ae_dilate (by positivity) hf] with t ht
  filter_upwards [affine_ae (Y (μ^β*t)) hμ ht] with x hx
  unfold pull sectionAt
  rw [abs_mul,abs_of_nonneg hA]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (by linarith only [hx, hm (μ^β*t)])) hA

/-- The spatial and pair costs at a fixed radius depend only on the
constants of the raw comparison, not on the chosen ratio. -/
def pairCost (q C c : ℝ) : ℝ := 16*C^2*32^(q+2)/c
def stepCost (q σ C c : ℝ) : ℝ :=
  max 1 (max (scalarCost q σ (16*C^2)) (pairCost q C c))

lemma stepCost_ge_one (q σ C c : ℝ) : 1 ≤ stepCost q σ C c := le_max_left _ _

lemma stepCost_ge_scalar (q σ C c : ℝ) :
    scalarCost q σ (16*C^2) ≤ stepCost q σ C c :=
  le_max_of_le_right (le_max_left _ _)

lemma stepCost_ge_pair (q σ C c : ℝ) :
    pairCost q C c ≤ stepCost q σ C c :=
  le_max_of_le_right (le_max_right _ _)

lemma moving_pair_bound (hf : chartSize β q σ 1 b₀ f)
    (hsub : Icc a b ⊆ Icc (-1) b₀)
    (hμ : 0 < μ) (hμ' : μ < 1/64) (hc : 0 < c)
    (hY : Measurable Y) (hpath : ∀ t ∈ Icc a b, ‖Y t‖ ≤ μ)
    (hpair : c*cum (fun t => pair β q (f t) 0 (32*μ)) a b ≤ 16*C^2*(32*μ)^(q+2)) :
    IntegrableOn (fun t => pair β q (f t) (Y t) (μ*16)) (Icc a b) ∧
    cum (fun t => pair β q (f t) (Y t) (μ*16)) a b ≤ pairCost q C c * μ^(q+2) := by
  have hinc (t : ℝ) (ht : t ∈ Icc a b) :
      ball (Y t) (μ*16) ⊆ ball (0:X) (32*μ) :=
    displaced_subset (hpath t ht) hμ (by norm_num) (by linarith)
  have hR : 32*μ ≤ 16 := by linarith
  have hi := hf.integrable_pair hsub hY
    (fun t ht => (hinc t ht).trans (ball_subset_ball hR))
  refine ⟨hi,?_⟩
  have hmajor : cum (fun t => pair β q (f t) (Y t) (μ*16)) a b ≤
      cum (fun t => pair β q (f t) 0 (32*μ)) a b := by
    apply setIntegral_mono_ae_restrict hi (hf.pair_at_origin hsub hR)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.1,
      ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact pair_mono (ht.1.mono (ball_subset_ball hR)) (hinc t ht')
  refine hmajor.trans ?_
  rw [pairCost,div_mul_eq_mul_div,le_div_iff₀ hc]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) hμ.le] at hpair
  linarith only [hpair]

/-- Conversion of the full family of localized entropy bounds to an
actual child chart. Integrability, a measurable reference, and both
components of the size are obtained together. -/
theorem improve_from_entropy {χ : ℝ → X → ℝ}
    (hf : chartSize β q σ 1 b₀ f) (hq : 2 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hc : 0 < c) (he : 0 < e)
    (hμ : 0 < μ) (hμ' : μ < 1/64) (hdy : ∃ n : ℕ, μ = (1/2:ℝ)^n)
    (hgain : stepCost q σ C c * μ^(q*(σ-γ)) ≤ 1)
    (hgain' : stepCost q σ C c * μ^(q*(1-γ)) ≤ 1)
    (hb : 0 ≤ b) (hsub : Icc (-(μ^β)) (μ^β*b) ⊆ Icc (-1) b₀)
    (hY : Measurable Y) (hpath : ∀ t ∈ Icc (-(μ^β)) (μ^β*b), ‖Y t‖ ≤ μ)
    (hχ : ∀ ℓ ∈ radii μ, cutoffData χ ℓ)
    (hA : ∀ᵐ t ∂volume.restrict (Icc (-(μ^β)) (μ^β*b)),
      ∀ ℓ ∈ radii μ, entropy q χ (f t) ℓ ≤ 16*C^2*ℓ^(q+2))
    (hpair : c*cum (fun t => pair β q (f t) 0 (32*μ)) (-(μ^β)) (μ^β*b) ≤
      16*C^2*(32*μ)^(q+2)) :
    ∃ m : ℝ → ℝ, Measurable m ∧
      chartSize β q σ (nextSize μ α γ e) b (pull β μ (e*μ^(-α)) Y m f) := by
  obtain ⟨M,hM,hM'⟩ := hf.2.1
  have hw : 0 < μ^β := by positivity
  have hAmp : 0 ≤ e*μ^(-α) := by positivity
  have hχμ := hχ μ ⟨⟨0,by simp⟩,by linarith⟩
  have hmass := (sq_pos_of_pos hμ).trans_le
    (shiftCutoff_mass hμ hχμ.2.1 hχμ.2.2.1 hχμ.2.2.2.1)
  obtain ⟨m,hm,hmb,hmc⟩ := exists_measurable_shiftMin hq hχμ.1 hχμ.2.1 hχμ.2.2.1
    hmass hf.1 hM
  obtain ⟨hi,hcost⟩ := moving_pair_bound hf hsub hμ hμ' hc hY hpath hpair
  have hmap : Icc (μ^β*(-1)) (μ^β*b) ⊆ Icc (-1) b₀ := by simpa only [mul_neg_one] using hsub
  have hab : -1 ≤ b := by linarith
  refine ⟨m,hm,measurable_pull hf.1 hY hm _ _ _,⟨_,mul_nonneg hAmp
    (show 0 ≤ 2*M by positivity),pull_bounded hμ hAmp hmb
      (ae_restrict_of_ae_restrict_of_subset hmap hM')⟩,?_,?_,?_⟩
  · have hall : ∀ᵐ t ∂volume.restrict (Icc (μ^β*(-1)) (μ^β*b)),
        finitePair β q (f t) (Y t) (μ*16) ∧ ∀ R : ℝ, 1 ≤ R →
          mass q (sectionAt μ (e*μ^(-α)) (Y t) (m t) (f t)) 0 R 0 ≤
            (nextSize μ α γ e)^q * R^(2+σ*q) := by
      rw [mul_neg_one]
      filter_upwards [hA,ae_restrict_of_ae_restrict_of_subset hsub hM',
        ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.1,
        ae_restrict_mem measurableSet_Icc] with t ht hmt hxt ht'
      have hinc : ball (Y t) (μ*16) ⊆ ball (0:X) 16 :=
        displaced_subset (hpath t ht') hμ (by norm_num) (by linarith)
      refine ⟨hxt.1.mono hinc,?_⟩
      intro R hR
      have hRp : 0 < R := by linarith
      have hcenter : m t = center q χ (f t) μ := hmc t (ae_restrict_of_ae hmt)
      have hX : ∀ R : ℝ, 1 ≤ R → mass q (f t) 0 R 0 ≤ R^(2+σ*q) := by
        simpa only [Real.one_rpow,one_mul] using hxt.2
      have hsp := spatial_entropy hq (by positivity : 0 ≤ 16*C^2) hσ hσ' hμ hdy
        hχ hf.1.of_uncurry_left hM hmt (hpath t ht') ht hX hR
      rw [hcenter,mass_rescale hμ hAmp]
      apply scale_cost hμ he.le (by positivity) hgain
      rw [Real.mul_rpow hμ.le hRp.le] at hsp
      rw [mul_assoc]
      exact hsp.trans (mul_le_mul_of_nonneg_right (stepCost_ge_scalar _ _ _ _) (by positivity))
    filter_upwards [ae_dilate hw hall] with t ht
    exact ⟨finitePair_rescale hμ hAmp ht.1 _,ht.2⟩
  · exact integrable_pair_pull m hμ hAmp hab (by simpa only [mul_neg_one] using hi)
  · rw [cum_pair_pull hμ hAmp hab, mul_neg_one]
    have hu := scale_cost (α := α) (X := cum (fun t => pair β q (f t) (Y t) (μ*16))
      (-(μ^β)) (μ^β*b)) hμ he.le (show (0:ℝ) ≤ 1 by norm_num) hgain' (by
        rw [one_mul, mul_one, add_comm (2:ℝ) q]
        exact hcost.trans (mul_le_mul_of_nonneg_right (stepCost_ge_pair _ _ _ _) (by positivity)))
    simpa only [mul_one] using hu



/-- The unabsorbed increment after spatial smoothing. It contains
the time-integrable smoothing error `E`, the transport majorant `F` and
the full family of entropy inequalities. No child quantities occur. -/
def rawIncrement (β q C c ε e μ b : ℝ) (f : Scalar) : Prop :=
  let J := Icc (-3*μ^β) (μ^β*b)
  ∃ (χ : ℝ → X → ℝ) (G : Set ℝ) (E F : ℝ → ℝ),
    (∀ ℓ ∈ radii μ, cutoffData χ ℓ) ∧ G ⊆ J ∧ (∀ᵐ s ∂volume.restrict J, s ∈ G) ∧
    IntegrableOn E J ∧ (∀ s ∈ G, 0 ≤ E s) ∧ cum E (-3*μ^β) (μ^β*b) ≤ C*ε^β ∧
    IntegrableOn F J ∧ (∀ s ∈ G, 0 ≤ F s) ∧ cum F (-3*μ^β) (μ^β*b) ≤ C ∧
    (∀ ℓ ∈ radii μ, ∀ s ∈ G, entropy q χ (f s) ℓ ≤ C*(ℓ^(q+2)+E s)) ∧
    (∀ ℓ ∈ radii μ, ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
      entropy q χ (f t) ℓ + c*cum (fun u => pair β q (f u) 0 ℓ) s t ≤
        entropy q χ (f s) ℓ +
          C*((t-s)*ℓ^(q+2-β) + ℓ^(-β)*cum E s t + (e/ℓ)*cum F s t))

/-- The raw estimates imply contraction on a translated child of the
normalized parent. The admissible right endpoint varies continuously
between the two geometries. -/
theorem improve {ε : ℝ}
    (hf : chartSize β q σ 1 b₀ f) (hβ : 0 < β) (hq : 2 ≤ q)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hc : 0 < c) (hC : 1 ≤ C)
    (hμ : 0 < μ) (hμ' : μ < 1/64) (hdy : ∃ n : ℕ, μ = (1/2:ℝ)^n)
    (hwin : 3*μ^β < 1/2)
    (hgain : stepCost q σ C c * μ^(q*(σ-γ)) ≤ 1)
    (hgain' : stepCost q σ C c * μ^(q*(1-γ)) ≤ 1)
    (hε : 0 < ε) (hε' : ε^β ≤ μ^(q+2+β)) (he : 0 < e) (he' : e ≤ μ^(q+3))
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hb₀ : μ^β*b ≤ b₀)
    (hY : Measurable Y) (hpath : ∀ t ∈ Icc (-(μ^β)) (μ^β*b), ‖Y t‖ ≤ μ)
    (hraw : rawIncrement β q C c ε e μ b f) :
    ∃ m : ℝ → ℝ, Measurable m ∧
      chartSize β q σ (nextSize μ α γ e) b (pull β μ (e*μ^(-α)) Y m f) := by
  obtain ⟨χ,G,E,F,hχ,hg,hG,hE,hEn,hE',hF,hFn,hF',hA,hstep⟩ := hraw
  have hw : 0 < μ^β := by positivity
  have hsub : Icc (-3*μ^β) (μ^β*b) ⊆ Icc (-1) b₀ :=
    Icc_subset_Icc (by linarith) hb₀
  have hinner : Icc (-(μ^β)) (μ^β*b) ⊆ Icc (-3*μ^β) (μ^β*b) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hmain := all_radii (A := fun ℓ t => entropy q χ (f t) ℓ)
    (p := fun ℓ t => pair β q (f t) 0 ℓ) (S := radii μ) (c := c)
    hμ hβ (by linarith : 0 < q) hC hc he.le he' hε hε'
    (fun _ h => radii_ge hμ h) (mul_nonneg hw.le hb)
    (mul_le_of_le_one_right hw.le hb') hg hG hE hEn hE' hF hFn hF'
    (fun ℓ hℓ => ⟨hf.pair_at_origin hsub (hℓ.2.trans (by norm_num)),
      fun _ _ => pair_nonneg ..⟩)
    (fun ℓ hℓ s hs => ⟨shiftEnergy_nonneg (hχ ℓ hℓ).2.2.1 _ _ _, hA ℓ hℓ s hs⟩) hstep
  refine improve_from_entropy hf hq hσ hσ' hc he hμ hμ' hdy hgain hgain'
    hb (hinner.trans hsub) hY hpath hχ ?_ (hmain.2 _ (thirtyTwo_mem_radii hμ'.le))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner hG,
    ae_restrict_mem measurableSet_Icc] with t ht ht'
  exact fun ℓ hℓ => hmain.1 ℓ hℓ t ht ht'.1

lemma chartSize.mul (hf : chartSize β q σ e b f) (hA : 0 ≤ A) (he : 0 ≤ e) :
    chartSize β q σ (A*e) b (fun t x => A * f t x) := by
  have hsection (t : ℝ) : (fun x => A * f t x) = sectionAt 1 A 0 0 (f t) := by
    funext x
    simp [sectionAt]
  have hpair (t : ℝ) :
      pair β q (fun x => A*f t x) 0 16 = A^q * pair β q (f t) 0 16 := by
    rw [hsection,pair_rescale zero_lt_one hA]
    simp
  have hpair' : (fun t => pair β q (fun x => A*f t x) 0 16) =
      (fun t => A^q * pair β q (f t) 0 16) := funext hpair
  obtain ⟨M,hM,hb⟩ := hf.2.1
  refine ⟨measurable_const.mul hf.1,⟨A*M,mul_nonneg hA hM,?_⟩,?_,?_,?_⟩
  · filter_upwards [hb] with t ht
    filter_upwards [ht] with x hx
    rw [abs_mul,abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left hx hA
  · filter_upwards [hf.2.2.1] with t ht
    rw [hsection]
    constructor
    · exact finitePair_rescale zero_lt_one hA (by simpa only [one_mul] using ht.1) _
    · intro R hR
      rw [mass_rescale zero_lt_one hA,Real.mul_rpow hA he]
      simp only [one_pow,inv_one,mul_one,one_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ht.2 R hR) (by positivity)
  · rw [hpair']
    exact hf.2.2.2.1.const_mul _
  · rw [hpair',Real.mul_rpow hA he]
    unfold cum
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf.2.2.2.2 (by positivity)

lemma chartSize.normalize (hf : chartSize β q σ e b f) (he : 0 < e) :
    chartSize β q σ 1 b (fun t x => e⁻¹*f t x) := by
  simpa only [inv_mul_cancel₀ he.ne'] using hf.mul (inv_nonneg.mpr he.le) he.le

lemma normalize_next {m : ℝ → ℝ} (hμ : 0 < μ) (he : 0 < e)
    (hchild : chartSize β q σ (nextSize μ α γ e) b (pull β μ (e*μ^(-α)) Y m f)) :
    chartSize β q σ 1 b (pull β μ (μ^(-γ)) Y m f) := by
  have hid : (nextSize μ α γ e)⁻¹ * (e*μ^(-α)) = μ^(-γ) := by
    rw [nextSize,Real.rpow_sub hμ, Real.rpow_neg hμ.le, Real.rpow_neg hμ.le]
    have hγ : 0 < μ^γ := by positivity
    have hα : 0 < μ^α := by positivity
    field_simp
  have hnorm := hchild.normalize (nextSize_pos hμ he)
  convert hnorm using 1
  funext t x
  unfold pull sectionAt
  rw [← mul_assoc (nextSize μ α γ e)⁻¹ (e*μ^(-α)),hid]

end Chart



section Physical

open Metric

variable {α β γ ν t r e μ M : ℝ} {θ : Scalar} {P Q : ℝ → X} {x : X}
  {B : ℝ → EulerDrift}

/-- The physical time attached to a normalized time `s`. -/
def stamp (β ν r t s : ℝ) : ℝ := t + r^β/ν*s

def past (β ν r t : ℝ) : Set ℝ := Icc (stamp β ν r t (-1)) t

def physicalField (β ν α r e t : ℝ) (P : ℝ → X) (m : ℝ → ℝ) (θ : Scalar) : Scalar :=
  fun s y =>
    let u := stamp β ν r t s
    (θ u (P u + r • y) - m u) / (ν*r^α*e)

/-- Parent coordinates of a new physical path. -/
def relative (β ν r t : ℝ) (P Q : ℝ → X) : ℝ → X :=
  fun s => r⁻¹ • (Q (stamp β ν r t s) - P (stamp β ν r t s))

def newReference (β ν α r e t : ℝ) (m n : ℝ → ℝ) : ℝ → ℝ :=
  fun u => m u + ν*r^α*e * n ((u-t)/(r^β/ν))

lemma stamp_mul (hμ : 0 < μ) (hr : 0 < r) (β ν t s : ℝ) :
    stamp β ν (μ*r) t s = stamp β ν r t (μ^β*s) := by
  unfold stamp
  rw [Real.mul_rpow hμ.le hr.le]
  ring

lemma continuous_stamp (β ν r t : ℝ) : Continuous (stamp β ν r t) :=
  continuous_const.add (continuous_const.mul continuous_id)

lemma measurable_relative (β ν r t : ℝ) (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (relative β ν r t P Q) :=
  (measurable_const_smul (r⁻¹)).comp
    ((hQ.sub hP).comp (continuous_stamp β ν r t).measurable)

lemma measurable_newReference {m n : ℝ → ℝ} (hm : Measurable m) (hn : Measurable n)
    (β ν α r e t : ℝ) : Measurable (newReference β ν α r e t m n) :=
  hm.add (measurable_const.mul
    (hn.comp ((measurable_id.sub measurable_const).div_const _)))

lemma denominator_identity (hμ : 0 < μ) (hr : 0 < r) (ν α γ e : ℝ) :
    ν*(μ*r)^α*nextSize μ α γ e = μ^γ*(ν*r^α*e) := by
  rw [nextSize, Real.mul_rpow hμ.le hr.le, Real.rpow_sub hμ]
  have h : 0 < μ^α := by positivity
  field_simp

/-- Exact equality of normalized fields, including the time and reference
changes. This lemma does not use any PDE assumption. -/
theorem physical_child (hμ : 0 < μ) (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (β α γ t : ℝ) (P Q : ℝ → X) (m n : ℝ → ℝ) (θ : Scalar) :
    physicalField β ν α (μ*r) (nextSize μ α γ e) t Q
      (newReference β ν α r e t m n) θ =
    pull β μ (μ^(-γ)) (relative β ν r t P Q) n (physicalField β ν α r e t P m θ) := by
  funext s y
  let u := stamp β ν r t (μ^β*s)
  have htime : (u-t)/(r^β/ν) = μ^β*s := by
    unfold u stamp
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity : r^β/ν ≠ 0)]
  have hspace : P u + r • (r⁻¹ • (Q u - P u) + μ • y) = Q u + (μ*r) • y := by
    rw [smul_add, ← mul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← mul_smul, mul_comm r μ,
      ← add_assoc, add_sub_cancel]
  unfold u at htime hspace
  simp only [physicalField,pull,sectionAt,relative,newReference,stamp_mul hμ hr,
    denominator_identity hμ hr,Real.rpow_neg hμ.le,htime,hspace]
  have hden : 0 < ν*r^α*e := by positivity
  have hpow : 0 < μ^γ := by positivity
  field_simp
  ring

/-- A trajectory uses an absolute tolerance in physical velocity. -/
def pathAt (B : ℝ → EulerDrift) (β ν α t r e : ℝ) (x : X) (P : ℝ → X) : Prop :=
  Measurable P ∧ P t = x ∧ ∃ M : ℝ,
    EulerTrajectory (B r) t (stamp β ν r t (-1)) (ν*r^α*e) M P

lemma stamp_past_lt (hν : 0 < ν) (hr : 0 < r) (β t : ℝ) :
    stamp β ν r t (-1) < t := by
  unfold stamp
  linarith [show 0 < r^β/ν by positivity]

lemma past_subset (hν : 0 < ν) (hr : 0 < r) (hμ : 0 < μ) (hμ' : μ ≤ 1)
    (hβ : 0 < β) (t : ℝ) : past β ν (μ*r) t ⊆ past β ν r t := by
  apply Icc_subset_Icc _ le_rfl
  rw [stamp_mul hμ hr]
  unfold stamp
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.rpow_le_one hμ.le hμ' hβ.le]

lemma stamp_in_child (hν : 0 < ν) (hr : 0 < r) (hμ : 0 < μ)
    {s : ℝ} (hs : s ∈ Icc (-(μ^β)) 0) :
    stamp β ν r t s ∈ past β ν (μ*r) t := by
  rw [past,stamp_mul hμ hr,mul_neg_one]
  have hp : 0 ≤ r^β/ν := by positivity
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hs.1 hp) _,
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp hs.2)⟩

lemma pathAt.continuous_past (hP : pathAt B β ν α t r e x P)
    (hν : 0 < ν) (hr : 0 < r) : ContinuousOn P (past β ν r t) := by
  obtain ⟨M,h⟩ := hP.2.2
  simpa only [past,uIcc_of_ge (stamp_past_lt hν hr β t).le] using h.1

private lemma physical_speed_time (hr : 0 < r) (hν : 0 < ν)
    (hα : α+β = 1) (e M : ℝ) :
    (r⁻¹ * (ν*r^α*e*(M+2))) * (r^β/ν) = e*(M+2) := by
  have hid : r^α * r^β = r := by
    rw [← Real.rpow_add hr,hα,Real.rpow_one]
  field_simp
  linear_combination (e*(M+2))*hid


/-- Quantitative path comparison from a drift difference at nearby
physical points. The parent Euler error and the child Euler error are
both charged against the parent tolerance. -/
theorem relative_stays (hν : 0 < ν) (hr : 0 < r) (hμ : 0 < μ) (hμ' : μ < 1)
    (hβ : 0 < β) (ha : 0 ≤ α) (hα : α+β = 1)
    (hag : α ≤ γ) (he : 0 < e) (hM : 0 ≤ M) (hsmall : e*(M+2) ≤ μ)
    (hP : pathAt B β ν α t r e x P)
    (hQ : pathAt B β ν α t (μ*r) (nextSize μ α γ e) x Q)
    (hV : ∀ᵐ u ∂volume.restrict (past β ν (μ*r) t), ‖Q u-P u‖ < r →
      ‖B (μ*r) u (Q u)-B r u (P u)‖ ≤ ν*r^α*e*M) :
    ∀ s ∈ Icc (-(μ^β)) 0, ‖relative β ν r t P Q s‖ ≤ μ := by
  have ht := (stamp_past_lt hν hr β t).le
  have ht' := (stamp_past_lt hν (mul_pos hμ hr) β t).le
  have hsub := past_subset hν hr hμ hμ'.le hβ t
  let J := past β ν (μ*r) t
  let Z (u : ℝ) := r⁻¹ • (Q u-P u)
  have hz : ContinuousOn Z J :=
    (continuousOn_const (c := r⁻¹)).smul ((hQ.continuous_past hν (mul_pos hμ hr)).sub
      ((hP.continuous_past hν hr).mono hsub))
  obtain ⟨_,hpt,M₁,h₁⟩ := hP
  obtain ⟨_,hqt,M₂,h₂⟩ := hQ
  obtain ⟨_,v,hv,hv',hve⟩ := h₁.subinterval (a := t) (b := stamp β ν (μ*r) t (-1))
    (by rw [uIcc_of_ge ht',uIcc_of_ge ht]; exact hsub)
  obtain ⟨_,w,hw,hw',hwe⟩ := h₂
  rw [uIcc_of_ge ht'] at hv' hve hw' hwe
  let V (u : ℝ) := r⁻¹ • (w u-v u)
  have hint (u : ℝ) (hu : u ∈ J) : Z u - Z t = ∫ s in t..u, V s := by
    have hI : uIcc t u ⊆ uIcc t (stamp β ν (μ*r) t (-1)) :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_ge ht']; exact hu)
    unfold Z V
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
      (hw.mono_set hI) (hv.mono_set hI), ← hw' u hu, ← hv' u hu, ← smul_sub]
    congr 1
    abel
  let L := r⁻¹ * (ν*r^α*e*(M+2))
  have hvel : ∀ᵐ u ∂volume.restrict J, ‖Z u‖ < 1 → ‖V u‖ ≤ L := by
    filter_upwards [hve,hwe,hV] with u hu hu' hbu
    intro hzu
    rw [show Z u = r⁻¹ • (Q u-P u) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one] at hzu
    have hwerr : ‖w u-B (μ*r) u (Q u)‖ ≤ ν*r^α*e*μ^α := by
      refine hu'.2.trans ?_
      rw [Real.mul_rpow hμ.le hr.le]
      have he' := mul_le_mul_of_nonneg_left (nextSize_le hμ hμ'.le hag he.le)
        (show 0 ≤ ν*(μ^α*r^α) by positivity)
      linarith only [he']
    unfold V L
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left
      (relative_velocity (by positivity) hμ hμ'.le ha hwerr hu.2 (hbu hzu)) (by positivity)
  have hD (u : ℝ) (hu : u ∈ J) : |u-t| ≤ r^β/ν := by
    have hl := hsub hu
    rw [abs_of_nonpos (sub_nonpos.mpr hl.2)]
    have hh := hl.1
    unfold stamp at hh
    linarith
  have hz0 : ‖Z t‖ ≤ 0 := by simp [Z,hqt,hpt]
  have heq : L * (r^β/ν) = e*(M+2) := physical_speed_time hr hν hα e M
  have hbound := no_exit (s := t) (B := 0) (right_mem_Icc.mpr ht') hz hz0 hint hvel
    (by unfold L; positivity) hD (by linarith)
  intro s hs
  exact (hbound _ (stamp_in_child hν hr hμ hs)).trans (by linarith)

end Physical

end Iteration
end PartialSQG
