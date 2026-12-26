/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Iteration
public import PartialSQG.Campanato

/-!
# Physical iteration and simultaneous terminal transfer

The threshold and smoothing parameters are independent of the center.
A countable family of reference balls provides a common set of terminal
times, regardless of the number of spatial paths and scales.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PartialSQG
namespace Iteration
open Propagation

section Terminal

open Metric

/-- At most one greatest right endpoint needs to be excluded. -/
private lemma ae_left_fixed (g : ℝ → ℝ) (a C : ℝ) :
    ∀ᵐ t ∂volume, a < t →
      (∀ᵐ u ∂volume.restrict (Ioo a t), g u ≤ C) → g t ≤ C := by
  let S := {v : ℝ | ∀ᵐ u ∂volume.restrict (Ioo a v), g u ≤ C}
  have hmax : ∀ᵐ t ∂volume, ¬ IsGreatest S t := by
    by_cases h : ∃ v, IsGreatest S v
    · obtain ⟨v,hv⟩ := h
      filter_upwards [volume.ae_ne v] with t ht
      exact fun h => ht (le_antisymm (hv.2 h.1) (h.2 hv.1))
    · exact Eventually.of_forall fun t ht => h ⟨t,ht⟩

  have hrat : ∀ᵐ t ∂volume, ∀ d : ℚ, (d:ℝ) ∈ S → t ∈ Ioo a (d:ℝ) → g t ≤ C := by
    apply ae_all_iff.mpr
    intro d
    by_cases hd : (d:ℝ) ∈ S
    · filter_upwards [ae_imp_of_ae_restrict
        (show ∀ᵐ u ∂volume.restrict (Ioo a (d:ℝ)), g u ≤ C from hd)] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [hmax,hrat] with t ht ht'
  intro hat hbound
  by_contra hbad
  apply ht
  refine ⟨hbound,?_⟩
  intro v hv
  by_contra! h
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn h
  have hsub : Ioo a (d:ℝ) ⊆ Ioo a v := Ioo_subset_Ioo le_rfl hd'.le
  exact hbad (ht' d (ae_restrict_of_ae_restrict_of_subset hsub hv) ⟨hat,hd⟩)

/-- Simultaneously at all earlier endpoints and levels. -/
theorem ae_left (g : ℝ → ℝ) :
    ∀ᵐ t ∂volume, ∀ a C : ℝ, a < t →
      (∀ᵐ u ∂volume.restrict (Ioo a t), g u ≤ C) → g t ≤ C := by
  have hall : ∀ᵐ t ∂volume, ∀ d b : ℚ, (d:ℝ) < t →
      (∀ᵐ u ∂volume.restrict (Ioo (d:ℝ) t), g u ≤ (b:ℝ)) → g t ≤ (b:ℝ) :=
    ae_all_iff.mpr fun d => ae_all_iff.mpr fun b => ae_left_fixed g d b
  filter_upwards [hall] with t ht
  intro a C hat hbound
  by_contra! h
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hat
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
  have hsub : Ioo (d:ℝ) t ⊆ Ioo a t := Ioo_subset_Ioo hd.le le_rfl
  exact (not_le_of_gt hb') (ht d b hd' ((ae_restrict_of_ae_restrict_of_subset
    hsub hbound).mono fun _ hu => hu.trans hb.le))

def bestMass (q : ℝ) (f : X → ℝ) (y : X) (R : ℝ) : ℝ :=
  ⨅ m : ℝ, mass q f y R m

lemma bestMass_le (q : ℝ) (f : X → ℝ) (y : X) (R m : ℝ) :
    bestMass q f y R ≤ mass q f y R m := by
  refine ciInf_le ⟨0,?_⟩ m
  rintro z ⟨i,rfl⟩
  exact mass_nonneg ..

/-- One common terminal set for arbitrary moving paths. -/
def terminal (q : ℝ) (θ : Scalar) (t : ℝ) : Prop :=
  ∀ i j k : ℚ, ∀ a C : ℝ, a < t →
    (∀ᵐ u ∂volume.restrict (Ioo a t), bestMass q (θ u) (i,j) k ≤ C) →
    bestMass q (θ t) (i,j) k ≤ C

theorem ae_terminal (q : ℝ) (θ : Scalar) : ∀ᵐ t ∂volume, terminal q θ t :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    ae_left (fun u => bestMass q (θ u) (i,j) k)


private lemma rational_ball (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ i j k : ℚ, ball x (r/4) ⊆ ball ((i:ℝ),(j:ℝ)) (k:ℝ) ∧
      ∀ y : X, dist y x < r/4 → ball ((i:ℝ),(j:ℝ)) (k:ℝ) ⊆ ball y r := by
  obtain ⟨i,hi,hi'⟩ := exists_rat_btwn (show x.1-r/8 < x.1 by linarith)
  obtain ⟨j,hj,hj'⟩ := exists_rat_btwn (show x.2-r/8 < x.2 by linarith)
  obtain ⟨k,hk,hk'⟩ := exists_rat_btwn (show 3*r/8 < r/2 by linarith)
  let c : X := (i,j)
  have hcx : dist c x < r/8 := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    unfold c
    simp only [abs_lt]
    constructor <;> constructor <;> linarith
  refine ⟨i,j,k,?_,?_⟩
  · intro z hz
    apply mem_ball.mpr
    rw [dist_comm c x] at hcx
    exact lt_of_le_of_lt (dist_triangle z x c) (by linarith [mem_ball.mp hz])
  · intro y hy z hz
    apply mem_ball.mpr
    rw [dist_comm y x] at hy
    exact lt_of_le_of_lt (dist_triangle z c y)
      (by linarith [mem_ball.mp hz,dist_triangle c x y])


variable {α β γ ν t r e μ q M a : ℝ} {θ : Scalar} {P : ℝ → X} {x : X}

lemma to_physical_ae {p : ℝ → Prop} (hν : 0 < ν) (hr : 0 < r)
    (h : ∀ᵐ s ∂volume.restrict (Icc (-1:ℝ) 0), p (stamp β ν r t s)) :
    ∀ᵐ u ∂volume.restrict (past β ν r t), p u := by
  let w := r^β/ν
  have hw : 0 < w := by unfold w; positivity
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero hw.ne')).ae (ae_imp_of_ae_restrict h)
  have ht := (measurePreserving_add_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae hs
  rw [past,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ht] with u hu
  intro hmem
  have hm : w⁻¹ * (u + -t) ∈ Icc (-1:ℝ) 0 := by
    rw [mem_Icc,le_inv_mul_iff₀ hw,inv_mul_le_iff₀ hw]
    have hl : t+w*(-1) ≤ u := hmem.1
    constructor <;> linarith [hmem.2]
  have hn := hu hm
  change p (t + w*(w⁻¹ * (u + -t))) at hn
  rw [← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul,add_comm u (-t),add_neg_cancel_left] at hn
  exact hn



/-- A moving ball contains a fixed rational ball on a sufficiently
short terminal interval. At a common terminal time this controls a
concentric quarter ball, without an endpoint identity for the path
of minimizing constants. -/
theorem terminal.transfer {A : ℝ} (ht : terminal q θ t) (hp : localMoments q (θ t))
    (hr : 0 < r) (ha : a < t) (hA : 0 < A)
    (hP : ContinuousOn P (Icc a t)) (hx : P t = x)
    (hG : ∀ᵐ u ∂volume.restrict (Icc a t), localMoments q (θ u) ∧
      ∃ m : ℝ, mass q (θ u) (P u) r m ≤ A) :
    ∃ m : ℝ, IntegrableOn (fun y => |θ t y - m| ^ q) (ball x (r/4)) ∧
      mass q (θ t) x (r/4) m ≤ 2*A := by
  obtain ⟨i,j,k,hball,houter⟩ := rational_ball x hr
  obtain ⟨d,hd,hδ⟩ := continuousWithinAt_iff.mp (hP t (right_mem_Icc.mpr ha.le))
    (r/4) (by positivity)
  let b := max a (t-d)
  have hb : b < t := max_lt ha (by linarith)
  have hsub : Ioo b t ⊆ Icc a t := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hbest : bestMass q (θ t) (i,j) k ≤ A := by
    apply ht i j k b A hb
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG,
      ae_restrict_mem measurableSet_Ioo] with u hu hu'
    obtain ⟨hmu,m,hm⟩ := hu
    have hdist : dist u t < d := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu'.2.le)]
      linarith [(le_max_right a (t-d)).trans_lt hu'.1]
    have hclose : dist (P u) x < r/4 := by
      rw [← hx]
      exact hδ (hsub hu') hdist
    exact (bestMass_le q _ _ _ m).trans
      ((mass_mono hmu (houter _ hclose)).trans hm)
  obtain ⟨m,hm⟩ := exists_lt_of_ciInf_lt (hbest.trans_lt (show A < 2*A by linarith))
  exact ⟨m,hp _ _ _,(mass_mono hp hball).trans hm.le⟩


/-- Physical oscillation cost from the normalized parent at radius one. -/
lemma physical_mass_ae {m : ℝ → ℝ} {σ : ℝ}
    (hν : 0 < ν) (hr : 0 < r) (he : 0 < e)
    (hfield : chartSize β q σ 1 0 (physicalField β ν α r e t P m θ)) :
    ∀ᵐ u ∂volume.restrict (past β ν r t),
      mass q (θ u) (P u) r (m u) ≤ (ν*r^α*e)^q * r^2 := by
  apply to_physical_ae hν hr
  filter_upwards [hfield.2.2.1] with s hs
  have hm := hs.2 1 le_rfl
  let u := stamp β ν r t s
  let N := ν*r^α*e
  have hN : 0 < N := by unfold N; positivity
  have heq : physicalField β ν α r e t P m θ s = sectionAt r N⁻¹ (P u) (m u) (θ u) := by
    funext y
    exact div_eq_inv_mul _ _
  rw [heq,mass_rescale hr (inv_nonneg.mpr hN.le),Real.inv_rpow hN.le] at hm
  simp only [mul_one,Real.one_rpow] at hm
  rw [← mul_inv,inv_mul_le_iff₀ (by positivity),mul_one] at hm
  exact hm

lemma physical_moments_ae {m : ℝ → ℝ} {σ : ℝ} (hq : 0 < q)
    (hν : 0 < ν) (hr : 0 < r) (he : 0 < e)
    (hθ : Measurable (Function.uncurry θ))
    (hfield : chartSize β q σ 1 0 (physicalField β ν α r e t P m θ)) :
    ∀ᵐ u ∂volume.restrict (past β ν r t), localMoments q (θ u) := by
  obtain ⟨M,hM,hM'⟩ := hfield.2.1
  apply to_physical_ae hν hr
  filter_upwards [hM'] with s hs
  let u := stamp β ν r t s
  let N := ν*r^α*e
  have hN : 0 < N := by unfold N; positivity
  apply localMoments_of_bounded (M := M*N+|m u|) hq hθ.of_uncurry_left
  filter_upwards [affine_ae (-(r⁻¹ • P u)) (inv_pos.mpr hr) hs] with y hy
  change |(θ u (P u + r • (-(r⁻¹ • P u) + r⁻¹ • y)) - m u) / N| ≤ M at hy
  rw [smul_add,smul_neg,← mul_smul,← mul_smul, mul_inv_cancel₀ hr.ne',one_smul,one_smul,
    add_neg_cancel_left,abs_div,abs_of_pos hN,div_le_iff₀ hN] at hy
  have hb := abs_sub_le (θ u y) (m u) 0
  rw [sub_zero,sub_zero] at hb
  exact hb.trans (add_le_add hy le_rfl)


theorem terminal.from_chart {m : ℝ → ℝ} {σ : ℝ} {B : ℝ → EulerDrift}
    (ht : terminal q θ t) (hp : localMoments q (θ t)) (hq : 0 < q)
    (hν : 0 < ν) (hr : 0 < r) (he : 0 < e)
    (hθ : Measurable (Function.uncurry θ)) (hP : pathAt B β ν α t r e x P)
    (hfield : chartSize β q σ 1 0 (physicalField β ν α r e t P m θ)) :
    ∃ b : ℝ, IntegrableOn (fun y => |θ t y - b| ^ q) (ball x (r/4)) ∧
      mass q (θ t) x (r/4) b ≤ 2*((ν*r^α*e)^q * r^2) := by
  refine ht.transfer hp hr (stamp_past_lt hν hr β t) (by positivity)
    (hP.continuous_past hν hr) hP.2.1 ?_
  filter_upwards [physical_moments_ae hq hν hr he hθ hfield,
    physical_mass_ae hν hr he hfield] with u hu hu'
  exact ⟨hu,m u,hu'⟩

end Terminal



section Cascade

open Metric

variable {α β γ σ ν t r e μ M q C c ε e₀ r₀ : ℝ} {θ : Scalar}
  {P Q : ℝ → X} {x : X} {B : ℝ → EulerDrift}

/-- Algebraic choices shared by every center of the tube. -/
def admissible (β q γ σ C c M μ ε e₀ : ℝ) : Prop :=
  0 < μ ∧ μ < 1/64 ∧ (∃ n : ℕ, μ = (1/2:ℝ)^n) ∧ 3*μ^β < 1/2 ∧
  stepCost q σ C c * μ^(q*(σ-γ)) ≤ 1 ∧ stepCost q σ C c * μ^(q*(1-γ)) ≤ 1 ∧
  0 < ε ∧ ε < 1/4 ∧ ε^β ≤ μ^(q+2+β) ∧ 0 < e₀ ∧
  (∀ e, 0 < e → e ≤ e₀ → e ≤ 1 ∧ e ≤ μ^(q+3) ∧ e ≤ ε^5 ∧ e*(M+2) ≤ μ)

/-- The velocity comparison constant can depend arbitrarily on the
dyadic ratio. The ratio is chosen before the tolerance. -/
theorem choose_admissible {V : ℝ → ℝ} (C c : ℝ) (hβ : 0 < β)
    (hq : 0 < q) (hg : γ < σ) (hσ : σ < 1)
    (hV : ∀ μ, 0 < μ → μ < 1/64 → 0 ≤ V μ) :
    ∃ μ ε e₀ : ℝ, admissible β q γ σ C c (V μ) μ ε e₀ := by
  obtain ⟨μ,hdy,hμ,hμ',hw,hgain,hgain'⟩ :=
    choose_ratio hβ hq hg hσ (stepCost_ge_one q σ C c)
  obtain ⟨ε,hε,hε',hs,e₀,h₀,ht⟩ := choose_smoothing hμ hμ' hq hβ (hV μ hμ hμ')
  exact ⟨μ,ε,e₀,hμ,hμ',hdy,hw,hgain,hgain',hε,hε',hs,h₀,ht⟩

/-- A normalized backward chart of the actual field at one physical
center and radius. This definition has no estimates at other radii. -/
def seed (β ν α q σ t r e : ℝ) (θ : Scalar) (B : ℝ → EulerDrift) (x : X) : Prop :=
  ∃ P : ℝ → X, ∃ m : ℝ → ℝ, pathAt B β ν α t r e x P ∧ Measurable m ∧
    chartSize β q σ 1 0 (physicalField β ν α r e t P m θ)


/-- Existence of paths on the backward cylinders, independent of any
size or regularity estimate for their scalar fields. -/
def pathsThrough (β ν α t r₀ e₀ : ℝ) (B : ℝ → EulerDrift) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∃ P, pathAt B β ν α t r e x P

/-- The raw transport, smoothing and entropy inputs at the current scale. -/
def incrementsThrough (β ν α q σ t r₀ e₀ C c μ ε : ℝ) (θ : Scalar)
    (B : ℝ → EulerDrift) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (P : ℝ → X) (m : ℝ → ℝ), pathAt B β ν α t r e x P → Measurable m →
    chartSize β q σ 1 0 (physicalField β ν α r e t P m θ) →
    rawIncrement β q C c ε e μ 0 (physicalField β ν α r e t P m θ)

/-- The local drift difference wherever the two physical paths are
within the parent radius of each other. -/
def driftThrough (β ν α q σ γ t r₀ e₀ M μ : ℝ) (θ : Scalar)
    (B : ℝ → EulerDrift) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (P : ℝ → X) (m : ℝ → ℝ), pathAt B β ν α t r e x P → Measurable m →
    chartSize β q σ 1 0 (physicalField β ν α r e t P m θ) →
    ∀ Q, pathAt B β ν α t (μ*r) (nextSize μ α γ e) x Q →
      ∀ᵐ u ∂volume.restrict (past β ν (μ*r) t), ‖Q u-P u‖ < r →
        ‖B (μ*r) u (Q u)-B r u (P u)‖ ≤ ν*r^α*e*M


/-- One real physical descent. The child path is selected by the path
existence input, then its relative displacement and both components of
its normalized size are proved. -/
theorem descend (hβ : 0 < β) (hν : 0 < ν) (ha : 0 ≤ α) (hα : α+β = 1)
    (hag : α ≤ γ) (hq : 2 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hC : 1 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (had : admissible β q γ σ C c M μ ε e₀)
    (hpaths : pathsThrough β ν α t r₀ e₀ B x)
    (hinc : incrementsThrough β ν α q σ t r₀ e₀ C c μ ε θ B x)
    (hvel : driftThrough β ν α q σ γ t r₀ e₀ M μ θ B x)
    (hr : 0 < r) (hr' : r ≤ r₀) (he : 0 < e) (he' : e ≤ e₀)
    (hseed : seed β ν α q σ t r e θ B x) :
    seed β ν α q σ t (μ*r) (nextSize μ α γ e) θ B x := by
  obtain ⟨hμ,hμ',hdy,hw,hg,hg',hε,_,hε',_,htol⟩ := had
  have hμ1 : μ < 1 := by linarith
  obtain ⟨_,heμ,_,heV⟩ := htol e he he'
  obtain ⟨P,m,hP,hm,hf⟩ := hseed
  have hchild := hpaths (μ*r) (mul_pos hμ hr)
    ((mul_le_of_le_one_left hr.le hμ1.le).trans hr') (nextSize μ α γ e)
    (nextSize_pos hμ he) ((nextSize_le hμ hμ1.le hag he.le).trans he')
  obtain ⟨Q,hQ⟩ := hchild
  have hY := relative_stays hν hr hμ hμ1 hβ ha hα hag he hM heV hP hQ
    (hvel r hr hr' e he he' P m hP hm hf Q hQ)
  have hi := hinc r hr hr' e he he' P m hP hm hf
  obtain ⟨n,hn,hn'⟩ := improve (α := α) hf hβ hq hσ hσ' hc hC
    hμ hμ' hdy hw hg hg' hε hε' he heμ le_rfl zero_le_one (by rw [mul_zero])
    (measurable_relative β ν r t hP.1 hQ.1) (by rw [mul_zero]; exact hY) hi
  refine ⟨Q,newReference β ν α r e t m n,hQ,measurable_newReference hm hn _ _ _ _ _ _,?_⟩
  rw [physical_child hμ hr hν he]
  exact normalize_next hμ he hn'



def radiusAt (μ r : ℝ) (j : ℕ) := μ^j*r

def sizeAt (μ α γ e : ℝ) (j : ℕ) := (μ^(γ-α))^j*e

lemma radiusAt_succ (μ r : ℝ) (j : ℕ) : radiusAt μ r (j+1) = μ * radiusAt μ r j := by
  unfold radiusAt
  rw [pow_succ]
  ring

lemma sizeAt_succ (μ α γ e : ℝ) (j : ℕ) :
    sizeAt μ α γ e (j+1) = nextSize μ α γ (sizeAt μ α γ e j) := by
  unfold sizeAt nextSize
  rw [pow_succ]
  ring

lemma radiusAt_pos (hμ : 0 < μ) (hr : 0 < r) (j : ℕ) : 0 < radiusAt μ r j :=
  mul_pos (pow_pos hμ _) hr

lemma radiusAt_le (hμ : 0 < μ) (hμ' : μ ≤ 1) (hr : 0 < r) (j : ℕ) :
    radiusAt μ r j ≤ r := mul_le_of_le_one_left hr.le (pow_le_one₀ hμ.le hμ')

lemma sizeAt_pos (hμ : 0 < μ) (he : 0 < e) (α γ : ℝ) (j : ℕ) :
    0 < sizeAt μ α γ e j := by
  unfold sizeAt
  positivity

lemma sizeAt_le (hμ : 0 < μ) (hμ' : μ ≤ 1) (hag : α ≤ γ) (he : 0 < e) (j : ℕ) :
    sizeAt μ α γ e j ≤ e :=
  mul_le_of_le_one_left he.le (pow_le_one₀ (by positivity)
    (Real.rpow_le_one hμ.le hμ' (sub_nonneg.mpr hag)))

lemma admissible.ratio (h : admissible β q γ σ C c M μ ε e₀) : 0 < μ ∧ μ < 1 :=
  ⟨h.1,by linarith [h.2.1]⟩

theorem cascade (hβ : 0 < β) (hν : 0 < ν) (ha : 0 ≤ α) (hα : α+β = 1)
    (hag : α ≤ γ) (hq : 2 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hC : 1 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (had : admissible β q γ σ C c M μ ε e₀)
    (hpaths : pathsThrough β ν α t r₀ e₀ B x)
    (hinc : incrementsThrough β ν α q σ t r₀ e₀ C c μ ε θ B x)
    (hvel : driftThrough β ν α q σ γ t r₀ e₀ M μ θ B x)
    (hr : 0 < r₀) (he : 0 < e) (he' : e ≤ e₀)
    (hseed : seed β ν α q σ t r₀ e θ B x) (j : ℕ) :
    seed β ν α q σ t (radiusAt μ r₀ j) (sizeAt μ α γ e j) θ B x := by
  obtain ⟨hμ,hμ'⟩ := had.ratio
  induction j with
  | zero => simpa only [radiusAt,sizeAt,pow_zero,one_mul] using hseed
  | succ j ih =>
    rw [radiusAt_succ,sizeAt_succ]
    exact descend hβ hν ha hα hag hq hσ hσ' hC hc hM had hpaths hinc hvel
      (radiusAt_pos hμ hr j) (radiusAt_le hμ hμ'.le hr j)
      (sizeAt_pos hμ he α γ j) ((sizeAt_le hμ hμ'.le hag he j).trans he') ih


lemma cost_scale (α γ q ν e : ℝ) (hμ : 0 < μ) (hr : 0 < r) (hν : 0 < ν)
    (he : 0 < e) (j : ℕ) :
    2*((ν*(radiusAt μ r j)^α * sizeAt μ α γ e j)^q * (radiusAt μ r j)^2) =
      2*((ν*r^α*e)^q*r^2) * (μ^j)^(2+γ*q) := by
  have hp : 0 < μ^j := pow_pos hμ _
  have hid : ν*(radiusAt μ r j)^α * sizeAt μ α γ e j =
      (μ^j)^γ * (ν*r^α*e) := by
    have hsize : sizeAt μ α γ e j = nextSize (μ^j) α γ e := by
      rw [sizeAt,nextSize,← Real.rpow_mul_natCast hμ.le,
        ← Real.rpow_natCast_mul hμ.le, mul_comm (γ-α), mul_comm e]
    rw [hsize]
    exact denominator_identity hp hr ν α γ e
  rw [hid,Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp.le,
    Real.rpow_add hp,Real.rpow_two]
  unfold radiusAt
  ring

/-- The bound at the arbitrary intermediate radius is obtained from
the smallest tested quarter ball still containing it. -/
lemma locate_radius {ρ : ℝ} (hμ : 0 < μ) (hμ' : μ < 1)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ r/4) :
    ∃ j : ℕ, ρ ≤ radiusAt μ r j / 4 ∧ μ^j ≤ 4/(μ*r)*ρ := by
  have hu : 0 < 4*ρ/r := by positivity
  have hu' : 4*ρ/r ≤ 1 := (div_le_one hr).mpr (by linarith)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hu hu' hμ hμ'
  rw [pow_succ,lt_div_iff₀ hr] at hj
  rw [div_le_iff₀ hr] at hj'
  refine ⟨j,by unfold radiusAt; linarith,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hj]

def terminalCost (ν α γ q r e μ : ℝ) : ℝ :=
  2*((ν*r^α*e)^q*r^2) * (4/(μ*r))^(2+γ*q)

lemma terminalCost_pos (hν : 0 < ν) (hr : 0 < r) (he : 0 < e) (hμ : 0 < μ)
    (α γ q : ℝ) : 0 < terminalCost ν α γ q r e μ := by
  unfold terminalCost
  positivity



theorem terminal.all_radii (ht : terminal q θ t) (hp : localMoments q (θ t))
    (hθ : Measurable (Function.uncurry θ))
    (hν : 0 < ν) (hq : 0 < q) (hg : 0 < γ) (hμ : 0 < μ) (hμ' : μ < 1)
    (hr : 0 < r₀) (he : 0 < e)
    (hseries : ∀ j : ℕ, seed β ν α q σ t (radiusAt μ r₀ j) (sizeAt μ α γ e j) θ B x)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ r₀/4) :
    ∃ m : ℝ, IntegrableOn (fun y => |θ t y-m|^q) (ball x ρ) ∧
      mass q (θ t) x ρ m ≤ terminalCost ν α γ q r₀ e μ * ρ^(2+γ*q) := by
  obtain ⟨j,hj,hj'⟩ := locate_radius hμ hμ' hr hρ hρ'
  obtain ⟨P,m,hP,_,hf⟩ := hseries j
  obtain ⟨b,hb,hb'⟩ := ht.from_chart hp hq hν (radiusAt_pos hμ hr j)
    (sizeAt_pos hμ he α γ j) hθ hP hf
  rw [cost_scale α γ q ν e hμ hr hν he j] at hb'
  refine ⟨b,hb.mono_set (ball_subset_ball hj),?_⟩
  refine (mass_mono hp (ball_subset_ball hj)).trans (hb'.trans ?_)
  have hcmp := Real.rpow_le_rpow (pow_pos hμ j).le hj'
    (show 0 ≤ 2+γ*q by positivity)
  rw [Real.mul_rpow (by positivity : 0 ≤ 4/(μ*r₀)) hρ.le] at hcmp
  unfold terminalCost
  rw [mul_assoc _ ((4/(μ*r₀))^(2+γ*q))]
  exact mul_le_mul_of_nonneg_left hcmp (by positivity)


/-- A single regularity statement with the exact spatial exponent and
the original scalar field. All remaining analytic inputs refer to
current-scale data and actual physical drift differences. -/
theorem holderAt_of_seeds {z : Z} {R U : ℝ}
    (hθ : Measurable (Function.uncurry θ))
    (hβ : 0 < β) (hν : 0 < ν) (ha : 0 ≤ α) (hα : α+β = 1)
    (hag : α < γ) (hg1 : γ < 1) (hq : 2 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hC : 1 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (had : admissible β q γ σ C c M μ ε e₀)
    (hR : 0 < R) (hr : 0 < r₀) (he : 0 < e) (he' : e ≤ e₀)
    (hbounded : ∀ᵐ t ∂volume.restrict (ball z.1 R), ∀ᵐ x ∂volume, |θ t x| ≤ U)
    (hdata : ∀ᵐ t ∂volume.restrict (ball z.1 R), ∀ x ∈ ball z.2 R,
      pathsThrough β ν α t r₀ e₀ B x ∧
      incrementsThrough β ν α q σ t r₀ e₀ C c μ ε θ B x ∧
      driftThrough β ν α q σ γ t r₀ e₀ M μ θ B x ∧
      seed β ν α q σ t r₀ e θ B x) :
    holderAt β θ z := by
  have hq' : 0 < q := by linarith
  have hg : 0 < γ := ha.trans_lt hag
  obtain ⟨hμ,hμ'⟩ := had.ratio
  refine holderAt_of_campanato hθ (show 1 ≤ q by linarith) hg (by linarith) hg1
    (terminalCost_pos hν hr he hμ α γ q).le hR (show 0 < r₀/4 by positivity) ?_
  filter_upwards [hdata,hbounded,ae_restrict_of_ae (ae_terminal q θ)] with t ht hbt hterm
  intro x hx ρ hρ hρ'
  obtain ⟨hpaths,hinc,hvel,hseed⟩ := ht x hx
  have hseries := cascade hβ hν ha hα hag.le hq hσ hσ' hC hc hM had hpaths hinc hvel
    hr he he' hseed
  exact hterm.all_radii (localMoments_of_bounded hq' hθ.of_uncurry_left hbt)
    hθ hν hq' hg hμ hμ' hr he hseries hρ hρ'

end Cascade

end Iteration
end PartialSQG
