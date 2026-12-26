/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.ScaledDensity
public import PartialSQG.CoarseTail
public import PartialSQG.ChartIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative physical velocity on normalized cylinders

A spatially constant trajectory error survives the change to moving coordinates.
The remaining drift is the integral of the difference of the two smooth tails.
All equalities involving the physical velocity are almost everywhere in space.
Coarse increments, which involve no singular local transform, hold at every point
of each good time slice.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration

open Set Filter Metric MeasureTheory
open scoped ENNReal

variable {α β ν r e t a b q R σ δ μ : ℝ} {θ : Scalar} {u : Vector}
  {P V b₀ : ℝ → X} {m : ℝ → ℝ} {I : Set ℝ}

theorem measurable_physicalVelocity (hu : Measurable (Function.uncurry u))
    (hP : Measurable P) (hV : Measurable V) (β ν α r e t : ℝ) :
    Measurable (Function.uncurry (physicalVelocity β ν α r e t P V u)) := by
  have ht : Measurable (fun z : Z => stamp β ν r t z.1) :=
    (continuous_stamp β ν r t).measurable.comp measurable_fst
  have hx : Measurable (fun z : Z => P (stamp β ν r t z.1) + r • z.2) :=
    (hP.comp ht).add ((measurable_const_smul r).comp measurable_snd)
  exact (measurable_const_smul _).comp ((hu.comp (ht.prodMk hx)).sub (hV.comp ht))

theorem measurable_physicalVelocity_slice (hu : Measurable (Function.uncurry u))
    (β ν α r e t : ℝ) (P V : ℝ → X) (s : ℝ) :
    Measurable (physicalVelocity β ν α r e t P V u s) := by
  exact (measurable_const_smul _).comp ((hu.of_uncurry_left.comp
    (measurable_const.add (measurable_const_smul r))).sub measurable_const)

theorem measurable_relativeTailIntegral {f : X → ℝ} (hf : Measurable f) (ρ : ℝ) :
    Measurable (fun x => ∫ z, relativeTailIntegrand ρ f x z) := by
  have hm : Measurable (fun z : X × X => relativeTailIntegrand ρ f z.1 z.2) :=
    (hf.comp measurable_snd).smul (((measurable_smoothTailK ρ).comp
      (measurable_fst.sub measurable_snd)).sub ((measurable_smoothTailK 1).comp
        (measurable_neg.comp measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem physicalField_eq_patch (β ν α r e t : ℝ) (P : ℝ → X)
    (m : ℝ → ℝ) (θ : Scalar) (s : ℝ) :
    let τ := stamp β ν r t s
    physicalField β ν α r e t P m θ s =
      patchScalar (θ τ) (P τ) r (ν*r^α*e)⁻¹ (m τ) :=
  physicalField_eq_section β ν α r e t P m θ s

/-- The drift error of the trajectory measured in the velocity units of
the cylinder. Its sign corresponds to subtracting the path velocity. -/
def physicalError (β ν α r e t : ℝ) (P V : ℝ → X) (θ : Scalar) (b₀ : ℝ → X)
    (s : ℝ) : X :=
  let τ := stamp β ν r t s
  (ν*r^α*e)⁻¹ • (coarse θ b₀ r τ (P τ) - V τ)

theorem physicalError_le (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)),
      ‖V τ - coarse θ b₀ r τ (P τ)‖ ≤ ν*r^α*e*δ) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ‖physicalError β ν α r e t P V θ b₀ s‖ ≤ δ := by
  filter_upwards [ae_stamp hr hν hV] with s hs
  rw [physicalError, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (ν*r^α*e)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < ν*r^α*e), norm_sub_rev]
  exact hs


private theorem velocity_sub_path {A : ℝ} {v c V n k : X} (he : A • (v-c) = n+k) :
    A • (v-V) = k + A • (c-V) + n := by
  rw [← sub_add_sub_cancel v c V, smul_add, he, add_comm n k, add_assoc, add_comm n, ← add_assoc]

/-- The patch identity simultaneously for every positive near radius. Both
integrals are absolutely convergent at the same good points. -/
theorem physicalVelocity_patch (hθ : Measurable (Function.uncurry θ))
    (hs : boundedSlab I β θ b₀) (hg : graph I θ u b₀)
    (hr : 0 < r) (hν : 0 < ν) (hab : a < b)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (α e : ℝ) (P V : ℝ → X) (m : ℝ → ℝ) :
    let f := physicalField β ν α r e t P m θ
    let v := physicalVelocity β ν α r e t P V u
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ᵐ y : X, ∀ ρ : ℝ, 0 < ρ →
      Integrable (patchNear ρ (f s) y) ∧ Integrable (relativeTailIntegrand ρ (f s) y) ∧
      v s y = (∫ z, relativeTailIntegrand ρ (f s) y z) +
        physicalError β ν α r e t P V θ b₀ s + ∫ z, patchNear ρ (f s) y z := by
  dsimp only
  have h := velocity_patch_on_slab hθ hs hg ((stamp_strictMono hr hν β t) hab) hI
  filter_upwards [ae_stamp hr hν h] with s hrow
  let τ := stamp β ν r t s
  filter_upwards [hrow (P τ) r hr] with y hy
  intro ρ hρ
  obtain ⟨hn,ht,he⟩ := hy ρ hρ (ν*r^α*e)⁻¹ (m τ)
  rw [physicalField_eq_patch]
  exact ⟨hn,ht,velocity_sub_path (V := V τ) he⟩

/-- The path error has no spatial dependence. The same error vector
therefore works on all the dyadic balls of an initial chart. -/
theorem physicalVelocity_relative_ae (hθ : Measurable (Function.uncurry θ))
    (hs : boundedSlab I β θ b₀) (hg : graph I θ u b₀)
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hab : a < b)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)),
      ‖V τ - coarse θ b₀ r τ (P τ)‖ ≤ ν*r^α*e*δ) (m : ℝ → ℝ) :
    let f := physicalField β ν α r e t P m θ
    let v := physicalVelocity β ν α r e t P V u
    ∀ᵐ s ∂volume.restrict (Icc a b), ∃ z : X, ‖z‖ ≤ δ ∧
      ∀ᵐ y : X, v s y = (∫ x, relativeTailIntegrand 1 (f s) y x) + z +
        ∫ x, patchNear 1 (f s) y x := by
  dsimp only
  filter_upwards [physicalVelocity_patch hθ hs hg hr hν hab hI α e P V m,
    physicalError_le hr hν he hV] with s hrow herror
  exact ⟨_,herror,hrow.mono fun _ hy => (hy 1 one_pos).2.2⟩


/-- Pointwise-in-space bound on the regular velocity remainder, valid
on any fixed normalized ball. The larger density ball is arbitrary. -/
theorem chartSize.physicalVelocity_on_ball
    (hfield : chartSize β q σ 1 b (physicalField β ν α r e t P m θ))
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hg : graph I θ u b₀) (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hq : 1 ≤ q) (hσ : σ < 1) (hb : 0 ≤ b)
    (hI : Icc (stamp β ν r t (-1)) (stamp β ν r t b) ⊆ I)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t b)),
      ‖V τ - coarse θ b₀ r τ (P τ)‖ ≤ ν*r^α*e*δ)
    (hR : 1 ≤ R) (D : ℝ) :
    let f := physicalField β ν α r e t P m θ
    let v := physicalVelocity β ν α r e t P V u
    ∀ᵐ s ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) D, density β f (s,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) R, ‖W y‖ ≤ coarseGrowthC R 1 σ + δ) ∧
        ∀ᵐ y : X, v s y = W y + ∫ z, (f s z - f s y) • smoothNearK 1 (y-z) := by
  dsimp only
  let f := physicalField β ν α r e t P m θ
  have hab : -1 < b := by linarith
  obtain ⟨M,_,hM⟩ := hfield.2.1
  filter_upwards [finite_physicalDensity_ae hr hν hθ hs hab hI α e P m,
    physicalVelocity_relative_ae hθ hs hg hr hν he hab hI hV m,
    hfield.2.2.1,hM] with s hd hrel hG hB
  obtain ⟨z,hz,hv⟩ := hrel
  have hf : Measurable (f s) := hfield.1.of_uncurry_left
  have hGr (L : ℝ) (hL : 1 ≤ L) : mass q (f s) 0 L 0 ≤ L^(2+σ*q) := by
    simpa only [Real.one_rpow,one_mul] using hG.2 L hL
  refine ⟨hd 0 D, fun y => (∫ x, relativeTailIntegrand 1 (f s) y x) + z,
    (measurable_relativeTailIntegral hf 1).add measurable_const, ?_, hv⟩
  intro y hy
  exact (norm_add_le _ _).trans (add_le_add
    (relativeTail_growth hq hR one_pos le_rfl hσ hf hB hGr hy).2 hz)

theorem chartSize.physicalVelocity_bound
    (hfield : chartSize β q σ 1 b (physicalField β ν α r e t P m θ))
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hg : graph I θ u b₀) (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hq : 1 ≤ q) (hσ : σ < 1) (hb : 0 ≤ b)
    (hI : Icc (stamp β ν r t (-1)) (stamp β ν r t b) ⊆ I)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t b)),
      ‖V τ - coarse θ b₀ r τ (P τ)‖ ≤ ν*r^α*e) :
    let f := physicalField β ν α r e t P m θ
    let v := physicalVelocity β ν α r e t P V u
    ∀ᵐ s ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (s,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ coarseGrowthC 33 1 σ + 1) ∧
        ∀ᵐ y : X, v s y = W y + ∫ z, (f s z - f s y) • smoothNearK 1 (y-z) :=
  hfield.physicalVelocity_on_ball hθ hs hg hr hν he hq hσ hb hI
    (V := V) (δ := 1) (by simpa only [mul_one] using hV) (by norm_num) 34


/-- Push a full-measure family of normalized statements back to the
physical time interval, including the forward half of a two-sided chart. -/
theorem ae_stamp_back {p : ℝ → Prop} (hr : 0 < r) (hν : 0 < ν)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), p (stamp β ν r t s)) :
    ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)), p τ := by
  let w := r^β/ν
  have hw : 0 < w := by unfold w; positivity
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero hw.ne')).ae (ae_imp_of_ae_restrict h)
  have ht := (measurePreserving_add_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae hs
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ht] with τ hτ
  intro hmem
  have hm : w⁻¹ * (τ + -t) ∈ Icc a b := by
    rw [mem_Icc,le_inv_mul_iff₀ hw,inv_mul_le_iff₀ hw]
    have hl : t+w*a ≤ τ := hmem.1
    have hu : τ ≤ t+w*b := hmem.2
    constructor <;> linarith only [hl,hu]
  have hn := hτ hm
  change p (t + w*(w⁻¹ * (τ + -t))) at hn
  rw [← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul,add_comm τ (-t),add_neg_cancel_left] at hn
  exact hn

/-- The coarse velocity difference is simultaneous in all child centers
within the parent ball. This also controls the forward part of a seed chart. -/
theorem chartSize.physicalCoarse_bound
    (hC : chartSize β q σ 1 b (physicalField β ν α r e t P m θ))
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hq : 1 ≤ q) (hσ : σ < 1) (hb : 0 ≤ b) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hJ : Icc (stamp β ν r t (-1)) (stamp β ν r t b) ⊆ I) :
    ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t b)),
      ∀ y : X, ‖y-P τ‖ < r →
        ‖coarse θ b₀ (μ*r) τ y - coarse θ b₀ r τ (P τ)‖ ≤ ν*r^α*e*coarseGrowthC 1 μ σ := by
  let f := physicalField β ν α r e t P m θ
  have hab : -1 < b := by linarith
  have hi := coarse_increment_on_slab hθ hs ((stamp_strictMono hr hν β t) hab) hJ
  obtain ⟨M,_,hM⟩ := hC.2.1
  apply ae_stamp_back hr hν
  filter_upwards [ae_stamp hr hν hi, hC.2.2.1, hM] with s hcoarse hG hB
  let τ := stamp β ν r t s
  have hf : Measurable (f s) := hC.1.of_uncurry_left
  have hGr (L : ℝ) (hL : 1 ≤ L) : mass q (f s) 0 L 0 ≤ L^(2+σ*q) := by
    simpa only [Real.one_rpow,one_mul] using hG.2 L hL
  intro y hy
  let x := r⁻¹ • (y-P τ)
  have hx : x ∈ ball (0:X) 1 := by
    unfold x
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
    exact hy
  have heq : P τ + r • x = y := by
    unfold x
    rw [smul_inv_smul₀ hr.ne', add_comm, sub_add_cancel]
  have htail := (relativeTail_growth hq le_rfl hμ hμ1 hσ hf hB hGr hx).2
  have hid := (hcoarse (P τ) x r μ hr hμ (ν*r^α*e)⁻¹ (m τ)).2
  have hD : 0 < ν*r^α*e := by positivity
  unfold f at htail
  rw [physicalField_eq_patch, hid, heq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hD), inv_mul_le_iff₀ hD] at htail
  exact htail


/-- The scale-comparison input of the physical descent. It holds for
all choices of the two paths allowed in the iteration. -/
theorem driftThrough_coarse {γ r₀ e₀ : ℝ} {x : X}
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hβ : 0 < β) (hν : 0 < ν) (hq : 1 ≤ q) (hσ : σ < 1)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hI : past β ν r₀ t ⊆ I) :
    driftThrough β ν α q σ γ t r₀ e₀ (coarseGrowthC 1 μ σ) μ θ (coarse θ b₀) x := by
  intro r hr hr' e he _ P m _ _ hC Q _
  have hr₀ := hr.trans_le hr'
  have hsub := (past_subset hν hr₀ (div_pos hr hr₀) ((div_le_one hr₀).mpr hr') hβ t).trans hI
  rw [div_mul_cancel₀ r hr₀.ne'] at hsub
  have hz : stamp β ν r t 0 = t := by simp [stamp]
  have h := hC.physicalCoarse_bound hθ hs hr hν he hq hσ le_rfl hμ hμ1
    (by rw [hz]; exact hsub)
  rw [hz] at h
  exact (ae_restrict_of_ae_restrict_of_subset (past_subset hν hr hμ hμ1 hβ t) h).mono
    fun τ hτ => hτ (Q τ)

/-- Data on a common set of slices of an initial chart. Neither a path
derivative nor any time regularity of the velocity enters this step. -/
theorem physical_initial_slices {M : ℝ}
    (hθ : Measurable (Function.uncurry θ)) (hu : Measurable (Function.uncurry u))
    (hs : boundedSlab I β θ b₀) (hg : graph I θ u b₀)
    (hr : 0 < r) (hν : 0 < ν) (hq : 2 ≤ q) (hab : a < b)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hM : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)),
      ∀ᵐ y : X, |θ τ y| ≤ M)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (stamp β ν r t a) (stamp β ν r t b)),
      ‖V τ - coarse θ b₀ r τ (P τ)‖ ≤ ν*r^α*δ) :
    let f := physicalField β ν α r 1 t P (fun _ => 0) θ
    let v := physicalVelocity β ν α r 1 t P V u
    ∀ᵐ s ∂volume.restrict (Icc a b),
      Measurable (f s) ∧ (∀ᵐ y : X, |f s y| ≤ M/(ν*r^α)) ∧ Measurable (v s) ∧
      (∀ i : ℕ, finitePair β q (f s) 0 (dyadic i)) ∧
      ∃ z : X, ‖z‖ ≤ δ ∧ ∀ᵐ y : X,
        v s y = (∫ x, relativeTailIntegrand 1 (f s) y x) + z + ∫ x, patchNear 1 (f s) y x := by
  dsimp only
  have hvel := physicalVelocity_relative_ae hθ hs hg hr hν one_pos hab hI
    (α := α) (P := P) (V := V) (δ := δ) (by simpa only [mul_one] using hV) (fun _ => 0)
  filter_upwards [ae_stamp hr hν hM, hvel,
    finite_physicalPairs_ae hr hν one_pos hq hθ hs hab hI α P (fun _ => 0)] with s hb hv hp
  refine ⟨measurable_physicalField_slice hθ _ _ _ _ _ _ _ _ s, ?_,
    measurable_physicalVelocity_slice hu _ _ _ _ _ _ _ _ s, fun i => hp _ _, hv⟩
  filter_upwards [affine_ae (P (stamp β ν r t s)) hr hb] with y hy
  simp only [physicalField, sub_zero, mul_one, abs_div, abs_of_pos (by positivity : 0 < ν*r^α)]
  exact div_le_div_of_nonneg_right hy (by positivity)

end PartialSQG.Iteration
