/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Normalize
public import PartialSQG.InitialChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density and pair integrability in a moving chart

We use extended nonnegative integrals for the square density. Its
transformation law is valid before its finiteness has been established.
The pair integrals of a bounded physical slice are then controlled by
this density on a fixed enlargement of the physical path.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration

open Set Filter Metric MeasureTheory
open scoped ENNReal

variable {α β ν r e t a b q R : ℝ} {θ : Scalar} {P : ℝ → X}
  {m : ℝ → ℝ} {b₀ : ℝ → X} {I : Set ℝ}

theorem lintegral_space (hr : 0 < r) (p : X) {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F (p+r • y)) = ENNReal.ofReal ((r^2)⁻¹) * ∫⁻ x, F x := by
  have hd : Module.finrank ℝ X = 2 := by simp [X, Module.finrank_prod]
  have hm : Measurable (fun x => F (p+x)) := hF.comp (measurable_const.add measurable_id)
  rw [← lintegral_map hm (measurable_const_smul r), Measure.map_addHaar_smul _ hr.ne',
    hd, abs_of_pos (by positivity : 0 < (r^2)⁻¹), lintegral_smul_measure,
    smul_eq_mul, lintegral_add_left_eq_self]

theorem lintegral_space_ball (hr : 0 < r) (p y : X) (R : ℝ)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in ball y R, F (p+r • z)) =
      ENNReal.ofReal ((r^2)⁻¹) * ∫⁻ x in ball (p+r • y) (r*R), F x := by
  have he : (ball y R).indicator (fun z => F (p+r • z)) =
      (fun z => (ball (p+r • y) (r*R)).indicator F (p+r • z)) := by
    ext z
    have hmem : p+r • z ∈ ball (p+r • y) (r*R) ↔ z ∈ ball y R := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
        ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]
    by_cases hz : z ∈ ball y R
    · rw [indicator_of_mem hz, indicator_of_mem (hmem.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (hmem.not.mpr hz)]
  rw [← lintegral_indicator measurableSet_ball, he, lintegral_space hr p
    (hF.indicator measurableSet_ball), lintegral_indicator measurableSet_ball]

theorem physicalField_eq_section (β ν α r e t : ℝ) (P : ℝ → X)
    (m : ℝ → ℝ) (θ : Scalar) (s : ℝ) :
    physicalField β ν α r e t P m θ s =
    sectionAt r (ν*r^α*e)⁻¹ (P (stamp β ν r t s))
      (m (stamp β ν r t s)) (θ (stamp β ν r t s)) := by
  funext y
  exact div_eq_inv_mul _ _

theorem measurable_physicalField (hθ : Measurable (Function.uncurry θ)) (hP : Measurable P)
    (hm : Measurable m) (β ν α r e t : ℝ) :
    Measurable (Function.uncurry (physicalField β ν α r e t P m θ)) := by
  have hu : Measurable (fun z : Z => stamp β ν r t z.1) :=
    (continuous_stamp β ν r t).measurable.comp measurable_fst
  have hx : Measurable (fun z : Z => P (stamp β ν r t z.1) + r • z.2) :=
    (hP.comp hu).add ((measurable_const_smul r).comp measurable_snd)
  exact ((hθ.comp (hu.prodMk hx)).sub (hm.comp hu)).div_const _

theorem measurable_physicalField_slice (hθ : Measurable (Function.uncurry θ))
    (β ν α r e t : ℝ) (P : ℝ → X) (m : ℝ → ℝ) (s : ℝ) :
    Measurable (physicalField β ν α r e t P m θ s) := by
  rw [physicalField_eq_section]
  exact measurable_const.mul ((hθ.of_uncurry_left.comp
    (measurable_const.add (measurable_const_smul r))).sub measurable_const)

/-- Exact spatial density scaling. The additive reference can be
arbitrary, since it disappears in each two-point difference. -/
theorem scaled_density (hr : 0 < r) (hθ : Measurable (Function.uncurry θ))
    (β ν α e t : ℝ) (P : ℝ → X) (m : ℝ → ℝ) (s : ℝ) (y : X) :
    let τ := stamp β ν r t s
    density β (physicalField β ν α r e t P m θ) (s,y) =
      ENNReal.ofReal (((ν*r^α*e)⁻¹)^2 * r^β) * density β θ (τ,P τ + r • y) := by
  let τ := stamp β ν r t s
  let A := (ν*r^α*e)⁻¹
  let p := P τ
  let F := fun z => ENNReal.ofReal (squareJump β (θ τ) (p+r • y) z)
  have hF : Measurable F :=
    ((measurable_squareJump β (show Measurable (θ τ) from hθ.of_uncurry_left)).comp
      measurable_prodMk_left).ennreal_ofReal
  have he (z : X) :
      ENNReal.ofReal (squareJump β (physicalField β ν α r e t P m θ s) y z) =
        ENNReal.ofReal (A^2 * (r^2 * r^β)) * F (p+r • z) := by
    unfold F
    rw [← ENNReal.ofReal_mul (by positivity), physicalField_eq_section]
    congr 1
    change (A * (θ τ (p+r • z)-m τ) - A * (θ τ (p+r • y)-m τ))^2 *
      len (z-y) ^ (-(2+β)) = A^2 * (r^2 * r^β) *
        ((θ τ (p+r • z)-θ τ (p+r • y))^2 *
          len (p+r • z-(p+r • y)) ^ (-(2+β)))
    rw [← mul_sub, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, ← smul_sub,
      scaled_kernel hr β]
    have hpow : 0 < r^β := by positivity
    field_simp
  dsimp only
  rw [← lintegral_squareJump, ← lintegral_squareJump]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_space hr p hF,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [show A^2 * (r^2 * r^β) * (r^2)⁻¹ = A^2 * r^β by field_simp]

theorem scaled_density_ball (hr : 0 < r) (hθ : Measurable (Function.uncurry θ))
    (β ν α e t : ℝ) (P : ℝ → X) (m : ℝ → ℝ) (s : ℝ) (y : X) (R : ℝ) :
    let τ := stamp β ν r t s
    (∫⁻ z in ball y R, density β (physicalField β ν α r e t P m θ) (s,z)) =
      ENNReal.ofReal (((ν*r^α*e)⁻¹)^2 * r^β * (r^2)⁻¹) *
        ∫⁻ x in ball (P τ+r • y) (r*R), density β θ (τ,x) := by
  dsimp only
  simp_rw [scaled_density hr hθ β ν α e t P m s]
  have hm : Measurable (fun x => density β θ (stamp β ν r t s,x)) :=
    (measurable_local_density β hθ).comp measurable_prodMk_left
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_space_ball hr _ _ _ hm,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

theorem finite_physicalDensity_ae (hr : 0 < r) (hν : 0 < ν)
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀) (hab : a < b)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (α e : ℝ) (P : ℝ → X) (m : ℝ → ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ (y : X) (R : ℝ),
      (∫⁻ z in ball y R, density β (physicalField β ν α r e t P m θ) (s,z)) < ⊤ := by
  obtain ⟨_,_,hgood⟩ := finite_energy_slices hθ hs ((stamp_strictMono hr hν β t) hab) hI
  filter_upwards [ae_stamp hr hν hgood] with s hs'
  intro y R
  rw [scaled_density_ball hr hθ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs'.2 _ _)


/-- On each true slice the power jump is integrable on the product
ball and its integral is bounded by the physical density. -/
theorem pair_le_density {M : ℝ} {Y : X} (hq : 2 ≤ q)
    (hf : Measurable (θ t)) (hM : ∀ᵐ x, |θ t x| ≤ M)
    (hd : (∫⁻ x in ball Y R, density β θ (t,x)) < ⊤) :
    finitePair β q (θ t) Y R ∧
      pair β q (θ t) Y R ≤ (2*M) ^ (q-2) * (∫⁻ x in ball Y R, density β θ (t,x)).toReal := by
  have hM' : ∀ᵐ x ∂volume.restrict (ball Y R), |θ t x| ≤ M := ae_restrict_of_ae hM
  have hi := integrable_powerJump_of_density hq hf hM' hd
  obtain ⟨hj,hj'⟩ := squareJump_le_density hf hd
  unfold finitePair IntegrableOn pair
  rw [← ball_prod_same, Measure.volume_eq_prod X X, ← Measure.prod_restrict]
  have hle := integral_mono_ae hi (hj.const_mul ((2*M)^(q-2))) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM',
      Measure.quasiMeasurePreserving_snd.ae hM'] with z hx hy
    exact powerJump_le_squareJump β hq hx hy)
  rw [integral_const_mul, integral_prod _ hj] at hle
  have hm : 0 ≤ M := by
    obtain ⟨x,hx⟩ := hM.exists
    exact (abs_nonneg _).trans hx
  exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_left hj' (by positivity))⟩


theorem finite_physicalPairs_ae (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hq : 2 ≤ q)
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀) (hab : a < b)
    (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (α : ℝ) (P : ℝ → X) (m : ℝ → ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ (y : X) (R : ℝ),
      finitePair β q (physicalField β ν α r e t P m θ s) y R := by
  obtain ⟨M,_,hgood,_⟩ := hs _ _ ((stamp_strictMono hr hν β t) hab) hI
  filter_upwards [finite_physicalDensity_ae hr hν hθ hs hab hI α e P m,
    ae_stamp hr hν hgood] with s hd hM
  let τ := stamp β ν r t s
  have hb : ∀ᵐ y, |physicalField β ν α r e t P m θ s y| ≤
      (M + |m τ|)/(ν*r^α*e) := by
    filter_upwards [affine_ae (P τ) hr hM.2] with y hy
    rw [physicalField, abs_div, abs_of_pos (by positivity : 0 < ν*r^α*e)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hy le_rfl)) (by positivity)
  intro y R
  exact (pair_le_density hq (measurable_physicalField_slice hθ _ _ _ _ _ _ _ _ s) hb (hd y R)).1


open Propagation

/-- One fixed physical ball controls all smaller moving balls on the
same compact time interval. -/
theorem slab_fixed_pair (hq : 2 ≤ q) (hθ : Measurable (Function.uncurry θ))
    (hs : boundedSlab I β θ b₀) (hab : a < b) (hI : Icc a b ⊆ I) (hR : 0 < R) :
    IntegrableOn (fun τ => pair β q (θ τ) 0 R) (Icc a b) ∧
    ∀ᵐ τ ∂volume.restrict (Icc a b), finitePair β q (θ τ) 0 R := by
  obtain ⟨M,_,hb,hd⟩ := hs _ _ hab hI
  have hm := measurable_local_density β hθ
  have hd' := hd R hR
  rw [Measure.volume_eq_prod ℝ X, setLIntegral_prod _ hm.aemeasurable] at hd'
  let D τ := (∫⁻ x in ball (0:X) R, density β θ (τ,x)).toReal
  have hi : IntegrableOn D (Icc a b) :=
    integrable_toReal_of_lintegral_ne_top hm.lintegral_prod_right'.aemeasurable hd'.ne
  have hall : ∀ᵐ τ ∂volume.restrict (Icc a b), finitePair β q (θ τ) 0 R ∧
      pair β q (θ τ) 0 R ≤ (2*M) ^ (q-2) * D τ := by
    filter_upwards [hb, ae_lt_top hm.lintegral_prod_right' hd'.ne] with τ ht ht'
    exact pair_le_density hq hθ.of_uncurry_left ht.2 ht'
  refine ⟨(hi.integrable.const_mul ((2*M)^(q-2))).mono'
    (measurable_pair hθ measurable_const β q R).aestronglyMeasurable ?_, hall.mono fun _ h => h.1⟩
  filter_upwards [hall] with τ hτ
  rw [Real.norm_of_nonneg (pair_nonneg ..)]
  exact hτ.2

theorem slab_moving_pair {a₀ b₁ D : ℝ} (hθ : Measurable (Function.uncurry θ))
    (hP : Measurable P) (hsub : Icc a b ⊆ Icc a₀ b₁)
    (hball : ∀ τ ∈ Icc a b, ball (P τ) R ⊆ ball 0 D)
    (hi : IntegrableOn (fun τ => pair β q (θ τ) 0 D) (Icc a₀ b₁))
    (hfin : ∀ᵐ τ ∂volume.restrict (Icc a₀ b₁), finitePair β q (θ τ) 0 D) :
    IntegrableOn (fun τ => pair β q (θ τ) (P τ) R) (Icc a b) ∧
    cum (fun τ => pair β q (θ τ) (P τ) R) a b ≤ cum (fun τ => pair β q (θ τ) 0 D) a₀ b₁ := by
  have hle : ∀ᵐ τ ∂volume.restrict (Icc a b), pair β q (θ τ) (P τ) R ≤
      pair β q (θ τ) 0 D := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfin,
      ae_restrict_mem measurableSet_Icc] with τ ht ht'
    exact pair_mono ht (hball τ ht')
  have hi' : IntegrableOn (fun τ => pair β q (θ τ) (P τ) R) (Icc a b) := by
    apply (hi.mono_set hsub).integrable.mono' (measurable_pair hθ hP β q R).aestronglyMeasurable
    filter_upwards [hle] with τ ht
    rw [Real.norm_of_nonneg (pair_nonneg ..)]
    exact ht
  exact ⟨hi', (integral_mono_ae hi' (hi.mono_set hsub) hle).trans
    (setIntegral_mono_set hi (ae_of_all _ fun _ => pair_nonneg ..) hsub.eventuallySubset)⟩


/-- Changing variables in the power pair, including the time Jacobian.
The factor r to the power β cancels exactly. -/
theorem physicalPair_transfer (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hab : a ≤ b)
    (hi : IntegrableOn (fun τ => pair β q (θ τ) (P τ) (r*R))
      (Icc (stamp β ν r t a) (stamp β ν r t b))) (α : ℝ) (m : ℝ → ℝ) :
    IntegrableOn (fun s => pair β q (physicalField β ν α r e t P m θ s) 0 R) (Icc a b) ∧
    cum (fun s => pair β q (physicalField β ν α r e t P m θ s) 0 R) a b =
      ((ν*r^α*e)⁻¹)^q * (r^2)⁻¹ * ν *
        cum (fun τ => pair β q (θ τ) (P τ) (r*R)) (stamp β ν r t a) (stamp β ν r t b) := by
  let A := (ν*r^α*e)⁻¹
  have hA : 0 ≤ A := by unfold A; positivity
  let F := fun τ => pair β q (θ τ) (P τ) (r*R)
  have hh : (fun s => pair β q (physicalField β ν α r e t P m θ s) 0 R) =
      fun s => A^q * (r^2)⁻¹ * r^β * F (stamp β ν r t s) := by
    funext s
    rw [physicalField_eq_section]
    exact pair_rescale hr hA _ _ _ _ _ _
  rw [hh]
  refine ⟨(integrable_stamp hr hν hab hi).integrable.const_mul _, ?_⟩
  have hab' := (stamp_strictMono hr hν β t).monotone hab
  unfold cum
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_stamp hr hν β t a b F, intervalIntegral.integral_of_le hab',
    ← integral_Icc_eq_integral_Ioc]
  change A ^ q * (r ^ 2)⁻¹ * r ^ β * _ = A ^ q * (r ^ 2)⁻¹ * ν *
    ∫ τ in Icc (stamp β ν r t a) (stamp β ν r t b), F τ
  have hpow : 0 < r^β := by positivity
  field_simp

theorem integrable_physicalPair (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hq : 2 ≤ q) (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hab : a < b) (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hP : Measurable P) (hc : ContinuousOn P (Icc (stamp β ν r t a) (stamp β ν r t b)))
    (α R : ℝ) (m : ℝ → ℝ) :
    IntegrableOn (fun s => pair β q (physicalField β ν α r e t P m θ s) 0 R) (Icc a b) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let D := |K| + |r*R| + 1
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨hi,hfin⟩ := slab_fixed_pair hq hθ hs ((stamp_strictMono hr hν β t) hab) hI hD
  have hball : ∀ τ ∈ Icc (stamp β ν r t a) (stamp β ν r t b), ball (P τ) (r*R) ⊆ ball 0 D := by
    intro τ ht z hz
    refine mem_ball.mpr ((dist_triangle z (P τ) 0).trans_lt ?_)
    rw [dist_zero_right]
    unfold D
    linarith only [hK τ ht, le_abs_self K, mem_ball.mp hz, le_abs_self (r*R)]
  exact (physicalPair_transfer hr hν he hab.le
    (slab_moving_pair hθ hP Subset.rfl hball hi hfin).1 α m).1

theorem integrable_physicalPairRatio (hr : 0 < r) (hν : 0 < ν) (he : 0 < e)
    (hq : 2 ≤ q) (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hab : a < b) (hI : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hP : Measurable P) (hc : ContinuousOn P (Icc (stamp β ν r t a) (stamp β ν r t b)))
    (α ξ b₁ : ℝ) (m : ℝ → ℝ) (i : ℕ) :
    IntegrableOn (pairRatio β q r ξ b₁ (physicalField β ν α r e t P m θ) i) (Icc a b) :=
  (integrable_physicalPair hr hν he hq hθ hs hab hI hP hc α (dyadic i) m).integrable.div_const _


/-- A single budget for every shrinking chart meeting a fixed slab and
a fixed bound for its center. Its value uses the energy of one fixed
physical ball. The radius restriction is in physical coordinates. -/
theorem exists_physicalPair_budget {a₀ b₁ : ℝ} (hν : 0 < ν) (hq : 2 ≤ q)
    (hθ : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hab : a₀ < b₁) (hI : Icc a₀ b₁ ⊆ I) (Rmax : ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (a t r : ℝ) (P : ℝ → X) (m : ℝ → ℝ), 0 < r → a < 1 →
      Measurable P → Icc (stamp β ν r t a) (stamp β ν r t 1) ⊆ Icc a₀ b₁ →
      (∀ τ ∈ Icc (stamp β ν r t a) (stamp β ν r t 1), ‖P τ‖ ≤ Rmax) →
      let f := physicalField β ν (1-β) r 1 t P m θ
      ∀ i : ℕ, r*dyadic i ≤ 8 →
        (∀ᵐ s ∂volume.restrict (Icc a 1), finitePair β q (f s) 0 (dyadic i)) ∧
        IntegrableOn (fun s => pair β q (f s) 0 (dyadic i)) (Icc a 1) ∧
        cum (fun s => pair β q (f s) 0 (dyadic i)) a 1 ≤ Q * r ^ (-2-(1-β)*q) := by
  let D := |Rmax| + 8
  let E := cum (fun τ => pair β q (θ τ) 0 D) a₀ b₁
  have hE : 0 ≤ E := integral_nonneg fun _ => pair_nonneg ..
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨hi,hfin⟩ := slab_fixed_pair hq hθ hs hab hI hD
  refine ⟨(ν⁻¹)^q * ν * E, by positivity, ?_⟩
  intro a t r P m hr ha hP hsub hpath f i hscale
  have hball : ∀ τ ∈ Icc (stamp β ν r t a) (stamp β ν r t 1),
      ball (P τ) (r*dyadic i) ⊆ ball 0 D := by
    intro τ hτ z hz
    refine mem_ball.mpr ((dist_triangle z (P τ) 0).trans_lt ?_)
    rw [dist_zero_right]
    unfold D
    linarith only [mem_ball.mp hz, hpath _ hτ, hscale, le_abs_self Rmax]
  obtain ⟨hi',hle⟩ := slab_moving_pair hθ hP hsub hball hi hfin
  obtain ⟨hit,heq⟩ := physicalPair_transfer hr hν zero_lt_one ha.le hi' (1-β) m
  have hg := finite_physicalPairs_ae hr hν zero_lt_one hq hθ hs ha
    (hsub.trans hI) (1-β) P m
  refine ⟨hg.mono fun _ h => h 0 _, hit, heq.trans_le ?_⟩
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  change ((ν * r^(1-β) * 1)⁻¹)^q * (r^2)⁻¹ * ν * E =
    (ν⁻¹)^q * ν * E * r ^ (-2-(1-β)*q)
  rw [mul_one, Real.inv_rpow (by positivity), Real.mul_rpow hν.le (by positivity),
    ← Real.rpow_mul hr.le, Real.inv_rpow hν.le, Real.rpow_sub hr, Real.rpow_neg hr.le,
    Real.rpow_two]
  have hνq : 0 < ν^q := by positivity
  have hrq : 0 < r^((1-β)*q) := by positivity
  field_simp

end PartialSQG.Iteration
