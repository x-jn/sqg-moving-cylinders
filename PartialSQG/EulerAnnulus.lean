/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EulerWindow
public import PartialSQG.KernelAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Annular speed differences from scalar dissipation

For a signed vector kernel of zero mean, use the scalar itself in the
fractional difference energy. A spatial Cauchy–Schwarz estimate first
freezes a reference value and then averages over that reference.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {β ν ξ b δ c r M K t C : ℝ} {θ : Scalar} {J : Set ℝ} {U : Set X}
  {V : ℝ → EulerDrift} {x y : X} {z : Z}

/-- Embed the scalar isometrically in the product plane for the spatial
difference estimates used by the speed argument. -/
def eulerScalar (θ : Scalar) : Vector := fun t x => (θ t x,0)

theorem eulerScalar_norm (θ : Scalar) (t : ℝ) (x y : X) :
    ‖eulerScalar θ t x - eulerScalar θ t y‖ = |θ t x - θ t y| := by
  simp [Prod.norm_def,eulerScalar,Real.norm_eq_abs]

theorem eulerScalar_pair (β : ℝ) (θ : Scalar) (t : ℝ) (x y : X) :
    ENNReal.ofReal (speedPair β (eulerScalar θ) ((t,x),y)) =
      dissipationValue β θ (t,x,y) := by
  simp only [speedPair,speedKernel,eulerScalar_norm,sq_abs,dissipationValue]

/-- Finiteness of the original scalar difference energy is sufficient
for all uses of Fubini below. -/
theorem eulerScalar_integrable (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t,x,y)) ≠ ∞) :
    IntegrableOn (speedPair β (eulerScalar θ)) ((J ×ˢ U) ×ˢ univ) := by
  have hm : Measurable (speedPair β (eulerScalar θ)) := by
    have he : Measurable (Function.uncurry (eulerScalar θ)) := hθ.prodMk measurable_const
    have h₁ : Measurable (fun p : Z × X => eulerScalar θ p.1.1 p.1.2) :=
      he.comp measurable_fst
    have h₂ : Measurable (fun p : Z × X => eulerScalar θ p.1.1 p.2) :=
      he.comp (measurable_fst.fst.prodMk measurable_snd)
    exact ((h₁.sub h₂).norm.pow_const (2 : ℕ)).div
      ((measurable_fst.snd.dist measurable_snd).pow_const (2 + β))
  let f (p : Z × X) := ENNReal.ofReal (speedPair β (eulerScalar θ) p)
  have hf : Measurable f := hm.ennreal_ofReal
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (fun _ => speedKernel_nonneg _ _ _ _))).mpr ?_⟩
  change (∫⁻ p in (J ×ˢ U) ×ˢ (univ : Set X), f p) < ∞
  rw [Measure.volume_eq_prod Z X,← Measure.restrict_prod_eq_prod_univ,
    Measure.volume_eq_prod ℝ X,← Measure.prod_restrict,
    lintegral_prod f hf.aemeasurable,lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  simp only [f,eulerScalar_pair]
  exact lt_top_iff_ne_top.mpr hE

/-- The jump under doubling has an annular representation. Only cancellation,
an upper support radius and an inverse area bound are needed. -/
def eulerAnnulus (V : ℝ → EulerDrift) (θ : Scalar) (K r t : ℝ) (x : X) : Prop :=
  ∃ W : X → X, IntegrableOn W (ball x (2 * r)) ∧
    (∫ y in ball x (2 * r), W y) = 0 ∧
    (∀ y ∈ ball x (2 * r), ‖W y‖ ≤ K / r ^ 2) ∧
    speedJump V r t x = ∫ y in ball x (2 * r), θ t y • W y

private theorem euler_ball_area (hr : 0 < r) (x : X) :
    0 < volume.real (ball x (2 * r)) := by
  rw [← ball_prod_same x.1 x.2,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_ball (by positivity),Real.volume_real_ball (by positivity)]
  positivity

private theorem euler_integral_sq {G : X → X} {d : X → ℝ}
    (hr : 0 < r) (hG : IntegrableOn G (ball x (2 * r)))
    (hd : IntegrableOn d (ball x (2 * r))) (hpt : ∀ y ∈ ball x (2 * r), ‖G y‖^2 ≤ d y) :
    ‖∫ y in ball x (2 * r), G y‖ ^ 2 ≤
      volume.real (ball x (2 * r)) * ∫ y in ball x (2 * r), d y := by
  let B := ball x (2 * r)
  let m := volume.real B
  have hm : 0 < m := euler_ball_area hr x
  have hi : IntegrableOn (fun _ : X => m⁻¹) B :=
    integrableOn_const measure_ball_lt_top.ne
  have hi' : (∫ _ in B, m⁻¹) = 1 := by
    rw [setIntegral_const,smul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  have hG' : IntegrableOn (fun y => m⁻¹ • (m • G y)) B := by
    simpa only [smul_smul,inv_mul_cancel₀ hm.ne',one_smul] using hG
  have h := speed_jensen (G := fun y => m • G y) hi.integrable hi' hG'.integrable
    (hd.integrable.const_mul m) (by
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := x) (ε := 2 * r))] with y hy
      refine ⟨by positivity,?_⟩
      rw [norm_smul,Real.norm_of_nonneg hm.le,mul_pow,← mul_assoc,pow_two m,inv_mul_cancel_left₀ hm.ne']
      exact mul_le_mul_of_nonneg_left (hpt y hy) hm.le)
  simpa only [smul_smul,inv_mul_cancel₀ hm.ne',one_smul,integral_const_mul] using h

/-- The zero-mean vector weight acts on scalar oscillation around any
reference point in the ball. Averaging these estimates over the reference
point removes the full area factor. -/
theorem eulerAnnulus.spatial (h : eulerAnnulus V θ K r t x)
    (hr : 0 < r) (hβ : 0 ≤ β) (ht : Measurable (θ t))
    (hm : ∀ᵐ y, |θ t y| ≤ M)
    (hi : ∀ᵐ y ∂volume.restrict (ball x (2*r)), Integrable (speedKernel β (eulerScalar θ t) y))
    (he : IntegrableOn (speedEnergy β (eulerScalar θ t)) (ball x (2*r))) :
    ‖speedJump V r t x‖ ^ 2 ≤ K^2 * 4 ^ (2+β) * r ^ (β-2) *
      ∫ y in ball x (2*r), speedEnergy β (eulerScalar θ t) y := by
  let B := ball x (2*r)
  let d := K^2 * 4 ^ (2+β) * r ^ (β-2)
  let m := volume.real B
  let v := eulerScalar θ t
  have hm' : 0 < m := euler_ball_area hr x
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : (K / r^2)^2 * (4*r) ^ (2+β) = d := by
    have heq : r ^ (2+β) = r^2 * r^2 * r ^ (β-2) := by
      rw [← Real.rpow_ofNat r 2,← Real.rpow_add hr,← Real.rpow_add hr]
      congr 1
      ring
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,heq]
    unfold d
    field_simp
  obtain ⟨W,hW,hW0,hWb,hjump⟩ := h
  have hθW : IntegrableOn (fun y => θ t y • W y) B := by
    exact hW.integrable.bdd_smul M ht.aestronglyMeasurable
      (ae_restrict_of_ae (hm.mono fun _ h => by rwa [Real.norm_eq_abs]))
  have hpt (y : X) (hy : y ∈ B) (hiy : Integrable (speedKernel β v y)) :
      ‖speedJump V r t x‖ ^ 2 ≤ m * (d * speedEnergy β v y) := by
    let G (z) := (θ t z - θ t y) • W z
    have hyW : IntegrableOn (fun z => θ t y • W z) B := hW.integrable.smul (θ t y)
    have hG : IntegrableOn G B := by
      simp only [G,sub_smul]
      exact hθW.integrable.sub hyW.integrable
    have hI : (∫ z in B, G z) = speedJump V r t x := by
      simp only [G,sub_smul]
      rw [integral_sub hθW.integrable hyW.integrable,integral_smul]
      simp only [B,hW0,smul_zero,sub_zero,hjump]
    rw [← hI]
    calc
      _ ≤ m * ∫ z in B, d * speedKernel β v y z := by
        apply euler_integral_sq hr hG (hiy.integrableOn.integrable.const_mul d)
        intro z hz
        have hθz := speedKernel_local (v := v) hβ hy hz
        rw [show ‖v y - v z‖ = |θ t z - θ t y| by
          rw [abs_sub_comm]; exact eulerScalar_norm θ t y z] at hθz
        rw [show G z = (θ t z - θ t y) • W z from rfl,norm_smul,
          Real.norm_eq_abs,mul_pow,← hd',mul_comm (|θ t z - θ t y|^2),mul_assoc]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hWb _ hz) 2) hθz
          (sq_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hiy (.of_forall (speedKernel_nonneg β v y))) hd) hm'.le
  have hcomp : (∫ _ in B, ‖speedJump V r t x‖^2) ≤
      ∫ y in B, m * (d * speedEnergy β v y) := by
    refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
      ((he.integrable.const_mul _).const_mul _) ?_
    filter_upwards [hi,ae_restrict_mem (measurableSet_ball (x := x) (ε := 2*r))]
      with y hy hy' using hpt y hy' hy
  rw [setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hcomp
  exact le_of_mul_le_mul_left hcomp hm'

/-- The space-time mass uses only the scalar and the local slab.
The second spatial integration in its density extends over the plane. -/
def eulerJumpMass (β : ℝ) (θ : Scalar) (J : Set ℝ) (U : Set X) :=
  speedMass (speedDensity β (eulerScalar θ) (interior (J ×ˢ U)))

theorem eulerJumpMass_finite (hθ : Measurable (Function.uncurry θ))
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t,x,y)) ≠ ∞) :
    IsFiniteMeasure (eulerJumpMass β θ J U) :=
  speedDensity_finite isOpen_interior.measurableSet
    ((eulerScalar_integrable hθ hE).mono_set (Set.prod_mono interior_subset Subset.rfl))

theorem eulerAnnulus.integrated (hβ : 0 ≤ β) (hr : 0 < r)
    (hθ : Measurable (Function.uncurry θ))
    (hm : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M)
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t,x,y)) ≠ ∞)
    (hsub : ball z (10*r) ⊆ interior (J ×ˢ U)) (hnear : (t,x) ∈ ball z (4*r))
    (ha : ∀ᵐ s ∂volume.restrict J, eulerAnnulus V θ K r s x) :
    (∫ s in Icc t (t+r), ‖speedJump V r s x‖^2) ≤
      K^2 * 4 ^ (2+β) * r ^ (β-2) * (eulerJumpMass β θ J U).real (ball z (10*r)) := by
  let Ω := interior (J ×ˢ U)
  let I := Icc t (t+r)
  let B := ball x (2*r)
  let μ := (volume.restrict I).prod (volume.restrict B)
  let f := eulerScalar θ
  have hIB : I ×ˢ B ⊆ Ω := (speed_cylinder_subset hr hnear).trans hsub
  have hIJ : I ⊆ J := fun s hs =>
    (interior_subset (hIB (show (s,x) ∈ I ×ˢ B from
      ⟨hs,mem_ball_self (by positivity)⟩))).1
  have hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ) :=
    (eulerScalar_integrable hθ hE).mono_set (Set.prod_mono interior_subset Subset.rfl)
  have hi : Integrable (speedPair β f) (μ.prod (volume : Measure X)) := by
    unfold μ
    rw [Measure.prod_restrict,Measure.restrict_prod_eq_prod_univ]
    exact hp.mono_set (Set.prod_mono hIB Subset.rfl)
  have hki : ∀ᵐ p ∂μ, Integrable (speedKernel β (f p.1) p.2) := hi.prod_right_ae
  have hei : Integrable (fun p => speedEnergy β (f p.1) p.2) μ := hi.integral_prod_left
  have hkd : ∀ᵐ s ∂volume.restrict I, ∀ᵐ y ∂volume.restrict B,
      Integrable (speedKernel β (f s) y) := Measure.ae_ae_of_ae_prod hki
  have hed : ∀ᵐ s ∂volume.restrict I, IntegrableOn (speedEnergy β (f s)) B := hei.prod_right_ae
  refine speed_integrated_jump (speedDensity_integrable isOpen_interior.measurableSet hp)
    (speedDensity_nonneg β f Ω) hr (by positivity) hnear ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hIJ hm,
    ae_restrict_of_ae_restrict_of_subset hIJ ha,hkd,hed,
    ae_restrict_mem (measurableSet_Icc (a := t) (b := t+r))] with s hms has hks hes hs
  have hd : (∫ y in B, speedDensity β f Ω (s,y)) = ∫ y in B, speedEnergy β (f s) y := by
    refine setIntegral_congr_fun measurableSet_ball ?_
    intro y hy
    exact Set.indicator_of_mem (hIB (show (s,y) ∈ I ×ˢ B from ⟨hs,hy⟩)) _
  rw [hd]
  exact has.spatial hr hβ (hθ.comp (measurable_prodMk_left (x := s))) hms hks hes

/-- The actual annular test kernel of the prescribed smoothed SQG drift. -/
def coarseJumpK (r : ℝ) (x y : X) : X :=
  smoothTailK r (x-y) - smoothTailK (2*r) (x-y)

theorem coarseJumpK_outer (hr : 0 < r) (hy : y ∉ ball x (2*r)) :
    coarseJumpK r x y = 0 := by
  have h : 2*r ≤ len (x-y) := by
    apply le_trans _ (norm_le_len _)
    rw [← dist_eq_norm,dist_comm x y]
    exact not_lt.mp (fun h => hy (mem_ball.mpr h))
  rw [coarseJumpK,smoothTailK_outer hr (by linarith : r ≤ len (x-y)),
    smoothTailK_outer (by positivity) h,sub_self]

theorem coarseJumpK_bound (hr : 0 < r) (x y : X) : ‖coarseJumpK r x y‖ ≤ 4 / r^2 := by
  by_cases h : len (x-y) ≤ r/2
  · rw [coarseJumpK,smoothTailK_zero hr h,
      smoothTailK_zero (by positivity) (by linarith : len (x-y) ≤ 2*r/2),sub_zero,norm_zero]
    positivity
  have hw : |tailWeight r (x-y) - tailWeight (2*r) (x-y)| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := tailWeight_bounds r (x-y)
    obtain ⟨h₃,h₄⟩ := tailWeight_bounds (2*r) (x-y)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [coarseJumpK,smoothTailK,smoothTailK,← sub_smul,norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  apply (norm_kernel_le (x-y)).trans
  apply (Real.rpow_le_rpow_of_nonpos (half_pos hr) (not_le.mp h).le
    (by norm_num : (-2 : ℝ) ≤ 0)).trans_eq
  rw [Real.rpow_neg (half_pos hr).le,Real.rpow_two]
  field_simp
  norm_num

private theorem coarseJumpK_diff (r : ℝ) (x y : X) :
    coarseJumpK r x y =
    (smoothTailK r (x-y) - farK (-y)) - (smoothTailK (2*r) (x-y) - farK (-y)) :=
  (sub_sub_sub_cancel_right _ _ _).symm

theorem coarseJumpK_integrable (hr : 0 < r) (x : X) : Integrable (coarseJumpK r x) := by
  exact ((integrable_smoothTailK_sub hr x).sub
    (integrable_smoothTailK_sub (by positivity : 0 < 2*r) x)).congr
      (Eventually.of_forall fun y => (coarseJumpK_diff r x y).symm)

theorem coarseJumpK_cancellation (hr : 0 < r) (x : X) : (∫ y, coarseJumpK r x y) = 0 := by
  have h : 0 < 2*r := by positivity
  simp_rw [coarseJumpK_diff]
  rw [integral_sub (integrable_smoothTailK_sub hr x) (integrable_smoothTailK_sub h x),
    integral_smoothTailK_sub_eq_zero hr,integral_smoothTailK_sub_eq_zero h,sub_zero]

variable {d : ℝ → X}

theorem coarse_speedJump (hr : 0 < r) (ht : Measurable (θ t)) (hM : 0 ≤ M)
    (hm : ∀ᵐ y, |θ t y| ≤ M) (d : ℝ → X) (x : X) :
    speedJump (coarse θ d) r t x = ∫ y, θ t y • coarseJumpK r x y := by
  have h : 0 < 2*r := by positivity
  rw [speedJump,coarse,coarse,add_sub_add_left_eq_sub,
    ← integral_sub (integrable_coarseIntegrand hr ht hM hm x)
      (integrable_coarseIntegrand h ht hM hm x)]
  simp_rw [coarseIntegrand,← smul_sub,← coarseJumpK_diff]

theorem coarse_annulus (hr : 0 < r) (ht : Measurable (θ t)) (hM : 0 ≤ M)
    (hm : ∀ᵐ y, |θ t y| ≤ M) (d : ℝ → X) (x : X) :
    eulerAnnulus (coarse θ d) θ 4 r t x := by
  refine ⟨coarseJumpK r x,(coarseJumpK_integrable hr x).integrableOn,?_,
    fun y _ => coarseJumpK_bound hr x y,?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy => coarseJumpK_outer hr hy)]
    exact coarseJumpK_cancellation hr x
  · rw [coarse_speedJump hr ht hM hm]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [coarseJumpK_outer hr hy,smul_zero]

variable {S : Set Z} {σ A : ℝ}

/-- Uniform local speed near Hausdorff-almost every point. A time
representative is needed only for the jump, since the spatially constant
velocity cancels. -/
theorem coarse_speed_local_ae (hβ : 2/3 ≤ β) (hβ' : β < 1)
    (hθ : Measurable (Function.uncurry θ)) (hM : 0 ≤ M)
    (hm : ∀ᵐ u ∂volume.restrict J, ∀ᵐ y ∂volume, |θ u y| ≤ M)
    (hE : (∫⁻ t in J, ∫⁻ x in U, ∫⁻ y, dissipationValue β θ (t,x,y)) ≠ ∞)
    (hsub : S ⊆ interior (J ×ˢ U))
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hgap : σ < 2 - 2 * β)
    (hspike : ∀ z ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u,y) ∈ ball z (4*r) →
      ∃ F : ℝ → X, F u = speedJump (coarse θ d) r u y ∧
        (∀ᵐ s ∂volume.restrict (Icc u (u+r)), F s = speedJump (coarse θ d) r s y) ∧
        ∀ s ∈ Icc u (u+r), ∀ s' ∈ Icc u (u+r),
          ‖F s - F s'‖ ≤ C * r ^ (-1-σ) * |s-s'|)
    (hlog : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ S, ∀ᵐ s, ∀ y,
      (s,y) ∈ ball z (4*r) → ‖coarse θ d r s y‖ ≤ A * Real.log (Real.exp 1 / r)) :
    ∀ᵐ z ∂Measure.hausdorffMeasure (5-3*β), z ∈ S →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ s, ∀ y,
        (s,y) ∈ ball z (4*r) → ‖coarse θ d r s y‖ ≤ L := by
  have hβ₀ : 0 ≤ β := by linarith only [hβ]
  obtain ⟨ℓ,hℓ,hℓ'⟩ := exists_between
    (show 3 - β + σ < 5 - 3 * β by linarith only [hgap])
  let γ := (ℓ - (3-β+σ)) / 3
  have hγ : 0 < γ := div_pos (sub_pos.mpr hℓ) (by norm_num)
  have : IsFiniteMeasure (eulerJumpMass β θ J U) := eulerJumpMass_finite hθ hE
  have hden := density_bound_ae (eulerJumpMass β θ J U)
    (by linarith only [hℓ,hβ',hσ] : 0 < ℓ) hℓ' (by norm_num : (0:ℝ) < 10)
  let D := max C (max A (4^2 * 4 ^ (2+β)))
  have hd : C ≤ D := le_max_left _ _
  have hd' : A ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd'' : 4^2 * 4 ^ (2+β) ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  filter_upwards [hden] with z hz
  intro hs
  refine speed_local_at_ae (β := β) (hC.trans hd) hσ hγ (by unfold γ; linarith only [hℓ]) hz ?_ ?_ ?_
  · obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp isOpen_interior z (hsub hs)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < a/10 by positivity)] with r hr
    intro u y hu
    have hr' : 0 < r := hr.1
    have hball' : ball z (10*r) ⊆ interior (J ×ˢ U) :=
      (ball_subset_ball (by linarith only [hr.2] : 10*r ≤ a)).trans hball
    have hAnn : ∀ᵐ t ∂volume.restrict J, eulerAnnulus (coarse θ d) θ 4 r t y :=
      hm.mono fun t ht => coarse_annulus hr' (hθ.comp (measurable_prodMk_left (x := t))) hM ht d y
    exact (eulerAnnulus.integrated hβ₀ hr' hθ hm hE hball' hu hAnn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd'' (by positivity))
        measureReal_nonneg)
  · filter_upwards [hspike z hs,self_mem_nhdsWithin] with r hr hr'
    filter_upwards [hr] with u hu
    intro y hy
    obtain ⟨F,hf,hf',hl⟩ := hu y hy
    refine ⟨F,hf,hf',fun s h s' h' => (hl s h s' h').trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (le_of_lt hr') _)) (abs_nonneg _)
  · filter_upwards [hlog,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr h
    filter_upwards [hr z hs] with s hsy
    intro y hy
    have hl : 0 ≤ Real.log (Real.exp 1 / r) := Real.log_nonneg
      ((one_le_div h.1).mpr (h.2.le.trans (Real.one_le_exp (by norm_num))))
    exact (hsy y hy).trans (mul_le_mul_of_nonneg_right hd' hl)

variable {I : Set ℝ} {v : Vector} {a₀ a₁ R ρ : ℝ}

/-- All small-scale Euler problems share a logarithmic speed constant
on a fixed spatial ball and time slab. -/
theorem coarse_euler_log (hθ : Measurable (Function.uncurry θ)) (hd : Measurable d)
    (hs : boundedSlab I β θ d) (hg : graph I θ v d)
    (ha : a₀ < a₁) (hI : Icc a₀ a₁ ⊆ I) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L : ℝ,
      EulerBounds (coarse θ d r) (coarseD θ r) a₀ a₁ 0 (R+1)
        (C * Real.log (Real.exp 1 / r)) L := by
  obtain ⟨m,hm,hB⟩ := coarse_eulerBounds hθ hd hs hg ha hI
  let W := m + 24 * tailGradC * m * (R+1)
  have hm' := zero_le_one.trans hm
  have hD := tailGradC_pos
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨W + 96*m,by positivity,?_⟩
  intro r hr hr'
  have h₁ := hB r hr hr' 0 (R+1) (by positivity)
  have hl : 1 ≤ Real.log (Real.exp 1 / r) := by
    rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp]
    linarith only [Real.log_nonpos hr.le hr']
  have hl' : Real.log (4/r) ≤ 4 * Real.log (Real.exp 1 / r) := by
    rw [Real.log_div (Real.exp_pos _).ne' hr.ne',Real.log_exp,
      Real.log_div (by norm_num : (4:ℝ) ≠ 0) hr.ne']
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num),
      Real.log_nonpos hr.le hr']
  have hle : m + 24 * tailGradC * m * (‖(0:X)‖ + (R+1)) + 24 * m * Real.log (4/r) ≤
      (W + 96*m) * Real.log (Real.exp 1 / r) := by
    rw [norm_zero,zero_add]
    change W + 24 * m * Real.log (4/r) ≤ _
    linarith only [le_mul_of_one_le_right hW hl,mul_le_mul_of_nonneg_left hl' hm']
  refine ⟨_,h₁.speed_nonneg.trans hle,h₁.lip_nonneg,h₁.speed_int,h₁.grad_int,?_⟩
  exact h₁.good.mono fun _ h x hx => ⟨(h x hx).1.trans hle,(h x hx).2⟩

theorem eulerSpan_tendsto (hβ : 0 < β) (ν : ℝ) :
    Tendsto (eulerSpan β ν) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun r : ℝ => 2 * r ^ β / ν) _ _
  simpa only [mul_zero,zero_div] using
    ((hi.rpow_const_nhds_zero hβ).const_mul 2).div_const ν

theorem euler_motion_tendsto (hβ : 0 < β) (ν C : ℝ) :
    Tendsto (fun r : ℝ => C * Real.log (Real.exp 1/r) * eulerSpan β ν r)
      (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((hi.rpow_const_nhds_zero hβ).sub
    (tendsto_log_mul_rpow_nhdsGT_zero hβ)).const_mul (C*2/ν)
  rw [sub_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.log_div (Real.exp_pos _).ne' (show 0 < r from hr).ne',Real.log_exp,eulerSpan]
  ring

/-- A fixed margin in space-time accommodates all small cylinders, their
transported centers and the auxiliary balls used in the counting argument. -/
theorem coarse_window_of_slab (hβ : 0 < β) (hν : 0 < ν) (hξ : 0 < ξ) (hb : 0 < b)
    (ha : a₀ < a₁) (hρ : 0 < ρ)
    (hmargin : thickening ρ S ⊆ Icc a₀ a₁ ×ˢ ball (0 : X) R)
    (hB : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ L : ℝ,
      EulerBounds (coarse θ d r) (coarseD θ r) a₀ a₁ 0 (R+1)
        (A * Real.log (Real.exp 1 / r)) L) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      eulerWindowBounds S (Icc a₀ a₁) (ball 0 (R+2)) (coarse θ d r) (coarse θ d)
        β ν ξ b r (A * Real.log (Real.exp 1 / r)) 0 ∧
      ∀ z ∈ S, ∀ᵐ s, ∀ y, (s,y) ∈ ball z (4*r) →
        ‖coarse θ d r s y‖ ≤ A * Real.log (Real.exp 1 / r) := by
  have hl := (sliceCutoff_tendsto hβ hξ hb).mono_right nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    (eulerSpan_tendsto hβ ν).eventually_lt_const (half_pos hρ),
    (euler_motion_tendsto hβ ν A).eventually_lt_const zero_lt_one,
    hl.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    Ioo_mem_nhdsGT (show 0 < ρ/4 by positivity)] with r hr hspan hmotion hcut hsmall
  have hr' : 0 < r := hr.1
  have hs : 0 < eulerSpan β ν r := by unfold eulerSpan; positivity
  obtain ⟨L,hE⟩ := hB r hr.1 hr.2.le
  have hR : ball (0 : X) R ⊆ ball 0 (R+1) := ball_subset_ball (by linarith)
  constructor
  · intro t hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
    have hi : uIcc (t - eulerSpan β ν r) (t + eulerSpan β ν r) ⊆ Icc a₀ a₁ := by
      intro s hs'
      rw [uIcc_of_le (by linarith)] at hs'
      have hst : dist (s,x) (t,x) ≤ eulerSpan β ν r := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq]
        exact max_le (abs_le.mpr ⟨by linarith [hs'.1],by linarith [hs'.2]⟩) hs.le
      have hsn : (s,x) ∈ thickening ρ S := mem_thickening_iff.mpr
        ⟨z,hz,(dist_triangle (s,x) (t,x) z).trans_lt
          (by linarith only [hst,hxz,hsmall.2,hspan,hρ])⟩
      exact (hmargin hsn).1
    refine ⟨?_,0,R+1,L,coarseD θ r,hE.subinterval
      (by rw [uIcc_of_le ha.le]; exact hi),?_,?_,?_⟩
    · intro s hs'
      apply hi
      have hs₀ : 0 ≤ r ^ β / ν := by positivity
      exact mem_uIcc.mpr (.inl ⟨hs'.1,hs'.2.trans
        ((sub_le_self t hs₀).trans (le_add_of_nonneg_right hs.le))⟩)
    · intro y hy
      have hy' := mem_ball.mp (hmargin (thickening_mono
        (by linarith only [hsmall.2,hρ] : r ≤ ρ) S hy)).2
      exact add_lt_add hy' hmotion
    · intro y hy x hx
      exact mem_ball.mpr ((dist_triangle x y (0:X)).trans_lt
        (by linarith only [mem_closedBall.mp hx,mem_ball.mp hy,hcut]))
    · exact Eventually.of_forall fun _ _ _ => by simp
  · intro z hz
    have hgood := hE.good
    rw [uIcc_of_le ha.le] at hgood
    filter_upwards [ae_imp_of_ae_restrict hgood] with s hs'
    intro y hy
    have hnear : (s,y) ∈ thickening ρ S := mem_thickening_iff.mpr
      ⟨z,hz,(mem_ball.mp hy).trans (by linarith only [hsmall.2])⟩
    obtain ⟨ht,hy'⟩ := hmargin hnear
    exact (hs' ht y (hR hy')).1

/-- The time estimate for jumps is the remaining temporal input in the
count. The exponent permits a logarithmic loss on the derivative. -/
def coarseTimeEstimate (S : Set Z) (θ : Scalar) (d : ℝ → X) (β : ℝ) : Prop :=
  ∃ C σ : ℝ, 0 ≤ C ∧ 0 ≤ σ ∧ σ < 2 - 2 * β ∧
  ∀ z ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u,y) ∈ ball z (4*r) →
      ∃ F : ℝ → X, F u = speedJump (coarse θ d) r u y ∧
        (∀ᵐ s ∂volume.restrict (Icc u (u+r)), F s = speedJump (coarse θ d) r s y) ∧
        ∀ s ∈ Icc u (u+r), ∀ s' ∈ Icc u (u+r),
          ‖F s - F s'‖ ≤ C * r ^ (-1-σ) * |s-s'|

/-- The one-slice regularity criterion is the remaining local regularity
input. Its scale threshold may depend on the speed constant. -/
def coarseTubeEstimate (S : Set Z) (θ : Scalar) (d : ℝ → X) (β ν : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ ξ b δ c : ℝ, 0 < ξ ∧ 0 < b ∧ 0 < δ ∧ 0 < c ∧ c ≤ 2 / ν ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      eulerTubeCriterion S θ (coarse θ d r) β ν ξ b δ c r (A * Real.log (Real.exp 1 / r))

/-- Compact-region reduction based on the actual truncated SQG kernel.
Only time control of annular scalar tests and the one-slice regularity
criterion are external analytic estimates. -/
theorem coarse_region_bounds (hβ : 2/3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (hθ : Measurable (Function.uncurry θ)) (hd : Measurable d)
    (hs : boundedSlab I β θ d) (hg : graph I θ v d)
    (ha : a₀ < a₁) (hI : Icc a₀ a₁ ⊆ I) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hmargin : thickening ρ S ⊆ Icc a₀ a₁ ×ˢ ball (0 : X) R)
    (hS : S ⊆ singular I β θ) (hbd : Bornology.IsBounded S)
    (hjump : coarseTimeEstimate S θ d β) (ht : coarseTubeEstimate S θ d β ν) :
    Measure.hausdorffMeasure (5 - 3 * β) S = 0 ∧ upperBoxDim S ≤ 5 - 3 * β ∧
      ∀ᵐ t ∂volume, zeroContentX (trace S t) (4 - 3 * β) := by
  have hβ₀ : 0 < β := by linarith only [hβ]
  let J := Icc a₀ a₁
  let U := ball (0:X) (R+2)
  obtain ⟨M,hM,hm,he⟩ := hs a₀ a₁ ha hI
  have hme : ∀ᵐ t ∂volume.restrict J, ∀ᵐ y ∂volume, |θ t y| ≤ M := hm.mono fun _ h => h.2
  have hE := dissipation_finite_of_euclidean β θ J U hβ₀ hθ (he (R+2) (by positivity))
  have hsub : S ⊆ interior (J ×ˢ U) := by
    apply (self_subset_thickening hρ S).trans
    apply interior_maximal _ isOpen_thickening
    exact hmargin.trans (Set.prod_mono Subset.rfl (ball_subset_ball (by linarith : R ≤ R+2)))
  obtain ⟨A,hA,hB⟩ := coarse_euler_log hθ hd hs hg ha hI hR
  obtain ⟨ξ,b,δ,c,hξ,hb,hδ,hc,hcν,htube⟩ := ht A hA
  have hw := coarse_window_of_slab hβ₀ hν hξ hb ha hρ hmargin hB
  have hlog := hw.mono fun _ h => h.2
  obtain ⟨C,σ,hC,hσ,hgap,hspike⟩ := hjump
  have hl := coarse_speed_local_ae hβ hβ' hθ (zero_le_one.trans hM)
    hme hE hsub hC hσ hgap hspike hlog
  let Bad r := eulerBadAnchors S (coarse θ d r) β ν c r (A * Real.log (Real.exp 1 / r))
  have hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, ∀ T ⊆ Prod.mk t ⁻¹' Bad r,
      failedWindow β ν ξ b δ 1 θ J U r t T := by
    filter_upwards [self_mem_nhdsWithin,hw,htube] with r hr hw' ht'
    exact failedWindow_of_euler hS hν hr hw'.1 ht'
  have hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ S, ∀ w ∈ ball z r, w ∉ Bad r →
      avoidsInTubeApprox (coarse θ d) β c r 0 w z := by
    filter_upwards [self_mem_nhdsWithin,hw] with r hr hw'
    exact avoidance_of_euler hν hr hcν hw'.1
  obtain ⟨k,hk,hnear⟩ := speed_log_anchors_approx hβ'.le hA le_rfl hc hlog hgood
  have hdim := dimensions_of_failedWindows hbd hβ hβ' hν hξ hb hδ zero_lt_one hk hθ hme hE
    (B := Bad) (by
      filter_upwards [hf] with r hf'
      exact fun t => hf' t _ (preimage_mono interior_subset)) hnear (by
      filter_upwards [hl] with z hz
      intro hzs
      obtain ⟨m,hmp,hm'⟩ := hz hzs
      exact speed_local_anchors_approx hβ'.le hmp le_rfl hc hm'
        (hgood.mono fun _ h => h z hzs))
  refine ⟨hdim.1,hdim.2.1,?_⟩
  have hsec := sections_of_failedWindows (fun t => Prod.mk t ⁻¹' S)
    hβ hβ' hν hξ hb hδ zero_lt_one (lt_min zero_lt_one hc) hθ hme hE (by
      filter_upwards [hf,hgood,self_mem_nhdsWithin] with r hf' hg' hr
      exact fun t => hf' t _ (section_subset_of_avoidance hc hr hg' t))
  filter_upwards [hsec.1] with t h
  apply zero_content_of_ratio
  rw [show 2 - (4 - 3 * β) = 3 * β - 2 by ring]
  exact h

/-- Extract the required slab and enlarged box from a compact region
in an arbitrary open interval. -/
theorem euler_compact_margin (ho : IsOpen I) (hi : OrdConnected I)
    (hc : IsCompact S) (hn : S.Nonempty) (hsub : S ⊆ I ×ˢ univ) :
    ∃ a b R ρ : ℝ, a < b ∧ Icc a b ⊆ I ∧ 0 < R ∧ 0 < ρ ∧
      thickening ρ S ⊆ Icc a b ×ˢ ball (0 : X) R := by
  obtain ⟨p,hp,hp'⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
  obtain ⟨q,hq,hq'⟩ := hc.exists_isMaxOn hn continuous_fst.continuousOn
  obtain ⟨δ,hδ,hpI⟩ := Metric.isOpen_iff.mp ho p.1 (hsub hp).1
  obtain ⟨η,hη,hqI⟩ := Metric.isOpen_iff.mp ho q.1 (hsub hq).1
  let a := p.1 - δ/2
  let b := q.1 + η/2
  have ha : a ∈ I := by
    apply hpI
    rw [mem_ball,Real.dist_eq,show a - p.1 = -(δ / 2) by unfold a; ring,
      abs_neg,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hb : b ∈ I := by
    apply hqI
    rw [mem_ball,Real.dist_eq,show b - q.1 = η/2 by unfold b; ring,
      abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  obtain ⟨R,hR,hball⟩ := hc.isBounded.subset_ball_lt 0 (0:Z)
  have hap : a < p.1 := sub_lt_self _ (half_pos hδ)
  have hqb : q.1 < b := lt_add_of_pos_right _ (half_pos hη)
  have hup : S ⊆ Ioo a b ×ˢ ball (0:X) R := by
    intro z hz
    refine ⟨⟨hap.trans_le (hp' hz),(hq' hz).trans_lt hqb⟩,?_⟩
    have h := hball hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at h
    exact h.2
  obtain ⟨ρ,hρ,hth⟩ := hc.exists_thickening_subset_open (isOpen_Ioo.prod isOpen_ball) hup
  exact ⟨a,b,R,ρ,(hap.trans_le (hp' hq)).trans hqb,hi.out ha hb,hR,hρ,
    hth.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)⟩

/-- The full conclusion of the geometric specification, conditional on
the annular time estimate and the one-slice regularity implication at all
sufficiently small scales on each compact region. -/
theorem dimensionalConclusion_of_coarse (hβ : 2/3 ≤ β) (hβ' : β < 1) (hν : 0 < ν)
    (ho : IsOpen I) (hi : OrdConnected I)
    (hθ : Measurable (Function.uncurry θ)) (hd : Measurable d)
    (hs : boundedSlab I β θ d) (hg : graph I θ v d)
    (ht : ∀ F : Set Z, IsCompact F → F ⊆ I ×ˢ univ →
      coarseTimeEstimate (singular I β θ ∩ F) θ d β ∧
      coarseTubeEstimate (singular I β θ ∩ F) θ d β ν) :
    dimensionalConclusion I β θ := by
  apply dimensionalConclusion_of_compacts ho
  intro F hF hFI
  rcases eq_empty_or_nonempty F with rfl | hn
  · rw [inter_empty,measure_empty,upperBoxDim_empty]
    refine ⟨rfl,by linarith,Eventually.of_forall fun t ε _ => ?_⟩
    exact Eventually.of_forall fun r => by simp [trace]
  obtain ⟨a,b,R,ρ,ha,hI,hR,hρ,hmargin⟩ := euler_compact_margin ho hi hF hn hFI
  obtain ⟨h1,h2⟩ := ht F hF hFI
  exact coarse_region_bounds hβ hβ' hν hθ hd hs hg ha hI hR.le hρ
    ((thickening_subset_of_subset ρ inter_subset_right).trans hmargin)
    inter_subset_left (hF.isBounded.subset inter_subset_right) h1 h2

/-- Conditional entry point. Neither remaining estimate is a field of
the definition of suitable lift. -/
theorem liftTheorem_of_coarse
    (h : ∀ β α : ℝ, (2 : ℝ) / 3 ≤ β → β < 1 → 0 < α →
      ∀ I : Set ℝ, IsOpen I → OrdConnected I →
      ∀ θ : Scalar, ∀ u : Vector, suitableLift I β α θ u →
      ∀ d : ℝ → X, Measurable d → boundedSlab I β θ d → graph I θ u d →
      ∃ ν : ℝ, 0 < ν ∧ ∀ F : Set Z, IsCompact F → F ⊆ I ×ˢ univ →
        coarseTimeEstimate (singular I β θ ∩ F) θ d β ∧
        coarseTubeEstimate (singular I β θ ∩ F) θ d β ν) :
    liftTheorem := by
  intro β α hβ hβ' hα I ho hi θ u hu
  obtain ⟨d,hd,hs,hg⟩ := hu.2.2.1
  obtain ⟨ν,hν,ht⟩ := h β α hβ hβ' hα I ho hi θ u hu d hd hs hg
  exact dimensionalConclusion_of_coarse hβ hβ' hν ho hi hu.1 hd hs hg ht

end PartialSQG
