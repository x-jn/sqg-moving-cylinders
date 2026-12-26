/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.MovingTest
public import PartialSQG.MovingEnvelope
public import PartialSQG.PathSmooth
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-dimensional laws along translating tests

On a fixed compact interval two positive time weights recover the mass and
transport separately from the given integrable flux. Product reassociation
retains the full signed pair form before any integral is split.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {I : Set ℝ} {η : ℝ → ℝ} {φ : X → ℝ} {Y v : ℝ → X}
  {θ : Scalar} {u : Vector} {α β q a b x y : ℝ} {F G : ℝ → ℝ}

section Integration

variable {E : Type*} [MeasureSpace E]
  {f : ℝ × E → ℝ}

private theorem move_mul_time (hf : Integrable f ((volume.restrict (Icc a b)).prod volume))
    (hη : Continuous η) :
    Integrable (fun p => f p * η p.1) ((volume.restrict (Icc a b)).prod volume) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hη.continuousOn
  refine hf.mul_bdd (c := C) (hη.measurable.comp measurable_fst).aestronglyMeasurable ?_
  exact Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC t ht)

private theorem move_time_integral [SFinite (volume : Measure E)]
    (hf : Integrable f ((volume.restrict (Icc a b)).prod volume))
    (hη : Continuous η) :
    (∫ p, f p * η p.1 ∂(volume.restrict (Icc a b)).prod volume) =
      ∫ t in Icc a b, (∫ z, f (t, z)) * η t := by
  rw [integral_prod _ (move_mul_time hf hη)]
  simp_rw [integral_mul_const]

private theorem move_to_interval {g : ℝ → ℝ} (hxy : x < y)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hη : tsupport η ⊆ Icc x y) :
    (∫ t in Icc a b, g t * η t) = ∫ t in x..y, g t * η t := by
  have hz : ∀ t ∉ Icc x y, g t * η t = 0 := by
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport (fun hm => ht (hη hm)), mul_zero]
  rw [intervalIntegral.integral_of_le hxy.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    hz t (fun hm => ht (Icc_subset_Icc hx.1 hy.2 hm))

end Integration

theorem MovingData.mass_integrable (hd : MovingData β θ u φ Y v F G a b) :
    IntegrableOn (moveI θ φ Y F) (Icc a b) :=
  hd.mass.integral_prod_left

theorem MovingData.rhs_integrable (hd : MovingData β θ u φ Y v F G a b) (α : ℝ) :
    IntegrableOn (moveJ α β θ u φ Y v F G) (Icc a b) :=
  hd.adv.integral_prod_left.sub (hd.pair.integral_prod_left.const_mul (α / 2))

theorem MovingData.eval (hd : MovingData β θ u φ Y v F G a b)
    (hη : ContDiff ℝ ∞ η) (hxy : x < y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hsub : tsupport η ⊆ Icc x y) :
    movingFunctional α β θ u φ Y v F G a b η =
      (∫ t in x..y, moveI θ φ Y F t * deriv η t) +
        ∫ t in x..y, moveJ α β θ u φ Y v F G t * η t := by
  have hη' : Continuous (deriv η) := hη.continuous_deriv (by simp)
  rw [movingFunctional, integral_add (move_mul_time hd.mass hη') (move_mul_time hd.adv hη.continuous),
    move_time_integral hd.mass hη', move_time_integral hd.adv hη.continuous,
    move_time_integral hd.pair hη.continuous, add_sub_assoc,
    ← move_to_interval hxy hx hy (tsupport_deriv_subset.trans hsub),
    ← move_to_interval hxy hx hy hsub, ← integral_const_mul]
  have hi : IntegrableOn (fun t => (∫ z, moveA θ u φ Y v F (t, z)) * η t) (Icc a b) :=
    IntegrableOn.mul_continuousOn hd.adv.integral_prod_left hη.continuous.continuousOn isCompact_Icc
  have hj : IntegrableOn (fun t => (∫ z, moveP β θ φ Y G (t, z)) * η t) (Icc a b) :=
    IntegrableOn.mul_continuousOn hd.pair.integral_prod_left hη.continuous.continuousOn isCompact_Icc
  rw [← integral_sub hi.integrable (hj.integrable.const_mul (α / 2))]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [moveJ, sub_mul, mul_assoc]

private theorem move_flux_eq (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (hY : ContDiff ℝ ∞ Y) (p : Z) :
    flux θ u (movingTest η φ Y) F p =
      moveM θ φ Y F p * deriv η p.1 + moveA θ u φ Y (deriv Y) F p * η p.1 := by
  rw [flux, movingTest_fderiv hη hφ hY]
  unfold moveM moveA movingDrift
  ring

private theorem move_pair_eq (p : ℝ × X × X) :
    pairTerm β θ (movingTest η φ Y) G ((p.1, p.2.1), p.2.2) =
      moveP β θ φ Y G p * η p.1 := by
  simp only [pairTerm, movingTest, shifted, moveP]
  ring

private theorem move_pair_integrable
    (h : Integrable (pairTerm β θ (movingTest η φ Y) G)) :
    Integrable (fun p : ℝ × X × X => moveP β θ φ Y G p * η p.1) := by
  have he := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure X) (volume : Measure X))
  have hi := (he.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr h
  exact hi.congr (Eventually.of_forall fun p => move_pair_eq p)

private theorem move_pair_integral :
    (∫ z, pairTerm β θ (movingTest η φ Y) G z) =
      ∫ p : ℝ × X × X, moveP β θ φ Y G p * η p.1 := by
  have he := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure X) (volume : Measure X))
  have heq := he.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding
    (pairTerm β θ (movingTest η φ Y) G)
  exact heq.symm.trans (integral_congr_ae (Eventually.of_forall fun p => move_pair_eq p))

private theorem move_cutoff_ae (h : ∀ t ∈ Icc a b, η t = 1) :
    ∀ᵐ t ∂volume.restrict (Icc a b), η t = 1 ∧ deriv η t = 0 := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have he : η =ᶠ[𝓝 t] fun _ => 1 :=
    by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using h s hs
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const _ _)⟩

private theorem move_integrable_restrict {E : Type*} [MeasureSpace E]
    [SFinite (volume : Measure E)] {f : ℝ × E → ℝ}
    (hf : Integrable f) (a b : ℝ) :
    Integrable f ((volume.restrict (Icc a b)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hf.integrableOn

/-- Separation by positive time tests, without assuming individual
integrability of any part of a signed flux. -/
theorem moving_data_smooth (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (hφ : ContDiff ℝ ∞ φ) (hY : ContDiff ℝ ∞ Y)
    (h : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ I →
      (∀ t, 0 ≤ ξ t) →
      Integrable (flux θ u (movingTest ξ φ Y) F) ∧
      Integrable (pairTerm β θ (movingTest ξ φ Y) G)) :
    MovingData β θ u φ Y (deriv Y) F G a b := by
  obtain ⟨ξ, hξ, hc, hs, hp, _, h1⟩ := exists_time_cutoff hI hsub
  have he := move_cutoff_ae h1
  obtain ⟨hf, hg⟩ := h ξ hξ hc hs hp
  have ha : Integrable (moveA θ u φ Y (deriv Y) F) ((volume.restrict (Icc a b)).prod volume) := by
    refine (move_integrable_restrict hf a b).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p ht
    rw [move_flux_eq hξ hφ hY, ht.1, ht.2, mul_zero, zero_add, mul_one]
  refine ⟨?_, ha, ?_⟩
  · have hξ' : ContDiff ℝ ∞ (ξ * Real.exp) := hξ.mul Real.contDiff_exp
    have hs' : tsupport (ξ * Real.exp) ⊆ I :=
      (tsupport_mul_subset_left (f := ξ) (g := Real.exp)).trans hs
    have hξe := (h (ξ * Real.exp) hξ' hc.mul_right hs'
      (fun t => mul_nonneg (hp t) (Real.exp_pos t).le)).1
    have hi := move_mul_time (move_integrable_restrict hξe a b)
      (η := fun t => (Real.exp t)⁻¹)
      (Real.continuous_exp.inv₀ (fun t => (Real.exp_pos t).ne'))
    refine (hi.sub ha).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p ht
    simp only [Pi.sub_apply, move_flux_eq hξ' hφ hY, deriv_mul
      (hξ.differentiable (by simp) p.1) (Real.differentiableAt_exp),
      Real.deriv_exp, Pi.mul_apply, ht.1, ht.2, zero_mul, zero_add, one_mul]
    field_simp
    ring
  · refine (move_integrable_restrict (move_pair_integrable hg) a b).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p ht
    rw [ht.1, mul_one]

/-- Evaluation of the full test, with time support inside the slab. -/
theorem movingFunctional_smooth (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc a b)
    (hφ : ContDiff ℝ ∞ φ) (hY : ContDiff ℝ ∞ Y) :
    movingFunctional α β θ u φ Y (deriv Y) F G a b η =
      (∫ p, flux θ u (movingTest η φ Y) F p) -
        (α / 2) * ∫ p, pairTerm β θ (movingTest η φ Y) G p := by
  rw [movingFunctional, move_pair_integral, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_prod_eq_prod_univ]
  congr 1
  · simp_rw [move_flux_eq hη hφ hY]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro p hp
    have ht : p.1 ∉ tsupport η := fun h => hp ⟨hs h, mem_univ _⟩
    rw [image_eq_zero_of_notMem_tsupport ht, deriv_of_notMem_tsupport ht]
    ring
  · congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro p hp
    have ht : p.1 ∉ tsupport η := fun h => hp ⟨hs h, mem_univ _⟩
    rw [image_eq_zero_of_notMem_tsupport ht, mul_zero]

theorem moving_data_weak_smooth (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hY : ContDiff ℝ ∞ Y) :
    MovingData β θ u φ Y (deriv Y) id (fun _ => 1) a b := by
  refine moving_data_smooth hI hsub hφ hY ?_
  intro ξ hξ hcξ hξI _
  have h := hs.2.2.2.2.1 _ (movingTest_test hξ hcξ hξI hφ hc hY)
  exact ⟨h.1, h.2.1⟩

theorem moving_data_entropy_smooth (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (hY : ContDiff ℝ ∞ Y) (c : ℝ) :
    MovingData β θ u φ Y (deriv Y) (fun s => |s - c| ^ (4 / (2 - β)))
      (fun s => shiftSlope (4 / (2 - β)) (s - c)) a b := by
  refine moving_data_smooth hI hsub hφ hY ?_
  intro ξ hξ hcξ hξI hξn
  have h := hs.2.2.2.2.2 c _ (movingTest_test hξ hcξ hξI hφ hc hY)
    (fun p => mul_nonneg (hξn p.1) (hn _))
  exact ⟨h.1, h.2.1⟩

theorem moving_weak_of_data (hab : a < b)
    (hd : MovingData β θ u φ Y v id (fun _ => 1) a b)
    (hlaw : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Icc a b →
      0 = movingFunctional α β θ u φ Y v id (fun _ => 1) a b ψ) :
    MovingWeakBalance α β θ u φ Y v a b := by
  have he : moveJ α β θ u φ Y v id (fun _ => 1) = movingWeakRHS α β θ u φ Y v := by
    funext t
    simp only [moveJ, movingWeakRHS, moveP, moveA, mul_one, id_eq]
  refine ⟨?_, ?_, ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hd.mass_integrable
  · rw [← he]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (hd.rhs_integrable α)
  · intro x hx y hy hxy ψ hψ hsub
    rw [← he]
    exact (hlaw ψ hψ (hsub.trans (Icc_subset_Icc hx.1 hy.2))).trans
      (hd.eval hψ hxy hx hy hsub)

theorem moving_entropy_of_data (hab : a < b)
    (hd : ∀ c, MovingData β θ u φ Y v (fun s => |s - c| ^ q)
      (fun s => shiftSlope q (s - c)) a b)
    (hlaw : ∀ c, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Icc a b → (∀ t, 0 ≤ ψ t) →
      0 ≤ movingFunctional α β θ u φ Y v (fun s => |s - c| ^ q)
        (fun s => shiftSlope q (s - c)) a b ψ) :
    MovingBalance α β θ u q φ Y v a b := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun c => (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hd c).mass_integrable
  · exact fun c => (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      ((hd c).rhs_integrable α)
  · intro c x hx y hy hxy ψ hψ hsub hpos
    exact (hlaw c ψ hψ (hsub.trans (Icc_subset_Icc hx.1 hy.2)) hpos).trans_eq
      ((hd c).eval hψ hxy hx hy hsub)

theorem moving_weak_smooth_eval (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hY : ContDiff ℝ ∞ Y)
    (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Icc a b) :
    0 = movingFunctional α β θ u φ Y (deriv Y) id (fun _ => 1) a b η := by
  have hηc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hηs
  have h := hs.2.2.2.2.1 _ (movingTest_test hη hηc (hηs.trans hsub) hφ hc hY)
  rw [movingFunctional_smooth hη hηs hφ hY, h.2.2, sub_self]

theorem moving_entropy_smooth_eval (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (hY : ContDiff ℝ ∞ Y)
    (c : ℝ) (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Icc a b) (hηn : ∀ t, 0 ≤ η t) :
    0 ≤ movingFunctional α β θ u φ Y (deriv Y) (fun s => |s - c| ^ (4 / (2 - β)))
      (fun s => shiftSlope (4 / (2 - β)) (s - c)) a b η := by
  have hηc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hηs
  have h := hs.2.2.2.2.2 c _ (movingTest_test hη hηc (hηs.trans hsub) hφ hc hY)
    (fun p => mul_nonneg (hηn p.1) (hn _))
  rw [movingFunctional_smooth hη hηs hφ hY]
  exact sub_nonneg.mpr h.2.2

/-- The signed equation holds for every compactly supported spatial test.
Neither nonnegativity nor zero mean is required. -/
theorem moving_weak_smooth (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hY : ContDiff ℝ ∞ Y) :
    MovingWeakBalance α β θ u φ Y (deriv Y) a b := by
  refine moving_weak_of_data hab (moving_data_weak_smooth hI hsub hs hφ hc hY) ?_
  exact fun _ hη hηs => moving_weak_smooth_eval hsub hs hφ hc hY hη hηs

/-- Every constant scalar translate has the entropy inequality along the same
smooth path. -/
theorem moving_entropy_smooth (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (hY : ContDiff ℝ ∞ Y) :
    MovingBalance α β θ u (4 / (2 - β)) φ Y (deriv Y) a b := by
  refine moving_entropy_of_data hab (moving_data_entropy_smooth hI hsub hs hφ hc hn hY) ?_
  exact fun c _ hη hηs => moving_entropy_smooth_eval hsub hs hφ hc hn hY c hη hηs

/-! ## Absolutely continuous paths

The approximating velocities have summable L¹ errors. Their norms then
have a common integrable bound, so the advective term and the two spatial
terms all pass to the limit by the same convergence theorem. -/

private theorem move_summable_error {μ : Measure ℝ} {f : ℕ → ℝ → X}
    (hi : ∀ n, Integrable (f n) μ)
    (hs : Summable fun n => ∫ t, ‖f n t‖ ∂μ) :
    ∃ D : ℝ → ℝ, Integrable D μ ∧ ∀ᵐ t ∂μ,
      (∀ n, ‖f n t‖ ≤ D t) ∧ Tendsto (fun n => ‖f n t‖) atTop (𝓝 0) := by
  let g (n : ℕ) (t : ℝ) := ENNReal.ofReal ‖f n t‖
  let S (t : ℝ) := ∑' n, g n t
  have hm (n : ℕ) : AEMeasurable (g n) μ := (hi n).norm.aemeasurable.ennreal_ofReal
  have hS : AEMeasurable S μ := AEMeasurable.tsum hm
  have hfin : ∫⁻ t, S t ∂μ ≠ ⊤ := by
    unfold S
    rw [lintegral_tsum hm]
    have he (n : ℕ) : ∫⁻ t, g n t ∂μ = ENNReal.ofReal (∫ t, ‖f n t‖ ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n).norm
        (Eventually.of_forall fun _ => norm_nonneg _)).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun t => (S t).toReal, integrable_toReal_of_lintegral_ne_top hS hfin, ?_⟩
  filter_upwards [ae_lt_top' hS hfin] with t ht
  have hsum : Summable (fun n => ‖f n t‖) := by
    have hh := ENNReal.summable_toReal (show ∑' n, g n t ≠ ⊤ from ht.ne)
    simpa only [g, ENNReal.toReal_ofReal (norm_nonneg _)] using hh
  refine ⟨?_, hsum.tendsto_atTop_zero⟩
  intro n
  have hle := ENNReal.toReal_mono ht.ne (show g n t ≤ S t from le_tsum (fun m => g m t) n)
  simpa only [g, ENNReal.toReal_ofReal (norm_nonneg _)] using hle

private theorem move_approx_ac (hv : IntegrableOn v (Icc a b))
    (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, v s) :
    ∃ (P : ℕ → ℝ → X) (D : ℝ → ℝ) (R : ℝ), (∀ n, ContDiff ℝ ∞ (P n)) ∧
      IntegrableOn D (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        (∀ n, ‖P n t‖ ≤ R ∧ ‖deriv (P n) t‖ ≤ D t) ∧
        Tendsto (fun n => P n t) atTop (𝓝 (Y t)) ∧
        Tendsto (fun n => deriv (P n) t) atTop (𝓝 (v t)) := by
  choose P hP _ _ hi hdiff hnear using fun n : ℕ =>
    smooth_path_with_error hv (Y a) (by positivity : 0 < (1/2 : ℝ) ^ n)
  have hsum : Summable (fun n => ∫ t in Icc a b, ‖deriv (P n) t - v t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hdiff
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨D, hD, hd⟩ := move_summable_error (f := fun n => deriv (P n) - v) hi hsum
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hP 0).continuous.continuousOn
  refine ⟨P, fun t => D t + ‖v t‖, R + 2, hP, hD.add hv.integrable.norm, ?_⟩
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t hdt ht
  have hnear' (n : ℕ) : dist (P n t) (Y t) ≤ (1/2 : ℝ) ^ n := by
    rw [dist_comm, hY t ht]
    exact hnear n t ht
  have hn (n : ℕ) : dist (P n t) (Y t) ≤ 1 :=
    (hnear' n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨?_, ?_, tendsto_iff_norm_sub_tendsto_zero.mpr hdt.2⟩
  · intro n
    constructor
    · have h₀ := norm_sub_norm_le (P n t) (Y t)
      have h₁ := norm_sub_norm_le (Y t) (P 0 t)
      rw [← dist_eq_norm] at h₀
      rw [← dist_eq_norm, dist_comm] at h₁
      linarith only [hn n, hn 0, hR t ht, h₀, h₁]
    · exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans (hdt.1 n))
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
      (fun _ => dist_nonneg) hnear' (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)))

private theorem move_slab_bounds {B : ℝ} (hθ : Measurable (Function.uncurry θ))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ x, |θ t x| ≤ B) :
    (∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z), |θ p.1 p.2| ≤ B) ∧
    (∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure (ℝ × X × X)),
      |θ p.1 p.2.1| ≤ B ∧ |θ p.1 (p.2.1 + p.2.2)| ≤ B) := by
  refine ⟨(Measure.ae_prod_iff_ae_ae (measurableSet_le hθ.norm measurable_const)).mpr hb, ?_⟩
  have hm : MeasurableSet {p : ℝ × X × X |
      |θ p.1 p.2.1| ≤ B ∧ |θ p.1 (p.2.1 + p.2.2)| ≤ B} :=
    (measurableSet_le (hθ.comp (measurable_fst.prodMk measurable_snd.fst)).norm
      measurable_const).inter (measurableSet_le
        (hθ.comp (measurable_fst.prodMk (measurable_snd.fst.add measurable_snd.snd))).norm
        measurable_const)
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [hb] with t ht
  have hm' : MeasurableSet {p : X × X |
      |θ t p.1| ≤ B ∧ |θ t (p.1 + p.2)| ≤ B} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm']
  filter_upwards [ht] with x hx
  exact ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae ht).mono
    fun _ hy => ⟨hx, hy⟩

private theorem move_limit {T : Type*} [MeasureSpace T]
    {H : ℕ → ℝ × T → ℝ} {h d : ℝ × T → ℝ}
    (hi : ∀ n, Integrable (H n) ((volume.restrict (Icc a b)).prod volume))
    (hd : Integrable d ((volume.restrict (Icc a b)).prod volume))
    (hbd : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume), ∀ n, ‖H n p‖ ≤ d p)
    (hlim : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume),
      Tendsto (fun n => H n p) atTop (𝓝 (h p))) :
    Integrable h ((volume.restrict (Icc a b)).prod volume) ∧
    ∀ ξ : ℝ → ℝ, Continuous ξ →
      Tendsto (fun n => ∫ p, H n p * ξ p.1 ∂(volume.restrict (Icc a b)).prod volume)
        atTop (𝓝 (∫ p, h p * ξ p.1 ∂(volume.restrict (Icc a b)).prod volume)) := by
  constructor
  · refine hd.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hi n).aestronglyMeasurable) hlim) ?_
    filter_upwards [hbd, hlim] with p hp hl
    exact le_of_tendsto hl.norm (Eventually.of_forall hp)
  · intro ξ hξ
    refine tendsto_integral_of_dominated_convergence
      (fun p => d p * ‖ξ p.1‖)
      (fun n => (move_mul_time (hi n) hξ).aestronglyMeasurable)
      (move_mul_time hd hξ.norm) ?_ ?_
    · intro n
      filter_upwards [hbd] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _)
    · exact hlim.mono fun p hp => hp.mul tendsto_const_nhds

section Transfer

variable {P : ℕ → ℝ → X} {D : ℝ → ℝ} {R K L B M : ℝ}
  {A : Z → ℝ} {E : ℝ × X × X → ℝ}

private theorem move_spatial_bounds (he : MovingEnvelope β θ u φ a b R A E)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hD : IntegrableOn D (Icc a b))
    (hp : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ n, ‖P n t‖ ≤ R ∧ ‖deriv (P n) t‖ ≤ D t)
    (hf : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z), |F (θ p.1 p.2)| ≤ M) :
    ∃ m j : Z → ℝ,
      Integrable m ((volume.restrict (Icc a b)).prod volume) ∧
      Integrable j ((volume.restrict (Icc a b)).prod volume) ∧
      ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z), ∀ n,
        ‖moveM θ φ (P n) F p‖ ≤ m p ∧
        ‖moveA θ u φ (P n) (deriv (P n)) F p‖ ≤ j p := by
  obtain ⟨W, hi, hn, hW⟩ := translated_test_envelope hφ hc R
  have hw : Integrable (fun p : Z => W p.2) ((volume.restrict (Icc a b)).prod volume) :=
    hi.comp_snd _
  refine ⟨_, _, hw.mul_const M, (he.intA.add (hD.integrable.mul_prod hi)).mul_const M, ?_⟩
  filter_upwards [he.drift, hf, Measure.quasiMeasurePreserving_fst.ae hp] with p ha hf' hp'
  intro n
  obtain ⟨hr, hv⟩ := hp' n
  obtain ⟨hw₀, hw₁⟩ := hW p.2 (P n p.1) hr
  have hA := ha (P n p.1) hr
  constructor
  · rw [Real.norm_eq_abs, moveM, abs_mul]
    exact mul_le_mul hw₀ hf' (abs_nonneg _) (hn _)
  · have hvel : |fderiv ℝ φ (p.2 - P n p.1) (deriv (P n) p.1)| ≤ D p.1 * W p.2 := by
      rw [← Real.norm_eq_abs, mul_comm]
      exact ((fderiv ℝ φ _).le_opNorm _).trans (mul_le_mul hw₁ hv (norm_nonneg _) (hn _))
    have hd : |movingDrift u φ (P n) (deriv (P n)) p.1 p.2| ≤ A p + D p.1 * W p.2 := by
      rw [movingDrift, map_sub]
      exact (abs_sub _ _).trans (add_le_add hA hvel)
    rw [Real.norm_eq_abs, moveA, abs_mul]
    exact mul_le_mul hd hf' (abs_nonneg _) ((abs_nonneg _).trans hd)

/-- A pointwise two-level estimate with the square retained in the first term. -/
private def movePairBound (B K L : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ d e s t : ℝ, |s| ≤ B → |t| ≤ B →
    |(s - t) * (d * G s - e * G t)| ≤
      K * (|d| * (s - t) ^ 2) + L * (|d - e| * |s - t|)

private theorem move_pair_bounds (he : MovingEnvelope β θ u φ a b R A E)
    (hp : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n, ‖P n t‖ ≤ R)
    (hb : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure (ℝ × X × X)),
      |θ p.1 p.2.1| ≤ B ∧ |θ p.1 (p.2.1 + p.2.2)| ≤ B)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hg : movePairBound B K L G) :
    ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure (ℝ × X × X)), ∀ n,
      ‖moveP β θ φ (P n) G p‖ ≤ (K + L) * E p := by
  filter_upwards [he.energy, he.difference, hb, Measure.quasiMeasurePreserving_fst.ae hp]
    with p he₁ he₂ ht hP
  intro n
  let s := θ p.1 p.2.1
  let t := θ p.1 (p.2.1 + p.2.2)
  let d := φ (p.2.1 - P n p.1)
  let e := φ (p.2.1 + p.2.2 - P n p.1)
  let k := len p.2.2 ^ (-(2 + β))
  have hk : 0 ≤ k := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  change ‖(s - t) * (d * G s - e * G t) * k‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, add_mul]
  refine (mul_le_mul_of_nonneg_right (hg d e s t ht.1 ht.2) hk).trans ?_
  rw [add_mul, mul_assoc K, mul_assoc L]
  exact add_le_add (mul_le_mul_of_nonneg_left (he₁ _ (hP n)) hK)
    (mul_le_mul_of_nonneg_left (he₂ _ (hP n)) hL)

private theorem move_integrands_tendsto (hφ : ContDiff ℝ ∞ φ)
    (hp : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n => P n t) atTop (𝓝 (Y t)) ∧
      Tendsto (fun n => deriv (P n) t) atTop (𝓝 (v t))) :
    (∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z),
      Tendsto (fun n => moveM θ φ (P n) F p) atTop (𝓝 (moveM θ φ Y F p))) ∧
    (∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z),
      Tendsto (fun n => moveA θ u φ (P n) (deriv (P n)) F p) atTop
        (𝓝 (moveA θ u φ Y v F p))) ∧
    (∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure (ℝ × X × X)),
      Tendsto (fun n => moveP β θ φ (P n) G p) atTop (𝓝 (moveP β θ φ Y G p))) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p ht
    exact ((hφ.continuous.tendsto _).comp (tendsto_const_nhds.sub ht.1)).mul tendsto_const_nhds
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p ht
    have hd : Tendsto (fun n => fderiv ℝ φ (p.2 - P n p.1)) atTop
        (𝓝 (fderiv ℝ φ (p.2 - Y p.1))) :=
      ((hφ.continuous_fderiv (by simp)).tendsto _).comp (tendsto_const_nhds.sub ht.1)
    have he : Continuous (fun w : (X →L[ℝ] ℝ) × X => w.1 w.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ((he.tendsto _).comp (hd.prodMk_nhds (tendsto_const_nhds.sub ht.2))).mul
      tendsto_const_nhds
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p ht
    have ht' (x : X) : Tendsto (fun n => φ (x - P n p.1)) atTop (𝓝 (φ (x - Y p.1))) :=
      (hφ.continuous.tendsto _).comp (tendsto_const_nhds.sub ht.1)
    exact (tendsto_const_nhds.mul (((ht' p.2.1).mul tendsto_const_nhds).sub
      ((ht' (p.2.1 + p.2.2)).mul tendsto_const_nhds))).mul tendsto_const_nhds

private theorem move_expand (hd : MovingData β θ u φ Y v F G a b)
    (hη : ContDiff ℝ ∞ η) :
    movingFunctional α β θ u φ Y v F G a b η =
      (∫ p, moveM θ φ Y F p * deriv η p.1 ∂(volume.restrict (Icc a b)).prod volume) +
      (∫ p, moveA θ u φ Y v F p * η p.1 ∂(volume.restrict (Icc a b)).prod volume) -
      (α / 2) * ∫ p, moveP β θ φ Y G p * η p.1 ∂(volume.restrict (Icc a b)).prod volume := by
  rw [movingFunctional, integral_add (move_mul_time hd.mass (hη.continuous_deriv (by simp)))
    (move_mul_time hd.adv hη.continuous)]

private theorem move_transfer (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hv : IntegrableOn v (Icc a b)) (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, v s)
    (hdata : ∀ Q : ℝ → X, ContDiff ℝ ∞ Q → MovingData β θ u φ Q (deriv Q) F G a b)
    (hsize : ∀ B : ℝ, 1 ≤ B → ∃ B' M K L : ℝ, B ≤ B' ∧ 0 ≤ K ∧ 0 ≤ L ∧
      (∀ r, |r| ≤ B' → |F r| ≤ M) ∧ movePairBound B' K L G) :
    MovingData β θ u φ Y v F G a b ∧
      ∃ P : ℕ → ℝ → X, (∀ n, ContDiff ℝ ∞ (P n)) ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
        Tendsto (fun n => movingFunctional α β θ u φ (P n) (deriv (P n)) F G a b η)
          atTop (𝓝 (movingFunctional α β θ u φ Y v F G a b η)) := by
  obtain ⟨P, D, R, hP, hD, ht⟩ := move_approx_ac hv hY
  obtain ⟨A, E, he⟩ := moving_envelope hI hab hsub hs hφ hc R
  obtain ⟨_, _, hslab, _⟩ := hs.2.2.1
  obtain ⟨B, hB, hb, _⟩ := hslab a b hab hsub
  obtain ⟨B', M, K, L, hB', hK, hL, hF, hG⟩ := hsize B hB
  have hb' : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ x, |θ t x| ≤ B' :=
    hb.mono fun _ h => h.2.mono fun _ hx => hx.trans hB'
  obtain ⟨hf, hg⟩ := move_slab_bounds hs.1 hb'
  obtain ⟨m, j, hm, hj, hmj⟩ := move_spatial_bounds he hφ hc hD
    (P := P) (ht.mono fun _ h => h.1) (F := F) (M := M)
    (hf.mono fun _ h => hF _ h)
  have hpair := move_pair_bounds he (P := P)
    (ht.mono fun _ h n => (h.1 n).1) hg hK hL hG
  obtain ⟨h₁, h₂, h₃⟩ := move_integrands_tendsto (F := F) (G := G) (θ := θ) (u := u)
    (β := β) (P := P) (Y := Y) (v := v) hφ (ht.mono fun _ h => h.2)
  have hd (n : ℕ) := hdata (P n) (hP n)
  obtain ⟨hiM, hM⟩ := move_limit (H := fun n => moveM θ φ (P n) F)
    (fun n => (hd n).mass) hm (hmj.mono fun _ h n => (h n).1) h₁
  obtain ⟨hiA, hA⟩ := move_limit (H := fun n => moveA θ u φ (P n) (deriv (P n)) F)
    (fun n => (hd n).adv) hj (hmj.mono fun _ h n => (h n).2) h₂
  obtain ⟨hiP, hlP⟩ := move_limit (H := fun n => moveP β θ φ (P n) G)
    (fun n => (hd n).pair) (he.intE.const_mul (K + L)) hpair h₃
  have hlim : MovingData β θ u φ Y v F G a b := ⟨hiM, hiA, hiP⟩
  refine ⟨hlim, P, hP, ?_⟩
  intro ξ hξ
  rw [move_expand hlim hξ]
  simp_rw [fun n => move_expand (α := α) (hd n) hξ]
  exact ((hM _ (hξ.continuous_deriv (by simp))).add (hA _ hξ.continuous)).sub
    (tendsto_const_nhds.mul (hlP _ hξ.continuous))

private theorem move_weak_size (B : ℝ) (_hB : 1 ≤ B) :
    ∃ B' M K L : ℝ, B ≤ B' ∧ 0 ≤ K ∧ 0 ≤ L ∧
      (∀ r, |r| ≤ B' → |id r| ≤ M) ∧ movePairBound B' K L (fun _ => 1) := by
  refine ⟨B, B, 0, 1, le_rfl, le_rfl, zero_le_one, fun _ h => h, ?_⟩
  intro d e s t _ _
  rw [mul_one, mul_one, zero_mul, zero_add, one_mul, abs_mul, mul_comm]

private theorem move_entropy_size (hq : 2 ≤ q) (c B : ℝ) (hB : 1 ≤ B) :
    ∃ B' M K L : ℝ, B ≤ B' ∧ 0 ≤ K ∧ 0 ≤ L ∧
      (∀ r, |r| ≤ B' → abs (|r - c| ^ q) ≤ M) ∧
        movePairBound B' K L (fun r => shiftSlope q (r - c)) := by
  let B' := B + |c|
  have hc : |c| ≤ B' := le_add_of_nonneg_left (by linarith)
  have hb : 0 ≤ B' := (abs_nonneg c).trans hc
  have hq' : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  refine ⟨B', (2*B') ^ q, q * (q-1) * (2*B') ^ (q-2),
    q * (2*B') ^ (q-1), le_add_of_nonneg_right (abs_nonneg _), by positivity,
    by positivity, ?_, ?_⟩
  · intro r hr
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub r c).trans
      (by linarith only [hr, hc])) hq'
  · intro d e s t hs ht
    exact (abs_shiftPair hq d e hs ht hc).trans_eq (by ring)

end Transfer

theorem moving_data_weak_ac (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hv : IntegrableOn v (Icc a b)) (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, v s) :
    MovingData β θ u φ Y v id (fun _ => 1) a b :=
  (move_transfer hI hab hsub hs hφ hc hv hY
    (fun _ => moving_data_weak_smooth hI hsub hs hφ hc) move_weak_size).1

/-- The full signed weak law in a frame with merely integrable velocity. -/
theorem moving_weak_ac (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hv : IntegrableOn v (Icc a b)) (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, v s) :
    MovingWeakBalance α β θ u φ Y v a b := by
  obtain ⟨hd, P, hP, hlim⟩ := move_transfer hI hab hsub hs hφ hc hv hY
    (fun _ => moving_data_weak_smooth hI hsub hs hφ hc) move_weak_size
  refine moving_weak_of_data hab hd ?_
  intro ψ hψ hψs
  exact tendsto_nhds_unique (tendsto_const_nhds.congr
    (fun n => moving_weak_smooth_eval hsub hs hφ hc (hP n) hψ hψs)) (hlim ψ hψ)

theorem moving_data_entropy_ac (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hq : 2 ≤ 4 / (2 - β))
    (hv : IntegrableOn v (Icc a b)) (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, v s)
    (c : ℝ) :
    MovingData β θ u φ Y v (fun s => |s - c| ^ (4 / (2 - β)))
      (fun s => shiftSlope (4 / (2 - β)) (s - c)) a b :=
  (move_transfer hI hab hsub hs hφ hc hv hY
    (fun _ hP => moving_data_entropy_smooth hI hsub hs hφ hc hn hP c)
    (move_entropy_size hq c)).1

/-- The distributional inequality for every constant shift along an absolutely
continuous path. This conclusion uses the given entropy law before passing to
the moving frame and applies on every subinterval of the compact slab. -/
theorem moving_entropy_ac (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hq : 2 ≤ 4 / (2 - β))
    (hv : IntegrableOn v (Icc a b)) (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, v s) :
    MovingBalance α β θ u (4 / (2 - β)) φ Y v a b := by
  refine moving_entropy_of_data hab (moving_data_entropy_ac hI hab hsub hs hφ hc hn hq hv hY) ?_
  intro c ψ hψ hψs hψn
  obtain ⟨_, P, hP, hlim⟩ := move_transfer hI hab hsub hs hφ hc hv hY
    (fun _ hP => moving_data_entropy_smooth hI hsub hs hφ hc hn hP c)
    (move_entropy_size hq c)
  exact ge_of_tendsto (hlim ψ hψ) (Eventually.of_forall
    fun n => moving_entropy_smooth_eval hsub hs hφ hc hn (hP n) c hψ hψs hψn)

end PartialSQG
