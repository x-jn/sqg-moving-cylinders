/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.MovingTest
public import PartialSQG.Cutoff
public import PartialSQG.Kernel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform integrable bounds for translations of spatial tests

Three fixed spatial tests, consisting of a cutoff and the two cutoff
coordinates, control all bounded translates on the same set of full
measure. The integrability used below comes from the physical laws
and the local square-energy assumption.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal Classical

structure MovingEnvelope (β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ)
    (a b R : ℝ) (A : Z → ℝ) (E : ℝ × X × X → ℝ) : Prop where
  intA : Integrable A ((volume.restrict (Icc a b)).prod volume)
  intE : Integrable E ((volume.restrict (Icc a b)).prod volume)
  drift : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z),
    ∀ y : X, ‖y‖ ≤ R → |fderiv ℝ φ (p.2-y) (u p.1 p.2)| ≤ A p
  energy : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure (ℝ × X × X)),
    ∀ y : X, ‖y‖ ≤ R →
      |φ (p.2.1-y)| * (θ p.1 p.2.1 - θ p.1 (p.2.1 + p.2.2)) ^ 2 *
        len p.2.2 ^ (-(2 + β)) ≤ E p
  difference : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure (ℝ × X × X)),
    ∀ y : X, ‖y‖ ≤ R →
      |φ (p.2.1-y) - φ (p.2.1+p.2.2-y)| *
        |θ p.1 p.2.1 - θ p.1 (p.2.1 + p.2.2)| * len p.2.2 ^ (-(2 + β)) ≤ E p

private def envDrift (u : Vector) (ψ : X → ℝ) (p : Z) : ℝ :=
  |fderiv ℝ ψ p.2 (u p.1 p.2)|

private def envDiff (β : ℝ) (θ : Scalar) (ψ : X → ℝ) (p : ℝ × X × X) : ℝ :=
  |ψ p.2.1 - ψ (p.2.1+p.2.2)| * |θ p.1 p.2.1 - θ p.1 (p.2.1+p.2.2)| *
    len p.2.2 ^ (-(2 + β))

private def envEnergy (β : ℝ) (θ : Scalar) (L : ℝ) (p : ℝ × X × X) : ℝ :=
  if p.2.1 ∈ ball (0:X) L then
    (θ p.1 p.2.1 - θ p.1 (p.2.1+p.2.2)) ^ 2 * len p.2.2 ^ (-(2 + β))
  else 0

private theorem envDiff_nonneg (β : ℝ) (θ : Scalar) (ψ : X → ℝ) (p : ℝ × X × X) :
    0 ≤ envDiff β θ ψ p :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg (len_nonneg _) _)

private theorem envEnergy_nonneg (β : ℝ) (θ : Scalar) (L : ℝ) (p : ℝ × X × X) :
    0 ≤ envEnergy β θ L p := by
  unfold envEnergy
  split
  · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (len_nonneg _) _)
  · exact le_rfl

private def spatialTest (η : ℝ → ℝ) (ψ : X → ℝ) (z : Z) := η z.1 * ψ z.2

private theorem spatialTest_valid {I : Set ℝ} {η : ℝ → ℝ} {ψ : X → ℝ}
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) (hi : tsupport η ⊆ I)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) : test I (spatialTest η ψ) := by
  have hs : tsupport (spatialTest η ψ) ⊆ tsupport η ×ˢ tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport η).prod (isClosed_tsupport ψ))
    intro z hz
    change η z.1 * ψ z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hη' : IsCompact (tsupport η) := hcη
  have hψ' : IsCompact (tsupport ψ) := hcψ
  exact ⟨(hη.comp contDiff_fst).mul (hψ.comp contDiff_snd),
    (hη'.prod hψ').of_isClosed_subset (isClosed_tsupport _) hs,
    fun z hz => ⟨hi (hs hz).1,mem_univ _⟩⟩

private theorem spatialTest_dir {η : ℝ → ℝ} {ψ : X → ℝ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) (z : Z) (v : X) :
    fderiv ℝ (spatialTest η ψ) z (0,v) = η z.1 * fderiv ℝ ψ z.2 v := by
  have h₁ := (hη.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h₂ := (hψ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have he : spatialTest η ψ = (η ∘ Prod.fst) * (ψ ∘ Prod.snd) := rfl
  rw [he,(h₁.mul h₂).fderiv]
  simp

private theorem envDrift_int {I : Set ℝ} {η : ℝ → ℝ} {ψ : X → ℝ}
    {a b : ℝ} {u : Vector} (hu : incompressible I u)
    (ht : test I (spatialTest η ψ)) (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ)
    (he : ∀ t ∈ Icc a b, η t = 1) :
    Integrable (envDrift u ψ) ((volume.restrict (Icc a b)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod]
  have h := (hu _ ht).1.abs
  refine h.integrableOn.integrable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
  change |fderiv ℝ (spatialTest η ψ) z (0,u z.1 z.2)| = _
  rw [spatialTest_dir hη hψ,he _ hz.1,one_mul]
  rfl

private theorem envDiff_int {I : Set ℝ} {η : ℝ → ℝ} {ψ : X → ℝ}
    {a b β α : ℝ} {θ : Scalar} {u : Vector} (hw : weakLaw I β α θ u)
    (ht : test I (spatialTest η ψ)) (he : ∀ t ∈ Icc a b, η t = 1) :
    Integrable (envDiff β θ ψ) ((volume.restrict (Icc a b)).prod volume) := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc a b))
    (volume : Measure X) (volume : Measure X)
  rw [Measure.volume_eq_prod X X,← hp.integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding,
    Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod,
    Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod]
  have h := (hw _ ht).2.1.abs
  refine h.integrableOn.integrable.congr ?_
  filter_upwards [ae_restrict_mem
    ((measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ)] with p hp'
  change |pairTerm β θ (spatialTest η ψ) (fun _ => 1) p| =
    envDiff β θ ψ (p.1.1,p.1.2,p.2)
  simp only [pairTerm,spatialTest,shifted,envDiff,he _ hp'.1.1,
    one_mul,mul_one,abs_mul,abs_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)]
  rw [mul_comm |θ p.1.1 p.1.2 - θ p.1.1 (p.1.2 + p.2)|]

private theorem envEnergy_int {a b β L : ℝ} {θ : Scalar}
    (hθ : Measurable (Function.uncurry θ))
    (hd : (∫⁻ p in Icc a b ×ˢ ball (0:X) L, density β θ p) < ⊤) :
    Integrable (envEnergy β θ L) ((volume.restrict (Icc a b)).prod volume) := by
  let f (z : Z × X) :=
    (θ z.1.1 z.1.2 - θ z.1.1 (z.1.2+z.2)) ^ 2 * len z.2 ^ (-(2 + β))
  have hm : Measurable f := by
    have hg : Measurable (fun z : Z × X => θ z.1.1 (z.1.2 + z.2)) :=
      hθ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
    exact (((hθ.comp measurable_fst).sub hg).pow_const (2:ℕ)).mul
      ((measurable_len_rpow _).comp measurable_snd)
  have hi : Integrable f ((volume.restrict (Icc a b ×ˢ ball (0:X) L)).prod volume) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (len_nonneg _) _))).mp ?_
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp only [density] at hd
    simpa only [f,sub_sq_comm] using hd.ne
  have hj : IntegrableOn f (((univ:Set ℝ) ×ˢ ball (0:X) L) ×ˢ univ)
      (((volume.restrict (Icc a b)).prod volume).prod volume) := by
    rw [IntegrableOn,← Measure.restrict_prod_eq_prod_univ,
      ← Measure.prod_restrict,Measure.restrict_univ,
      Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hi
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc a b))
    (volume : Measure X) (volume : Measure X)
  rw [Measure.volume_eq_prod X X,← hp.integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding]
  refine (hj.integrable_indicator
    ((MeasurableSet.univ.prod measurableSet_ball).prod MeasurableSet.univ)).congr ?_
  filter_upwards with z
  simp [indicator,f,envEnergy]
  rfl

/-! ## Uniform reduction to three fixed tests -/

private def coord₁ (L : ℝ) (x : X) := cutoff L x * x.1

private def coord₂ (L : ℝ) (x : X) := cutoff L x * x.2

private theorem norm_le_coords (x : X) : ‖x‖ ≤ |x.1| + |x.2| := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private theorem weighted_disp (x w : X) {L : ℝ} (hx : x ∈ ball (0:X) L) :
    |cutoff L w| * ‖x-w‖ ≤
      |coord₁ L x - coord₁ L w| + |coord₂ L x - coord₂ L w| +
        |cutoff L x - cutoff L w| * L := by
  have he : cutoff L w • (x-w) = (cutoff L x • x - cutoff L w • w) -
      (cutoff L x - cutoff L w) • x := by
    rw [smul_sub,sub_smul]
    abel
  rw [← Real.norm_eq_abs,← norm_smul,he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (norm_le_coords _) (mul_le_mul_of_nonneg_left
    (mem_ball_zero_iff.mp hx).le (abs_nonneg _))

private theorem cut_pair_inside {φ : X → ℝ} {F D L : ℝ} {x w y : X}
    (hx : x ∈ ball (0:X) L)
    (hφ : ∀ z, cutoff L z * φ (z-y) = φ (z-y))
    (hf : ∀ z, |φ z| ≤ F) (hd : 0 ≤ D) (hlip : ∀ z z', |φ z-φ z'| ≤ D * ‖z-z'‖) :
    |φ (x-y) - φ (w-y)| ≤
      (F + D*L) * |cutoff L x - cutoff L w| +
      D * (|coord₁ L x - coord₁ L w| + |coord₂ L x - coord₂ L w|) := by
  have he : φ (x-y) - φ (w-y) =
      (cutoff L x - cutoff L w) * φ (x-y) + cutoff L w * (φ (x-y)-φ (w-y)) := by
    rw [sub_mul,mul_sub,hφ,hφ]
    ring
  have hg := hlip (x-y) (w-y)
  rw [sub_sub_sub_cancel_right] at hg
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hg (abs_nonneg _))).trans
  rw [mul_left_comm |cutoff L w|]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_disp x w hx) hd)).trans_eq
  ring

private theorem cut_pair {φ : X → ℝ} {F D L : ℝ} {y : X} (hL : 0 < L)
    (hs : ∀ x, x-y ∈ tsupport φ → x ∈ ball (0:X) L)
    (hf : ∀ z, |φ z| ≤ F) (hF : 0 ≤ F) (hd : 0 ≤ D)
    (hlip : ∀ z z', |φ z-φ z'| ≤ D * ‖z-z'‖) (x w : X) :
    |φ (x-y) - φ (w-y)| ≤
      (F + D*L) * |cutoff L x - cutoff L w| +
      D * (|coord₁ L x - coord₁ L w| + |coord₂ L x - coord₂ L w|) := by
  have hz (z : X) (h : z ∉ ball (0:X) L) : φ (z-y) = 0 := by
    by_contra he
    exact h (hs z (subset_tsupport _ he))
  have hφ (z : X) : cutoff L z * φ (z-y) = φ (z-y) := by
    by_cases h : z ∈ ball (0:X) L
    · rw [cutoff_one hL h,one_mul]
    · rw [hz z h,mul_zero]
  by_cases hx : x ∈ ball (0:X) L
  · exact cut_pair_inside hx hφ hf hd hlip
  by_cases hw : w ∈ ball (0:X) L
  · rw [abs_sub_comm (φ _),abs_sub_comm (cutoff L x),
      abs_sub_comm (coord₁ L x),abs_sub_comm (coord₂ L x)]
    exact cut_pair_inside hw hφ hf hd hlip
  rw [hz x hx,hz w hw,sub_self,abs_zero]
  positivity

private theorem cut_drift {φ : X → ℝ} {D L : ℝ} {y : X} (hL : 0 < L)
    (hs : ∀ x, x-y ∈ tsupport φ → x ∈ ball (0:X) L)
    (hd : 0 ≤ D) (hφ : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) (x v : X) :
    |fderiv ℝ φ (x-y) v| ≤ D *
      (|fderiv ℝ (coord₁ L) x v| + |fderiv ℝ (coord₂ L) x v|) := by
  by_cases hx : x ∈ ball (0:X) L
  · have h₁ : coord₁ L =ᶠ[𝓝 x] Prod.fst := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      rw [coord₁,cutoff_one hL hz,one_mul]
    have h₂ : coord₂ L =ᶠ[𝓝 x] Prod.snd := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      rw [coord₂,cutoff_one hL hz,one_mul]
    rw [h₁.fderiv_eq,h₂.fderiv_eq,fderiv_fst,fderiv_snd,← Real.norm_eq_abs]
    exact ((fderiv ℝ φ (x-y)).le_opNorm v).trans
      (mul_le_mul (hφ _) (norm_le_coords v) (norm_nonneg _) hd)
  · have h : x-y ∉ tsupport φ := fun hz => hx (hs x hz)
    rw [fderiv_of_notMem_tsupport ℝ h]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity

/-- A family of translated test functions admits integrable majorants
independent of the individual translate. Bounds on β are unnecessary here. -/
theorem moving_envelope {I : Set ℝ} {a b β α : ℝ} {θ : Scalar} {u : Vector}
    {φ : X → ℝ} (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (R : ℝ) : ∃ A E, MovingEnvelope β θ u φ a b R A E := by
  obtain ⟨η,hη,hcη,hiη,_,_,he⟩ := exists_time_cutoff hI hsub
  obtain ⟨S,hS⟩ := (show IsCompact (tsupport φ) from hc).exists_bound_of_continuousOn
    (continuous_id : Continuous (id : X → X)).continuousOn
  let L := max 0 (S+R) + 1
  have hL : 0 < L := by unfold L; linarith [le_max_left 0 (S+R)]
  have hsup (y : X) (hy : ‖y‖ ≤ R) (x : X) (hx : x-y ∈ tsupport φ) :
      x ∈ ball (0:X) L := by
    apply mem_ball_zero_iff.mpr
    have h₁ : ‖x-y‖ ≤ S := hS _ hx
    unfold L
    linarith [norm_sub_norm_le x y, le_max_right 0 (S+R)]
  obtain ⟨F₀,hF₀⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨D₀,hD₀⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  let F := max 0 F₀
  let D := max 0 D₀
  have hF : 0 ≤ F := le_max_left _ _
  have hD : 0 ≤ D := le_max_left _ _
  have hf (z : X) : |φ z| ≤ F := by
    rw [← Real.norm_eq_abs]
    exact (hF₀ z).trans (le_max_right _ _)
  have hd (z : X) : ‖fderiv ℝ φ z‖ ≤ D := (hD₀ z).trans (le_max_right _ _)
  have hlip (z w : X) : |φ z - φ w| ≤ D * ‖z-w‖ := by
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hd x) (mem_univ w) (mem_univ z)
  have h₀ := cutoff_contDiff L
  have h₁ : ContDiff ℝ ∞ (coord₁ L) := h₀.mul contDiff_fst
  have h₂ : ContDiff ℝ ∞ (coord₂ L) := h₀.mul contDiff_snd
  have hχ := cutoff_compact hL
  have hT₀ := spatialTest_valid hη hcη hiη h₀ hχ
  have hT₁ := spatialTest_valid hη hcη hiη h₁ (show HasCompactSupport (coord₁ L) from
    hχ.mul_right (f' := Prod.fst))
  have hT₂ := spatialTest_valid hη hcη hiη h₂ (show HasCompactSupport (coord₂ L) from
    hχ.mul_right (f' := Prod.snd))
  have hu := hs.2.2.2.1
  have hw := hs.2.2.2.2.1
  obtain ⟨_,_,hslab,_⟩ := hs.2.2.1
  obtain ⟨_,_,_,hden⟩ := hslab a b hab hsub
  let A (p : Z) := D * (envDrift u (coord₁ L) p + envDrift u (coord₂ L) p)
  let W (p : ℝ × X × X) := (F + D*L) * envDiff β θ (cutoff L) p +
      D * (envDiff β θ (coord₁ L) p + envDiff β θ (coord₂ L) p)
  let E (p : ℝ × X × X) := F * envEnergy β θ L p + W p
  refine ⟨A,E,?_,?_,?_,?_,?_⟩
  · exact ((envDrift_int hu hT₁ hη h₁ he).add
      (envDrift_int hu hT₂ hη h₂ he)).const_mul D
  · exact ((envEnergy_int hs.1 (hden L hL)).const_mul F).add
      (((envDiff_int hw hT₀ he).const_mul (F + D*L)).add
        (((envDiff_int hw hT₁ he).add (envDiff_int hw hT₂ he)).const_mul D))
  · exact Eventually.of_forall fun p y hy =>
      cut_drift hL (hsup y hy) hD hd p.2 (u p.1 p.2)
  · filter_upwards with p
    intro y hy
    have hW : 0 ≤ W p := add_nonneg
      (mul_nonneg (add_nonneg hF (mul_nonneg hD hL.le)) (envDiff_nonneg _ _ _ _))
      (mul_nonneg hD (add_nonneg (envDiff_nonneg _ _ _ _) (envDiff_nonneg _ _ _ _)))
    apply le_trans _ (le_add_of_nonneg_right hW)
    by_cases hx : p.2.1 ∈ ball (0:X) L
    · rw [envEnergy,ite_eq_left hx,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)) (Real.rpow_nonneg (len_nonneg _) _)
    · have hz : φ (p.2.1-y) = 0 := by
        by_contra h
        exact hx (hsup y hy _ (subset_tsupport _ h))
      rw [envEnergy,ite_eq_right hx,hz,abs_zero,zero_mul,zero_mul,mul_zero]
  · filter_upwards with p
    intro y hy
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hF (envEnergy_nonneg β θ L p)))
    have hp := cut_pair hL (hsup y hy) hf hF hD hlip p.2.1 (p.2.1+p.2.2)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
      (Real.rpow_nonneg (len_nonneg _) _)).trans_eq
    unfold W envDiff
    ring

/-- A fixed spatial majorant controls the values and derivative norms of
all translates in a bounded family. -/
theorem translated_test_envelope {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (R : ℝ) :
    ∃ W : X → ℝ, Integrable W ∧ (∀ x, 0 ≤ W x) ∧ ∀ x y : X, ‖y‖ ≤ R →
      |φ (x-y)| ≤ W x ∧ ‖fderiv ℝ φ (x-y)‖ ≤ W x := by
  obtain ⟨S,hS⟩ := (show IsCompact (tsupport φ) from hc).exists_bound_of_continuousOn
    (continuous_id : Continuous (id : X → X)).continuousOn
  obtain ⟨F,hF⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  let L := max 0 (S+R) + 1
  let C := max 0 (max F D)
  have hL : 0 < L := by unfold L; linarith [le_max_left 0 (S+R)]
  have hi : IntegrableOn (fun _ : X => C) (ball (0:X) L) :=
    integrableOn_const (by rw [volume_ball_X _ hL.le]; exact ENNReal.ofReal_ne_top)
  refine ⟨(ball (0:X) L).indicator (fun _ => C),hi.integrable_indicator measurableSet_ball,
    indicator_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro x y hy
  by_cases hx : x ∈ ball (0:X) L
  · rw [indicator_of_mem hx,← Real.norm_eq_abs]
    exact ⟨(hF _).trans ((le_max_left _ D).trans (le_max_right _ _)),
      (hD _).trans ((le_max_right F _).trans (le_max_right _ _))⟩
  · have hz : x-y ∉ tsupport φ := by
      intro ht
      apply hx
      apply mem_ball_zero_iff.mpr
      have hh : ‖x-y‖ ≤ S := hS _ ht
      unfold L
      linarith [norm_sub_norm_le x y,le_max_right 0 (S+R)]
    have h₀ : φ (x-y) = 0 := by
      by_contra h
      exact hz (subset_tsupport _ h)
    rw [indicator_of_notMem hx,h₀,fderiv_of_notMem_tsupport ℝ hz,abs_zero,norm_zero]
    exact ⟨le_rfl,le_rfl⟩

/-- The bound for a velocity error has precisely L¹ cost in time. -/
theorem moving_vel_bound {a b : ℝ} {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ → X, IntegrableOn w (Icc a b) →
      ∃ A : Z → ℝ, Integrable A ((volume.restrict (Icc a b)).prod volume) ∧
      (∫ p, A p ∂(volume.restrict (Icc a b)).prod volume) ≤ C * (∫ t in Icc a b, ‖w t‖) ∧
      ∀ᵐ p ∂((volume.restrict (Icc a b)).prod volume : Measure Z),
        ∀ y : X, ‖y‖ ≤ R → |fderiv ℝ φ (p.2-y) (w p.1)| ≤ A p := by
  obtain ⟨W,hi,hn,hW⟩ := translated_test_envelope hφ hc R
  refine ⟨∫ x, W x,integral_nonneg hn,fun w hw =>
    ⟨fun p => ‖w p.1‖ * W p.2,hw.integrable.norm.mul_prod hi,?_,?_⟩⟩
  · rw [integral_prod_mul (fun t => ‖w t‖) W,mul_comm]
  · filter_upwards with p
    intro y hy
    rw [← Real.norm_eq_abs,mul_comm]
    exact ((fderiv ℝ φ (p.2-y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hW p.2 y hy).2 (norm_nonneg _))

theorem movingDrift_aeMeasurable {a b : ℝ} {φ : X → ℝ} {u : Vector} {Y v : ℝ → X}
    (hu : Measurable (Function.uncurry u)) (hφ : ContDiff ℝ ∞ φ)
    (hY : ContinuousOn Y (Icc a b)) (hv : IntegrableOn v (Icc a b)) :
    AEMeasurable (Function.uncurry (movingDrift u φ Y v))
      ((volume.restrict (Icc a b)).prod volume) := by
  have h : Continuous (fun p : X × X => fderiv ℝ φ p.1 p.2) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  exact h.measurable.comp_aemeasurable
    ((measurable_snd.aemeasurable.sub (hY.aemeasurable measurableSet_Icc).comp_fst).prodMk
      (hu.aemeasurable.sub hv.integrable.aemeasurable.comp_fst))

theorem MovingEnvelope.control {β a b R : ℝ} {θ : Scalar} {u : Vector}
    {φ : X → ℝ} {Y v : ℝ → X} {A : Z → ℝ} {E : ℝ × X × X → ℝ}
    (he : MovingEnvelope β θ u φ a b R A E)
    (hθ : Measurable (Function.uncurry θ)) (hu : Measurable (Function.uncurry u))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hY : ContinuousOn Y (Icc a b)) (hv : IntegrableOn v (Icc a b))
    (hR : ∀ t ∈ Icc a b, ‖Y t‖ ≤ R) :
    MovingControl β θ u φ Y v a b := by
  let μ := (volume.restrict (Icc a b)).prod (volume : Measure (X × X))
  have hY' : AEMeasurable (fun p : ℝ × X × X => Y p.1) μ :=
    (hY.aemeasurable measurableSet_Icc).comp_fst
  have h₁ := hφ.continuous.measurable.comp_aemeasurable
    (measurable_snd.fst.aemeasurable.sub hY')
  have h₂ := hφ.continuous.measurable.comp_aemeasurable
    ((measurable_snd.fst.add measurable_snd.snd).aemeasurable.sub hY')
  have hδ : Measurable (fun p : ℝ × X × X => θ p.1 p.2.1 - θ p.1 (p.2.1+p.2.2)) :=
    (hθ.comp (measurable_fst.prodMk measurable_snd.fst)).sub
      (hθ.comp (measurable_fst.prodMk (measurable_snd.fst.add measurable_snd.snd)))
  have hk := (measurable_len_rpow (-(2+β))).comp
    (measurable_snd.snd : Measurable (fun p : ℝ × X × X => p.2.2))
  have hr : ∀ᵐ t ∂volume.restrict (Icc a b), ‖Y t‖ ≤ R :=
    (ae_restrict_mem measurableSet_Icc).mono hR
  constructor
  · obtain ⟨_,_,hwa⟩ := moving_vel_bound (a := a) (b := b) hφ hc R
    obtain ⟨W,hW,_,hb⟩ := hwa v hv
    refine Integrable.mono' (he.intA.add hW)
      (movingDrift_aeMeasurable hu hφ hY hv).aestronglyMeasurable ?_
    filter_upwards [he.drift,hb,Measure.quasiMeasurePreserving_fst.ae hr] with p hp hw ht
    rw [Real.norm_eq_abs,movingDrift,map_sub]
    exact (abs_sub _ _).trans (add_le_add (hp _ ht) (hw _ ht))
  · refine Integrable.mono' he.intE
      ((h₁.norm.mul (hδ.pow_const (2 : ℕ)).aemeasurable).mul hk.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [he.energy,Measure.quasiMeasurePreserving_fst.ae hr] with p hp ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (len_nonneg _) _))]
    exact hp _ ht
  · refine Integrable.mono' he.intE
      (((h₁.sub h₂).norm.mul hδ.norm.aemeasurable).mul hk.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [he.difference,Measure.quasiMeasurePreserving_fst.ae hr] with p hp ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (len_nonneg _) _))]
    exact hp _ ht

theorem moving_control {I : Set ℝ} {a b β α : ℝ} {θ : Scalar} {u : Vector}
    {φ : X → ℝ} {Y v : ℝ → X} (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hY : ContinuousOn Y (Icc a b)) (hv : IntegrableOn v (Icc a b)) :
    MovingControl β θ u φ Y v a b := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  obtain ⟨_,_,he⟩ := moving_envelope hI hab hsub hs hφ hc R
  exact he.control hs.1 hs.2.1 hφ hc hY hv hR

/-! ## Incompressibility in a translating frame -/

private theorem static_integral_zero {I : Set ℝ} {u : Vector} {η : ℝ → ℝ} {ψ : X → ℝ}
    (hu : incompressible I u) (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hiη : tsupport η ⊆ I) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun p : Z => η p.1 * fderiv ℝ ψ p.2 (u p.1 p.2)) (volume.prod volume) ∧
    (∫ p : Z, η p.1 * fderiv ℝ ψ p.2 (u p.1 p.2) ∂volume.prod volume) = 0 := by
  rw [← Measure.volume_eq_prod]
  have h := hu _ (spatialTest_valid hη hcη hiη hψ hcψ)
  simp only [spatialTest_dir hη hψ] at h
  exact h

private theorem static_zero_ae {I : Set ℝ} {a b : ℝ} {u : Vector} {ψ : X → ℝ}
    (hI : IsOpen I) (hsub : Icc a b ⊆ I) (hu : incompressible I u)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), (∫ x : X, fderiv ℝ ψ x (u t x)) = 0 := by
  obtain ⟨η,hη,hcη,hiη,_,_,he⟩ := exists_time_cutoff hI hsub
  have hi := (static_integral_zero hu hη hcη hiη hψ hcψ).1.integral_prod_left
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    (by
      intro g hg hcg
      have ht : tsupport (g * η) ⊆ I :=
        (tsupport_mul_subset_right (f := g) (g := η)).trans hiη
      have hv := static_integral_zero hu (hg.mul hη) hcg.mul_right ht hψ hcψ
      have hh := hv.2
      rw [integral_prod _ hv.1] at hh
      simp only [smul_eq_mul,integral_const_mul,mul_assoc] at hh ⊢
      exact hh)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hz] with t ht h
  simpa only [he t ht,one_mul] using h

theorem translated_static_zero_ae {I : Set ℝ} {a b : ℝ} {u : Vector} {φ : X → ℝ}
    (hI : IsOpen I) (hsub : Icc a b ⊆ I) (hu : incompressible I u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (y : X) :
    ∀ᵐ t ∂volume.restrict (Icc a b), (∫ x : X, fderiv ℝ φ (x-y) (u t x)) = 0 := by
  let ψ : X → ℝ := fun x => φ (x-y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hcψ : HasCompactSupport ψ := by
    have hh : IsCompact ((fun z : X => z+y) '' tsupport φ) :=
      (show IsCompact (tsupport φ) from hc).image (continuous_id.add continuous_const)
    exact HasCompactSupport.of_support_subset_isCompact hh
      (fun x hx => ⟨x-y,subset_tsupport φ hx,sub_add_cancel x y⟩)
  have hd (x : X) : fderiv ℝ ψ x = fderiv ℝ φ (x-y) := by
    exact ((hφ.differentiable (by simp) (x-y)).hasFDerivAt.comp x
      (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) y)).fderiv
  simpa only [hd] using static_zero_ae hI hsub hu hψ hcψ

/-- A constant velocity contributes zero spatial integral for every translate. -/
theorem translated_direction_integral {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (y v : X) :
    Integrable (fun x : X => fderiv ℝ φ (x-y) v) ∧ (∫ x, fderiv ℝ φ (x-y) v) = 0 := by
  have hm : Integrable (fun x => fderiv ℝ φ x v) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hz := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure X)) (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa only [one_mul] using hm) (by simpa only [one_mul] using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
  refine ⟨hm.comp_sub_right y,?_⟩
  rw [integral_sub_right_eq_self (fun x => fderiv ℝ φ x v)]
  simpa using hz

open TopologicalSpace

/-- All centers in a fixed bounded set have one common exceptional set
in time. A countable dense testing family is enlarged using the envelope,
without taking an uncountable intersection of full-measure sets. -/
private theorem translated_bounded_zero_ae {I : Set ℝ} {a b β α : ℝ} {θ : Scalar} {u : Vector}
    {φ : X → ℝ} (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y : X, ‖y‖ < R →
      Integrable (fun x : X => fderiv ℝ φ (x-y) (u t x)) ∧
      (∫ x : X, fderiv ℝ φ (x-y) (u t x)) = 0 := by
  obtain ⟨A,_,he⟩ := moving_envelope hI hab hsub hs hφ hc R
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n : ℕ,
      (∫ x : X, fderiv ℝ φ (x - denseSeq X n) (u t x)) = 0 :=
    ae_all_iff.mpr fun n => translated_static_zero_ae hI hsub hs.2.2.2.1 hφ hc (denseSeq X n)
  filter_upwards [he.intA.prod_right_ae,Measure.ae_ae_of_ae_prod he.drift,hd] with t hi hb ht
  intro y hy
  let g (z x : X) := fderiv ℝ φ (x-z) (u t x)
  have hm (z : X) : Measurable (g z) := by
    have hu : Measurable (u t) := hs.2.1.comp (measurable_const.prodMk measurable_id)
    have h : Continuous (fun p : X × X => fderiv ℝ φ p.1 p.2) :=
      ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
    exact h.measurable.comp ((measurable_id.sub_const z).prodMk hu)
  have hbound (z : X) (hz : ‖z‖ ≤ R) : ∀ᵐ x : X, ‖g z x‖ ≤ A (t,x) := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    exact hx z hz
  refine ⟨hi.mono' (hm y).aestronglyMeasurable (hbound y hy.le),?_⟩
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp ((denseRange_denseSeq X) y)
  have hlim : Tendsto (fun n => ∫ x, g (w n) x) atTop (𝓝 (∫ x, g y x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => A (t,x))
      (Eventually.of_forall fun n => (hm (w n)).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [hw'.norm.eventually (gt_mem_nhds hy)] with n hn
      exact hbound _ hn.le
    · filter_upwards with x
      have h : Continuous (fun z => g z x) :=
        ((hφ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const
      exact (h.tendsto y).comp hw'
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨k,hk⟩ := hw n
  change 0 = ∫ x, g (w n) x
  rw [← hk]
  exact (ht k).symm

/-- Incompressibility survives every choice of the spatial shift and
of the subtracted constant velocity, simultaneously at almost every time. -/
theorem moving_incompressible_all {I : Set ℝ} {a b β α : ℝ} {θ : Scalar} {u : Vector}
    {φ : X → ℝ} (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y w : X,
      Integrable (fun x : X => fderiv ℝ φ (x-y) (u t x - w)) ∧
      (∫ x : X, fderiv ℝ φ (x-y) (u t x - w)) = 0 := by
  have hf := ae_all_iff.mpr (fun n : ℕ =>
    translated_bounded_zero_ae hI hab hsub hs hφ hc (n:ℝ))
  filter_upwards [hf] with t ht
  intro y w
  obtain ⟨n,hn⟩ := exists_nat_gt ‖y‖
  obtain ⟨hu,hu₀⟩ := ht n y hn
  obtain ⟨hv,hv₀⟩ := translated_direction_integral hφ hc y w
  simp only [map_sub]
  exact ⟨hu.sub hv,by rw [integral_sub hu hv,hu₀,hv₀,sub_zero]⟩

theorem moving_incompressible_ac {I : Set ℝ} {a b β α : ℝ} {θ : Scalar} {u : Vector}
    {φ : X → ℝ} {Y v : ℝ → X} (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I)
    (hs : suitableLift I β α θ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (_hY : ContinuousOn Y (Icc a b)) (_hv : IntegrableOn v (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Integrable (movingDrift u φ Y v t) ∧
      (∫ x, movingDrift u φ Y v t x) = 0 :=
  (moving_incompressible_all hI hab hsub hs hφ hc).mono fun t ht => ht (Y t) (v t)

end PartialSQG
