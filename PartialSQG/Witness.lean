/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.KernelAngle
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Constant scalar fields and spatially uniform drifts

Every constant scalar, with any measurable spatially uniform drift
essentially bounded on compact time sets, satisfies all the lift laws.
In particular the suitable class is nonempty on every time interval.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Set Filter
open scoped ContDiff

private theorem witness_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (v : E) :
    Integrable (fun x => fderiv ℝ ψ x v) μ ∧ (∫ x, fderiv ℝ ψ x v ∂μ) = 0 := by
  have hm : Integrable (fun x => fderiv ℝ ψ x v) μ :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hi : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hz := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ => (1 : ℝ)) (g := ψ) (v := v)
    (by simp) (by simpa only [one_mul] using hm) (by simpa only [one_mul] using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hψ.differentiable (by simp) x)
  exact ⟨hm,by simpa using hz⟩

variable {I : Set ℝ} {b : ℝ → X} {ψ : Z → ℝ}


private theorem witness_spatial (hψ : test I ψ) (t : ℝ) (d : X) :
    (∫ x : X, fderiv ℝ ψ (t,x) (0,d)) = 0 := by
  let φ := fun x : X => ψ (t,x)
  have hs : ContDiff ℝ ∞ φ := hψ.1.comp (contDiff_const.prodMk contDiff_id)
  have hc : HasCompactSupport φ := by
    have hk : IsCompact (Prod.snd '' tsupport ψ) :=
      (show IsCompact (tsupport ψ) from hψ.2.1).image continuous_snd
    exact HasCompactSupport.of_support_subset_isCompact hk
      (fun x hx => ⟨(t,x), subset_tsupport ψ hx, rfl⟩)
  have hd (x : X) : fderiv ℝ φ x d = fderiv ℝ ψ (t,x) (0,d) := by
    have h : fderiv ℝ φ x = (fderiv ℝ ψ (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
      ((hψ.1.differentiable (by simp) (t,x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).fderiv
    rw [h]
    rfl
  simpa only [hd] using (witness_derivative volume hs hc d).2

/-- Spatially uniform velocity components may vary measurably in time. -/
theorem incompressible_uniform (hb : Measurable b)
    (hB : ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      ∃ M ≥ (0:ℝ), ∀ᵐ t ∂volume.restrict K, ‖b t‖ ≤ M) :
    incompressible I (fun t _ => b t) := by
  intro ψ hψ
  have hk : IsCompact (Prod.fst '' tsupport ψ) :=
    (show IsCompact (tsupport ψ) from hψ.2.1).image continuous_fst
  obtain ⟨M,hM,hbM⟩ := hB _ hk (by
    rintro _ ⟨P,hP,rfl⟩
    exact (hψ.2.2 hP).1)
  let g (P : Z) := fderiv ℝ ψ P (0,b P.1)
  have hd := hψ.1.continuous_fderiv (by simp)
  have hm : Measurable g := by
    have h : Continuous (fun p : Z × Z => fderiv ℝ ψ p.1 p.2) :=
      (hd.comp continuous_fst).clm_apply continuous_snd
    exact h.measurable.comp (measurable_id.prodMk
      (measurable_const.prodMk (hb.comp measurable_fst)))


  have hi : Integrable g := by
    have hI : Integrable (fderiv ℝ ψ) :=
      hd.integrable_of_hasCompactSupport (hψ.2.1.fderiv ℝ)
    refine (hI.norm.mul_const M).mono' hm.aestronglyMeasurable ?_
    have hguard : ∀ᵐ P : Z, P.1 ∈ Prod.fst '' tsupport ψ → ‖b P.1‖ ≤ M :=
      Measure.quasiMeasurePreserving_fst.ae (ae_imp_of_ae_restrict hbM)
    filter_upwards [hguard] with P hP
    by_cases hp : P ∈ tsupport ψ
    · refine ((fderiv ℝ ψ P).le_opNorm (0,b P.1)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Prod.norm_def]
      exact max_le (by simpa using hM) (hP ⟨P,hp,rfl⟩)
    simp [g,fderiv_of_notMem_tsupport ℝ hp]
  refine ⟨hi,?_⟩
  change (∫ P, g P) = 0
  rw [Measure.volume_eq_prod ℝ X,integral_prod _ hi]
  simp only [g,witness_spatial hψ,integral_zero]



variable {u : Vector}

/-- Both the time and spatial parts of every constant scalar flux integrate to zero. -/
theorem incompressible.constant_flux (hu : incompressible I u)
    (hψ : test I ψ) (c : ℝ) (F : ℝ → ℝ) :
    Integrable (flux (fun _ _ => c) u ψ F) ∧
      (∫ P, flux (fun _ _ => c) u ψ F P) = 0 := by
  let D (P : Z) := fderiv ℝ ψ P (1,0)
  let E (P : Z) := fderiv ℝ ψ P (0,u P.1 P.2)
  have hd : Integrable D ∧ (∫ P, D P) = 0 :=
    witness_derivative ((volume : Measure ℝ).prod (volume : Measure X)) hψ.1 hψ.2.1 (1,0)
  have he : Integrable E ∧ (∫ P, E P) = 0 := hu ψ hψ
  have hid : flux (fun _ _ => c) u ψ F = fun P => F c * (D P + E P) := by
    funext P
    unfold flux D E
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [hid]
  exact ⟨(hd.1.add he.1).const_mul _,by
    rw [integral_const_mul,integral_add hd.1 he.1,hd.2,he.2,add_zero,mul_zero]⟩

lemma constant_pairTerm (β c : ℝ) (ψ : Z → ℝ) (G : ℝ → ℝ) :
    pairTerm β (fun _ _ => c) ψ G = fun _ => 0 := by
  funext z
  simp [pairTerm]

theorem incompressible.constant_weakLaw (hu : incompressible I u)
    (β α c : ℝ) : weakLaw I β α (fun _ _ => c) u := by
  intro ψ hψ
  obtain ⟨hi,hz⟩ := hu.constant_flux hψ c id
  exact ⟨hi,by simp [constant_pairTerm], by simp [hz,constant_pairTerm]⟩

theorem incompressible.constant_entropyLaw (hu : incompressible I u)
    (β α q c : ℝ) : entropyLaw I β α q (fun _ _ => c) u := by
  intro d ψ hψ _
  obtain ⟨hi,hz⟩ := hu.constant_flux hψ c (fun v => |v-d|^q)
  exact ⟨hi,by simp [constant_pairTerm], by simp [hz,constant_pairTerm]⟩



/-- The full far difference, including the reference kernel, must be integrated
before any cancellation is used. -/
theorem graph_constant (I : Set ℝ) (c : ℝ) (b : ℝ → X) :
    graph I (fun _ _ => c) (fun t _ => b t) b := by
  refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
  have hn : nearIntegrand (fun _ _ => c) t x = fun _ => 0 := by
    funext y
    simp [nearIntegrand]
  have hf : farIntegrand (fun _ _ => c) t x = fun y => c • (farK (x-y) - farK (-y)) := rfl
  rw [hn,hf]
  exact ⟨by simp, (integrable_farK_sub x).smul c, by
    rw [integral_smul,integral_farK_sub_eq_zero,smul_zero,integral_zero,add_zero,add_zero]⟩



theorem boundedSlab_constant (β c : ℝ)
    (hB : ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      ∃ M ≥ (0:ℝ), ∀ᵐ t ∂volume.restrict K, ‖b t‖ ≤ M) :
    boundedSlab I β (fun _ _ => c) b := by
  intro s t _ hI
  obtain ⟨M,_,hM⟩ := hB (Icc s t) isCompact_Icc hI
  refine ⟨max 1 (max M |c|), le_max_left _ _, ?_, ?_⟩
  · filter_upwards [hM] with τ hτ
    exact ⟨hτ.trans ((le_max_left _ _).trans (le_max_right _ _)),
      Eventually.of_forall fun _ => (le_max_right _ _).trans (le_max_right _ _)⟩
  intro R _
  simp [density]

/-- The representative, graph, weak identity and all shifted power laws
belong to the same lift, with no restriction on the scalar amplitude. -/
theorem suitableLift_constant_uniform (β α c : ℝ) (hb : Measurable b)
    (hB : ∀ K : Set ℝ, IsCompact K → K ⊆ I →
      ∃ M ≥ (0:ℝ), ∀ᵐ t ∂volume.restrict K, ‖b t‖ ≤ M) :
    suitableLift I β α (fun _ _ => c) (fun t _ => b t) := by
  have hu := incompressible_uniform hb hB
  exact ⟨measurable_const,hb.comp measurable_fst,
    ⟨b,hb,boundedSlab_constant β c hB,graph_constant I c b⟩,hu,
    hu.constant_weakLaw _ _ _,hu.constant_entropyLaw _ _ _ _⟩



/-- Continuous time dependence suffices even if the drift is unbounded at infinity. -/
theorem suitableLift_constant_continuous (I : Set ℝ) (β α c : ℝ) (hb : Continuous b) :
    suitableLift I β α (fun _ _ => c) (fun t _ => b t) := by
  apply suitableLift_constant_uniform β α c hb.measurable
  intro K hK _
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
  exact (hM t ht).trans (le_max_right _ _)

/-- Constant drifts include the canonical zero velocity. -/
theorem suitableLift_constant (I : Set ℝ) (β α c : ℝ) (d : X) :
    suitableLift I β α (fun _ _ => c) (fun _ _ => d) :=
  suitableLift_constant_continuous I β α c (continuous_const (y := d))

theorem suitableLift_nonempty (I : Set ℝ) (β α : ℝ) :
    ∃ (θ : Scalar) (u : Vector), suitableLift I β α θ u :=
  ⟨_,_,suitableLift_constant I β α 1 0⟩

/-- A direct check of the regularity predicate on the witnesses. -/
theorem singular_constant (I : Set ℝ) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    singular I β (fun _ _ => c) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  apply hz.2
  refine ⟨1,1-β/2,0,one_pos,by linarith,by linarith,le_rfl,
    (fun _ _ => c),measurable_const,Eventually.of_forall (fun _ =>
      Eventually.of_forall fun _ => rfl),?_⟩
  intro t _ x _ y _
  simp

end PartialSQG
