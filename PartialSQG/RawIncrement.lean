/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.ContinuousDifferences
public import PartialSQG.RawEntropy
public import PartialSQG.RawTransport
public import PartialSQG.NormalizedFlux
public import PartialSQG.PropagationStep

/-!
# From the normalized equation to the raw increment

The two time-dependent majorants are the q-th power of the mollification
error on the inner square and one plus the pair integral on the parent
square. Their integrals are uniform in the ratio and normalization.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter MeasureTheory Metric Propagation
open scoped ENNReal

variable {α β ν q σ μ ε e ℓ P b b₀ C : ℝ} {f : Scalar} {v : Vector}

def rawAmplitude (α β ν q σ P : ℝ) : ℝ :=
  max (mollOriginCost (α/ν) β q σ P) (mollDiffCost (α/ν) β q σ P)

def rawCost (α β ν q σ P : ℝ) : ℝ :=
  let A := rawAmplitude α β ν q σ P
  max 16 (max (anchorCost q A)
    (max (α/(2*ν) * rawSpatialCost β q σ A) (rawAdvC β q σ P)))

theorem rawCost_ge_one (α β ν q σ P : ℝ) : 1 ≤ rawCost α β ν q σ P :=
  (show (1:ℝ) ≤ 16 by norm_num).trans (le_max_left _ _)

/-- Bounded remainder after removing the unit near interaction. -/
def rawVelocity (β P b : ℝ) (f : Scalar) (v : Vector) : Prop :=
  ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
    (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
    ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
      ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • smoothNearK 1 (y-z)

private def majorant (β q C ε e ℓ : ℝ) (f : Scalar) (s : ℝ) : ℝ :=
  C * (ℓ^(q+2-β) + ℓ^(-β)*mollError q ε (f s) + (e/ℓ)*(1 + pair β q (f s) 0 16))

private theorem combined_bound {R T J F : ℝ} (ha : 0 < α) (hν : 0 < ν)
    (he : 0 < e) (hl : 0 < ℓ) (hJ : 0 ≤ J) (hF : 0 ≤ F)
    (hS : R ≤ rawSpatialCost β q σ (rawAmplitude α β ν q σ P) * J)
    (hT : T ≤ rawAdvC β q σ P / ℓ * F) :
    e*T + α/(2*ν)*R ≤ rawCost α β ν q σ P * (J + (e/ℓ)*F) := by
  let A := rawAmplitude α β ν q σ P
  have hs : α/(2*ν) * rawSpatialCost β q σ A ≤ rawCost α β ν q σ P :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have ht : rawAdvC β q σ P ≤ rawCost α β ν q σ P :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  rw [add_comm, mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_)
    ((mul_le_mul_of_nonneg_left hT he.le).trans ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs hJ
  · rw [show e*(rawAdvC β q σ P / ℓ * F) = rawAdvC β q σ P * (e/ℓ*F) by ring]
    exact mul_le_mul_of_nonneg_right ht (by positivity)

private theorem slice_bounds (hf : chartSize β q σ 1 b₀ f)
    (hw : ZeroMeanLaw (Ioo (-1) b₀) (α/ν) β e f v)
    (ha : 0 < α) (hν : 0 < ν) (hb : 2/3 ≤ β) (hu : β < 1)
    (hq : q = 4/(2-β)) (hσ : σ < 1) (hP : 0 ≤ P) (hV : rawVelocity β P b₀ f v)
    (he : 0 < e) (hμ : 0 < μ) (hμ' : μ ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (heμ : e ≤ μ * ε^4) :
    ∀ᵐ s ∂volume.restrict (Icc (-(1/2)) b₀), ∀ ℓ ∈ radii μ,
      let C := rawCost α β ν q σ P
      let m := center q cutoff (f s) ℓ
      entropy q cutoff (f s) ℓ ≤ C * (ℓ^(q+2)+mollError q ε (f s)) ∧
      (Integrable (normAdv q ℓ (f s) (v s)) →
        e * (∫ x, normAdv q ℓ (f s) (v s) x) + α / (2*ν) *
          (entropyInteriorC β q cutoffC * ℓ ^ (-β) * mass q (f s) 0 (4*ℓ) m +
          entropyExteriorC β q * ℓ * mass (q-1) (f s) 0 (2*ℓ) m * entropyTail β (f s) m 0 ℓ)
        ≤ majorant β q C ε e ℓ f s) := by
  let A := rawAmplitude α β ν q σ P
  have hb' : 1/2 ≤ β := by linarith
  have hb₀ : 0 < β := by linarith
  have hq' := (near_entropy_exponent hb hu hq).1.le
  have ha' := div_pos ha hν
  have hA : 0 ≤ A := (mollOriginCost_pos ha' hb₀ hu q hσ hP).le.trans (le_max_left _ _)
  have hs : Icc (-(1/2)) b₀ ⊆ Icc (-1) b₀ := Icc_subset_Icc (by norm_num) le_rfl
  obtain ⟨B,hB,hbB⟩ := hf.2.1
  have hd := hf.mollDiff_small hw ha' hb' hu hq' hσ nearKernel_smooth hP hV he.le hε hε' heμ
  have ho := hf.mollify_origin hw ha' hb' hu hq' hσ nearKernel_smooth hP hV he.le hε hε' heμ hμ'
  have ht := hf.raw_normAdv_bound hb hu hq hσ hP hV
  filter_upwards [hd,ho,ae_restrict_of_ae_restrict_of_subset hs ht,
    ae_restrict_of_ae_restrict_of_subset hs hbB,
    ae_restrict_of_ae_restrict_of_subset hs hf.2.2.1] with t hdt hot htt hbt hxt
  have hg (y : X) (hy : ‖y‖ ≤ 8) :
      |mollify ε (f t) y - mollify ε (f t) 0| ≤ A * (‖y‖+μ) := by
    have h := hdt 0 (by simp) y hy
    rw [zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hx (R : ℝ) (hR : 1 ≤ R) : mass q (f t) 0 R 0 ≤ R^(2+σ*q) := by
    simpa only [Real.one_rpow, one_mul] using hxt.2 R hR
  intro ℓ hℓ C m
  have hl := hμ.trans_le (radii_ge hμ hℓ)
  obtain ⟨hE,hS⟩ := raw_spatial hb₀ hu hq' hσ hε hl hℓ.2 (radii_ge hμ hℓ) hA
    hf.1.of_uncurry_left hB hbt hx (hot.trans (le_max_left _ _)) hg
  have hm := mollError_nonneg q ε (f t)
  have hp := pair_nonneg β q (f t) 0 16
  have hC : anchorCost q A ≤ C := le_max_of_le_right (le_max_left _ _)
  refine ⟨hE.trans (mul_le_mul_of_nonneg_right hC (by positivity)),fun hi => ?_⟩
  exact combined_bound ha hν he hl (by positivity) (by positivity) hS (htt ℓ hl hℓ.2 hi)

private theorem majorant_int {a : ℝ}
    (hE : IntegrableOn (fun u => mollError q ε (f u)) (Icc a b))
    (hF : IntegrableOn (fun u => 1 + pair β q (f u) 0 16) (Icc a b)) :
    IntegrableOn (majorant β q C ε e ℓ f) (Icc a b) := by
  have h₀ : IntegrableOn (fun _ => ℓ^(q+2-β)) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  exact ((h₀.integrable.add (hE.integrable.const_mul (ℓ^(-β)))).add
    (hF.integrable.const_mul (e/ℓ))).const_mul C

private theorem majorant_cum {a : ℝ}
    (hE : IntegrableOn (fun u => mollError q ε (f u)) (Icc a b))
    (hF : IntegrableOn (fun u => 1 + pair β q (f u) 0 16) (Icc a b)) (hab : a ≤ b) :
    cum (majorant β q C ε e ℓ f) a b = C * ((b-a)*ℓ^(q+2-β) +
      ℓ^(-β)*cum (fun u => mollError q ε (f u)) a b +
      (e/ℓ)*cum (fun u => 1 + pair β q (f u) 0 16) a b) := by
  have h₀ : IntegrableOn (fun _ => ℓ^(q+2-β)) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have h₁ := hE.integrable.const_mul (ℓ^(-β))
  have h₂ := hF.integrable.const_mul (e/ℓ)
  have h₃ : IntegrableOn (fun t => ℓ^(q+2-β) + ℓ^(-β)*mollError q ε (f t)) (Icc a b) :=
    h₀.integrable.add h₁
  unfold majorant cum
  rw [integral_const_mul, integral_add h₃.integrable h₂,
    integral_add h₀.integrable h₁, setIntegral_const, Real.volume_real_Icc_of_le hab,
    smul_eq_mul, integral_const_mul, integral_const_mul]

private theorem transport_cost {a : ℝ}
    (hf : chartSize β q σ 1 b₀ f) (hsub : Icc a b ⊆ Icc (-1) b₀)
    (hab : a ≤ b) (hd : b-a ≤ 1) :
    IntegrableOn (fun t => 1 + pair β q (f t) 0 16) (Icc a b) ∧
    cum (fun t => 1 + pair β q (f t) 0 16) a b ≤ 2 := by
  have hi := hf.2.2.2.1.mono_set hsub
  have hj : IntegrableOn (fun _ => (1:ℝ)) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine ⟨hj.integrable.add hi.integrable, ?_⟩
  have hp : (∫ t in Icc a b, pair β q (f t) 0 16) ≤ 1 := by
    refine (setIntegral_mono_set hf.2.2.2.1 (Eventually.of_forall fun _ => pair_nonneg ..)
      hsub.eventuallySubset).trans ?_
    simpa only [cum,Real.one_rpow] using hf.2.2.2.2
  unfold cum
  rw [integral_add hj.integrable hi.integrable, setIntegral_const, Real.volume_real_Icc_of_le hab,
    smul_eq_mul, mul_one]
  linarith

private theorem radii_countable (μ : ℝ) : (radii μ).Countable := by
  apply (countable_range (fun j : ℕ => (2:ℝ)^j * μ)).mono
  rintro ℓ ⟨⟨j,hj⟩,_⟩
  exact ⟨j,hj.symm⟩

private theorem epsilon_small (hb : 0 < β) (hq : 0 < q) (he : 0 < ε)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hS : ε^β ≤ μ^(q+2+β)) (he' : e ≤ ε^5) :
    e ≤ μ * ε^4 := by
  have h : ε ≤ μ :=
    (Real.rpow_le_rpow_iff he.le hμ.le hb).mp
      (hS.trans (Real.rpow_le_rpow_of_exponent_ge hμ hμ' (by linarith)))
  apply he'.trans
  rw [show (5:ℕ) = 4+1 by rfl, pow_succ']
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The unabsorbed increment on the parent time interval. Both the symmetric
    and backward geometries are allowed. The normalized law carries α/ν. -/
theorem chartSize.raw_increment_on (hf : chartSize β q σ 1 b₀ f)
    (hw : ZeroMeanLaw (Ioo (-1) b₀) (α/ν) β e f v)
    (ha : 0 < α) (hν : 0 < ν) (hb : 2/3 ≤ β) (hu : β < 1)
    (hq : q = 4/(2-β)) (hσ : σ < 1) (hP : 0 ≤ P) (hV : rawVelocity β P b₀ f v)
    (hN : ∀ ℓ ∈ radii μ, ∃ G, NormalizedEntropyOn α β ν q e ℓ (-3*μ^β) (μ^β*b) f v G)
    (he : 0 < e) (hμ : 0 < μ) (hμ' : μ < 1/64) (hwin : 3*μ^β < 1/2)
    (hε : 0 < ε) (hε' : ε < 1/4) (hS : ε^β ≤ μ^(q+2+β)) (he' : e ≤ ε^5)
    (h₀ : 0 ≤ b) (h₁ : b ≤ 1) (hend : μ^β*b ≤ b₀) :
    rawIncrement β q (rawCost α β ν q σ P) (entropyCoeff α ν q) ε e μ b f := by
  let C := rawCost α β ν q σ P
  let a := -3*μ^β
  let d := μ^β*b
  let J := Icc a d
  have hp : 0 < μ^β := by positivity
  have had : a ≤ d := (show a ≤ 0 by unfold a; linarith).trans (mul_nonneg hp.le h₀)
  have hlen : d-a ≤ 1 := by
    unfold d a
    linarith [mul_le_of_le_one_right hp.le h₁]
  have hsub : J ⊆ Icc (-(1/2)) b₀ := Icc_subset_Icc (by unfold a; linarith) hend
  have hsub' := hsub.trans (Icc_subset_Icc (by norm_num : (-1:ℝ) ≤ -(1/2)) le_rfl)
  have hβ : 0 < β := by linarith
  have hq₂ := (near_entropy_exponent hb hu hq).1.le
  have hμ₁ : μ ≤ 1 := by linarith
  have hε₁ : ε ≤ 1 := by linarith
  have heμ := epsilon_small hβ (by linarith : 0 < q) hε hμ hμ₁ hS he'
  have hg := ae_restrict_of_ae_restrict_of_subset hsub
    (slice_bounds hf hw ha hν hb hu hq hσ hP hV he hμ hμ₁ hε hε₁ heμ)
  obtain ⟨hE,hE'⟩ := hf.mollError_bound hβ hu.le (one_le_two.trans hq₂) hε hε₁ hsub'
  obtain ⟨hF,hF'⟩ := transport_cost hf hsub' had hlen
  let G := {s : ℝ | s ∈ J ∧ ∀ ℓ, ∀ hl : ℓ ∈ radii μ,
    entropy q cutoff (f s) ℓ ≤ C * (ℓ^(q+2)+mollError q ε (f s)) ∧ s ∈ (hN ℓ hl).choose}
  have hG : ∀ᵐ s ∂volume.restrict J, s ∈ G := by
    have hfull : ∀ᵐ s ∂volume.restrict J, ∀ ℓ, ∀ hl : ℓ ∈ radii μ, s ∈ (hN ℓ hl).choose :=
      (ae_ball_iff (radii_countable μ)).mpr fun ℓ hl => (hN ℓ hl).choose_spec.full
    filter_upwards [ae_restrict_mem measurableSet_Icc,hfull,hg] with s hs hst hgs
    exact ⟨hs,fun ℓ hl => ⟨(hgs ℓ hl).1,hst ℓ hl⟩⟩
  have hC : 16 ≤ C := le_max_left _ _
  refine ⟨cutoff,G,fun s => mollError q ε (f s),fun s => 1 + pair β q (f s) 0 16,
    fun ℓ hl => raw_cutoffData (hμ.trans_le (radii_ge hμ hl)), fun _ h => h.1,hG,
    hE,fun _ _ => mollError_nonneg ..,
    hE'.trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    hF,fun _ _ => add_nonneg zero_le_one (pair_nonneg ..), hF'.trans (by linarith),
    fun ℓ hl s hs => (hs.2 ℓ hl).1,?_⟩
  intro ℓ hl s hs t ht hst
  obtain ⟨B,hB,hbB⟩ := hf.2.1
  have hn := (hN ℓ hl).choose_spec
  have hinc := hn.dissipation ha hν hβ hu hq₂ (hμ.trans_le (radii_ge hμ hl)) hf.1
    ((ae_restrict_of_ae_restrict_of_subset hsub' hbB).mono fun _ h => ⟨B,hB,h⟩)
    (majorant_int (C := C) (e := e) (ℓ := ℓ) hE hF)
    ((hg.and hn.adv).mono fun _ h => (h.1 ℓ hl).2 h.2)
  have hval := hinc.2.2 s (hs.2 ℓ hl).2 t (ht.2 ℓ hl).2 hst
  have hloc : Icc s t ⊆ J := Icc_subset_Icc hs.1.1 ht.1.2
  rw [majorant_cum (hE.mono_set hloc) (hF.mono_set hloc) hst] at hval
  exact hval

/-- Backward specialization for the physical chart iteration. -/
theorem chartSize.raw_increment (hf : chartSize β q σ 1 0 f)
    (hw : ZeroMeanLaw (Ioo (-1) 0) (α/ν) β e f v)
    (ha : 0 < α) (hν : 0 < ν) (hb : 2/3 ≤ β) (hu : β < 1)
    (hq : q = 4/(2-β)) (hσ : σ < 1) (hP : 0 ≤ P) (hV : rawVelocity β P 0 f v)
    (hN : ∀ ℓ ∈ radii μ, ∃ G, NormalizedEntropyOn α β ν q e ℓ (-3*μ^β) (μ^β*0) f v G)
    (he : 0 < e) (hμ : 0 < μ) (hμ' : μ < 1/64) (hwin : 3*μ^β < 1/2)
    (hε : 0 < ε) (hε' : ε < 1/4) (hS : ε^β ≤ μ^(q+2+β)) (he' : e ≤ ε^5) :
    rawIncrement β q (rawCost α β ν q σ P) (entropyCoeff α ν q) ε e μ 0 f :=
  hf.raw_increment_on hw ha hν hb hu hq hσ hP hV hN he hμ hμ' hwin hε hε' hS he'
    le_rfl zero_le_one (by simp)

end PartialSQG.Iteration
