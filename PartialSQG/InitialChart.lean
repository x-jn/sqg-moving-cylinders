/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Cutoff
public import PartialSQG.Cover
public import PartialSQG.Density

/-!
# Initial moving chart

Dyadic reference comparisons and finite physical cutoff errors.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PartialSQG
namespace Iteration
open Propagation Metric

def dyadic (i : ℕ) : ℝ := (2:ℝ)^i

def entropyRatio (q r ξ b : ℝ) (f : Scalar) (i : ℕ) (s : ℝ) : ℝ :=
  entropy q cutoff (f s) (dyadic i) / weight r ξ b (dyadic i)^q

def pairRatio (β q r ξ b : ℝ) (f : Scalar) (i : ℕ) (s : ℝ) : ℝ :=
  pair β q (f s) 0 (dyadic i) / weight r ξ b (dyadic i)^q


lemma dyadic_one (i : ℕ) : 1 ≤ dyadic i := one_le_pow₀ (by norm_num)
lemma dyadic_pos (i : ℕ) : 0 < dyadic i := zero_lt_one.trans_le (dyadic_one i)
lemma dyadic_succ (i : ℕ) : dyadic (i+1) = 2*dyadic i := by
  rw [dyadic,dyadic,pow_succ,mul_comm]
lemma dyadic_add_two (i : ℕ) : dyadic (i+2) = 4*dyadic i := by
  rw [dyadic,dyadic,pow_add]
  ring
lemma dyadic_mono {i j : ℕ} (h : i ≤ j) : dyadic i ≤ dyadic j :=
  pow_le_pow_right₀ (by norm_num) h

variable {q β ξ b r T L D : ℝ}

lemma weight_dilate (ξ : ℝ) (hr : 0 < r) (hb : 0 ≤ b)
    (hT : 1 ≤ T) (hL : 0 < L) :
    weight r ξ b (T*L) ≤ T^(1+b) * weight r ξ b L := by
  have ht : 0 < T := by linarith
  have hpow := Real.one_le_rpow hT hb
  have h : max 1 ((r*(T*L)/r^ξ)^b) ≤ T^b * max 1 ((r*L/r^ξ)^b) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hpow (le_max_left _ _)
    · rw [show r*(T*L)/r^ξ = T*(r*L/r^ξ) by ring,Real.mul_rpow ht.le (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  unfold weight
  rw [Real.rpow_add ht,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg ht.le hL.le)).trans_eq (by ring)


lemma weight_four_div (ξ : ℝ) (hr : 0 < r) (hb : 0 ≤ b) (hq : 0 ≤ q) (hL : 0 < L) :
    weight r ξ b (4*L)^q / weight r ξ b L^q ≤ ((4:ℝ)^(1+b))^q := by
  have hw := weight_pos r ξ b hL
  rw [div_le_iff₀ (by positivity)]
  rw [← Real.mul_rpow (by positivity) hw.le]
  exact Real.rpow_le_rpow (weight_pos _ _ _ (by positivity)).le
    (weight_dilate ξ hr hb (by norm_num) hL) hq



/-- Growth of the envelope of the reference values. -/
def referenceWeight (q r ξ b L : ℝ) : ℝ := L^(-2/q)*weight r ξ b L

def shrink (q : ℝ) : ℝ := 2^(2/q)/2
def referenceCost (q : ℝ) : ℝ := 2*2^(2/q)/(1-shrink q)
def dyadicCost (q : ℝ) : ℝ := 2^q*(1+4*(referenceCost q)^q)

lemma referenceWeight_pos (q r ξ b : ℝ) (hL : 0 < L) :
    0 < referenceWeight q r ξ b L :=
  mul_pos (Real.rpow_pos_of_pos hL _) (weight_pos _ _ _ hL)

lemma shrink_lt_one (hq : 2 < q) : shrink q < 1 := by
  have hqp : 0 < q := by linarith
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
    ((div_lt_one hqp).mpr hq)
  rw [Real.rpow_one] at h
  unfold shrink
  linarith

lemma referenceCost_pos (hq : 2 < q) : 0 < referenceCost q :=
  div_pos (by positivity) (sub_pos.mpr (shrink_lt_one hq))

lemma dyadicCost_pos (hq : 2 < q) : 0 < dyadicCost q := by
  have h := referenceCost_pos hq
  unfold dyadicCost
  positivity

private lemma double_identity (q : ℝ) (hL : 0 < L) :
    (2:ℝ)^(2/q) * (2*L)^(-2/q) = L^(-2/q) := by
  rw [Real.mul_rpow (by norm_num) hL.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
    show 2/q + -2/q = 0 by ring, Real.rpow_zero,one_mul]


lemma referenceWeight_step (q ξ : ℝ) (hr : 0 < r) (hb : 0 ≤ b) (hL : 0 < L) :
    referenceWeight q r ξ b L ≤ shrink q * referenceWeight q r ξ b (2*L) := by
  have hscale : 2*weight r ξ b L ≤ weight r ξ b (2*L) := by
    unfold weight
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply max_le_max le_rfl
    apply Real.rpow_le_rpow (by positivity) _ hb
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr.le)
      (by positivity)
  unfold referenceWeight shrink
  calc
    _ = ((2:ℝ)^(2/q)/2) * ((2*L)^(-2/q) * (2 * weight r ξ b L)) := by
      linear_combination -(weight r ξ b L) * double_identity q hL
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by positivity))
      (by positivity)

variable {f : Scalar} {s K M : ℝ} {i j : ℕ}

lemma entropyRatio_nonneg (q r ξ b : ℝ) (f : Scalar) (i : ℕ) (s : ℝ) :
    0 ≤ entropyRatio q r ξ b f i s :=
  div_nonneg (shiftEnergy_nonneg (cutoff_data (dyadic_pos i)).2.2.1 _ _ _)
    (Real.rpow_nonneg (weight_pos r ξ b (dyadic_pos i)).le _)

lemma inner_mass (hq : 2 < q) (hf : Measurable (f s))
    (hfm : ∀ᵐ x ∂volume, |f s x| ≤ M)
    (hk : ∀ n, entropyRatio q r ξ b f n s ≤ K) (i : ℕ) :
    mass q (f s) 0 (dyadic i) (center q cutoff (f s) (dyadic i)) ≤
      K * weight r ξ b (dyadic i)^q :=
  (mass_le_entropy hq.le (dyadic_pos i) (cutoff_data (dyadic_pos i)) hf hfm).trans
    ((div_le_iff₀ (Real.rpow_pos_of_pos (weight_pos _ _ _ (dyadic_pos i)) _)).mp (hk i))


lemma dyadic_jump (hq : 2 < q) (hM : 0 ≤ M) (hf : Measurable (f s))
    (hfm : ∀ᵐ x ∂volume, |f s x| ≤ M) (hK : 0 ≤ K)
    (hk : ∀ n, entropyRatio q r ξ b f n s ≤ K) (i : ℕ) :
    |center q cutoff (f s) (dyadic i) - center q cutoff (f s) (dyadic (i+1))| ≤
      2*2^(2/q)*K^(1/q)*referenceWeight q r ξ b (dyadic (i+1)) := by
  let m := center q cutoff (f s)
  have hq' : 0 < q := by linarith
  have hp := dyadic_pos i
  obtain ⟨_,hi,h₀,h₁,h₂⟩ := cutoff_data hp
  have hcmp : |m (dyadic i) - m (dyadic (i+1))| ≤ 2*(dyadic i)^(-2/q) *
      (mass q (f s) 0 (2*dyadic i) (m (dyadic (i+1))))^(1/q) :=
    (shiftMin_ball hq.le hp hi h₀ h₁ h₂ hf hM (ae_restrict_of_ae hfm)).2.2.2 _
  rw [← dyadic_succ] at hcmp
  refine hcmp.trans ?_
  have hw := weight_pos r ξ b (dyadic_pos (i+1))
  calc
    _ ≤ 2*(dyadic i)^(-2/q)*(K * weight r ξ b (dyadic (i+1))^q)^(1/q) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mass_nonneg ..)
        (inner_mass hq hf hfm hk (i+1)) (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul hw.le,
        mul_one_div_cancel hq'.ne', Real.rpow_one, dyadic_succ, referenceWeight,
        ← double_identity q hp]
      ring



theorem dyadic_center (hq : 2 < q) (hr : 0 < r) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hf : Measurable (f s)) (hfm : ∀ᵐ x ∂volume, |f s x| ≤ M) (hK : 0 ≤ K)
    (hk : ∀ n, entropyRatio q r ξ b f n s ≤ K) (hij : i ≤ j) :
    |center q cutoff (f s) (dyadic i) - center q cutoff (f s) (dyadic j)| ≤
      referenceCost q*K^(1/q)*referenceWeight q r ξ b (dyadic j) := by
  have hp := referenceCost_pos hq
  induction j, hij using Nat.le_induction with
  | base =>
    rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (referenceWeight_pos _ _ _ _ (dyadic_pos _)).le
  | succ j _ ih =>
    let m := center q cutoff (f s)
    have hw : referenceWeight q r ξ b (dyadic j) ≤
        shrink q * referenceWeight q r ξ b (dyadic (j+1)) := by
      rw [dyadic_succ]
      exact referenceWeight_step q ξ hr hb (dyadic_pos j)
    have h1 := ih.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    have h2 := dyadic_jump hq hM hf hfm hK hk j
    have hcoef : referenceCost q * (1-shrink q) = 2*2^(2/q) :=
      div_mul_cancel₀ _ (sub_pos.mpr (shrink_lt_one hq)).ne'
    refine (abs_sub_le (m (dyadic i)) (m (dyadic j)) (m (dyadic (j+1)))).trans
      ((add_le_add h1 h2).trans_eq ?_)
    linear_combination -(K^(1/q)*referenceWeight q r ξ b (dyadic (j+1)))*hcoef

lemma referenceWeight_cancel (hq : 2 < q) (hL : 0 < L) (r ξ b : ℝ) :
    L^2 * referenceWeight q r ξ b L ^ q = weight r ξ b L ^ q := by
  have hq' : 0 < q := by linarith
  rw [referenceWeight,Real.mul_rpow (by positivity) (weight_pos _ _ _ hL).le,
    ← Real.rpow_mul hL.le,div_mul_cancel₀ _ hq'.ne',
    Real.rpow_neg hL.le, Real.rpow_two,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]


/-- Dyadic expansion of a single reference. The constant is independent
of the separation of the two radii and of the scale of the chart. -/
theorem mass_dyadic (hq : 2 < q) (hr : 0 < r) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hf : Measurable (f s)) (hfm : ∀ᵐ x ∂volume, |f s x| ≤ M) (hK : 0 ≤ K)
    (hk : ∀ n, entropyRatio q r ξ b f n s ≤ K) (hij : i ≤ j) :
    mass q (f s) 0 (dyadic j) (center q cutoff (f s) (dyadic i)) ≤
      dyadicCost q * K * weight r ξ b (dyadic j)^q := by
  have hq' : 0 < q := by linarith
  let m := center q cutoff (f s)
  let D := dyadic j
  have hp : 0 < D := dyadic_pos j
  have hrc := referenceCost_pos hq
  have hrw := referenceWeight_pos q r ξ b hp
  have hm := dyadic_center hq hr hb hM hf hfm hK hk hij
  have hbase := inner_mass hq hf hfm hk j
  have hfn := localMoments_of_bounded hq' hf hfm
  refine (mass_shift hq' hfn _ hp.le (m (dyadic i)) (m D)).trans ?_
  have hmean := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hm hq'.le) (show 0 ≤ 4*D^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hbase hmean)
    (show 0 ≤ (2:ℝ)^q by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ referenceCost q*K^(1/q)) hrw.le,
    Real.mul_rpow hrc.le (by positivity), ← Real.rpow_mul hK,one_div_mul_cancel hq'.ne',
    Real.rpow_one, dyadicCost]
  have hid := referenceWeight_cancel hq hp r ξ b
  unfold D at *
  linear_combination ((2:ℝ)^q*4*(referenceCost q)^q*K)*hid



section Slice

variable {ν d δ U : ℝ} {θ : X → ℝ} {Y : X}

lemma entropy_le_mass (hq : 2 < q) (hL : 0 < L) (hf : Measurable θ)
    (hU : 0 ≤ U) (hb : ∀ᵐ x ∂volume, |θ x| ≤ U) (m : ℝ) :
    entropy q cutoff θ L ≤ mass q θ 0 (2*L) m := by
  obtain ⟨_,hi,h₀,h₁,h₂⟩ := cutoff_data hL
  have hbt : ∀ᵐ x ∂volume.restrict (ball (0:X) (2*L)), |θ x| ≤ U := ae_restrict_of_ae hb
  have h := (shiftMin_ball hq.le hL hi h₀ h₁ h₂ hf hU hbt).2.2.1 m
  refine h.trans (integral_mono_ae (integrable_shiftEnergy hq.le hi hf hbt m)
    (localMoments_of_bounded (by linarith : 0 < q) hf hb 0 (2*L) m) ?_)
  filter_upwards [h₂] with x hx
  exact mul_le_of_le_one_left (by positivity) hx

lemma entropy_amplitude (hq : 2 < q) (hL : 0 < L) (hf : Measurable θ)
    (hU : 0 ≤ U) (hb : ∀ᵐ x ∂volume, |θ x| ≤ U) :
    entropy q cutoff θ L ≤ 16*U^q*L^2 := by
  obtain ⟨_,hi,h₀,h₁,h₂⟩ := cutoff_data hL
  have hχ := (sq_pos_of_pos hL).trans_le (shiftCutoff_mass hL hi h₀ h₁)
  have h := shiftEnergy_shiftMin_le_mass hq.le hi h₀ hχ hf hU (ae_restrict_of_ae hb)
  have hc : (∫ x in ball (0:X) (2*L), cutoff L x) ≤ 16*L^2 := by
    have h' := integral_mono_ae hi (integrableOn_const (C := (1:ℝ)) measure_ball_ne_top) h₂
    rw [setIntegral_const,smul_eq_mul,volume_ball _ (by positivity)] at h'
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))


lemma meanOscillation_mass (hq : 2 < q) (hD : 0 < D)
    (hf : Measurable θ) (hb : ∀ᵐ x ∂volume, |θ x| ≤ U)
    (h : meanOscillation q θ (closedBall Y D) ≤ d) :
    ∃ m, mass q θ Y D m ≤ 4*D^2 * d^q := by
  have hq' : 0 < q := by linarith
  let S := closedBall Y D
  let m := (∫ x in S, θ x) / volume.real S
  have hi : IntegrableOn (fun x => |θ x-m|^q) S :=
    (localMoments_of_bounded hq' hf hb Y (D+1) m).mono_set
      (closedBall_subset_ball (by linarith))
  have hv : volume.real S = 4*D^2 := by
    unfold S
    rcases Y with ⟨u,v⟩
    rw [← closedBall_prod_same,Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod,
      Real.volume_real_closedBall hD.le,Real.volume_real_closedBall hD.le]
    ring
  have hn : 0 ≤ (∫ x in S, |θ x-m|^q) / volume.real S :=
    div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) measureReal_nonneg
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hn (1/q)) h hq'.le
  rw [← Real.rpow_mul hn,one_div_mul_cancel hq'.ne',Real.rpow_one,hv,
    div_le_iff₀ (by positivity),mul_comm (d^q)] at hpow
  refine ⟨m,le_trans ?_ hpow⟩
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    ball_subset_closedBall.eventuallySubset

lemma amplitude_section (hν : 0 < ν) (hr : 0 < r) (β : ℝ) (Y : X)
    (hb : ∀ᵐ x ∂volume, |θ x| ≤ U) :
    ∀ᵐ x ∂volume, |sectionAt r (ν*r^(1-β))⁻¹ Y 0 θ x| ≤ (U/ν)*r^(-(1-β)) := by
  filter_upwards [affine_ae Y hr hb] with x hx
  rw [sectionAt,sub_zero,abs_mul,abs_of_pos (by positivity),Real.rpow_neg hr.le]
  refine le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) (le_of_eq ?_)
  rw [mul_inv,div_eq_mul_inv]
  ring



private lemma slice_identity (hr : 0 < r) (hν : 0 < ν) (hδ : 0 < δ)
    (hL : 0 < L) (hdim : 2 + q*(β/2) = q) (ξ b : ℝ) :
    (ν*r^(1-β))⁻¹^q * (r^2)⁻¹ *
      (4*(2*(r*L))^2 * sliceThreshold β ξ b δ r (r*L)^q) =
    16*(δ/ν)^q * weight r ξ b L^q := by
  let A := max 1 ((r*L/r^ξ)^b)
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hp : 0 < r^(1-β) := by positivity
  have he : L^2 * (L^(β/2))^q = L^q := by
    rw [← Real.rpow_two L,← Real.rpow_mul hL.le,← Real.rpow_add hL,
      mul_comm (β/2),hdim]
  have hS : sliceThreshold β ξ b δ r (r*L)^q =
      δ^q*(r^(1-β))^q * (L^(β/2))^q * A^q := by
    unfold sliceThreshold
    rw [mul_div_cancel_left₀ _ hr.ne',Real.mul_rpow (by positivity) hA,
      Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hδ.le hp.le]
  rw [hS,Real.inv_rpow (by positivity),Real.mul_rpow hν.le hp.le,
    Real.div_rpow hδ.le hν.le,weight,Real.mul_rpow hL.le hA]
  change _ = 16 * (δ^q/ν^q) * (L^q*A^q)
  have h1 : 0 < ν^q := by positivity
  have h2 : 0 < (r^(1-β))^q := by positivity
  field_simp
  rw [← he]
  ring


theorem entropyRatio_slice {P : ℝ → X} {θ : Scalar} {t : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hδ : 0 < δ) (hq : 2 < q)
    (hdim : 2 + q*(β/2) = q)
    (hθ : Measurable (Function.uncurry θ)) (hU : 0 ≤ U)
    (hbound : ∀ᵐ x ∂volume, |θ (stamp β ν r t s) x| ≤ U)
    (htest : ∀ R : ℝ, 0 < R →
      meanOscillation q (θ (stamp β ν r t s))
        (closedBall (P (stamp β ν r t s)) (2*R)) < sliceThreshold β ξ b δ r R)
    (i : ℕ) :
    entropyRatio q r ξ b (physicalField β ν (1-β) r 1 t P (fun _ => 0) θ) i s ≤
      16*(δ/ν)^q := by
  let L := dyadic i
  let u := stamp β ν r t s
  let Y := P u
  let A := (ν*r^(1-β))⁻¹
  have hL : 0 < L := dyadic_pos i
  have hA : 0 < A := by unfold A; positivity
  have hs := htest (r*L) (mul_pos hr hL)
  have hf : Measurable (θ u) := hθ.of_uncurry_left
  obtain ⟨m,hm⟩ := meanOscillation_mass hq (by positivity : 0 < 2*(r*L)) hf hbound hs.le
  have hmeas : Measurable (sectionAt r A Y 0 (θ u)) :=
    measurable_const.mul ((hf.comp (measurable_const.add (measurable_const_smul r))).sub
      measurable_const)
  have heq : physicalField β ν (1-β) r 1 t P (fun _ => 0) θ s =
      sectionAt r A Y 0 (θ u) := by
    funext y
    simp only [physicalField,mul_one,sectionAt,div_eq_inv_mul,A,Y,u]
  have hm' : mass q (sectionAt r A Y 0 (θ u)) 0 (2*L) (A*m) =
      A^q * (r^2)⁻¹ * mass q (θ u) Y (2*(r*L)) m := by
    rw [show 2*(r*L) = r*(2*L) by ring,← mass_rescale hr hA.le]
    unfold mass
    simp only [sectionAt,sub_zero,mul_sub]
  unfold entropyRatio
  rw [heq,div_le_iff₀ (Real.rpow_pos_of_pos (weight_pos _ _ _ hL) _)]
  refine (entropy_le_mass hq hL hmeas (by positivity)
    (amplitude_section hν hr β Y hbound) (A*m)).trans ?_
  rw [hm']
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (slice_identity hr hν hδ hL hdim ξ b)

end Slice



section Growth

variable {σ : ℝ}

lemma weight_le_large (hr : 0 < r) (hr' : r ≤ 1) (hξ : ξ ≤ 1)
    (hb : 0 ≤ b) (hL : 1 ≤ L) :
    weight r ξ b L ≤ L^(1+b) := by
  have hp := zero_lt_one.trans_le hL
  have hrξ : r ≤ r^ξ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr' hξ
  unfold weight
  rw [Real.rpow_add hp,Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine max_le (Real.one_le_rpow hL hb) (Real.rpow_le_rpow (by positivity) ?_ hb)
  rw [div_le_iff₀ (by positivity),mul_comm L]
  exact mul_le_mul_of_nonneg_right hrξ hp.le

def initialMassCost (q b : ℝ) := dyadicCost q * (2:ℝ)^((1+b)*q)
def initialPairCost (q b : ℝ) := ((16:ℝ)^(1+b))^q

lemma initialMassCost_pos (b : ℝ) (hq : 2 < q) : 0 < initialMassCost q b :=
  mul_pos (dyadicCost_pos hq) (by positivity)

lemma initialPairCost_pos (q b : ℝ) : 0 < initialPairCost q b := by
  unfold initialPairCost
  positivity

lemma shell_enlargement {R : ℝ} (hR : 1 ≤ R) :
    ∃ j : ℕ, R ≤ dyadic j ∧ dyadic j ≤ 2*R := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hR (show (1:ℝ)<2 by norm_num)
  exact ⟨k+1,hk'.le,by rw [dyadic,pow_succ]; linarith⟩


theorem mass_from_peak {R : ℝ} (hq : 2 < q) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 0 ≤ b) (hξ : ξ ≤ 1) (hgrowth : (1+b)*q ≤ 2+σ*q)
    (hM : 0 ≤ M) (hf : Measurable (f s))
    (hfm : ∀ᵐ x ∂volume, |f s x| ≤ M) (hK : 0 ≤ K)
    (hk : ∀ n, entropyRatio q r ξ b f n s ≤ K) (hR : 1 ≤ R) :
    mass q (f s) 0 R (center q cutoff (f s) 1) ≤
      initialMassCost q b * K * R^(2+σ*q) := by
  obtain ⟨j,hj,hj'⟩ := shell_enlargement hR
  have hq' : 0 < q := by linarith
  have hp := zero_lt_one.trans_le hR
  have hbase := mass_dyadic hq hr hb hM hf hfm hK hk (Nat.zero_le j)
  rw [show dyadic 0 = 1 from pow_zero _] at hbase
  have hw := weight_pos r ξ b (dyadic_pos j)
  have hpow : weight r ξ b (dyadic j)^q ≤ (2:ℝ)^((1+b)*q)*R^(2+σ*q) := by
    calc
      _ ≤ ((dyadic j)^(1+b))^q := Real.rpow_le_rpow hw.le
        (weight_le_large hr hr' hξ hb (dyadic_one j)) hq'.le
      _ = dyadic j ^ ((1+b)*q) := (Real.rpow_mul (dyadic_pos j).le _ _).symm
      _ ≤ (2*R)^((1+b)*q) := Real.rpow_le_rpow (dyadic_pos j).le hj' (by positivity)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hgrowth)
          (by positivity)
  have hdy := dyadicCost_pos hq
  refine (mass_mono (localMoments_of_bounded hq' hf hfm) (ball_subset_ball hj)).trans
    (hbase.trans ?_)
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by unfold initialMassCost; ring)



/-- Recovery of an actual spatially centered chart. -/
theorem chart_of_peak {e : ℝ}
    (hq : 2 < q) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 0 ≤ b) (hξ : ξ ≤ 1) (hgrowth : (1+b)*q ≤ 2+σ*q)
    (hM : 0 ≤ M) (hf : Measurable (Function.uncurry f))
    (hfm : ∀ᵐ s ∂volume.restrict (Icc (-1:ℝ) 1), ∀ᵐ x ∂volume, |f s x| ≤ M)
    (hK : 0 ≤ K) (hk : ∀ᵐ s ∂volume.restrict (Icc (-1:ℝ) 1),
      ∀ n, entropyRatio q r ξ b f n s ≤ K)
    (hsmall : initialMassCost q b * K ≤ e^q)
    (hp : ∀ᵐ s ∂volume.restrict (Icc (-1:ℝ) 1), finitePair β q (f s) 0 16)
    (hi : IntegrableOn (fun s => pair β q (f s) 0 16) (Icc (-1) 1))
    (hcost : cum (fun s => pair β q (f s) 0 16) (-1) 1 ≤ e^q) :
    ∃ m : ℝ → ℝ, Measurable m ∧ chartSize β q σ e 1 (fun s x => f s x - m s) := by
  obtain ⟨hχ,hχi,hχ₀,hχ₁,hχ₂⟩ := cutoff_data (show (0:ℝ)<1 by norm_num)
  have hmass := (by norm_num : (0:ℝ)<1^2).trans_le
    (shiftCutoff_mass zero_lt_one hχi hχ₀ hχ₁)
  obtain ⟨m,hm,hmb,hmc⟩ := exists_measurable_shiftMin hq.le hχ hχi hχ₀ hmass hf hM
  refine ⟨m,hm,hf.sub (hm.comp measurable_fst),⟨2*M,by positivity,?_⟩,?_,?_,?_⟩
  · filter_upwards [hfm] with s hs
    filter_upwards [hs] with x hx
    exact (abs_sub _ _).trans (by linarith only [hx,hmb s])
  · filter_upwards [hfm,hk,hp] with s hs hs' hsp
    constructor
    · simpa only [finitePair,powerJump_sub_const] using hsp
    intro R hR
    have hmeq : m s = center q cutoff (f s) 1 := hmc s (ae_restrict_of_ae hs)
    have hbase := mass_from_peak hq hr hr' hb hξ hgrowth hM hf.of_uncurry_left hs hK hs' hR
    have hrp : 0 < R := zero_lt_one.trans_le hR
    have hbase' := hbase.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
    simpa only [mass,sub_zero,hmeq] using hbase'
  · simpa only [pair,powerJump_sub_const] using hi
  · simpa only [pair,powerJump_sub_const] using hcost

end Growth



section Budget

variable {c C H U Q ν δ e a : ℝ}

/-- Initial slice plus the two bounds beyond the last interior scale. -/
def startup (β q ξ b ν U Q c δ r : ℝ) : ℝ :=
  16*(δ/ν)^q + (16*(U/ν)^q+c*Q)*r^gain β q ξ b

def initialLimit (q b c H e : ℝ) : ℝ :=
  min (H/2) (min (e^q/initialMassCost q b) (c*e^q/initialPairCost q b))

lemma initialLimit_pos (b : ℝ) (hq : 2 < q) (hc : 0 < c) (hH : 0 < H) (he : 0 < e) :
    0 < initialLimit q b c H e :=
  lt_min (by positivity) (lt_min (div_pos (by positivity) (initialMassCost_pos b hq))
    (div_pos (by positivity) (initialPairCost_pos q b)))

lemma startup_nonneg (β q ξ b : ℝ) (hν : 0 < ν) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hc : 0 < c) (hδ : 0 < δ) (hr : 0 < r) :
    0 ≤ startup β q ξ b ν U Q c δ r := by
  unfold startup
  positivity

lemma final_envelope {A : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : -2 ≤ a) :
    envelope A C a 1 ≤ envelope A C (-2) 1 := by
  unfold envelope
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    (by positivity)


/-- The early threshold is fixed first.  All smaller physical scales
then work simultaneously, including when `β = 2/3`. -/
theorem choose_initial_threshold (ν U Q C : ℝ) (hβ : 2/3 ≤ β) (hq : 3 ≤ q)
    (hξ : 0 < ξ) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) (he : 0 < e) :
    ∃ δ > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ 1/16 ∧
      envelope (startup β q ξ b ν U Q c δ r) C (-2) 1 ≤ initialLimit q b c H e := by
  have hq' : 0 < q := by linarith
  have hgain := gain_pos hβ hq hξ hb
  have hlim := initialLimit_pos b (by linarith : 2 < q) hc hH he
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have ht' : Tendsto (fun d : ℝ => d/ν) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using ht.div_const ν
  let A := Real.exp ((8*C+1)*(1-(-2)))
  have hT : Tendsto (fun d : ℝ => 4*(16*(d/ν)^q)*A) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((((ht'.rpow_const_nhds_zero hq').const_mul 16).const_mul 4).mul_const A)
  obtain ⟨δ,hδ,hδ'⟩ := (hp.and (hT.eventually (gt_mem_nhds hlim))).exists
  have hT' : Tendsto (fun r => envelope (startup β q ξ b ν U Q c δ r) C (-2) 1)
      (𝓝[>] (0:ℝ)) (𝓝 (4*(16*(δ/ν)^q)*A)) := by
    simpa only [envelope,startup,A,mul_zero,add_zero] using
      (((((ht.rpow_const_nhds_zero hgain).const_mul (16*(U/ν)^q+c*Q)).const_add
        (16*(δ/ν)^q)).const_mul 4).mul_const A)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hp, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    hT'.eventually (gt_mem_nhds hδ')] with r hr hr' he'
  exact ⟨hr, le_of_lt hr', le_of_lt he'⟩


/-- Time-integrated estimates on a given finite list, before the
bootstrap or the choice of its last radius. The norm and pair functions
are fixed by the actual scalar, and both inequalities are unabsorbed. -/
def normalizedSteps (β q r ξ b c C H κ a : ℝ) (f : Scalar) (G : Set ℝ) : Prop :=
  ∀ N : ℕ, (∀ i ≤ N+2, r*dyadic i ≤ 8) →
    (∀ i ≤ N+2, IntegrableOn (pairRatio β q r ξ b f i) (Icc a 1)) →
    (∀ᵐ s ∂volume.restrict (Icc a 1), ∀ i ≤ N+2, finitePair β q (f s) 0 (dyadic i)) →
    (∀ i ≤ N, ∃ g : ℝ → ℝ, IntegrableOn g (Icc a 1) ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
        entropyRatio q r ξ b f i t ≤ entropyRatio q r ξ b f i s + cum g s t) ∧
    (∀ t ∈ G, (∀ s ∈ G, s ≤ t → ∀ i, entropyRatio q r ξ b f i s ≤ H) → ∀ i ≤ N,
      entropyRatio q r ξ b f i t + c * cum (pairRatio β q r ξ b f i) a t ≤
        entropyRatio q r ξ b f i a + C * cum (peak (entropyRatio q r ξ b f)) a t +
          κ * cum (pairRatio β q r ξ b f (i+2)) a t)

/-- The fixed physical box estimate in the uncentered chart. -/
def boxBudget (β q r a Q : ℝ) (f : Scalar) : Prop :=
  ∀ i, r*dyadic i ≤ 8 →
    (∀ᵐ s ∂volume.restrict (Icc a 1), finitePair β q (f s) 0 (dyadic i)) ∧
    IntegrableOn (fun s => pair β q (f s) 0 (dyadic i)) (Icc a 1) ∧
    cum (fun s => pair β q (f s) 0 (dyadic i)) a 1 ≤ Q*r^(-2-(1-β)*q)


lemma exterior_entropyRatio (hν : 0 < ν) (hU : 0 ≤ U) (hq : 2 < q) (hr : 0 < r)
    (hb : 0 ≤ b) (hscale : 1 ≤ r * dyadic i) (hf : Measurable (f s))
    (hbound : ∀ᵐ x ∂volume, |f s x| ≤ (U/ν)*r^(-(1-β))) (ξ : ℝ) :
    entropyRatio q r ξ b f i s ≤ 16*(U/ν)^q*r^gain β q ξ b := by
  have hL := dyadic_pos i
  have hw := weight_pos r ξ b hL
  have h := entropy_amplitude hq hL hf (by positivity) hbound
  have hh := (exterior_scale β ξ hr hL hscale hb hq.le).1
  unfold entropyRatio
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hr.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 16*(U/ν)^q by positivity))
  ring


lemma cum_pairRatio (β q r ξ b : ℝ) (f : Scalar) (i : ℕ) (a : ℝ) :
    cum (pairRatio β q r ξ b f i) a 1 =
      cum (fun s => pair β q (f s) 0 (dyadic i)) a 1 / weight r ξ b (dyadic i)^q := by
  simp only [cum,pairRatio,integral_div]

lemma exterior_pairRatio (hq : 2 < q) (hQ : 0 ≤ Q) (hr : 0 < r) (hb : 0 ≤ b)
    (hscale : 1 ≤ r * dyadic i) (hbox : boxBudget β q r a Q f)
    (hfit : r * dyadic i ≤ 8) (ξ : ℝ) :
    cum (pairRatio β q r ξ b f i) a 1 ≤ Q*r^gain β q ξ b := by
  have hL := dyadic_pos i
  have hw := weight_pos r ξ b hL
  rw [cum_pairRatio]
  refine (div_le_div_of_nonneg_right (hbox i hfit).2.2 (by positivity)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exterior_scale β ξ hr hL hscale hb hq.le).2 hQ



lemma pair_limit (hq : 2 < q) (hc : 0 < c) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 0 ≤ b) (hξ : ξ ≤ 1) (hK : 0 ≤ K) (hk : K ≤ c*e^q/initialPairCost q b)
    (hp : c * cum (pairRatio β q r ξ b f 4) a 1 ≤ K) :
    cum (fun s => pair β q (f s) 0 16) a 1 ≤ e^q := by
  have hw := weight_pos r ξ b (show (0:ℝ) < 16 by norm_num)
  have hl : weight r ξ b 16 ^ q ≤ initialPairCost q b :=
    Real.rpow_le_rpow hw.le (weight_le_large hr hr' hξ hb (by norm_num)) (by linarith)
  rw [cum_pairRatio,show dyadic 4 = 16 by norm_num [dyadic],← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hp
  exact (mul_le_mul_iff_right₀ hc).mp ((hp.trans (mul_le_mul_of_nonneg_left hl hK)).trans
    ((le_div_iff₀ (initialPairCost_pos q b)).mp hk))


private lemma cutoff_controls_pair {N : ℕ} (hr : 0 < r) (hr' : r ≤ 1/16)
    (hN : 1 ≤ r * dyadic N) : 4 ≤ N+2 := by
  by_contra h
  have h' := hN.trans (mul_le_mul_of_nonneg_left (dyadic_mono (show N ≤ 3 by omega)) hr.le)
  rw [show dyadic 3 = 8 by norm_num [dyadic]] at h'
  linarith

private lemma pair_finite_all {N : ℕ} (hbox : boxBudget β q r a Q f)
    (hfit : ∀ i ≤ N+2, r * dyadic i ≤ 8) :
    ∀ᵐ s ∂volume.restrict (Icc a 1), ∀ i ≤ N+2, finitePair β q (f s) 0 (dyadic i) := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i ≤ N+2
  · filter_upwards [(hbox i (hfit i hi)).1] with s hs
    exact fun _ => hs
  exact Eventually.of_forall fun _ hi' => (hi hi').elim



/-- A bound at time `a` and the two exterior estimates suffice.
No pair estimate at physical radius larger than eight enters. -/
theorem propagate_to_peak {κ : ℝ} {G : Set ℝ}
    (hν : 0 < ν) (hq : 2 < q) (hb : 0 ≤ b) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 < H) (hκ : 2*κ ≤ c) (hδ : 0 < δ)
    (hr : 0 < r) (hr' : r ≤ 1/16)
    (hsmall : envelope (startup β q ξ b ν U Q c δ r) C (-2) 1 ≤ K) (hK : K ≤ H/2)
    (ha : a ∈ Icc (-2:ℝ) (-1)) (hg : G ⊆ Icc a 1) (hag : a ∈ G)
    (hG : ∀ᵐ s ∂volume.restrict (Icc a 1), s ∈ G)
    (hf : Measurable (Function.uncurry f))
    (hbound : ∀ s ∈ G, ∀ᵐ x ∂volume, |f s x| ≤ (U/ν)*r^(-(1-β)))
    (hstart : ∀ i, entropyRatio q r ξ b f i a ≤ 16*(δ/ν)^q)
    (hbox : boxBudget β q r a Q f)
    (hpk : IntegrableOn (peak (entropyRatio q r ξ b f)) (Icc a 1))
    (hint : normalizedSteps β q r ξ b c C H κ a f G) :
    (∀ s ∈ G, ∀ i, entropyRatio q r ξ b f i s ≤ K) ∧
    c * cum (pairRatio β q r ξ b f 4) a 1 ≤ K := by
  let A := startup β q ξ b ν U Q c δ r
  have hA : 0 ≤ A := startup_nonneg β q ξ b hν hU hQ hc hδ hr
  have hend : envelope A C a 1 ≤ K := (final_envelope hA hC ha.1).trans hsmall
  have hab : a < 1 := by linarith only [ha.2]
  obtain ⟨N,_,hlarge,hfit⟩ := cutoff_index hr (by linarith)
  have hd (i : ℕ) (hi : i ≤ N+2) :
      IntegrableOn (pairRatio β q r ξ b f i) (Icc a 1) :=
    (hbox i (hfit i hi)).2.1.div_const _
  obtain ⟨hincr,hstep⟩ := hint N hfit hd (pair_finite_all hbox hfit)
  have hini (i : ℕ) : entropyRatio q r ξ b f i a ≤ A :=
    (hstart i).trans (le_add_of_nonneg_right (by positivity))


  have hbig (i : ℕ) (hi : N < i) (s : ℝ) (hs : s ∈ G) :
      entropyRatio q r ξ b f i s ≤ A := by
    have hh := exterior_entropyRatio (i := i) hν hU hq hr hb (hlarge i hi.le)
      hf.of_uncurry_left (hbound s hs) ξ
    unfold A startup
    exact hh.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hc.le hQ))
      (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  have hcharge (i : ℕ) (hi : N < i) (hi' : i ≤ N+2) :
      c * cum (pairRatio β q r ξ b f i) a 1 ≤ A := by
    have hh := exterior_pairRatio (i := i) hq hQ hr hb (hlarge i hi.le) hbox (hfit i hi') ξ
    refine (mul_le_mul_of_nonneg_left hh hc.le).trans ?_
    unfold A startup
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have hd' (i : ℕ) (s : ℝ) : 0 ≤ pairRatio β q r ξ b f i s :=
    div_nonneg (pair_nonneg _ _ _ _ _) (Real.rpow_nonneg
      (weight_pos _ _ _ (dyadic_pos i)).le _)
  obtain ⟨hprop,_,hcost⟩ :=
    propagate hab hg hag hG hH hc hC hA hκ (hend.trans hK)
      (fun s _ i => entropyRatio_nonneg _ _ _ _ _ i s) hpk
      (fun i hi => ⟨hd i hi,fun s _ => hd' i s⟩) hini hbig hcharge hincr hstep
  exact ⟨fun s hs i => (hprop s hs i).trans ((envelope_le hA hC (hg hs).2).trans hend),
    (hcost 4 (cutoff_controls_pair hr hr' (hlarge N le_rfl))).trans hend⟩


/-- A common early slice produces a centered symmetric chart. -/
theorem initial_chart {σ κ t : ℝ} {P : ℝ → X} {θ f : Scalar} {G : Set ℝ}
    (hν : 0 < ν) (hq : 2 < q) (hdim : 2+q*(β/2) = q)
    (hξ : ξ ≤ 1) (hb : 0 ≤ b) (hgrowth : (1+b)*q ≤ 2+σ*q)
    (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 < H)
    (hκ : 2*κ ≤ c) (hδ : 0 < δ) (he : 0 < e) (hr : 0 < r) (hr' : r ≤ 1/16)
    (hsmall : envelope (startup β q ξ b ν U Q c δ r) C (-2) 1 ≤ initialLimit q b c H e)
    (ha : a ∈ Icc (-2:ℝ) (-1)) (hg : G ⊆ Icc a 1) (hag : a ∈ G)
    (hG : ∀ᵐ s ∂volume.restrict (Icc a 1), s ∈ G)
    (hθ : Measurable (Function.uncurry θ))
    (heq : f = physicalField β ν (1-β) r 1 t P (fun _ => 0) θ)
    (hf : Measurable (Function.uncurry f))
    (hbound : ∀ s ∈ G, ∀ᵐ x ∂volume, |θ (stamp β ν r t s) x| ≤ U)
    (htest : ∀ R : ℝ, 0 < R → meanOscillation q (θ (stamp β ν r t a))
      (closedBall (P (stamp β ν r t a)) (2*R)) < sliceThreshold β ξ b δ r R)
    (hbox : boxBudget β q r a Q f)
    (hpk : IntegrableOn (peak (entropyRatio q r ξ b f)) (Icc a 1))
    (hint : normalizedSteps β q r ξ b c C H κ a f G) :
    ∃ m : ℝ → ℝ, Measurable m ∧
      chartSize β q σ 1 1 (physicalField β ν (1-β) r e t P m θ) := by
  let K := initialLimit q b c H e
  have hK : 0 < K := initialLimit_pos b hq hc hH he
  have hK' : K ≤ H/2 := min_le_left _ _
  have hK'' : K ≤ e^q / initialMassCost q b := (min_le_right _ _).trans (min_le_left _ _)
  have hK''' : K ≤ c*e^q / initialPairCost q b := (min_le_right _ _).trans (min_le_right _ _)
  have hamp (s : ℝ) (hs : s ∈ G) :
      ∀ᵐ x ∂volume, |f s x| ≤ (U/ν)*r^(-(1-β)) := by
    rw [heq]
    simpa only [physicalField,sectionAt,div_eq_inv_mul,mul_one] using
      amplitude_section hν hr β (P (stamp β ν r t s)) (hbound s hs)
  have hstart (i : ℕ) : entropyRatio q r ξ b f i a ≤ 16*(δ/ν)^q := by
    rw [heq]
    exact entropyRatio_slice hr hν hδ hq hdim hθ hU (hbound a hag) htest i
  obtain ⟨hpeak,hacc⟩ := propagate_to_peak hν hq hb hU hQ hc hC hH hκ hδ hr hr' hsmall hK'
    ha hg hag hG hf hamp hstart hbox hpk hint
  have hr1 : r ≤ 1 := by linarith
  have hsub : Icc (-1:ℝ) 1 ⊆ Icc a 1 := Icc_subset_Icc ha.2 le_rfl
  have hgood := ae_restrict_of_ae_restrict_of_subset hsub hG
  have hD : dyadic 4 = 16 := by norm_num [dyadic]
  have hbox4 := hbox 4 (by rw [hD]; linarith)
  rw [hD] at hbox4


  have hcost := (cum_subinterval hG hbox4.2.1 (fun _ _ => pair_nonneg _ _ _ _ _)
    ha.2 le_rfl).trans (pair_limit hq hc hr hr1 hb hξ hK.le hK''' hacc)
  have hmass : initialMassCost q b * K ≤ e^q := by
    rw [mul_comm]
    exact (le_div_iff₀ (initialMassCost_pos b hq)).mp hK''
  obtain ⟨n,hn,hchart⟩ := chart_of_peak (M := (U/ν)*r^(-(1-β))) hq hr hr1 hb hξ hgrowth
    (by positivity) hf (hgood.mono hamp) hK.le (hgood.mono hpeak) hmass
    (ae_restrict_of_ae_restrict_of_subset hsub hbox4.1) (hbox4.2.1.mono_set hsub) hcost
  let m := newReference β ν (1-β) r 1 t (fun _ => 0) n
  refine ⟨m,measurable_newReference measurable_const hn _ _ _ _ _ _,?_⟩
  have hid : physicalField β ν (1-β) r e t P m θ = fun s x => e⁻¹ * (f s x - n s) := by
    funext s x
    have ht : (stamp β ν r t s - t)/(r^β/ν) = s := by
      rw [stamp,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]
    simp only [heq,physicalField,m,newReference,ht,zero_add,mul_one,sub_zero]
    have hα : 0 < r^(1-β) := by positivity
    field_simp
  rw [hid]
  exact hchart.normalize he

end Budget
end Iteration
end PartialSQG
