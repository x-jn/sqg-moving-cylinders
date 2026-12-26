/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.NearPair
public import PartialSQG.NormalizeEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear transport at every subunit radius of a normalized chart

We first transfer the (q+1)-moment from a scalar to its translate by the
weighted q-minimizer. This step avoids any uniform pointwise bound on that
minimizer as the cutoff shrinks. The near velocity is estimated on the
original scalar, using the power jump integral on the fixed larger ball.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter Metric MeasureTheory
open scoped ENNReal

variable {β q σ ℓ P b M : ℝ} {u : X → ℝ} {f : Scalar} {v : Vector}

private theorem raw_succ {x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    x ^ (q+1) = x ^ q * x := by
  rw [Real.rpow_add_of_nonneg hx hq zero_le_one, Real.rpow_one]

private theorem raw_split {a z : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    2*a * z^q ≤ a^(q+1) + 4*z^(q+1) := by
  have hq' := zero_le_one.trans hq
  rw [raw_succ hq' ha, raw_succ hq' hz]
  rcases le_total a (2*z) with h | h
  · have he := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hz q)
    exact (show 2*a * z^q ≤ 4*(z^q*z) by linarith only [he]).trans
      (le_add_of_nonneg_left (by positivity))
  have h2 : (2:ℝ) ≤ 2^q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hq
  have he : 2*z^q ≤ a^q := by
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hz _)).trans ?_
    rw [← Real.mul_rpow zero_le_two hz]
    exact Real.rpow_le_rpow (by positivity) h hq'
  exact (show 2*a * z^q ≤ a^q*a by linarith only [mul_le_mul_of_nonneg_right he ha]).trans
    (le_add_of_nonneg_right (by positivity))

/-- Raise the comparison at the weighted q-minimizer by a full power.
The cost is independent of both the weight's mass and the scalar bound. -/
theorem shiftMin_next_power {μ : Measure X} {χ : X → ℝ}
    (hq : 2 ≤ q) (hi : Integrable χ μ) (hχ : ∀ᵐ x ∂μ, 0 ≤ χ x)
    (hm : 0 < ∫ x, χ x ∂μ) (hf : Measurable u)
    (hM : 0 ≤ M) (hB : ∀ᵐ x ∂μ, |u x| ≤ M) :
    (∫ x, χ x ∂μ) * (|shiftMin μ q χ u| / 2) ^ (q+1) ≤
      4 * ∫ x, χ x * |u x|^(q+1) ∂μ := by
  let a := |shiftMin μ q χ u| / 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hq' := one_le_two.trans hq
  have hj := shiftMin_half_pow_bound hq hi hχ hm hf hM hB 0
  simp only [shiftEnergy, sub_zero] at hj
  have h₀ : (∫ x, χ x ∂μ) * a^(q+1) ≤ (∫ x, χ x * |u x|^q ∂μ) * a := by
    rw [raw_succ (zero_le_one.trans hq') ha, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj ha
  have h₁ : 2*a * (∫ x, χ x * |u x|^q ∂μ) ≤
      (∫ x, χ x ∂μ) * a^(q+1) + 4 * ∫ x, χ x * |u x|^(q+1) ∂μ := by
    have hA := integrable_shiftEnergy hq hi hf hB 0
    have hC := integrable_shiftEnergy (show 2 ≤ q+1 by linarith) hi hf hB 0
    simp only [sub_zero] at hA hC
    rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul,
      ← integral_add (hi.mul_const _) (hC.const_mul _)]
    refine integral_mono_ae (hA.const_mul _) ((hi.mul_const _).add (hC.const_mul _)) ?_
    filter_upwards [hχ] with x hx
    linarith only [mul_le_mul_of_nonneg_left (raw_split hq' ha (abs_nonneg (u x))) hx]
  change (∫ x, χ x ∂μ) * a^(q+1) ≤ _
  linarith only [h₀, h₁]

def rawShiftC (q : ℝ) : ℝ := 2^(q+1) * (1 + 64*2^(q+1))

theorem rawShiftC_pos (q : ℝ) : 0 < rawShiftC q := by
  unfold rawShiftC
  positivity

/-- The unweighted (q+1)-moment on the doubled ball is stable under
subtraction of the weighted q-minimizer on the same ball. -/
theorem mass_next_power_center (hq : 2 ≤ q) (hℓ : 0 < ℓ) (hf : Measurable u)
    (hM : 0 ≤ M) (hB : ∀ᵐ x : X, |u x| ≤ M) :
    mass (q+1) u 0 (2*ℓ) (center q cutoff u ℓ) ≤
      rawShiftC q * mass (q+1) u 0 (2*ℓ) 0 := by
  let m := center q cutoff u ℓ
  have hq' : 2 ≤ q+1 := by linarith
  have hq₀ := zero_lt_two.trans_le hq'
  have hm := localMoments_of_bounded hq₀ hf hB
  obtain ⟨_, hi, h₀, h₁, h₂⟩ := cutoff_data hℓ
  have hvol := shiftCutoff_mass hℓ hi h₀ h₁
  have hn := shiftMin_next_power hq hi h₀ ((sq_pos_of_pos hℓ).trans_le hvol)
    hf hM (ae_restrict_of_ae hB)
  have he : (∫ x in ball (0:X) (2*ℓ), cutoff ℓ x * |u x|^(q+1)) ≤
      mass (q+1) u 0 (2*ℓ) 0 := by
    have hA := integrable_shiftEnergy hq' hi hf (ae_restrict_of_ae hB) 0
    simp only [sub_zero] at hA
    refine integral_mono_ae hA (hm 0 (2*ℓ) 0) ?_
    filter_upwards [h₂] with x hx
    rw [sub_zero]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hx
  have hp : ℓ^2 * (|m| / 2)^(q+1) ≤ 4 * mass (q+1) u 0 (2*ℓ) 0 :=
    (mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ (|m| / 2)^(q+1))).trans
      (hn.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hterm : 4 * (2*ℓ)^2 * |m-0|^(q+1) ≤
      64*2^(q+1) * mass (q+1) u 0 (2*ℓ) 0 := by
    rw [sub_zero, show |m| = 2 * (|m| / 2) by ring,
      Real.mul_rpow zero_le_two (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2:ℝ)^(q+1))]
  refine (mass_shift hq₀ hm 0 (by positivity : 0 ≤ 2*ℓ) m 0).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm)
    (by positivity : 0 ≤ (2:ℝ)^(q+1))).trans_eq ?_
  unfold rawShiftC
  ring

/-- The L^q mass allowed by the chart on the fixed larger ball. -/
def rawMassCap (q σ : ℝ) : ℝ := (16:ℝ)^(2 + σ*q)

/-- The smooth truncation differs from the sharp one by an annular term. -/
def rawAdvDrift (q σ P : ℝ) : ℝ := P + cutoffMassC q * rawMassCap q σ ^ (1/q)

/-- Constant for the unshifted (q+1)-powers of velocity and scalar. -/
def rawAdvPower (β q σ : ℝ) : ℝ :=
  nearPowerC β q * rawMassCap q σ ^ (1/q) * (4 * rawMassCap q σ + 1)

def rawAdvC (β q σ P : ℝ) : ℝ :=
  cutoffC * ((1 + (1 + rawAdvDrift q σ P) * rawShiftC q) * rawAdvPower β q σ +
    16 * rawAdvDrift q σ P)

theorem rawMassCap_pos (q σ : ℝ) : 0 < rawMassCap q σ := by
  unfold rawMassCap
  positivity

theorem rawAdvDrift_nonneg (q σ : ℝ) (hP : 0 ≤ P) : 0 ≤ rawAdvDrift q σ P := by
  have := rawMassCap_pos q σ
  have := cutoffMassC_pos q
  unfold rawAdvDrift
  positivity

theorem rawAdvPower_pos (hb : 0 < β) (hq : 1 < q) (σ : ℝ) : 0 < rawAdvPower β q σ := by
  have := rawMassCap_pos q σ
  have := nearPowerC_pos hb hq
  unfold rawAdvPower
  positivity

theorem rawAdvC_nonneg (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) (σ : ℝ)
    (hP : 0 ≤ P) : 0 ≤ rawAdvC β q σ P := by
  have := rawShiftC_pos q
  have := rawAdvDrift_nonneg q σ hP
  have := rawAdvPower_pos (by linarith : 0 < β)
    (one_lt_two.trans (near_entropy_exponent hb hu hq).1) σ
  have := zero_le_one.trans cutoffC_one
  unfold rawAdvC
  positivity

private theorem raw_product {a z w E r : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hE : 0 ≤ E) (hr : r ≤ a+E) :
    r*w^q ≤ (a^(q+1) + z^(q+1)) + (1+E)*w^(q+1) + E := by
  have hl : w^q ≤ 1 + w^(q+1) := by
    rcases le_total w 1 with h | h
    · exact (Real.rpow_le_one hw h hq.le).trans (le_add_of_nonneg_right (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le h (le_add_of_nonneg_right zero_le_one)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hy : a*w^q ≤ a^(q+1) + w^(q+1) := by
    rw [raw_succ hq.le ha, raw_succ hq.le hw, mul_comm a]
    rcases le_total a w with h | h
    · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw h hq.le) ha).trans
      (le_add_of_nonneg_right (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hw q),
    mul_le_mul_of_nonneg_left hl hE, hy, Real.rpow_nonneg hz (q+1)]

variable {τ : ℝ} {w : X → X}

private theorem raw_velocity_bounds
    (hb : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β) (hℓ' : ℓ ≤ 1)
    (hf : Measurable (f τ)) (hm : localMoments q (f τ))
    (hQ : mass q (f τ) 0 16 0 ≤ rawMassCap q σ)
    (hp : finitePair β q (f τ) 0 16)
    (hv : ∀ᵐ x ∂volume.restrict (ball (0:X) 2), ‖w x - ∫ y, patchNear 1 (f τ) x y‖ ≤ P) :
    IntegrableOn (transportPower q f τ) (ball 0 (2*ℓ)) ∧
    (∫ x in ball 0 (2*ℓ), transportPower q f τ x) ≤
      rawAdvPower β q σ * (1 + pair β q (f τ) 0 16) ∧
    ∀ᵐ x ∂volume.restrict (ball (0:X) (2*ℓ)),
      ‖w x‖ ≤ ‖∫ y, nearIntegrand f τ x y‖ + rawAdvDrift q σ P := by
  let B := ball (0:X) (2*ℓ)
  let C := ball (0:X) 16
  let H := rawMassCap q σ ^ (1/q)
  have hH : 0 ≤ H := Real.rpow_nonneg (rawMassCap_pos _ _).le _
  have hB : B ⊆ ball (0:X) 2 := ball_subset_ball (by linarith)
  have hBC : B ⊆ C := ball_subset_ball (by linarith)
  have hsub (x : X) (hx : x ∈ B) : nearDisk x ⊆ C := by
    intro y hy
    refine mem_ball.mpr ((dist_triangle y x 0).trans_lt ?_)
    linarith only [mem_ball.mp (nearDisk_subset_ball x hy), mem_ball.mp (hB hx)]
  have hi : IntegrableOn (fun y => |f τ y| ^ q) C := by
    simpa only [sub_zero] using hm 0 16 0
  have hj : (∫ y in C, |f τ y| ^ q) ≤ rawMassCap q σ := by
    simpa only [mass, sub_zero] using hQ
  have hcap (x : X) (hx : x ∈ B) : nearMass q (f τ) x ^ (1/q) ≤ H := by
    have hn := setIntegral_mono_set hi
      (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg (f τ y)) q)
      (hsub x hx).eventuallySubset
    exact Real.rpow_le_rpow (nearMass_nonneg _ _ _) (hn.trans hj) (by positivity)
  have hd := hp
  unfold finitePair IntegrableOn at hd
  rw [← ball_prod_same, Measure.volume_eq_prod X X, ← Measure.prod_restrict] at hd
  obtain ⟨hT, hTest⟩ := near_transport_nested hb hq hs one_pos hH measurableSet_ball
    measure_ball_ne_top hBC hsub hf hi hd
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => by simpa using hcap x hx)
  refine ⟨hT, ?_, ?_⟩
  · rw [div_one, ← pair_eq_iterated hp] at hTest
    refine hTest.trans ?_
    unfold rawAdvPower
    rw [mul_assoc (nearPowerC β q * _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (nearPowerC_pos hb hq).le hH)
    linarith only [hj, mul_nonneg (rawMassCap_pos q σ).le (pair_nonneg β q (f τ) 0 16)]
  · have hd' : ∀ᵐ x ∂volume.restrict B, IntegrableOn (powerJump β q (f τ) x) C :=
      ae_restrict_of_ae_restrict_of_subset hBC hd.prod_right_ae
    filter_upwards [ae_restrict_mem measurableSet_ball, hd',
      ae_restrict_of_ae_restrict_of_subset hB hv] with x hx hdx hvx
    have hi' := hi.mono_set (hsub x hx)
    have ht := (near_power hb hq hs hf hi' (hdx.mono_set (hsub x hx))).1
    have hz := (patchNear_eq_sharp hq hf hi' ht).2.trans
      (mul_le_mul_of_nonneg_left (hcap x hx) (cutoffMassC_pos q).le)
    let V := ∫ y, patchNear 1 (f τ) x y
    let U := ∫ y, nearIntegrand f τ x y
    have he : ‖V-U‖ ≤ cutoffMassC q * H := hz
    change ‖w x - V‖ ≤ P at hvx
    change ‖w x‖ ≤ ‖U‖ + (P + cutoffMassC q * H)
    linarith only [norm_sub_norm_le (w x) V, norm_sub_norm_le V U, hvx, he]

private theorem raw_normAdv_measurable (hf : Measurable u) (hw : AEMeasurable w volume)
    (q ℓ : ℝ) : AEStronglyMeasurable (normAdv q ℓ u w) volume := by
  have h : Continuous (fun p : X × X => fderiv ℝ (cutoff ℓ) p.1 p.2) :=
    (((cutoff_contDiff ℓ).continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_snd
  have hj : Measurable (fun x => |u x - center q cutoff u ℓ|^q) :=
    (continuous_abs.measurable.comp (hf.sub_const _)).pow_const _
  exact ((h.measurable.comp_aemeasurable (aemeasurable_id.prodMk hw)).mul
    hj.aemeasurable).aestronglyMeasurable

private theorem raw_adv_algebra {A B D V E S T : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hS : 0 ≤ S) (hV : V ≤ 16)
    (hA : A ≤ T * (1+D)) (hB : B ≤ S*A) :
    A + (1+E)*B + V*E ≤ ((1+(1+E)*S)*T + 16*E)*(1+D) := by
  calc
    _ ≤ (1+(1+E)*S)*A + 16*E*(1+D) := by
      linarith only [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1+E),
        mul_le_mul_of_nonneg_right hV hE, mul_nonneg hE hD]
    _ ≤ (1+(1+E)*S)*(T*(1+D)) + 16*E*(1+D) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) le_rfl
    _ = _ := by ring

private theorem raw_normAdv_pointwise
    (hq : 0 < q) (hℓ : 0 < ℓ) {E : ℝ} (hE : 0 ≤ E) {x : X}
    (hv : ‖w x‖ ≤ ‖∫ y, nearIntegrand f τ x y‖ + E) :
    |normAdv q ℓ (f τ) w x| ≤ cutoffC / ℓ *
      (transportPower q f τ x + (1+E)*|f τ x - center q cutoff (f τ) ℓ|^(q+1) + E) := by
  rw [normAdv, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have he := ((fderiv ℝ (cutoff ℓ) x).le_opNorm (w x)).trans
    (mul_le_mul_of_nonneg_right (cutoff_grad hℓ x) (norm_nonneg _))
  rw [Real.norm_eq_abs] at he
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (abs_nonneg _) q)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_product hq (norm_nonneg _) (abs_nonneg _)
    (abs_nonneg _) hE hv) (div_nonneg (zero_le_one.trans cutoffC_one) hℓ.le)

/-- One-time transport bound, allowing an arbitrary small cutoff and a
unit near velocity with bounded error. The exponent need only satisfy
the transport constraint. No norm of the full scalar enters the cost. -/
theorem raw_normAdv_at (hb : 0 < β) (hq : 2 ≤ q) (hs : 2/q ≤ β) (hP : 0 ≤ P)
    (hf : Measurable (f τ)) (hM : 0 ≤ M) (hB : ∀ᵐ y : X, |f τ y| ≤ M)
    (hQ : mass q (f τ) 0 16 0 ≤ rawMassCap q σ)
    (hp : finitePair β q (f τ) 0 16)
    (hw : AEMeasurable w volume)
    (hv : ∀ᵐ x ∂volume.restrict (ball (0:X) 2), ‖w x - ∫ y, patchNear 1 (f τ) x y‖ ≤ P)
    (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) :
    Integrable (normAdv q ℓ (f τ) w) ∧
    (∫ x, |normAdv q ℓ (f τ) w x|) ≤
      rawAdvC β q σ P / ℓ * (1 + pair β q (f τ) 0 16) := by
  let B := ball (0:X) (2*ℓ)
  let m := center q cutoff (f τ) ℓ
  let Z := fun x => |f τ x - m|^(q+1)
  let T := transportPower q f τ
  let E := rawAdvDrift q σ P
  let F := fun x => cutoffC / ℓ * (T x + (1+E)*Z x + E)
  have hE : 0 ≤ E := rawAdvDrift_nonneg _ _ hP
  have hq₀ := zero_lt_two.trans_le hq
  obtain ⟨hT, hTest, hV⟩ := raw_velocity_bounds hb (one_lt_two.trans_le hq) hs hℓ'
    hf (localMoments_of_bounded hq₀ hf hB) hQ hp hv
  have hZ : IntegrableOn Z B :=
    localMoments_of_bounded (add_pos hq₀ one_pos) hf hB 0 (2*ℓ) m
  have hC : IntegrableOn (fun _ : X => E) B := integrableOn_const measure_ball_ne_top
  have hsum : IntegrableOn (fun x => T x + (1+E)*Z x) B :=
    hT.integrable.add (hZ.integrable.const_mul (1+E))
  have hF : IntegrableOn F B :=
    (hsum.integrable.add hC.integrable).const_mul (cutoffC / ℓ)
  have hdom : ∀ᵐ x ∂volume.restrict B, |normAdv q ℓ (f τ) w x| ≤ F x :=
    hV.mono fun _ hx => raw_normAdv_pointwise hq₀ hℓ hE hx
  have hi : IntegrableOn (normAdv q ℓ (f τ) w) B := by
    refine hF.integrable.mono' (raw_normAdv_measurable hf hw q ℓ).restrict ?_
    simpa only [Real.norm_eq_abs] using hdom
  have hz (x : X) (hx : x ∉ B) : normAdv q ℓ (f τ) w x = 0 := by
    simp [normAdv, cutoff_grad_outer hℓ hx]
  refine ⟨(hi.integrable_indicator measurableSet_ball).congr ?_, ?_⟩
  · filter_upwards with x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx, hz x hx]
  · have hZle : (∫ x in B, Z x) ≤ rawShiftC q * ∫ x in B, T x := by
      refine (mass_next_power_center hq hℓ hf hM hB).trans
        (mul_le_mul_of_nonneg_left ?_ (rawShiftC_pos q).le)
      refine integral_mono (localMoments_of_bounded (add_pos hq₀ one_pos) hf hB 0 (2*ℓ) 0)
        hT.integrable (fun x => ?_)
      rw [sub_zero]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    have hvB : volume.real B ≤ 16 := by
      rw [show B = ball 0 (2*ℓ) from rfl, volume_ball _ (by positivity)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hℓ') (add_nonneg zero_le_one hℓ.le)]
    have hzero (x : X) (hx : x ∉ B) : |normAdv q ℓ (f τ) w x| = 0 := by
      rw [hz x hx, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine (integral_mono_ae hi.integrable.abs hF.integrable hdom).trans ?_
    unfold F
    rw [integral_const_mul, integral_add hsum.integrable hC.integrable,
      integral_add hT.integrable (hZ.integrable.const_mul (1+E)), integral_const_mul,
      setIntegral_const, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (raw_adv_algebra (pair_nonneg β q (f τ) 0 16)
      hE (rawShiftC_pos q).le hvB hTest hZle)
      (div_nonneg (zero_le_one.trans cutoffC_one) hℓ.le)).trans_eq ?_
    unfold rawAdvC E
    ring

/-- A common set of slices works for all small positive radii. Here the
remainder need only be bounded on the double unit ball. The spatial
integrability of the transport is a conclusion. -/
theorem chartSize.raw_normAdv (hf : chartSize β q σ 1 b f)
    (hb : 0 < β) (hq : 2 ≤ q) (hs : 2/q ≤ β) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 2, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, patchNear 1 (f τ) y z) :
    ∀ᵐ τ ∂volume.restrict (Icc (-1) b), ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      Integrable (normAdv q ℓ (f τ) (v τ)) ∧
      (∫ x, |normAdv q ℓ (f τ) (v τ) x|) ≤
        rawAdvC β q σ P / ℓ * (1 + pair β q (f τ) 0 16) := by
  obtain ⟨N, hN, hθ⟩ := hf.2.1
  filter_upwards [hθ, hf.2.2.1, hV] with τ hτ hτp hτV
  obtain ⟨W, hW, hWb, hw⟩ := hτV
  have hm : Measurable (f τ) := hf.1.of_uncurry_left
  have hk : Measurable (Function.uncurry (patchNear 1 (f τ))) :=
    ((hm.comp measurable_snd).sub (hm.comp measurable_fst)).smul
      ((measurable_smoothNearK 1).comp (measurable_fst.sub measurable_snd))
  have hv : AEMeasurable (v τ) volume :=
    (hW.add hk.stronglyMeasurable.integral_prod_right'.measurable).aemeasurable.congr
      (EventuallyEq.symm hw)
  have hv' : ∀ᵐ x ∂volume.restrict (ball (0:X) 2),
      ‖v τ x - ∫ y, patchNear 1 (f τ) x y‖ ≤ P := by
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_mem measurableSet_ball] with x hxx hx
    rw [hxx, add_sub_cancel_right]
    exact hWb _ hx
  have hQ : mass q (f τ) 0 16 0 ≤ rawMassCap q σ := by
    simpa only [Real.one_rpow, one_mul, rawMassCap] using hτp.2 16 (by norm_num)
  exact fun _ hℓ hℓ' => raw_normAdv_at hb hq hs hP hm hN hτ hQ hτp.1 hv hv' hℓ hℓ'

/-- Signed form for the normalized entropy flux, with the same velocity
hypotheses as the interior difference bound. -/
theorem chartSize.raw_normAdv_bound (hf : chartSize β q σ 1 b f)
    (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) (_hσ : σ < 1) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • smoothNearK 1 (y-z)) :
    ∀ᵐ τ ∂volume.restrict (Icc (-1) b), ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      Integrable (normAdv q ℓ (f τ) (v τ)) →
      (∫ x, normAdv q ℓ (f τ) (v τ) x) ≤
        rawAdvC β q σ P / ℓ * (1 + pair β q (f τ) 0 16) := by
  obtain ⟨hq', hs⟩ := near_entropy_exponent hb hu hq
  have hV' : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 2, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, patchNear 1 (f τ) y z := by
    filter_upwards [hV] with τ hv
    obtain ⟨W, hW, hWb, hw⟩ := hv.2
    exact ⟨W, hW, fun y hy => hWb y (ball_subset_ball (by norm_num) hy), hw⟩
  filter_upwards [hf.raw_normAdv (by linarith : 0 < β) hq'.le hs hP hV'] with τ hτ
  intro ℓ hℓ hℓ' hi
  exact (integral_mono hi hi.abs (fun _ => le_abs_self _)).trans (hτ ℓ hℓ hℓ').2

end PartialSQG.Iteration
