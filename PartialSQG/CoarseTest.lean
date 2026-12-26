/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EulerAnnulus
public import PartialSQG.NearPair
public import PartialSQG.MovingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Smooth annular tests for coarse velocity increments

The scalar projection of a coarse velocity increment is an ordinary weak
test. Its first two spatial derivatives have exact integral scaling.
The diffusion pairing is absolutely integrable by the translation estimate
at order one, since the dissipation exponent is strictly below one.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology ContDiff Interval

variable {r t M β α a b R : ℝ} {θ : Scalar} {u : Vector} {x y : X}
  {I : Set ℝ} {φ : X → ℝ}

def coarseTest (j : X →L[ℝ] ℝ) (r : ℝ) (x y : X) : ℝ := j (coarseJumpK r x y)

theorem coarseTest_smooth (j : X →L[ℝ] ℝ) (hr : 0 < r) (x : X) :
    ContDiff ℝ ∞ (coarseTest j r x) := by
  have h : ContDiff ℝ ∞ (fun y : X => x-y) := contDiff_const.sub contDiff_id
  exact j.contDiff.comp (((smoothTailK_contDiff hr).comp h).sub
    ((smoothTailK_contDiff (by positivity : 0 < 2*r)).comp h))

theorem coarseTest_support (j : X →L[ℝ] ℝ) (hr : 0 < r) (x : X) :
    tsupport (coarseTest j r x) ⊆ closedBall x (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra h
  exact hy (by rw [coarseTest,coarseJumpK_outer hr (fun hh => h (ball_subset_closedBall hh)),map_zero])

theorem coarseTest_compact (j : X →L[ℝ] ℝ) (hr : 0 < r) (x : X) :
    HasCompactSupport (coarseTest j r x) :=
  (isCompact_closedBall x (2*r)).of_isClosed_subset (isClosed_tsupport _)
    (coarseTest_support j hr x)

theorem coarseTest_gradient_zero (j : X →L[ℝ] ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hx : x ∈ ball (0:X) R) (hy : y ∉ ball (0:X) (R+3)) :
    fderiv ℝ (coarseTest j r x) y = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have h' := mem_closedBall.mp (coarseTest_support j hr x (tsupport_fderiv_subset ℝ h))
  exact hy (mem_ball.mpr ((dist_triangle y x 0).trans_lt
    (by linarith only [h',hr1,mem_ball.mp hx])))

theorem coarseTest_mass (j : X →L[ℝ] ℝ) (hr : 0 < r) (ht : Measurable (θ t))
    (hm : ∀ᵐ y, |θ t y| ≤ M) (hM : 0 ≤ M) (d : ℝ → X) (x : X) :
    movingWeakMass θ (coarseTest j r x) 0 t = j (speedJump (coarse θ d) r t x) := by
  have hi : Integrable (fun y => θ t y • coarseJumpK r x y) :=
    (coarseJumpK_integrable hr x).bdd_smul M ht.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hm)
  rw [movingWeakMass,coarse_speedJump hr ht hM hm,← j.integral_comp_comm hi]
  simp [coarseTest,mul_comm]

theorem coarseTest_scale (j : X →L[ℝ] ℝ) (hr : 0 < r) (x : X) :
    coarseTest j r x = fun y => (r⁻¹)^2 • coarseTest j 1 0 (r⁻¹ • (y-x)) := by
  funext y
  have he (ρ : ℝ) :
      smoothTailK ρ (0 - r⁻¹ • (y-x)) = (r^2) • smoothTailK (ρ*r) (x-y) := by
    rw [zero_sub,← smul_neg,neg_sub,← smoothTailK_scale_jacobian hr ρ (r⁻¹ • (x-y)),
      smul_inv_smul₀ hr.ne']
  simp only [coarseTest,coarseJumpK,he,one_mul,mul_one,← smul_sub,map_smul,smul_smul,
    inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'),one_smul]

private theorem coarse_fderiv_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (hg : ContDiff ℝ ∞ g) (x : X) (s c : ℝ) :
    fderiv ℝ (fun y => c • g (s • (y-x))) =
      fun y => (c*s) • fderiv ℝ g (s • (y-x)) := by
  funext y
  have h := (((contDiff_infty_iff_fderiv.mp hg).1 (s • (y-x))).hasFDerivAt.comp y
    (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul s)).const_smul c
  refine h.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro z
  simp [smul_smul]

private theorem coarse_l1_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E) (x : X) (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) :
    (∫ y, ‖c • g (r⁻¹ • (y-x))‖) = c * (r^2 * ∫ y, ‖g y‖) := by
  have hd : Module.finrank ℝ X = 2 := by simp [X,Module.finrank_prod]
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [integral_const_mul,integral_sub_right_eq_self (fun y => ‖g (r⁻¹ • y)‖),
    Measure.integral_comp_smul_of_nonneg volume (fun y => ‖g y‖) r⁻¹
      (hR := by positivity),hd,inv_pow,inv_inv,smul_eq_mul]

/-- L¹ estimates with a constant uniform in the center and the radius. -/
theorem coarseTest_l1 (j : X →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ x : X,
      (∫ y, ‖coarseTest j r x y‖) ≤ C ∧
      (∫ y, ‖fderiv ℝ (coarseTest j r x) y‖) ≤ C / r ∧
      (∫ y, ‖fderiv ℝ (fderiv ℝ (coarseTest j r x)) y‖) ≤ C / r^2 := by
  let g := coarseTest j 1 0
  let C := (∫ y, ‖g y‖) + (∫ y, ‖fderiv ℝ g y‖) + (∫ y, ‖fderiv ℝ (fderiv ℝ g) y‖)
  have hg : ContDiff ℝ ∞ g := coarseTest_smooth j one_pos _
  have hg' := (contDiff_infty_iff_fderiv.mp hg).2
  have h₀ : 0 ≤ ∫ y, ‖g y‖ := integral_nonneg fun _ => norm_nonneg _
  have h₁ : 0 ≤ ∫ y, ‖fderiv ℝ g y‖ := integral_nonneg fun _ => norm_nonneg _
  have h₂ : 0 ≤ ∫ y, ‖fderiv ℝ (fderiv ℝ g) y‖ := by positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro r hr x
  rw [coarseTest_scale j hr x,coarse_fderiv_scale hg,coarse_fderiv_scale hg',
    coarse_l1_scale g x hr (by positivity),
    coarse_l1_scale (fderiv ℝ g) x hr (by positivity),
    coarse_l1_scale (fderiv ℝ (fderiv ℝ g)) x hr (by positivity)]
  refine ⟨?_,?_,?_⟩
  · field_simp
    unfold C
    linarith only [h₁,h₂]
  · field_simp
    unfold C
    linarith only [h₀,h₂]
  · field_simp
    unfold C
    linarith only [h₀,h₁]


def coarseDiffIntegrand (β : ℝ) (f φ : X → ℝ) (z : X × X) : ℝ :=
  (f z.1 - f (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) * len z.2 ^ (-(2+β))

private theorem coarse_kernel_bound (hb : 0 < β) (hb' : β < 1)
    (hg : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ B : X → ℝ, Integrable B ∧
      (∀ h : X, (∫ y, ‖φ (y+h) - φ y‖) * len h ^ (-(2+β)) ≤ B h) ∧
      (∫ h, B h) ≤ (∫ y, ‖fderiv ℝ φ y‖) * kernelC (1-β) +
        (2 * ∫ y, ‖φ y‖) * kernelC β := by
  let U := ball (0 : X) 1
  let n := U.indicator (fun h => len h ^ ((1-β)-2))
  let f := Uᶜ.indicator (fun h => len h ^ (-β-2))
  let P := ∫ y, ‖fderiv ℝ φ y‖
  let Q := 2 * ∫ y, ‖φ y‖
  have hp : 0 ≤ P := by unfold P; positivity
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hβ : 0 < 1-β := sub_pos.mpr hb'
  have hn : Integrable n := (integrableOn_len_ball hβ one_pos).integrable_indicator
    measurableSet_ball
  have hf : Integrable f := (integrableOn_len_ball_compl hb one_pos).integrable_indicator
    measurableSet_ball.compl
  refine ⟨fun h => P * n h + Q * f h,(hn.const_mul P).add (hf.const_mul Q),?_,?_⟩
  · intro h
    have h₀ := len_nonneg h
    by_cases hu : h ∈ U
    · simp only [n,f,indicator_of_mem hu,indicator_of_notMem (notMem_compl_iff.mpr hu),
        mul_zero,add_zero]
      have he : len h * len h ^ (-(2+β)) ≤ len h ^ ((1-β)-2) := by
        by_cases hz : h = 0
        · rw [hz,len_zero,zero_mul]
          exact Real.rpow_nonneg (by norm_num) _
        rw [mul_comm,← Real.rpow_add_one (len_pos hz).ne',
          show -(2+β)+1 = (1-β)-2 by ring]
      calc
        _ ≤ (len h * P) * len h ^ (-(2+β)) := by
          gcongr
          exact (test_translate_l1 h hg hc).trans (mul_le_mul_of_nonneg_right (norm_le_len h) hp)
        _ = P * (len h * len h ^ (-(2+β))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he hp
    · simp only [n,f,indicator_of_notMem hu,indicator_of_mem (mem_compl hu),mul_zero,zero_add]
      have hi := hg.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure X)) hc
      have htr : Integrable (fun y => ‖φ (y+h)‖) := (hi.comp_add_right h).norm
      rw [show -(2+β) = -β-2 by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (integral_mono ((hi.comp_add_right h).sub hi).norm (htr.add hi.norm)
        (fun _ => norm_sub_le _ _)).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add htr hi.norm,integral_add_right_eq_self (fun x => ‖φ x‖)]
      exact (two_mul _).symm
  · rw [integral_add (hn.const_mul P) (hf.const_mul Q),integral_const_mul,integral_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hp) (mul_le_mul_of_nonneg_left ?_ hq)
    · unfold n U
      rw [integral_indicator measurableSet_ball]
      simpa using integral_len_ball_le hβ (r := 1) one_pos
    · unfold f U
      rw [integral_indicator measurableSet_ball.compl]
      simpa using integral_len_ball_compl_le hb (r := 1) one_pos

theorem coarseTest_diffusion {f : X → ℝ} (hb : 0 < β) (hb' : β < 1)
    (hf : Measurable f) (hm : ∀ᵐ y, |f y| ≤ M) (hM : 0 ≤ M)
    (hg : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (coarseDiffIntegrand β f φ) ∧
    |∫ z, coarseDiffIntegrand β f φ z| ≤
      2 * M * ((∫ y, ‖fderiv ℝ φ y‖) * kernelC (1-β) +
        (2 * ∫ y, ‖φ y‖) * kernelC β) := by
  obtain ⟨B,hB,hk,hk'⟩ := coarse_kernel_bound hb hb' hg hc
  let F := coarseDiffIntegrand β f φ
  have hφ := hg.continuous.measurable
  have hF : Measurable F := by unfold F coarseDiffIntegrand; fun_prop
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure X)) hc
  have hs (h : X) : Integrable (fun y => F (y,h)) ∧
      (∫ y, ‖F (y,h)‖) ≤ 2 * M * B h := by
    let D := fun y => 2 * M * ‖φ (y+h) - φ y‖ * len h ^ (-(2+β))
    have hd : Integrable D := (((hi.comp_add_right h).sub hi).norm.const_mul _).mul_const _
    have he : ∀ᵐ y, ‖F (y,h)‖ ≤ D y := by
      filter_upwards [hm,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hm]
        with y hy hy'
      have h₀ := len_nonneg h
      have h₁ : ‖f y - f (y+h)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
        rw [Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
        exact add_le_add hy hy')
      simp only [D,F,coarseDiffIntegrand,norm_mul,norm_sub_rev (φ y) (φ (y+h)),
        Real.norm_of_nonneg (Real.rpow_nonneg h₀ (-(2+β)))]
      gcongr
    have hfi := hd.mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable he
    refine ⟨hfi,(integral_mono_ae hfi.norm hd he).trans ?_⟩
    unfold D
    rw [integral_mul_const,integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk h) (by positivity)
  let A := fun h => ∫ y, ‖F (y,h)‖
  have ha : Integrable A := by
    refine (hB.const_mul (2*M)).mono'
      hF.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with h
    rw [Real.norm_of_nonneg (show 0 ≤ A h by unfold A; positivity)]
    exact (hs h).2
  have hfi : Integrable F (volume.prod volume) :=
    (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun h => (hs h).1,ha⟩
  refine ⟨hfi,?_⟩
  change |∫ z, F z ∂volume.prod volume| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_prod_symm _ hfi.norm]
  refine (integral_mono ha (hB.const_mul (2*M)) fun h => (hs h).2).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hk' (by positivity)


/-- The logarithm is retained here, prior to taking a power loss in time. -/
def coarseTestRate (r : ℝ) : ℝ := (1 + Real.log (1/(r/2))) / r

theorem coarseTestRate_nonneg (hr : 0 < r) (hr1 : r ≤ 1) : 0 ≤ coarseTestRate r := by
  have hl := Real.log_nonneg ((one_le_div (half_pos hr)).mpr (by linarith only [hr1] : r/2 ≤ 1))
  unfold coarseTestRate
  positivity

private theorem coarseTest_rhs_algebra {P N H W D G F : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hM : 0 ≤ M) (hb : 0 < β) (hb' : β < 1) (hα : 0 < α)
    (hr : 0 < r) (hr1 : r ≤ 1) (hD : D ≤ H/r^2) (hG : G ≤ H/r) (hF : F ≤ H) :
    W * (D * (kernelC 1 * r) + (2 * G) * (8 * Real.log (1/(r/2)))) + P * (N * G) +
      α / 2 * (2 * M * (G * kernelC (1-β) + (2 * F) * kernelC β)) ≤
    (W * (H * kernelC 1 + 16 * H) + P * (N*H) +
      α / 2 * (2 * M * (H * kernelC (1-β) + (2 * H) * kernelC β))) * coarseTestRate r := by
  have hl := Real.log_nonneg ((one_le_div (half_pos hr)).mpr (by linarith only [hr1] : r/2 ≤ 1))
  have hk := kernelC_pos hb
  have hk' := kernelC_pos (sub_pos.mpr hb')
  have hk1 := kernelC_pos one_pos
  have h₁ : 1/r ≤ coarseTestRate r :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hl) hr.le
  have h₂ : 1 ≤ coarseTestRate r := ((one_le_div hr).mpr hr1).trans h₁
  have h₃ : Real.log (1/(r/2)) / r ≤ coarseTestRate r :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr.le
  have hg : G ≤ H * coarseTestRate r :=
    hG.trans ((by ring : H/r = H * (1/r)).le.trans (mul_le_mul_of_nonneg_left h₁ hH))
  have hf : F ≤ H * coarseTestRate r := hF.trans (le_mul_of_one_le_right hH h₂)
  have hd : D * (kernelC 1*r) ≤ H * kernelC 1 * coarseTestRate r := calc
    _ ≤ H/r^2 * (kernelC 1*r) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = H * kernelC 1 * (1/r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hgl : (2 * G) * (8 * Real.log (1/(r/2))) ≤ 16 * H * coarseTestRate r := calc
    _ ≤ 2 * (H/r) * (8 * Real.log (1/(r/2))) := by gcongr
    _ = 16 * H * (Real.log (1/(r/2))/r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd hgl) hW)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hN) hP))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hg hk'.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf zero_le_two) hk.le))
      (by positivity : 0 ≤ 2*M)) (by positivity : 0 ≤ α/2))).trans_eq ?_
  ring

/-- Uniform estimate for the signed weak equation. The exceptional times
are independent of both the center and the radius. -/
theorem coarseTest_rhs (hb : 0 < β) (hb' : β < 1) (hα : 0 < α)
    (hs : suitableLift I β α θ u) (hab : a < b) (hI : Icc a b ⊆ I)
    (hR : 0 < R) (j : X →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ ball (0:X) R,
        |movingWeakRHS α β θ u (coarseTest j r x) 0 0 t| ≤ C * coarseTestRate r := by
  obtain ⟨N,P,hN,hP,hv⟩ := velocity_pairing_suitable hb hs hab hI 0
    (by positivity : 0 < R+3)
  obtain ⟨d,_,hd,_⟩ := hs.2.2.1
  obtain ⟨M,hM,hm⟩ := finite_energy_slices hs.1 hd hab hI
  obtain ⟨H,hH,hh⟩ := coarseTest_l1 j
  have hW := nearWeight_nonneg 1 0 N
  have hk := kernelC_pos hb
  have hk' := kernelC_pos (sub_pos.mpr hb')
  have hk1 := kernelC_pos one_pos
  have hn := zero_le_one.trans hN
  have hm' := zero_le_one.trans hM
  refine ⟨nearWeight 1 0 N * (H * kernelC 1 + 16 * H) + P * (N*H) +
      α / 2 * (2 * M * (H * kernelC (1-β) + (2 * H) * kernelC β)),by positivity,?_⟩
  filter_upwards [hv,hm] with t ht htm
  intro r hr hr1 x hx
  have hg := coarseTest_smooth j hr x
  have hc := coarseTest_compact j hr x
  have hv' := (ht 1 0 r (fderiv ℝ (coarseTest j r x)) hr hr1 (hg.fderiv_right (by simp))
    (hc.fderiv ℝ) (fun _ hy => coarseTest_gradient_zero j hr hr1 hx hy)).2
  simp only [one_mul,add_zero,abs_one,abs_zero] at hv'
  have he := (coarseTest_diffusion hb hb' (hs.1.comp (measurable_prodMk_left (x := t)))
    htm.1 hm' (hg.of_le (by simp)) hc).2
  obtain ⟨h₀,h₁,h₂⟩ := hh r hr x
  simp only [movingWeakRHS,movingDrift,Pi.zero_apply,sub_zero,
    mul_comm (fderiv ℝ (coarseTest j r x) _ _) (θ t _)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < α/2)]
  exact (add_le_add hv' (mul_le_mul_of_nonneg_left he (by positivity))).trans
    (coarseTest_rhs_algebra hP hn hH hW hm' hb hb' hα hr hr1 h₂ h₁ h₀)

end PartialSQG
