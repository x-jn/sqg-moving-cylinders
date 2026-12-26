/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Cutoff
import PartialSQG.NearPair
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial mollification of a bounded measurable lift

The scalar bound may depend on the individual normalization. The Lipschitz
constant comes from the integral of the gradient of the smooth kernel.
The estimates for the local moments below are independent of both bounds.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Metric MeasureTheory
open scoped ContDiff ENNReal

/-- The spatial probability weight is centered at the evaluation point. -/
def mollify (ε : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y : X, mollifier ε x y * f y

/-- Spatial difference, with the displacement before the base point. -/
def mollDiff (ε : ℝ) (f : X → ℝ) (h x : X) : ℝ :=
  mollify ε f (x+h) - mollify ε f x

def mollifyLip (ε M : ℝ) : ℝ :=
  |M| * ∫ z : X, ‖fderiv ℝ (mollifier ε 0) z‖

def mollDiffLip (ε M : ℝ) : ℝ := 3 * mollifyLip ε M

theorem mollifyLip_nonneg (ε M : ℝ) : 0 ≤ mollifyLip ε M :=
  mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

theorem mollDiffLip_nonneg (ε M : ℝ) : 0 ≤ mollDiffLip ε M :=
  mul_nonneg (by norm_num) (mollifyLip_nonneg _ _)

theorem measurable_mollifier_pair (ε : ℝ) :
    Measurable (fun p : X × X => mollifier ε p.1 p.2) := by
  have he : (fun p : X × X => mollifier ε p.1 p.2) =
      (fun p => mollifier ε 0 (p.2-p.1)) := funext fun p => mollifier_translate ε p.1 p.2
  rw [he]
  exact (mollifier_contDiff ε 0).continuous.measurable.comp (measurable_snd.sub measurable_fst)

theorem measurable_mollify {F : Scalar} (hf : Measurable (Function.uncurry F)) (ε : ℝ) :
    Measurable (fun p : Z => mollify ε (F p.1) p.2) := by
  have h : Measurable (fun p : Z × X => mollifier ε p.1.2 p.2 * F p.1.1 p.2) := by
    exact ((measurable_mollifier_pair ε).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_mollDiff {F : Scalar} (hf : Measurable (Function.uncurry F)) (ε : ℝ) :
    Measurable (fun p : ℝ × X × X => mollDiff ε (F p.1) p.2.1 p.2.2) := by
  have ha : Measurable (fun p : ℝ × X × X => (p.1, p.2.2+p.2.1)) :=
    measurable_fst.prodMk (measurable_snd.snd.add measurable_snd.fst)
  have hb : Measurable (fun p : ℝ × X × X => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  simp only [mollDiff]
  apply Measurable.sub
  · simpa only [Function.comp_def] using (measurable_mollify hf ε).comp ha
  · simpa only [Function.comp_def] using (measurable_mollify hf ε).comp hb

variable {ε M q R : ℝ} {f : X → ℝ}

theorem mollifier_grad_integrable (hε : 0 < ε) (x : X) :
    Integrable (fun z => ‖fderiv ℝ (mollifier ε x) z‖) :=
  (((mollifier_contDiff ε x).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    ((mollifier_compact hε x).fderiv ℝ)).norm

/-- Quantitative dependence on the averaging radius at fixed normalization. -/
theorem mollifyLip_le (hε : 0 < ε) (M : ℝ) :
    mollifyLip ε M ≤ 4 * mollifierC * |M| / ε := by
  have hz : ∀ z ∉ ball (0:X) ε, ‖fderiv ℝ (mollifier ε 0) z‖ = 0 :=
    fun z h => by rw [mollifier_grad_zero hε h, norm_zero]
  have hi := (mollifier_grad_integrable hε 0).integrableOn
    (s := ball (0:X) ε)
  have hc : IntegrableOn (fun _ => mollifierC / ε^3) (ball (0:X) ε) :=
    integrableOn_const measure_ball_ne_top
  have hl := integral_mono hi.integrable hc.integrable (mollifier_grad hε 0)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, setIntegral_const,
    smul_eq_mul, Iteration.volume_ball _ hε.le] at hl
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg M)).trans_eq (by field_simp)

theorem mollDiffLip_le (hε : 0 < ε) (M : ℝ) :
    mollDiffLip ε M ≤ 12 * mollifierC * |M| / ε :=
  (mul_le_mul_of_nonneg_left (mollifyLip_le hε M) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    (by ring)

theorem mollifier_mul_integrable (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (x : X) :
    Integrable (fun y => mollifier ε x y * f y) := by
  refine ((mollifier_integrable hε x).mul_const M).mono'
    (((mollifier_contDiff ε x).continuous.measurable.mul hf).aestronglyMeasurable) ?_
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifier_nonneg hε _ _)]
  exact mul_le_mul_of_nonneg_left hy (mollifier_nonneg hε _ _)

theorem mollify_abs_le (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (x : X) : |mollify ε f x| ≤ M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := (mollifier_integrable hε x).mul_const M
  refine (integral_mono_ae (mollifier_mul_integrable hε hf hb x).norm h ?_).trans_eq ?_
  · filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifier_nonneg hε _ _)]
    exact mul_le_mul_of_nonneg_left hy (mollifier_nonneg hε _ _)
  · rw [integral_mul_const, mollifier_integral hε, one_mul]

theorem mollDiff_abs_le (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (h x : X) : |mollDiff ε f h x| ≤ 2*M := by
  rw [two_mul]
  exact (abs_sub _ _).trans
    (add_le_add (mollify_abs_le hε hf hb _) (mollify_abs_le hε hf hb _))

theorem mollDiff_eq_integral (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (h x : X) :
    mollDiff ε f h x = ∫ y : X, (mollifier ε (x+h) y - mollifier ε x y) * f y := by
  simp_rw [sub_mul]
  rw [integral_sub (mollifier_mul_integrable hε hf hb (x+h))
    (mollifier_mul_integrable hε hf hb x)]
  rfl

private theorem mollifier_l1_lip (hε : 0 < ε) (x y : X) :
    (∫ z : X, ‖mollifier ε x z - mollifier ε y z‖) ≤
      dist x y * ∫ z : X, ‖fderiv ℝ (mollifier ε 0) z‖ := by
  have hc : ContDiff ℝ 1 (mollifier ε 0) := (mollifier_contDiff ε 0).of_le (by simp)
  have h := test_translate_l1 (y-x) hc (mollifier_compact hε 0)
  rw [← dist_eq_norm, dist_comm] at h
  refine le_trans (le_of_eq ?_) h
  rw [← integral_sub_right_eq_self
    (fun z : X => ‖mollifier ε 0 (z + (y-x)) - mollifier ε 0 z‖) y]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only
    rw [mollifier_translate ε x z, mollifier_translate ε y z,
      show z-y+(y-x) = z-x by abel])

theorem mollify_lip (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (x y : X) :
    |mollify ε f x - mollify ε f y| ≤ mollifyLip ε M * dist x y := by
  have hx := mollifier_mul_integrable hε hf hb x
  have hy := mollifier_mul_integrable hε hf hb y
  have h := (mollifier_integrable hε x).sub (mollifier_integrable hε y)
  rw [mollify, mollify, ← integral_sub hx hy, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hx.sub hy).norm (h.norm.const_mul |M|) ?_).trans ?_)
  · filter_upwards [hb] with z hz
    simp only [Pi.sub_apply, ← sub_mul, norm_mul, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_abs_self _)) (abs_nonneg _)
  · rw [integral_const_mul, mollifyLip, mul_assoc, mul_comm (∫ z, _)]
    exact mul_le_mul_of_nonneg_left (mollifier_l1_lip hε x y) (abs_nonneg _)

theorem mollify_continuous (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) : Continuous (mollify ε f) := by
  suffices LipschitzWith ⟨_,mollifyLip_nonneg ε M⟩ (mollify ε f) from this.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [Real.dist_eq]
  exact mollify_lip hε hf hb x y

theorem mollDiff_lip (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (h x k y : X) :
    |mollDiff ε f h x - mollDiff ε f k y| ≤ mollDiffLip ε M * dist (h,x) (k,y) := by
  unfold mollDiff mollDiffLip
  rw [sub_sub_sub_comm, Prod.dist_eq]
  have hp := mollifyLip_nonneg ε M
  have hd : dist (x+h) (y+k) ≤ dist x y + dist h k := by
    simpa only [dist_add_right,dist_add_left] using dist_triangle (x+h) (y+h) (y+k)
  refine (abs_sub _ _).trans ((add_le_add (mollify_lip hε hf hb _ _)
    (mollify_lip hε hf hb _ _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hd hp,
    mul_le_mul_of_nonneg_left (le_max_left (dist h k) (dist x y)) hp,
    mul_le_mul_of_nonneg_left (le_max_right (dist h k) (dist x y)) hp]

theorem mollDiff_lip_right (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (h x y : X) :
    |mollDiff ε f h x - mollDiff ε f h y| ≤ mollDiffLip ε M * dist x y := by
  have hl := mollDiff_lip hε hf hb h x h y
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hl
  exact hl

/-- Jensen's inequality with the actual probability density. -/
theorem mollify_jensen (hε : 0 < ε) (hq : 1 ≤ q) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) (x : X) :
    |mollify ε f x|^q ≤ ∫ y, mollifier ε x y * |f y|^q := by
  let w : X → ℝ≥0∞ := fun y => ENNReal.ofReal (mollifier ε x y)
  let μ := volume.withDensity w
  have hw : Measurable w := (mollifier_contDiff ε x).continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂volume, w y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (y : X) : (w y).toReal = mollifier ε x y :=
    ENNReal.toReal_ofReal (mollifier_nonneg hε _ _)
  have : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = volume.withDensity w from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, show w = (fun y => ENNReal.ofReal (mollifier ε x y)) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal (mollifier_integrable hε x)
        (Eventually.of_forall (mollifier_nonneg hε x)), mollifier_integral hε x, ENNReal.ofReal_one]
  have hfi : Integrable f μ := by
    refine (integrable_withDensity_iff_integrable_smul' hw ht).mpr ?_
    simp only [he, smul_eq_mul]
    exact mollifier_mul_integrable hε hf hb x
  have hqm : Measurable (fun y => |f y|^q) :=
    (continuous_abs.measurable.comp hf).pow_const _
  have hqb : ∀ᵐ y ∂volume, |(|f y|^q)| ≤ M^q := by
    filter_upwards [hb] with y hy
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy (zero_le_one.trans hq)
  have hi : Integrable (fun y => |f y|^q) μ := by
    refine (integrable_withDensity_iff_integrable_smul' hw ht).mpr ?_
    simp only [he, smul_eq_mul]
    exact mollifier_mul_integrable hε hqm hqb x
  have hc : Continuous (fun a : ℝ => a^q) :=
    continuous_id'.rpow_const (fun _ => Or.inr (zero_le_one.trans hq))
  have hj := (convexOn_rpow hq).map_integral_le (f := fun y => |f y|) hc.continuousOn
    isClosed_Ici (Eventually.of_forall fun _ => abs_nonneg _) hfi.abs hi
  have hn : |∫ y, f y ∂μ| ≤ ∫ y, |f y| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
  have main := (Real.rpow_le_rpow (abs_nonneg _) hn (zero_le_one.trans hq)).trans hj
  simp only [μ, integral_withDensity_eq_integral_toReal_smul hw ht, he, smul_eq_mul] at main
  exact main

/-- Integrating the local Jensen estimate costs only the enlargement of
the integration region. The overlap constant is exactly one by symmetry. -/
theorem mollify_integral_rpow_le (hε : 0 < ε) (hR : ε ≤ R) (hq : 1 ≤ q)
    (hf : Measurable f) (hb : ∀ᵐ z ∂volume, |f z| ≤ M) :
    (∫ x in ball (0:X) R, |mollify ε f x|^q) ≤
      ∫ x in ball (0:X) (2*R), |f x|^q := by
  let μ := (volume : Measure X).restrict (ball 0 R)
  let ν := (volume : Measure X).restrict (ball 0 (2*R))
  let G := fun z : X × X => mollifier ε z.1 z.2 * |f z.2|^q
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hq' := zero_lt_one.trans_le hq
  have hfi : Integrable (fun y => |f y|^q) ν := by
    simpa only [sub_zero] using
      (Iteration.localMoments_of_bounded hq' hf hb 0 (2*R) 0).integrable
  have hgi : Integrable (fun x => |mollify ε f x|^q) μ := by
    simpa only [sub_zero] using (Iteration.localMoments_of_bounded hq'
      (mollify_continuous hε hf hb).measurable
      (Eventually.of_forall (mollify_abs_le hε hf hb)) 0 R 0).integrable
  have hm : Measurable G :=
    (measurable_mollifier_pair ε).mul
      ((continuous_abs.measurable.comp (hf.comp measurable_snd)).pow_const q)
  have hi : Integrable G (μ.prod ν) := by
    refine ((hfi.comp_snd μ).const_mul (1 / ε^2)).mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    have hp := Real.rpow_nonneg (abs_nonneg (f z.2)) q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mollifier_nonneg hε z.1 z.2) hp)]
    exact mul_le_mul_of_nonneg_right (mollifier_le hε z.1 z.2) hp
  have hj : (∫ x, |mollify ε f x|^q ∂μ) ≤ ∫ x, ∫ y, G (x,y) ∂ν ∂μ := by
    refine integral_mono_ae hgi hi.integral_prod_left ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0:X)) (ε := R))] with x hx
    refine (mollify_jensen hε hq hf hb x).trans_eq ?_
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro y hy
    have he : y ∉ ball x ε := by
      intro hyx
      exact hy (mem_ball.mpr ((dist_triangle y x 0).trans_lt
        (by linarith only [mem_ball.mp hyx, mem_ball.mp hx, hR])))
    simp only [G, mollifier_zero hε he, zero_mul]
  rw [← integral_prod G hi, integral_prod_symm G hi] at hj
  refine hj.trans (integral_mono hi.integral_prod_right hfi ?_)
  intro y
  change (∫ x in ball (0:X) R, mollifier ε x y * |f y|^q) ≤ |f y|^q
  rw [integral_mul_const]
  refine mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) ?_
  have symm : (fun x => mollifier ε x y) = mollifier ε y := funext fun x => mollifier_symm ε x y
  rw [symm]
  exact (setIntegral_le_integral (mollifier_integrable hε y)
    (Eventually.of_forall (mollifier_nonneg hε y))).trans_eq (mollifier_integral hε y)

theorem mollify_integral_abs_le (hε : 0 < ε) (hR : ε ≤ R) (hf : Measurable f)
    (hb : ∀ᵐ z ∂volume, |f z| ≤ M) :
    (∫ x in ball (0:X) R, |mollify ε f x|) ≤ ∫ x in ball (0:X) (2*R), |f x| := by
  simpa only [Real.rpow_one] using mollify_integral_rpow_le hε hR le_rfl hf hb

end PartialSQG
