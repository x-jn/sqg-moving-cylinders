/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Spec
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Planar kernel estimates in the product metric

The kernels use Euclidean length. We compare that length to the product norm,
compute radial majorants for the product norm, and return to the actual kernels.
Both integrability and quantitative integral estimates are proved.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set
open scoped ENNReal

theorem len_nonneg (x : X) : 0 ≤ len x := Real.sqrt_nonneg _

@[simp] theorem len_zero : len 0 = 0 := by simp [len]

theorem len_sq (x : X) : len x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem abs_fst_le_len (x : X) : |x.1| ≤ len x := by
  apply le_of_sq_le_sq _ (len_nonneg x)
  rw [sq_abs, len_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem abs_snd_le_len (x : X) : |x.2| ≤ len x := by
  apply le_of_sq_le_sq _ (len_nonneg x)
  rw [sq_abs, len_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_le_len (x : X) : ‖x‖ ≤ len x := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_fst_le_len x) (abs_snd_le_len x)

theorem len_le_two_mul_norm (x : X) : len x ≤ 2 * ‖x‖ := by
  have h₁ : |x.1| ≤ ‖x‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  have h₂ : |x.2| ≤ ‖x‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq]
  nlinarith [sq_nonneg ‖x‖]

theorem len_pos {x : X} (hx : x ≠ 0) : 0 < len x :=
  (norm_pos_iff.mpr hx).trans_le (norm_le_len x)

@[simp] theorem len_eq_zero {x : X} : len x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact len_zero⟩
  by_contra hx
  exact (len_pos hx).ne' h

@[simp] theorem len_neg (x : X) : len (-x) = len x := by simp [len]

theorem len_sub_rev (x y : X) : len (x - y) = len (y - x) := by
  rw [← len_neg (x - y), neg_sub]

theorem len_smul (t : ℝ) (x : X) : len (t • x) = |t| * len x := by
  simp only [len, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  rw [← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem len_add_le (x y : X) : len (x + y) ≤ len x + len y := by
  have h : x.1 * y.1 + x.2 * y.2 ≤ len x * len y := by
    apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg x) (len_nonneg y))
    rw [mul_pow, len_sq, len_sq]
    nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg x) (len_nonneg y))
  rw [len_sq, add_sq (len x) (len y), len_sq, len_sq, Prod.fst_add, Prod.snd_add]
  nlinarith

theorem len_sub_le (x y : X) : len (x - y) ≤ len x + len y := by
  simpa [sub_eq_add_neg] using len_add_le x (-y)

theorem abs_len_sub_le (x y : X) : |len x - len y| ≤ len (x - y) := by
  have h₁ := len_add_le (x - y) y
  have h₂ := len_add_le (y - x) x
  rw [sub_add_cancel] at h₁ h₂
  rw [len_sub_rev y x] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

@[fun_prop] theorem continuous_len : Continuous len := by
  unfold len
  fun_prop

@[fun_prop] theorem measurable_len : Measurable len := continuous_len.measurable

theorem measurable_len_rpow (s : ℝ) : Measurable (fun x : X => len x ^ s) :=
  measurable_len.pow_const _

scoped instance volumeXIsAddHaar : (volume : Measure X).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem volume_ball_X (x : X) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rcases x with ⟨a,b⟩
  rw [← ball_prod_same, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
    Real.volume_ball, Real.volume_ball, sq, ← ENNReal.ofReal_mul (show 0 ≤ 2 * r by positivity)]

theorem volume_real_ball_X (x : X) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = (2 * r) ^ 2 := by
  rw [measureReal_def, volume_ball_X x hr, ENNReal.toReal_ofReal (sq_nonneg _)]

@[simp] theorem kernel_zero : kernel 0 = 0 := by simp [kernel]

theorem kernel_neg (x : X) : kernel (-x) = -kernel x := by
  ext <;> simp [kernel]

@[fun_prop] theorem measurable_kernel : Measurable kernel := by
  unfold kernel
  fun_prop

theorem norm_kernel_le (x : X) : ‖kernel x‖ ≤ len x ^ (-2 : ℝ) := by
  by_cases hx : x = 0
  · subst x
    rw [kernel_zero, norm_zero]
    exact Real.rpow_nonneg (len_nonneg _) _
  have hl := len_pos hx
  have hv : ‖((x.2, -x.1) : X)‖ ≤ len x := by
    simpa [Prod.norm_def, max_comm] using norm_le_len x
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have ht : len x ^ 3 ≤ 2 * Real.pi * len x ^ 3 :=
    le_mul_of_one_le_left (by positivity) hπ
  rw [kernel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by have := Real.pi_pos; positivity),
    Real.rpow_neg hl.le, Real.rpow_two]
  calc
    _ ≤ (len x ^ 3)⁻¹ * len x :=
      mul_le_mul (inv_anti₀ (by positivity) ht) hv
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp


/-- The explicit coefficient used for both Euclidean and product-metric regions. -/
def kernelC (s : ℝ) : ℝ := 8 / s * (2 : ℝ) ^ s

theorem kernelC_pos {s : ℝ} (hs : 0 < s) : 0 < kernelC s := by
  unfold kernelC
  positivity

/-- Radial integration for the product norm. Its unit ball has area four. -/
private theorem radial_integral {A : Set ℝ} (hA : MeasurableSet A) (t : ℝ)
    (hi : IntegrableOn (fun y : ℝ => y ^ (t - 1)) (Ioi 0 ∩ A)) :
    IntegrableOn (fun x : X => ‖x‖ ^ (t - 2)) {x | ‖x‖ ∈ A} ∧
    (∫ x in {x : X | ‖x‖ ∈ A}, ‖x‖ ^ (t - 2)) =
       8 * ∫ y : ℝ in Ioi 0 ∩ A, y ^ (t - 1) := by
  let f := A.indicator (fun y : ℝ => y ^ (t - 2))
  have hd : Module.finrank ℝ X = 2 := by simp [X, Module.finrank_prod]
  have hv : volume.real (ball (0 : X) 1) = 4 := by
    rw [volume_real_ball_X 0 zero_le_one]
    norm_num
  have hm : MeasurableSet {x : X | ‖x‖ ∈ A} := measurable_norm hA
  have hh : {x : X | ‖x‖ ∈ A}.indicator (fun x : X => ‖x‖ ^ (t - 2)) =
      fun x : X => f ‖x‖ := by
    funext x
    simp [indicator, f]
  have he : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ X - 1) • f y)
      (A.indicator fun y : ℝ => y ^ (t - 1)) (Ioi 0) := by
    intro y hy
    have hpos : 0 < y := hy
    by_cases ha : y ∈ A
    · simp only [hd, Nat.reduceSub, pow_one, smul_eq_mul, f, indicator_of_mem ha]
      rw [show t - 1 = 1 + (t - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
    · simp [f, ha]
  constructor
  · rw [← integrable_indicator_iff hm, hh, integrable_fun_norm_addHaar _ (f := f),
      integrableOn_congr_fun he measurableSet_Ioi,
      integrableOn_indicator_iff hA.nullMeasurableSet, Set.inter_comm]
    exact hi
  · rw [← integral_indicator hm, hh, integral_fun_norm_addHaar _ f,
      setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator hA, hd, hv]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring

/-- The exact integral for the sup norm on its own open ball. -/
theorem norm_rpow_ball {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x : X => ‖x‖ ^ (s - 2)) (ball 0 r) ∧
    (∫ x in ball (0 : X) r, ‖x‖ ^ (s - 2)) = (8 / s) * r ^ s := by
  have hi : IntegrableOn (fun y : ℝ => y ^ (s - 1)) (Ioi 0 ∩ Iio r) := by
    rw [Ioi_inter_Iio, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
    linarith
  have h := radial_integral measurableSet_Iio s hi
  have he : {x : X | ‖x‖ ∈ Iio r} = ball (0 : X) r := by
    ext x
    simp
  rw [he, Ioi_inter_Iio] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by linarith : -1 < s - 1)),
    show s - 1 + 1 = s by ring, Real.zero_rpow hs.ne']
  ring

/-- The exact integral for the sup norm on the complement of its open ball. -/
theorem norm_rpow_ball_compl {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x : X => ‖x‖ ^ (-s - 2)) (ball 0 r)ᶜ ∧
    (∫ x in (ball (0 : X) r)ᶜ, ‖x‖ ^ (-s - 2)) = (8 / s) * r ^ (-s) := by
  have hi' : Ioi (0 : ℝ) ∩ Ici r = Ici r :=
    inter_eq_right.mpr (Ici_subset_Ioi.mpr hr)
  have ht : -s - 1 < -1 := by linarith
  have hi : IntegrableOn (fun y : ℝ => y ^ (-s - 1)) (Ioi 0 ∩ Ici r) := by
    rw [hi', IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
    exact integrableOn_Ioi_rpow_of_lt ht hr
  have h := radial_integral measurableSet_Ici (-s) hi
  have he : {x : X | ‖x‖ ∈ Ici r} = (ball (0 : X) r)ᶜ := by
    ext x
    simp
  rw [he, hi'] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← restrict_Ioi_eq_restrict_Ici, integral_Ioi_rpow_of_lt ht hr,
      show -s - 1 + 1 = -s by ring]
  ring

theorem len_rpow_near_le {s : ℝ} (hs : 0 < s) (x : X) :
    len x ^ (s - 2) ≤ (2 : ℝ) ^ s * ‖x‖ ^ (s - 2) := by
  rcases le_total (s - 2) 0 with hz | hz
  · have hh : len x ^ (s - 2) ≤ ‖x‖ ^ (s - 2) := by
      by_cases hx : x = 0
      · simp [hx]
      exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) (norm_le_len x) hz
    exact hh.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two hs.le))
  · calc
      _ ≤ (2 * ‖x‖) ^ (s - 2) :=
        Real.rpow_le_rpow (len_nonneg _) (len_le_two_mul_norm x) hz
      _ = 2 ^ (s - 2) * ‖x‖ ^ (s - 2) :=
        Real.mul_rpow (by norm_num) (norm_nonneg x)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)

theorem len_rpow_far_le {s : ℝ} (hs : 0 < s) (x : X) :
    len x ^ (-s - 2) ≤ ‖x‖ ^ (-s - 2) := by
  by_cases hx : x = 0
  · simp [hx]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) (norm_le_len x) (by linarith)

theorem integrableOn_len_ball {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x : X => len x ^ (s - 2)) (ball 0 r) := by
  have h := (norm_rpow_ball hs hr).1.const_mul ((2 : ℝ) ^ s)
  refine Integrable.mono' h (measurable_len_rpow _).aestronglyMeasurable ?_
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (len_nonneg x) (s - 2))]
    using len_rpow_near_le hs x

theorem integral_len_ball_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ x in ball (0 : X) r, len x ^ (s - 2)) ≤ kernelC s * r ^ s := by
  have h := norm_rpow_ball hs hr
  calc
    _ ≤ ∫ x in ball (0 : X) r, (2 : ℝ) ^ s * ‖x‖ ^ (s - 2) :=
      integral_mono (integrableOn_len_ball hs hr) (h.1.const_mul _) (len_rpow_near_le hs)
    _ = _ := by rw [integral_const_mul, h.2, kernelC]; ring

theorem integrableOn_len_ball_compl {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x : X => len x ^ (-s - 2)) (ball 0 r)ᶜ := by
  refine Integrable.mono' (norm_rpow_ball_compl hs hr).1
    (measurable_len_rpow _).aestronglyMeasurable ?_
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (len_nonneg x) (-s - 2))]
    using len_rpow_far_le hs x

private theorem integral_len_ball_compl_sharp {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ x in (ball (0 : X) r)ᶜ, len x ^ (-s - 2)) ≤ 8 / s * r ^ (-s) := by
  have h := norm_rpow_ball_compl hs hr
  exact (integral_mono (integrableOn_len_ball_compl hs hr) h.1
    (len_rpow_far_le hs)).trans_eq h.2

theorem integral_len_ball_compl_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ x in (ball (0 : X) r)ᶜ, len x ^ (-s - 2)) ≤ kernelC s * r ^ (-s) := by
  apply (integral_len_ball_compl_sharp hs hr).trans
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow one_le_two hs.le)) (by positivity)


theorem len_near_subset_ball (r : ℝ) : {x : X | len x < r} ⊆ ball (0 : X) r :=
  fun x hx => mem_ball_zero_iff.mpr ((norm_le_len x).trans_lt hx)

theorem len_far_subset_ball_compl (r : ℝ) :
    {x : X | r ≤ len x} ⊆ (ball (0 : X) (r / 2))ᶜ := by
  intro x hx
  change r ≤ len x at hx
  intro h
  have ht := mem_ball_zero_iff.mp h
  linarith [len_le_two_mul_norm x]

theorem integrableOn_len_near {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x : X => len x ^ (s - 2)) {x | len x < r} :=
  (integrableOn_len_ball hs hr).mono_set (len_near_subset_ball r)

theorem integral_len_near_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ x in {x : X | len x < r}, len x ^ (s - 2)) ≤ kernelC s * r ^ s := by
  apply le_trans _ (integral_len_ball_le hs hr)
  exact setIntegral_mono_set (integrableOn_len_ball hs hr)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (len_nonneg x) _)
    (Filter.Eventually.of_forall fun _ h => len_near_subset_ball r h)

theorem integrableOn_len_far {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun x : X => len x ^ (-s - 2)) {x | r ≤ len x} :=
  (integrableOn_len_ball_compl hs (half_pos hr)).mono_set (len_far_subset_ball_compl r)

theorem integral_len_far_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ x in {x : X | r ≤ len x}, len x ^ (-s - 2)) ≤ kernelC s * r ^ (-s) := by
  calc
    _ ≤ ∫ x in (ball (0 : X) (r / 2))ᶜ, len x ^ (-s - 2) :=
      setIntegral_mono_set (integrableOn_len_ball_compl hs (half_pos hr))
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (len_nonneg x) _)
        (Filter.Eventually.of_forall fun _ h => len_far_subset_ball_compl r h)
    _ ≤ 8 / s * (r / 2) ^ (-s) := integral_len_ball_compl_sharp hs (half_pos hr)
    _ = _ := by
      rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num),
        div_inv_eq_mul, kernelC]
      ring


/-- Young's pointwise majorant in the near-field graph. -/
theorem norm_smul_kernel_le (β a : ℝ) (x : X) :
    ‖a • kernel x‖ ≤ a ^ 2 * len x ^ (-(2 + β)) + len x ^ (β - 2) := by
  by_cases hx : x = 0
  · subst x
    rw [kernel_zero, smul_zero, norm_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (len_nonneg _) _))
      (Real.rpow_nonneg (len_nonneg _) _)
  have hl := len_pos hx
  have hp := Real.rpow_nonneg hl.le β
  have hb : |a| * len x ^ β ≤ a ^ 2 + (len x ^ β) ^ 2 := by
    nlinarith [sq_nonneg (|a| - len x ^ β), sq_abs a, mul_nonneg (abs_nonneg a) hp]
  have h₁ : len x ^ β * len x ^ (-(2 + β)) = len x ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hl, show β + -(2 + β) = -2 by ring]
  have h₂ : (len x ^ β) ^ 2 * len x ^ (-(2 + β)) = len x ^ (β - 2) := by
    rw [sq, mul_assoc, h₁, ← Real.rpow_add hl, sub_eq_add_neg]
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |a| * len x ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left (norm_kernel_le x) (abs_nonneg _)
    _ = (|a| * len x ^ β) * len x ^ (-(2 + β)) := by rw [mul_assoc, h₁]
    _ ≤ (a ^ 2 + (len x ^ β) ^ 2) * len x ^ (-(2 + β)) :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hl.le _)
    _ = _ := by rw [add_mul, h₂]

theorem integrableOn_smul_kernel_near {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {f : X → ℝ} (hf : Measurable f)
    (hd : IntegrableOn (fun x : X => f x ^ 2 * len x ^ (-(2 + β))) {x | len x < r}) :
    IntegrableOn (fun x : X => f x • kernel x) {x | len x < r} := by
  refine Integrable.mono' (hd.add (integrableOn_len_near hβ hr))
    (hf.smul measurable_kernel).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => norm_smul_kernel_le β (f x) x

theorem measurableSet_len_annulus (r R : ℝ) :
    MeasurableSet {x : X | r ≤ len x ∧ len x < R} :=
  (measurableSet_le measurable_const measurable_len).inter
    (measurableSet_lt measurable_len measurable_const)

theorem integrableOn_kernel_annulus {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IntegrableOn kernel {x : X | r ≤ len x ∧ len x < R} := by
  let S := {x : X | r ≤ len x ∧ len x < R}
  have hs : S ⊆ ball (0 : X) R := fun _ h => len_near_subset_ball R h.2
  have hv : volume S ≠ ⊤ := by
    refine ((measure_mono hs).trans_lt ?_).ne
    rw [volume_ball_X _ hR.le]
    exact ENNReal.ofReal_lt_top
  have hi : IntegrableOn (fun _ : X => r ^ (-2 : ℝ)) S := integrableOn_const hv
  refine Integrable.mono' hi measurable_kernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_len_annulus r R)] with x hx
  exact (norm_kernel_le x).trans (Real.rpow_le_rpow_of_nonpos hr hx.1 (by norm_num))

/-- Oddness under reflection makes the annular counterterm identically zero.
For positive radii the preceding theorem supplies absolute integrability. -/
theorem integral_kernel_annulus (r R : ℝ) :
    (∫ x in {x : X | r ≤ len x ∧ len x < R}, kernel x) = 0 := by
  let S := {x : X | r ≤ len x ∧ len x < R}
  have hm : MeasurableSet S := measurableSet_len_annulus r R
  have hodd : (fun x : X => S.indicator kernel (-x)) =
      fun x : X => -S.indicator kernel x := by
    funext x
    by_cases hx : x ∈ S
    · have hm' : -x ∈ S := by simpa [S] using hx
      rw [indicator_of_mem hm', indicator_of_mem hx, kernel_neg]
    · have hm' : -x ∉ S := by simpa [S] using hx
      rw [indicator_of_notMem hm', indicator_of_notMem hx, neg_zero]
  have hu := integral_neg_eq_self (S.indicator kernel) (volume : Measure X)
  rw [hodd, integral_neg, integral_indicator hm] at hu
  apply Prod.ext
  · exact CharZero.neg_eq_self_iff.mp (congrArg Prod.fst hu)
  · exact CharZero.neg_eq_self_iff.mp (congrArg Prod.snd hu)


/-- Uniform difference bound for a negative power off the origin. -/
theorem abs_rpow_neg_sub_le {s r x y : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hx : r ≤ x) (hy : r ≤ y) :
    |x ^ (-s) - y ^ (-s)| ≤ s * r ^ (-s - 1) * |x - y| := by
  have hd : ∀ z ∈ Ici r, HasDerivWithinAt (fun w : ℝ => w ^ (-s))
      (-s * z ^ (-s - 1)) (Ici r) z := by
    intro z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl (hr.trans_le hz).ne')).hasDerivWithinAt
  have hb : ∀ z ∈ Ici r, ‖-s * z ^ (-s - 1)‖ ≤ s * r ^ (-s - 1) := by
    intro z hz
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hs,
      abs_of_nonneg (Real.rpow_nonneg (hr.trans_le hz).le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hz (by linarith)) hs.le
  simpa only [Real.norm_eq_abs] using
    (convex_Ici r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (show y ∈ Ici r from hy) (show x ∈ Ici r from hx)

theorem abs_len_rpow_neg_sub_le {x y : X} {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hx : r ≤ len x) (hy : r ≤ len y) :
    |len x ^ (-s) - len y ^ (-s)| ≤ s * r ^ (-s - 1) * len (x - y) :=
  (abs_rpow_neg_sub_le hs hr hx hy).trans
    (mul_le_mul_of_nonneg_left (abs_len_sub_le x y) (by positivity))

theorem abs_diss_kernel_sub_le {x y : X} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hx : r ≤ len x) (hy : r ≤ len y) :
    |len x ^ (-(2 + β)) - len y ^ (-(2 + β))| ≤
        (2 + β) * r ^ (-(3 + β)) * len (x - y) := by
  rw [show -(3 + β) = -(2 + β) - 1 by ring]
  exact abs_len_rpow_neg_sub_le (by positivity) hr hx hy

private def rot (x : X) : X := (x.2, -x.1)

private theorem norm_rot_le (x : X) : ‖rot x‖ ≤ len x := by
  simpa [rot, Prod.norm_def, max_comm] using norm_le_len x

private theorem kernel_eq_rot (x : X) :
    kernel x = ((2 * Real.pi)⁻¹ : ℝ) • (len x ^ (-3 : ℝ) • rot x) := by
  rw [kernel, Real.rpow_neg (len_nonneg _), Real.rpow_ofNat, mul_inv, mul_smul]
  rfl

/-- Expand the coefficient difference against the shorter of the two vectors. -/
private theorem norm_kernel_sub_of_len_le {x y : X} (hx : 0 < len x) (hxy : len x ≤ len y) :
    ‖kernel x - kernel y‖ ≤ len (x - y) * len x ^ (-3 : ℝ) := by
  have hy := hx.trans_le hxy
  have hd := len_nonneg (x - y)
  have hrot : rot x - rot y = rot (x - y) := by
    ext <;> simp [rot]
    ring
  have h₁ : ‖(len x ^ (-3 : ℝ) - len y ^ (-3 : ℝ)) • rot x‖ ≤
      3 * (len (x - y) * len x ^ (-3 : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (3 * len x ^ ((-3 : ℝ) - 1) * len (x - y)) * len x :=
        mul_le_mul (abs_len_rpow_neg_sub_le (by norm_num : (0 : ℝ) < 3) hx le_rfl hxy)
          (norm_rot_le x) (norm_nonneg _) (by positivity)
      _ = 3 * (len (x - y) * (len x ^ ((-3 : ℝ) - 1) * len x)) := by ring
      _ = _ := by
        have he : len x ^ ((-3 : ℝ) - 1) * len x = len x ^ (-3 : ℝ) := by
          simpa only [sub_add_cancel, Real.rpow_one] using
            (Real.rpow_add hx ((-3 : ℝ) - 1) 1).symm
        rw [he]
  have h₂ : ‖len y ^ (-3 : ℝ) • (rot x - rot y)‖ ≤
      len (x - y) * len x ^ (-3 : ℝ) := by
    rw [hrot, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hy.le _), mul_comm]
    exact mul_le_mul (norm_rot_le _) (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num))
      (Real.rpow_nonneg hy.le _) hd
  have he : kernel x - kernel y =
      ((2 * Real.pi)⁻¹ : ℝ) • ((len x ^ (-3 : ℝ) - len y ^ (-3 : ℝ)) • rot x +
        len y ^ (-3 : ℝ) • (rot x - rot y)) := by
    rw [kernel_eq_rot, kernel_eq_rot, ← smul_sub, sub_smul,
        smul_sub (len y ^ (-3 : ℝ)), sub_add_sub_cancel]
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  apply (norm_add_le _ _).trans
  apply (add_le_add h₁ h₂).trans
  have hπ : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  linarith [mul_le_mul_of_nonneg_right hπ
    (mul_nonneg hd (Real.rpow_nonneg hx.le (-3 : ℝ)))]

/-- Away from zero the SQG kernel gains one inverse power on taking a
difference. No segment avoiding the origin is assumed. -/
theorem norm_kernel_sub_le {x y : X} {r : ℝ} (hr : 0 < r)
    (hx : r ≤ len x) (hy : r ≤ len y) :
    ‖kernel x - kernel y‖ ≤ len (x - y) * r ^ (-3 : ℝ) := by
  rcases le_total (len x) (len y) with h | h
  · exact (norm_kernel_sub_of_len_le (hr.trans_le hx) h).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hx (by norm_num))
        (len_nonneg _))
  · rw [norm_sub_rev, len_sub_rev]
    exact (norm_kernel_sub_of_len_le (hr.trans_le hy) h).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hy (by norm_num))
        (len_nonneg _))


@[fun_prop] theorem measurable_nearK : Measurable nearK :=
  measurable_kernel.ite (measurableSet_lt measurable_len measurable_const) measurable_const

@[fun_prop] theorem measurable_farK : Measurable farK :=
  measurable_kernel.sub measurable_nearK

theorem nearK_neg (x : X) : nearK (-x) = -nearK x := by
  by_cases hx : len x < 1 <;> simp [nearK, hx, kernel_neg]

theorem farK_eq_kernel {x : X} (hx : 1 ≤ len x) : farK x = kernel x := by
  simp [farK, nearK, not_lt.mpr hx]

theorem norm_farK_le_one (x : X) : ‖farK x‖ ≤ 1 := by
  by_cases hx : len x < 1
  · simp [farK, nearK, hx]
  rw [farK_eq_kernel (not_lt.mp hx)]
  calc
    _ ≤ len x ^ (-2 : ℝ) := norm_kernel_le x
    _ ≤ (1 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_one (not_lt.mp hx) (by norm_num)
    _ = _ := Real.one_rpow _

theorem norm_farK_sub_le (x y : X) (hy : 2 * (1 + len x) ≤ len y) :
    ‖farK (x - y) - farK (-y)‖ ≤ 8 * len x * len y ^ (-3 : ℝ) := by
  have hx := len_nonneg x
  have h₁ : 1 ≤ len y / 2 := by linarith
  have h₂ : len y / 2 ≤ len (x - y) := by
    have h := (abs_le.mp (abs_len_sub_le x y)).1
    linarith
  have h₃ : len y / 2 ≤ len (-y) := by rw [len_neg]; linarith
  rw [farK_eq_kernel (h₁.trans h₂), farK_eq_kernel (h₁.trans h₃)]
  apply (norm_kernel_sub_le (zero_lt_one.trans_le h₁) h₂ h₃).trans_eq
  rw [sub_neg_eq_add, sub_add_cancel, Real.div_rpow (len_nonneg _) (by norm_num),
    Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_ofNat]
  ring

/-- At finite square-difference density the near graph is absolutely integrable. -/
theorem integrable_nearIntegrand_of_density {θ : Scalar} {t β : ℝ} {x : X}
    (hβ : 0 < β) (hθ : Measurable (θ t)) (hd : density β θ (t,x) < ⊤) :
    Integrable (nearIntegrand θ t x) := by
  let f (z : X) := θ t (x + z) - θ t x
  have hf : Measurable f := (hθ.comp (measurable_const.add measurable_id)).sub_const _
  have hd' : Integrable (fun z : X => f z ^ 2 * len z ^ (-(2 + β))) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp hd.ne
    · exact ((hf.pow_const _).mul (measurable_len_rpow _)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z =>
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (len_nonneg z) _)
  have hn := integrableOn_smul_kernel_near hβ zero_lt_one hf hd'.integrableOn
  rw [← integrable_indicator_iff (measurableSet_lt measurable_len measurable_const)] at hn
  have hu : Integrable (fun z : X => f z • nearK z) := by
    refine hn.congr (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : len z < 1 <;> simp [indicator, nearK, hz]
  refine (hu.neg.comp_add_left (-x)).congr (Filter.Eventually.of_forall fun y => ?_)
  change -(f (-x + y) • nearK (-x + y)) = (θ t y - θ t x) • nearK (x - y)
  rw [← smul_neg, ← nearK_neg, show -(-x + y) = x - y by simp [sub_eq_add_neg, add_comm]]
  simp [f]

/-- Bounded measurable scalar slices suffice for convergence of the differenced far graph. -/
theorem integrable_farIntegrand_of_bounded {θ : Scalar} {t M : ℝ}
    (hθ : Measurable (θ t)) (hM : 0 ≤ M)
    (hb : ∀ᵐ y : X, |θ t y| ≤ M) (x : X) :
    Integrable (farIntegrand θ t x) := by
  let r := 2 * (1 + len x)
  have hx := len_nonneg x
  have hr : 0 < r := by unfold r; positivity
  have hm : Measurable (farIntegrand θ t x) := by
    unfold farIntegrand
    fun_prop
  have hl : IntegrableOn (farIntegrand θ t x) {y | len y < r} := by
    have hv : volume {y : X | len y < r} ≠ ⊤ := by
      refine ((measure_mono (len_near_subset_ball r)).trans_lt ?_).ne
      rw [volume_ball_X _ hr.le]
      exact ENNReal.ofReal_lt_top
    refine Integrable.mono' (integrableOn_const (C := M * 2) hv)
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hb] with y hy
    rw [farIntegrand, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hy
      ((norm_sub_le _ _).trans
        ((add_le_add (norm_farK_le_one _) (norm_farK_le_one _)).trans_eq (by norm_num)))
      (norm_nonneg _) hM
  have hf : IntegrableOn (farIntegrand θ t x) {y | len y < r}ᶜ := by
    have he : {y : X | len y < r}ᶜ = {y | r ≤ len y} := by ext; simp
    rw [he]
    refine Integrable.mono' ((integrableOn_len_far zero_lt_one hr).const_mul (M * (8 * len x)))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hb,
      ae_restrict_mem (measurableSet_le measurable_const measurable_len)] with y hy hz
    rw [farIntegrand, norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul hy (norm_farK_sub_le x y hz) (norm_nonneg _) hM).trans_eq
    rw [mul_assoc M, show (-(1 : ℝ) - 2) = -3 by norm_num]
  simpa using hl.union hf

/-- Exact logarithmic cost on a sup-norm annulus. -/
theorem norm_rpow_annulus {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    IntegrableOn (fun x : X => ‖x‖ ^ (-2 : ℝ)) {x | r ≤ ‖x‖ ∧ ‖x‖ < R} ∧
    (∫ x in {x : X | r ≤ ‖x‖ ∧ ‖x‖ < R}, ‖x‖ ^ (-2 : ℝ)) = 8 * Real.log (R / r) := by
  have he : Ioi (0 : ℝ) ∩ Ico r R = Ico r R :=
    inter_eq_right.mpr (fun _ hx => hr.trans_le hx.1)
  have hi : IntegrableOn (fun y : ℝ => y ^ ((0 : ℝ) - 1)) (Ioi 0 ∩ Ico r R) := by
    simp only [he, zero_sub, Real.rpow_neg_one]
    have hc : ContinuousOn (fun y : ℝ => y⁻¹) (Icc r R) :=
      continuousOn_id.inv₀ (fun _ hy => (hr.trans_le hy.1).ne')
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have ht := radial_integral measurableSet_Ico 0 hi
  simp only [he, zero_sub, Real.rpow_neg_one] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos hr (hr.trans_le hR)]

theorem norm_kernel_le_norm_rpow (x : X) : ‖kernel x‖ ≤ ‖x‖ ^ (-2 : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  exact (norm_kernel_le x).trans
    (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) (norm_le_len x) (by norm_num))

/-- Logarithmic loss for the absolute kernel in Euclidean annuli. -/
theorem integral_norm_kernel_annulus_le {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (∫ x in {x : X | r ≤ len x ∧ len x < R}, ‖kernel x‖) ≤
      8 * Real.log (R / (r / 2)) := by
  have hs : {x : X | r ≤ len x ∧ len x < R} ⊆
      {x : X | r / 2 ≤ ‖x‖ ∧ ‖x‖ < R} := by
    intro x hx
    exact ⟨by linarith [hx.1, len_le_two_mul_norm x], (norm_le_len x).trans_lt hx.2⟩
  have h := norm_rpow_annulus (half_pos hr) ((half_le_self hr.le).trans hR)
  rw [← h.2]
  exact (integral_mono (integrableOn_kernel_annulus hr (hr.trans_le hR)).norm
    (h.1.mono_set hs) norm_kernel_le_norm_rpow).trans
    (setIntegral_mono_set h.1
      (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall fun _ hx => hs hx))

open Filter Topology

theorem norm_fderiv_kernel_le {x : X} (hx : x ≠ 0) :
    ‖fderiv ℝ kernel x‖ ≤ 16 * len x ^ (-3 : ℝ) := by
  have hp := len_pos hx
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))]
    with y hy
  apply (norm_kernel_sub_le (half_pos hp) (le_of_lt hy) (half_le_self hp.le)).trans
  apply (mul_le_mul_of_nonneg_right (len_le_two_mul_norm _) (by positivity)).trans_eq
  rw [Real.div_rpow hp.le (by norm_num),
    Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_ofNat]
  ring

def dissFarC (β : ℝ) : ℝ := 4 * (2 + β) * (4 : ℝ) ^ (3 + β)

theorem dissFarC_pos {β : ℝ} (hβ : 0 < β) : 0 < dissFarC β := by
  unfold dissFarC
  positivity

/-- A directional far estimate in product-metric balls. The kernel uses
Euclidean lengths, so the safe lower radius is one fourth of |y|. -/
theorem diss_far_variation_le {β ℓ : ℝ} {x y : X}
    (hβ : 0 < β) (hℓ : 0 < ℓ) (hx : x ∈ ball (0:X) (2 * ℓ))
    (hy : y ∉ ball (0:X) (4 * ℓ)) :
    |len (x - y) ^ (-(2 + β)) - len y ^ (-(2 + β))| ≤
      dissFarC β * ℓ * len y ^ (-(3 + β)) := by
  rw [mem_ball_zero_iff] at hx hy
  have hp : 0 < len y := by linarith [norm_le_len y]
  have h₁ : len y / 4 ≤ len (x-y) := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev] at h
    linarith [norm_le_len (x-y),len_le_two_mul_norm y]
  have h₂ : len y / 4 ≤ len (-y) := by rw [len_neg]; linarith
  have h := abs_diss_kernel_sub_le hβ (by positivity) h₁ h₂
  rw [len_neg,sub_neg_eq_add,sub_add_cancel] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left
    (show len x ≤ 4 * ℓ by linarith [len_le_two_mul_norm x]) (by positivity)).trans_eq
  rw [Real.div_rpow hp.le (by norm_num), Real.rpow_neg (show (0 : ℝ) ≤ 4 by norm_num),
    div_inv_eq_mul,dissFarC]
  ring

theorem norm_mul_diss_le (β : ℝ) (x : X) :
    ‖x‖ * len x ^ (-(2 + β)) ≤ len x ^ (1 - β - 2) := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,zero_mul]
    exact Real.rpow_nonneg (len_nonneg _) _
  apply (mul_le_mul_of_nonneg_right (norm_le_len x)
    (Real.rpow_nonneg (len_nonneg _) _)).trans_eq
  rw [show 1 - β - 2 = 1 + -(2 + β) by ring,Real.rpow_add (len_pos hx),Real.rpow_one]

theorem integrableOn_norm_diss {β r : ℝ} (hβ : β < 1) (hr : 0 < r) :
    IntegrableOn (fun x : X => ‖x‖ * len x ^ (-(2 + β))) (ball 0 r) := by
  refine Integrable.mono' (integrableOn_len_ball (sub_pos.mpr hβ) hr)
    (measurable_norm.mul (measurable_len_rpow _)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (len_nonneg _) _))]
  exact norm_mul_diss_le β x

theorem integral_norm_diss_le {β r : ℝ} (hβ : β < 1) (hr : 0 < r) :
    (∫ x in ball (0 : X) r, ‖x‖ * len x ^ (-(2 + β))) ≤
      kernelC (1 - β) * r ^ (1 - β) :=
  (integral_mono (integrableOn_norm_diss hβ hr) (integrableOn_len_ball (sub_pos.mpr hβ) hr)
    (norm_mul_diss_le β)).trans (integral_len_ball_le (sub_pos.mpr hβ) hr)

end PartialSQG
