/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The derivative of a translated power entropy

The bounds below include the endpoint exponent three. The integral estimates use
the product of a level difference and a shift difference, so a bound for the
ordinary first difference of the derivative alone would be insufficient.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Topology

/-- Derivative evaluated at the centered scalar, in the factors of the entropy law. -/
def shiftSlope (q v : ℝ) : ℝ := q * v * |v| ^ (q - 2)

/-- Second derivative of the scalar entropy. -/
def shiftCurv (q v : ℝ) : ℝ := q * (q - 1) * |v| ^ (q - 2)

variable {q x y B : ℝ}

@[simp] theorem shiftSlope_zero (q : ℝ) : shiftSlope q 0 = 0 := by
  simp [shiftSlope]

@[simp] theorem shiftSlope_neg (q x : ℝ) : shiftSlope q (-x) = -shiftSlope q x := by
  simp [shiftSlope]

@[simp] theorem shiftCurv_neg (q x : ℝ) : shiftCurv q (-x) = shiftCurv q x := by
  simp [shiftCurv]

theorem hasDerivAt_shiftPower (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ q) (shiftSlope q x) x := by
  simpa only [shiftSlope, mul_right_comm q (|x| ^ (q - 2)) x] using
    hasDerivAt_abs_rpow x hq

theorem continuous_shiftSlope (hq : 2 ≤ q) : Continuous (shiftSlope q) :=
  (continuous_const.mul continuous_id).mul
    (continuous_id.abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hq)))

theorem continuous_shiftCurv (hq : 2 ≤ q) : Continuous (shiftCurv q) :=
  continuous_const.mul
    (continuous_id.abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hq)))

theorem shiftSlope_nonneg_eq (hq : 2 ≤ q) (hx : 0 ≤ x) :
    shiftSlope q x = q * x ^ (q - 1) := by
  have hp : 1 + (q - 2) ≠ 0 := by linarith
  rw [shiftSlope, abs_of_nonneg hx, mul_assoc, ← Real.rpow_one_add' hx hp]
  rw [show 1 + (q - 2) = q - 1 by ring]

theorem abs_shiftSlope (hq : 2 ≤ q) (x : ℝ) :
    |shiftSlope q x| = q * |x| ^ (q - 1) := by
  rw [← shiftSlope_nonneg_eq hq (abs_nonneg x)]
  simp only [shiftSlope, abs_mul, abs_abs, abs_of_nonneg (show 0 ≤ q by linarith),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (q - 2))]

private theorem hasDerivAt_shiftSlope_pos (hq : 2 ≤ q) (hx : 0 < x) :
    HasDerivAt (shiftSlope q) (shiftCurv q x) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := q - 1)
    (Or.inl hx.ne')).const_mul q
  rw [shiftCurv, abs_of_pos hx, mul_assoc, show q - 2 = q - 1 - 1 by ring]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  exact shiftSlope_nonneg_eq hq ht.le

private theorem hasDerivAt_shiftSlope_ne (hq : 2 ≤ q) (hx : x ≠ 0) :
    HasDerivAt (shiftSlope q) (shiftCurv q x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h' := ((hasDerivAt_shiftSlope_pos hq (neg_pos.mpr h)).comp x
      (hasDerivAt_neg x)).neg
    convert h' using 1
    · ext t
      simp
    · simp
  · exact hasDerivAt_shiftSlope_pos hq h

theorem hasDerivAt_shiftSlope (hq : 2 ≤ q) (x : ℝ) :
    HasDerivAt (shiftSlope q) (shiftCurv q x) x := by
  by_cases hx : x = 0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne (fun _ ht => hasDerivAt_shiftSlope_ne hq ht)
      (continuous_shiftSlope hq).continuousAt (continuous_shiftCurv hq).continuousAt
  · exact hasDerivAt_shiftSlope_ne hq hx

/-- The factor for the two-point inequality when the centered values have opposite signs. -/
theorem midpoint_rpow_le_add {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (2 : ℝ) ^ (1 - p) * (u + v) ^ p ≤ u ^ p + v ^ p := by
  have h := (convexOn_rpow hp).2 (show u ∈ Ici (0:ℝ) from hu)
    (show v ∈ Ici (0:ℝ) from hv) (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2 : ℝ) * u + 1/2 * v = (2:ℝ)⁻¹ * (u + v) by ring,
    Real.mul_rpow (by norm_num) (add_nonneg hu hv), ← Real.rpow_neg_eq_inv_rpow 2 p] at h
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  linarith

private theorem shiftSlope_inc_pos (hq : 2 ≤ q) (hx : 0 ≤ x) (hxy : x ≤ y) :
    q * (2 : ℝ) ^ (2 - q) * (y-x) ^ (q-1) ≤ shiftSlope q y - shiftSlope q x := by
  have h₀ : 0 ≤ q := by linarith
  have hk := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num : (1:ℝ) ≤ 2) (by linarith : 2-q ≤ 0)
  have ht := Real.add_rpow_le_rpow_add hx (sub_nonneg.mpr hxy) (by linarith : 1 ≤ q - 1)
  rw [show x + (y-x) = y by ring] at ht
  rw [shiftSlope_nonneg_eq hq (hx.trans hxy), shiftSlope_nonneg_eq hq hx]
  calc
    _ ≤ q * 1 * (y-x) ^ (q-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk h₀)
        (Real.rpow_nonneg (sub_nonneg.mpr hxy) _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht h₀]

theorem shiftSlope_inc (hq : 2 ≤ q) (hxy : x ≤ y) :
    q * (2 : ℝ) ^ (2 - q) * (y-x) ^ (q-1) ≤ shiftSlope q y - shiftSlope q x := by
  rcases le_total 0 x with hx | hx
  · exact shiftSlope_inc_pos hq hx hxy
  rcases le_total y 0 with hy | hy
  · have h := shiftSlope_inc_pos hq (neg_nonneg.mpr hy) (neg_le_neg hxy)
    rwa [neg_sub_neg, shiftSlope_neg, shiftSlope_neg, neg_sub_neg] at h
  have ht := midpoint_rpow_le_add (by linarith : 1 ≤ q-1) hy (neg_nonneg.mpr hx)
  rw [show 1 - (q-1) = 2-q by ring, ← sub_eq_add_neg] at ht
  have he := shiftSlope_nonneg_eq hq (neg_nonneg.mpr hx)
  rw [shiftSlope_neg] at he
  rw [shiftSlope_nonneg_eq hq hy]
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ q by linarith)]

theorem shiftSlope_strictMono (hq : 2 ≤ q) : StrictMono (shiftSlope q) := by
  intro x y hxy
  have hq0 : 0 < q := by linarith
  have hd : 0 < y-x := sub_pos.mpr hxy
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (shiftSlope_inc hq hxy.le))

/-- Sharp strong monotonicity, including coincident arguments. -/
theorem shiftSlope_coercive (hq : 2 ≤ q) (x y : ℝ) :
    q * (2 : ℝ) ^ (2-q) * |x-y| ^ q ≤ (x-y) * (shiftSlope q x - shiftSlope q y) := by
  suffices h : ∀ u v : ℝ, v ≤ u →
      q * (2 : ℝ) ^ (2-q) * |u-v| ^ q ≤ (u-v) * (shiftSlope q u - shiftSlope q v) by
    rcases le_total y x with hxy | hxy
    · exact h x y hxy
    · rw [abs_sub_comm, ← neg_sub y x, ← neg_sub (shiftSlope q y) (shiftSlope q x), neg_mul_neg]
      exact h y x hxy
  intro u v huv
  have h₀ := sub_nonneg.mpr huv
  have hpow := Real.rpow_one_add' (y := q-1) h₀ (by linarith)
  rw [show 1 + (q-1) = q by ring] at hpow
  rw [abs_of_nonneg h₀, hpow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shiftSlope_inc hq huv) h₀

/-- Strict tangent inequality, used to rule out other minimizers. -/
theorem shiftPower_tangent_lt (hq : 2 ≤ q) (hne : x ≠ y) :
    shiftSlope q x * (y-x) < |y| ^ q - |x| ^ q := by
  have hd := hasDerivAt_shiftPower (by linarith : 1 < q)
  have hc : Continuous (fun t : ℝ => |t| ^ q) := continuous_iff_continuousAt.mpr
    fun t => (hd t).continuousAt
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ (shiftSlope q) h hc.continuousOn
      (fun t _ => hd t)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    exact (mul_lt_mul_of_pos_right (shiftSlope_strictMono hq hz.1) (sub_pos.mpr h)).trans_eq he
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ (shiftSlope q) h hc.continuousOn
      (fun t _ => hd t)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    have hlt := mul_lt_mul_of_pos_right (shiftSlope_strictMono hq hz.2) (sub_pos.mpr h)
    linarith

theorem shiftPower_tangent (hq : 2 ≤ q) (x y : ℝ) :
    shiftSlope q x * (y-x) ≤ |y| ^ q - |x| ^ q := by
  rcases eq_or_ne x y with h | h
  · simp [h]
  · exact (shiftPower_tangent_lt hq h).le


private theorem shiftDeriv_bound {f g : ℝ → ℝ} {D : ℝ}
    (hfg : ∀ t : ℝ, HasDerivAt f (g t) t) (hb : ∀ t, |t| ≤ B → |g t| ≤ D)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |f x - f y| ≤ D * |x-y| := by
  have h := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := g) (C := D) (fun t _ => (hfg t).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hb t (abs_le.mpr ht))
    (show y ∈ Icc (-B) B from abs_le.mp hy) (show x ∈ Icc (-B) B from abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using h

theorem shiftPower_lipschitz (hq : 2 ≤ q) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(|x| ^ q) - |y| ^ q| ≤ q * B ^ (q-1) * |x-y| := by
  apply shiftDeriv_bound (hasDerivAt_shiftPower (by linarith : 1 < q)) _ hx hy
  intro t ht
  rw [abs_shiftSlope hq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht
    (by linarith)) (by linarith)

theorem shiftSlope_lipschitz (hq : 2 ≤ q) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |shiftSlope q x - shiftSlope q y| ≤ q * (q-1) * B ^ (q-2) * |x-y| := by
  apply shiftDeriv_bound (hasDerivAt_shiftSlope hq) _ hx hy
  intro t ht
  have hp : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  rw [shiftCurv, abs_of_nonneg (by positivity : 0 ≤ q * (q-1) * |t| ^ (q-2))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht
    (by linarith)) (by positivity)

theorem shiftCurv_lipschitz (hq : 3 ≤ q) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |shiftCurv q x - shiftCurv q y| ≤ q * (q-1) * ((q-2) * B ^ (q-3)) * |x-y| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  have hp : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  have hq2 : 0 ≤ q-2 := by linarith
  have hb (t : ℝ) (ht : t ∈ Icc 0 B) :
      ‖(q-2) * t ^ ((q-2)-1)‖ ≤ (q-2) * B ^ (q-3) := by
    have ht0 : 0 ≤ t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (q-2) * t ^ ((q-2)-1)),
      show q-2-1 = q-3 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2 (by linarith)) hq2
  have h := (convex_Icc 0 B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_rpow_const (x := t) (p := q-2)
      (Or.inr (by linarith))).hasDerivWithinAt)
    hb (show |y| ∈ Icc 0 B from ⟨abs_nonneg _, hy⟩)
    (show |x| ∈ Icc 0 B from ⟨abs_nonneg _, hx⟩)
  simp only [Real.norm_eq_abs] at h
  rw [shiftCurv, shiftCurv, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ q * (q-1)), mul_assoc (q * (q-1)) _ |x-y|]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by positivity)))
    (by positivity)

/-- Translation of the two centered arguments with a common parameter.
This is the product bound at the exponent-three endpoint as well. -/
theorem shiftSlope_mixed_lipschitz (hq : 3 ≤ q) {b c : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |(shiftSlope q (x-b) - shiftSlope q (y-b)) -
      (shiftSlope q (x-c) - shiftSlope q (y-c))| ≤
       q * (q-1) * ((q-2) * (2*B) ^ (q-3)) * |b-c| * |x-y| := by
  have hq' : 2 ≤ q := by linarith
  let f : ℝ → ℝ := fun t => shiftSlope q (t-b) - shiftSlope q (t-c)
  let g : ℝ → ℝ := fun t => shiftCurv q (t-b) - shiftCurv q (t-c)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have he (a : ℝ) : HasDerivAt (fun s : ℝ => shiftSlope q (s-a))
        (shiftCurv q (t-a)) t := by
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_shiftSlope hq' (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
    exact (he b).sub (he c)
  have hg (t : ℝ) (ht : |t| ≤ B) :
      |g t| ≤ q * (q-1) * ((q-2) * (2*B) ^ (q-3)) * |b-c| := by
    have htb := (abs_sub t b).trans (show |t| + |b| ≤ 2*B by linarith)
    have htc := (abs_sub t c).trans (show |t| + |c| ≤ 2*B by linarith)
    have h := shiftCurv_lipschitz hq htb htc
    rwa [show t-b-(t-c) = c-b by ring, abs_sub_comm c b] at h
  have h := shiftDeriv_bound hd hg hx hy
  unfold f at h
  rwa [show shiftSlope q (x-b) - shiftSlope q (x-c) -
      (shiftSlope q (y-b) - shiftSlope q (y-c)) =
      shiftSlope q (x-b) - shiftSlope q (y-b) -
      (shiftSlope q (x-c) - shiftSlope q (y-c)) by ring] at h

/-- The numerator of the symmetric entropy dissipation with the two
cutoff values made explicit. -/
def shiftPair (q d e x y b : ℝ) : ℝ :=
  (x-y) * (d * shiftSlope q (x-b) - e * shiftSlope q (y-b))

theorem shiftPair_symm (q d e x y b : ℝ) :
    shiftPair q d e x y b = shiftPair q e d y x b := by
  unfold shiftPair
  ring

/-- A single integrable majorant for the variation of the paired entropy
under translation of the scalar. The first summand has a squared jump and
the second includes exactly one cutoff difference. -/
theorem shiftPair_lipschitz (hq : 3 ≤ q) (d e : ℝ) {b c : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |shiftPair q d e x y b - shiftPair q d e x y c| ≤
      |b-c| * (|d| * (q * (q-1) * ((q-2) * (2*B) ^ (q-3))) * (x-y)^2 +
        |d-e| * (q * (q-1) * (2*B) ^ (q-2)) * |x-y|) := by
  let G := shiftSlope q
  have h1 := shiftSlope_mixed_lipschitz hq hx hy hb hc
  have h2 := shiftSlope_lipschitz (by linarith : 2 ≤ q)
    ((abs_sub y b).trans (by linarith : |y|+|b| ≤ 2*B))
    ((abs_sub y c).trans (by linarith : |y|+|c| ≤ 2*B))
  rw [show y-b-(y-c) = c-b by ring, abs_sub_comm c b] at h2
  have he : shiftPair q d e x y b - shiftPair q d e x y c =
      (x-y) * (d * ((G (x-b) - G (y-b)) - (G (x-c) - G (y-c))) +
        (d-e) * (G (y-b) - G (y-c))) := by unfold shiftPair G; ring
  rw [he, abs_mul]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans
  rw [abs_mul d, abs_mul (d-e)]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg d))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg (d-e)))) (abs_nonneg (x-y))).trans
  rw [← sq_abs (x-y)]
  exact le_of_eq (by ring)

private theorem shiftSlope_absorb (hq : 2 ≤ q) (x y : ℝ) :
    |(x-y) * shiftSlope q x| ≤ 2 * q * (|x| ^ q + |y| ^ q) := by
  have hq0 : 0 ≤ q := by linarith
  have hpow (u : ℝ) : |u| ^ q = |u| * |u| ^ (q-1) := by
    have h := Real.rpow_one_add' (y := q-1) (abs_nonneg u) (by linarith)
    rwa [show 1 + (q-1) = q by ring] at h
  rw [abs_mul, abs_shiftSlope hq]
  rcases le_total |x| |y| with h | h
  · calc
      _ ≤ (2 * |y|) * (q * |y| ^ (q-1)) := by
        exact mul_le_mul ((abs_sub _ _).trans (by linarith))
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg x) h (by linarith)) hq0)
          (by positivity) (by positivity)
      _ = 2 * q * |y| ^ q := by rw [hpow y]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) q)) (by positivity)
  · calc
      _ ≤ (2 * |x|) * (q * |x| ^ (q-1)) :=
        mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)
      _ = 2 * q * |x| ^ q := by rw [hpow x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) q)) (by positivity)

private theorem shiftPair_lower_ordered (hq : 2 ≤ q) {d e : ℝ} (he : 0 ≤ e)
    (hed : e ≤ d) (x y b : ℝ) :
    e * (q * (2 : ℝ) ^ (2-q) * |x-y| ^ q) -
      |d-e| * (2 * q * (|x-b| ^ q + |y-b| ^ q)) ≤ shiftPair q d e x y b := by
  have hm := shiftSlope_coercive hq (x-b) (y-b)
  have hs := shiftSlope_absorb hq (x-b) (y-b)
  rw [show x-b-(y-b) = x-y by ring] at hm hs
  have hh := mul_le_mul_of_nonneg_left hm he
  have hlo := (neg_le_abs ((x-y) * shiftSlope q (x-b))).trans hs
  have hh' := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hed)
  rw [abs_of_nonneg (sub_nonneg.mpr hed), shiftPair]
  linarith only [hh, hh']

/-- Keeping the smaller cutoff at both points leaves only a first
difference of the cutoff in the error term. -/
theorem shiftPair_lower (hq : 2 ≤ q) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (x y b : ℝ) :
    min d e * (q * (2 : ℝ) ^ (2-q) * |x-y| ^ q) -
      |d-e| * (2 * q * (|x-b| ^ q + |y-b| ^ q)) ≤ shiftPair q d e x y b := by
  rcases le_total e d with h | h
  · rw [min_eq_right h]
    exact shiftPair_lower_ordered hq he h x y b
  · rw [min_eq_left h, shiftPair_symm, abs_sub_comm d e, abs_sub_comm x y,
      add_comm (|x-b| ^ q)]
    exact shiftPair_lower_ordered hq hd h y x b

end PartialSQG
