/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EntropyPair
public import PartialSQG.InitialChart
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The exterior product in the localized entropy inequality

On a shell whose inner radius is `t * L`, split the product at the
threshold `|w(y)| = t * |w(x)|`. The two terms use only local powers
of order `q`. Even growth of their integrals like `t^(q+2)` leaves a
summable factor `2^(-n * β)`, without any loss at equality.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
namespace Iteration
open Set Filter Metric MeasureTheory Propagation

variable {β q L t A M m : ℝ} {f : X → ℝ}

private lemma split_shell_power (hq : 1 ≤ q) (ht : 0 < t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(q-1) * y ≤ t * x^q + (t/t^q) * y^q := by
  have hE (z : ℝ) (hz : 0 ≤ z) : z^(q-1) * z = z^q := by
    rw [← Real.rpow_add_one' hz (by linarith : q-1+1 ≠ 0), sub_add_cancel]
  rcases le_total y (t*x) with h | h
  · refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx (q-1))).trans ?_
    rw [mul_left_comm, hE x hx]
    exact le_add_of_nonneg_right (by positivity)
  have h' := (le_div_iff₀ ht).mpr ((mul_comm x t).le.trans h)
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hx h' (sub_nonneg.mpr hq)) hy).trans ?_
  calc
    _ = t * (y/t)^q := by
        rw [← hE (y/t) (div_nonneg hy ht.le)]
        field_simp
    _ = t/t^q * y^q := by rw [Real.div_rpow hy ht.le]; ring
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

private lemma shell_inner (hq : 1 ≤ q) (ht : 0 < t) (hL : 0 ≤ L)
    (hf : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M) (m : ℝ) (y : X) :
    mass (q-1) f 0 (2*L) m * |f y-m| ≤ t * mass q f 0 (2*L) m +
      (4*(2*L)^2*(t/t^q)) * |f y-m|^q := by
  have hi := integrableOn_entropy_power hf hb 0 (2*L) m (show 0 ≤ q by linarith)
  have hj := integrableOn_entropy_power hf hb 0 (2*L) m (sub_nonneg.mpr hq)
  have hc : IntegrableOn (fun _ => t/t^q * |f y-m|^q) (ball (0:X) (2*L)) :=
    integrableOn_const measure_ball_ne_top
  have h := integral_mono (hj.mul_const |f y-m|) ((hi.const_mul t).add hc)
    (fun x => split_shell_power hq ht (abs_nonneg _) (abs_nonneg _))
  simp only [Pi.add_apply, integral_add (hi.const_mul t) hc, integral_mul_const,
    integral_const_mul, setIntegral_const, smul_eq_mul, volume_ball _ (mul_nonneg zero_le_two hL)] at h
  simpa only [mass, mul_assoc] using h

private lemma shell_product (hq : 1 ≤ q) (ht : 0 < t) (hL : 0 ≤ L)
    (hf : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M)
    (hA : mass q f 0 (2*L) m ≤ A)
    (hD : mass q f 0 (2*t*L) m ≤ t^(q+2) * A) :
    mass (q-1) f 0 (2*L) m * (∫ y in ball (0:X) (2*t*L), |f y-m|) ≤
      32 * L^2 * t^3 * A := by
  have hi := integrableOn_entropy_power hf hb 0 (2*t*L) m (show 0 ≤ q by linarith)
  have hj : IntegrableOn (fun y => |f y-m|) (ball (0:X) (2*t*L)) := by
    simpa only [Real.rpow_one] using
      integrableOn_entropy_power hf hb 0 (2*t*L) m zero_le_one
  have hc : IntegrableOn (fun _ => t * mass q f 0 (2*L) m) (ball (0:X) (2*t*L)) :=
    integrableOn_const measure_ball_ne_top
  let Z := 4*(2*L)^2*(t/t^q)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have h := integral_mono (hj.const_mul (mass (q-1) f 0 (2*L) m)) (hc.add (hi.const_mul Z))
    (shell_inner hq ht hL hf hb m)
  simp only [Pi.add_apply, integral_add hc (hi.const_mul Z), integral_const_mul,
    setIntegral_const, smul_eq_mul, volume_ball _ (by positivity : 0 ≤ 2*t*L)] at h
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA
      (by positivity : 0 ≤ 4*(2*t*L)^2)) ht.le)
    (mul_le_mul_of_nonneg_left hD hZ)).trans_eq ?_)
  unfold Z
  rw [Real.rpow_add ht, Real.rpow_two]
  have hn : 0 < t ^ q := by positivity
  field_simp
  ring

private lemma shell_kernel (hβ : 0 < β) (hL : 0 < L) (ht : 4 ≤ t)
    (hf : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M) (m : ℝ) :
    (∫ y in ball (0:X) (2*t*L) \ ball 0 (t*L), |f y-m| * len (y-0) ^ (-(3+β))) ≤
      (∫ y in ball (0:X) (2*t*L), |f y-m|) * (t*L)^(-(3+β)) := by
  have ht' : 0 < t := by linarith
  let S := ball (0:X) (2*t*L) \ ball 0 (t*L)
  have hS : S ⊆ (ball (0:X) (4*L))ᶜ := fun _ hy hy' =>
    hy.2 (ball_subset_ball (mul_le_mul_of_nonneg_right ht hL.le) hy')
  have hi := (integrableOn_entropyTail hβ hL hf hb m 0).mono_set hS
  have hj : IntegrableOn (fun y => |f y-m|) (ball (0:X) (2*t*L)) := by
    simpa only [Real.rpow_one] using
      integrableOn_entropy_power hf hb 0 (2*t*L) m zero_le_one
  have hsub : S ⊆ ball (0:X) (2*t*L) := sdiff_subset
  have hj' := hj.mul_const ((t*L)^(-(3+β)))
  rw [← integral_mul_const]
  refine le_trans ?_ (setIntegral_mono_set hj'
    (ae_of_all _ (fun y => mul_nonneg (abs_nonneg _) (by positivity))) hsub.eventuallySubset)
  apply setIntegral_mono_on hi (IntegrableOn.mono_set hj' hsub)
    (measurableSet_ball.diff measurableSet_ball)
  intro y hy
  have hy' : t*L ≤ len (y-0) :=
    (not_lt.mp (mt mem_ball.mpr hy.2)).trans (by rw [dist_eq_norm]; exact norm_le_len _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hy' (by linarith)) (abs_nonneg _)


private lemma shell_cost (hβ : 0 < β) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (hf : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M)
    (hA : mass q f 0 (2*L) m ≤ A) (n : ℕ)
    (hD : mass q f 0 (2*dyadic (n+2)*L) m ≤ dyadic (n+2)^(q+2) * A) :
    L * mass (q-1) f 0 (2*L) m *
      (∫ y in ball (0:X) (2*dyadic (n+2)*L) \ ball 0 (dyadic (n+2)*L),
        |f y-m| * len (y-0) ^ (-(3+β))) ≤ 32 * A * ((2:ℝ)^(-β))^n := by
  let t := dyadic (n+2)
  have ht : 4 ≤ t := by unfold t; rw [dyadic_add_two]; linarith [dyadic_one n]
  have ht' : 0 < t := by linarith
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hA' : 0 ≤ A := (mass_nonneg _ _ _ _ _).trans hA
  refine (mul_le_mul_of_nonneg_left (shell_kernel hβ hL' ht hf hb m)
    (mul_nonneg hL'.le (mass_nonneg _ _ _ _ _))).trans ?_
  rw [← mul_assoc, mul_assoc L]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (shell_product hq ht' hL'.le hf hb hA hD) hL'.le) (by positivity)).trans ?_
  calc
    _ = 32 * A * (t*L)^(-β) := by
      have he : (t*L)^(3:ℕ) * (t*L)^(-(3+β)) = (t*L)^(-β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : 0 < t*L)]
        norm_num
      rw [← he]
      ring
    _ ≤ _ := by
      rw [Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
      have hd : (2:ℝ)^n ≤ t * L :=
        (dyadic_mono (Nat.le_add_right n 2)).trans (le_mul_of_one_le_right ht'.le hL)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hd (neg_nonpos.mpr hβ.le)) (by positivity)

private lemma shell_decomposition (hL : 0 < L)
    (U : ℕ → Set X) (hU : ∀ n, U n = ball (0:X) (dyadic (n+2)*L)) :
    (⋃ n : ℕ, U (n+1) \ U n) = (ball 0 (4*L))ᶜ ∧
    Pairwise (Function.onFun Disjoint (fun n : ℕ => U (n+1) \ U n)) := by
  classical
  have hmono : Monotone U := by
    intro i j hij
    rw [hU i, hU j]
    exact ball_subset_ball (mul_le_mul_of_nonneg_right
      (dyadic_mono (Nat.add_le_add_right hij 2)) hL.le)
  have hzero : U 0 = ball (0:X) (4*L) := by rw [hU 0]; norm_num [dyadic]
  have hdis (i j : ℕ) (h : i < j) : Disjoint (U (i+1) \ U i) (U (j+1) \ U j) :=
    disjoint_left.mpr fun _ hx hy => hy.2 (hmono (show i+1 ≤ j from h) hx.1)
  refine ⟨?_, fun i j h => ?_⟩
  · rw [← hzero]
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact fun hx₀ => hn.2 (hmono (Nat.zero_le n) hx₀)
    · intro hx
      have he : ∃ n : ℕ, x ∈ U n := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist x 0 / L) (by norm_num : (1:ℝ) < 2)
        refine ⟨n, ?_⟩
        rw [hU n,mem_ball]
        exact (div_lt_iff₀ hL).mp (hn.trans_le (dyadic_mono (Nat.le_add_right n 2)))
      have hmem := Nat.find_spec he
      generalize hh : Nat.find he = k at hmem
      cases k with
      | zero => exact (hx hmem).elim
      | succ n =>
        exact mem_iUnion.mpr ⟨n, hmem, Nat.find_min he (by omega : n < Nat.find he)⟩
  · rcases lt_or_gt_of_ne h with hij | hij
    · exact hdis i j hij
    · exact (hdis j i hij).symm

/-- A product estimate using only the local growth of the power at
doubling radii. The outer integral is the actual absolutely integrable
kernel tail. The constant does not depend on the scalar bound. -/
theorem shell_tail_bound (hβ : 0 < β) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (hf : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M)
    (hD : ∀ n : ℕ, mass q f 0 (2*dyadic n*L) m ≤ dyadic n^(q+2) * A) :
    L * mass (q-1) f 0 (2*L) m * entropyTail β f m 0 L ≤
      32 * A * (1 - (2:ℝ)^(-β))⁻¹ := by
  let U (n : ℕ) := ball (0:X) (dyadic (n+2)*L)
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨he,hd⟩ := shell_decomposition hL' U (fun _ => rfl)
  have hi := integrableOn_entropyTail hβ hL' hf hb m 0
  rw [← he] at hi
  have hm (n : ℕ) : MeasurableSet (U (n+1) \ U n) :=
    measurableSet_ball.diff measurableSet_ball
  have hg := hasSum_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-β))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hA : mass q f 0 (2*L) m ≤ A := by simpa [dyadic] using hD 0
  unfold entropyTail
  rw [← he]
  refine hasSum_le ?_ ((hasSum_integral_iUnion hm hd hi).mul_left _) (hg.mul_left _)
  intro n
  have heq : U (n+1) = ball (0:X) (2*dyadic (n+2)*L) := by
    unfold U
    rw [show n+1+2 = n+2+1 by omega, dyadic_succ]
  rw [heq]
  exact shell_cost hβ hL hq hf hb hA n (hD (n+2))


/-- Cost of controlling the doubled and quadrupled balls at the center
of the original ball. It suffices that `b*q ≤ 2`. -/
def fourMassCost (q : ℝ) := (4:ℝ)^(q+2) * dyadicCost q

def tailProductCost (β q : ℝ) := 32 * fourMassCost q * (1 - (2:ℝ)^(-β))⁻¹

lemma fourMassCost_pos (hq : 2 < q) : 0 < fourMassCost q :=
  mul_pos (by positivity) (dyadicCost_pos hq)

lemma tailProductCost_pos (hβ : 0 < β) (hq : 2 < q) : 0 < tailProductCost β q :=
  mul_pos (mul_pos (by norm_num) (fourMassCost_pos hq)) (inv_pos.mpr
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))))

variable {F : Scalar} {s r ξ b K : ℝ}

lemma weight_growth (ξ : ℝ) (hr : 0 < r) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hbq : b*q ≤ 2) (ht : 1 ≤ t) (hL : 0 < L) :
    weight r ξ b (t*L)^q ≤ t^(q+2) * weight r ξ b L^q := by
  have hw := weight_pos r ξ b hL
  have ht' := zero_lt_one.trans_le ht
  refine (Real.rpow_le_rpow (weight_pos _ _ _ (by positivity)).le
    (weight_dilate ξ hr hb ht hL) hq).trans ?_
  rw [Real.mul_rpow (by positivity) hw.le, ← Real.rpow_mul ht'.le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)

lemma dyadic_mass_expand (hq : 2 < q) (hr : 0 < r) (hb : 0 ≤ b) (hbq : b*q ≤ 2)
    (hM : 0 ≤ M) (hf : Measurable (F s)) (hfm : ∀ᵐ x ∂volume, |F s x| ≤ M)
    (hK : 0 ≤ K) (hk : ∀ n, entropyRatio q r ξ b F n s ≤ K) (i n : ℕ) :
    mass q (F s) 0 (dyadic n*dyadic i) (center q cutoff (F s) (dyadic i)) ≤
      dyadic n^(q+2) * (dyadicCost q * K * weight r ξ b (dyadic i)^q) := by
  have h := mass_dyadic hq hr hb hM hf hfm hK hk (Nat.le_add_left i n)
  rw [show dyadic (n+i) = dyadic n * dyadic i by simp only [dyadic,pow_add]] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (weight_growth ξ hr hb (by linarith : 0 ≤ q) hbq (dyadic_one n) (dyadic_pos i))
    (mul_nonneg (dyadicCost_pos hq).le hK)).trans_eq ?_)
  ring

lemma dyadic_four_mass (hq : 2 < q) (hr : 0 < r) (hb : 0 ≤ b) (hbq : b*q ≤ 2)
    (hM : 0 ≤ M) (hf : Measurable (F s)) (hfm : ∀ᵐ x ∂volume, |F s x| ≤ M)
    (hK : 0 ≤ K) (hk : ∀ n, entropyRatio q r ξ b F n s ≤ K) (i : ℕ) :
    mass q (F s) 0 (4*dyadic i) (center q cutoff (F s) (dyadic i)) ≤
      fourMassCost q * K * weight r ξ b (dyadic i)^q := by
  have h := dyadic_mass_expand hq hr hb hbq hM hf hfm hK hk i 2
  rw [show dyadic 2 = 4 by norm_num [dyadic]] at h
  simpa only [fourMassCost, mul_assoc] using h

/-- Uniform control of the full exterior error by the entropy supremum.
Neither the local reference nor the amplitude bound enters the cost. -/
theorem dyadic_tail_product (hβ : 0 < β) (hq : 2 < q) (hr : 0 < r)
    (hb : 0 ≤ b) (hbq : b*q ≤ 2) (hM : 0 ≤ M)
    (hf : Measurable (F s)) (hfm : ∀ᵐ x ∂volume, |F s x| ≤ M)
    (hK : 0 ≤ K) (hk : ∀ n, entropyRatio q r ξ b F n s ≤ K) (i : ℕ) :
    let L := dyadic i
    let z := center q cutoff (F s) L
    L * mass (q-1) (F s) 0 (2*L) z * entropyTail β (F s) z 0 L ≤
      tailProductCost β q * K * weight r ξ b L^q := by
  let L := dyadic i
  let W := weight r ξ b L
  let z := center q cutoff (F s) L
  have hw := weight_pos r ξ b (dyadic_pos i)
  have hD (n : ℕ) : mass q (F s) 0 (2*dyadic n*L) z ≤
      dyadic n^(q+2) * (fourMassCost q * K * W^q) := by
    have h := dyadic_mass_expand hq hr hb hbq hM hf hfm hK hk i (n+1)
    have hp := dyadic_pos n
    rw [dyadic_succ, Real.mul_rpow (by norm_num) hp.le] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4)
        (by linarith : 0 ≤ q+2)) (by positivity))
      (mul_nonneg (mul_nonneg (dyadicCost_pos hq).le hK)
        (Real.rpow_nonneg hw.le q))).trans_eq ?_)
    unfold W L fourMassCost
    ring
  refine (shell_tail_bound hβ (dyadic_one i) (by linarith : 1 ≤ q) hf hfm hD).trans_eq ?_
  unfold W L tailProductCost
  ring

end Iteration
end PartialSQG
