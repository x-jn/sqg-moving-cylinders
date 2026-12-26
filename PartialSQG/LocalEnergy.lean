/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Kernel
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PartialSQG

/-- A scale-invariant constant for the pointwise and integrated square-energy estimates.
The weight of the averaging density is bounded by M divided by the squared radius. -/
def localEnergyC (β q M : ℝ) : ℝ :=
  (2 : ℝ) ^ q * (M * 4 ^ (2 + β) + 2 * 2 ^ (2 + β)) * 2 ^ (β / 2)

theorem localEnergyC_pos {β q M : ℝ} (hM : 0 ≤ M) : 0 < localEnergyC β q M := by
  unfold localEnergyC
  positivity

private theorem balance_square_energy {β q A J D R M : ℝ} (hb : 0 < β) (hq : 2 < q)
    (hscale : q * (β / 2) = q - 2) (hA : 0 ≤ A) (hJ : 0 < J) (hD : 0 ≤ D)
    (hR : 0 < R) (hM : 0 ≤ M)
    (hbase : A^2 ≤ M * R ^ β * D)
    (hsmall : ∀ r : ℝ, 0 < r → r ≤ R →
      A ^ q * r^2 ≤ J + A ^ (q - 2) * (2 * r) ^ (2 + β) * D) :
    A ^ q ≤ (M + 2 * 2 ^ (2 + β)) * (2 * J) ^ (β / 2) * D := by
  rcases hA.eq_or_lt with hz | ha
  · rw [← hz, Real.zero_rpow (by linarith : q ≠ 0)]
    positivity
  have hpow (r : ℝ) (hr : 0 < r) :
      (A ^ q * r^2) ^ (β / 2) = A ^ (q - 2) * r ^ β := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le,
      hscale, ← Real.rpow_two r, ← Real.rpow_mul hr.le, show 2 * (β / 2) = β by ring]
  rcases le_total (A ^ q * R^2) (2 * J) with h | h
  · have h1 := Real.rpow_le_rpow (by positivity) h (half_pos hb).le
    rw [hpow R hR] at h1
    calc
      A ^ q = A ^ (q - 2) * A^2 := by
        rw [← Real.rpow_two, ← Real.rpow_add ha, sub_add_cancel]
      _ ≤ A ^ (q - 2) * (M * R ^ β * D) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = M * (A ^ (q - 2) * R ^ β) * D := by ring
      _ ≤ M * (2 * J) ^ (β / 2) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM) hD
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)) hD
  · let r := Real.sqrt (2 * J / A ^ q)
    have hq0 : 0 < A ^ q := by positivity
    have hr : 0 < r := Real.sqrt_pos_of_pos (by positivity)
    have he : A ^ q * r^2 = 2 * J := by
      rw [show r^2 = 2 * J / A ^ q from Real.sq_sqrt (by positivity)]
      exact mul_div_cancel₀ _ hq0.ne'
    have hrR : r ≤ R := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hR.le, (div_le_iff₀ hq0).mpr (by rw [mul_comm (R^2)]; exact h)⟩
    have hs := hsmall r hr hrR
    have h2 : A ^ q * r^2 ≤ 2 * (A ^ (q - 2) * (2 * r) ^ (2 + β) * D) := by
      linarith only [hs, he]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    calc
      A ^ q * r^2 ≤ _ := h2
      _ = 2 * 2 ^ (2 + β) * (2 * J) ^ (β / 2) * D * r^2 := by
        rw [← he, hpow r hr, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
          Real.rpow_add hr, Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (by positivity)) hD)
        (sq_nonneg _)

/-- Inside a square, every smaller neighborhood contains a half-radius square. -/
theorem localEnergy_subball {c x : ℝ × ℝ} {R r : ℝ}
    (hx : x ∈ ball c R) (hr : 0 < r) (hrR : r ≤ R) :
    ∃ z : ℝ × ℝ, ball z (r/2) ⊆ ball c R ∧ ball z (r/2) ⊆ ball x r := by
  have hR := hr.trans_le hrR
  let t := r / (2 * R)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
    (by linarith))
  have htr : t * R = r / 2 := by
    unfold t
    field_simp
  let z := x + t • (c - x)
  have hxc := (mem_ball.mp hx).le
  have hxz : dist z x ≤ r / 2 := by
    rw [dist_eq_norm, show z - x = t • (c - x) by unfold z; module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht, ← dist_eq_norm, dist_comm c x, ← htr]
    exact mul_le_mul_of_nonneg_left hxc ht
  have hcz : dist z c ≤ R - r / 2 := by
    rw [dist_eq_norm, show z - c = (1 - t) • (x - c) by unfold z; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', ← dist_eq_norm]
    calc
      _ ≤ (1 - t) * R := mul_le_mul_of_nonneg_left hxc ht'
      _ = _ := by rw [sub_mul, one_mul, htr]
  refine ⟨z, ?_, ?_⟩
  · exact fun y hy => mem_ball.mpr ((dist_triangle y z c).trans_lt (by
      linarith only [mem_ball.mp hy, hcz]))
  · exact fun y hy => mem_ball.mpr ((dist_triangle y z x).trans_lt (by
      linarith only [mem_ball.mp hy, hxz]))

private theorem localEnergy_vol (x : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x (r / 2)) = r^2 := by
  rw [volume_real_ball_X x (half_pos hr).le]
  ring

private theorem square_energy_base {β R M : ℝ} {c x : ℝ × ℝ}
    {f ω g : ℝ × ℝ → ℝ} (hR : 0 < R) (hx : x ∈ ball c R)
    (hw : IntegrableOn ω (ball c R)) (hwf : IntegrableOn (fun y => ω y * f y) (ball c R))
    (hw1 : (∫ y in ball c R, ω y) = 1) (hw0 : (∫ y in ball c R, ω y * f y) = 0)
    (hwb : ∀ᵐ y ∂volume.restrict (ball c R), 0 ≤ ω y ∧ ω y ≤ M / R^2)
    (hg : IntegrableOn g (ball c R))
    (hdom : ∀ y r, dist y x ≤ r → (f x - f y)^2 ≤ (2*r)^(2+β) * g y) :
    (|f x| / 2)^2 ≤ M * 4 ^ (2 + β) * R ^ β * ∫ y in ball c R, g y := by
  let B := ball c R
  let C := M / R^2 * (2 * (2*R))^(2+β)
  have hle : ∀ᵐ y ∂volume.restrict B,
      (f x)^2 * ω y - 2 * f x * (ω y * f y) ≤ C * g y := by
    filter_upwards [hwb, ae_restrict_mem (measurableSet_ball (x := c) (ε := R))] with y hy hyB
    have hdist : dist y x ≤ 2 * R := by
      linarith only [dist_triangle y c x, mem_ball.mp hyB, mem_ball.mp hx, dist_comm c x]
    calc
      _ ≤ ω y * (f x - f y)^2 := by
        nlinarith only [mul_nonneg hy.1 (sq_nonneg (f y))]
      _ ≤ M / R^2 * (f x - f y)^2 := mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)
      _ ≤ M / R^2 * ((2 * (2*R))^(2+β) * g y) :=
        mul_le_mul_of_nonneg_left (hdom y _ hdist) (hy.1.trans hy.2)
      _ = _ := by unfold C; ring
  have hsum := integral_mono_ae
    ((hw.integrable.const_mul ((f x)^2)).sub (hwf.integrable.const_mul (2 * f x)))
    (hg.integrable.const_mul C) hle
  simp only [Pi.sub_apply] at hsum
  rw [integral_sub (hw.integrable.const_mul _) (hwf.integrable.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hw1, hw0, mul_one, mul_zero,
    sub_zero] at hsum
  have hc : C = M * 4 ^ (2 + β) * R ^ β := by
    unfold C
    rw [show 2 * (2*R) = 4 * R by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le,
      Real.rpow_add hR, Real.rpow_two]
    field_simp
  rw [hc] at hsum
  exact le_trans (by rw [div_pow, sq_abs]; nlinarith only [sq_nonneg (f x)]) hsum

private theorem half_power_split {x y q β r d : ℝ} (hq : 2 < q) (hr : 0 < r) (hd : 0 ≤ d)
    (h : (x - y)^2 ≤ (2*r) ^ (2 + β) * d) :
    (|x| / 2) ^ q ≤ |y| ^ q + (|x| / 2) ^ (q - 2) * (2*r) ^ (2 + β) * d := by
  have hq0 : 0 < q := by linarith
  rcases le_or_gt (|x|/2) |y| with hle | hgt
  · exact (Real.rpow_le_rpow (by positivity) hle hq0.le).trans
      (le_add_of_nonneg_right (by positivity))
  have hp := (abs_nonneg y).trans_lt hgt
  have hdiff : |x| / 2 ≤ |x - y| := by
    linarith only [hgt, abs_sub_abs_le_abs_sub x y]
  have hs : (|x|/2)^2 ≤ (x-y)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hp.le hdiff 2
  calc
    (|x|/2)^q = (|x|/2)^(q-2) * (|x|/2)^2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hp, sub_add_cancel]
    _ ≤ (|x|/2)^(q-2) * ((2*r)^(2+β) * d) :=
      mul_le_mul_of_nonneg_left (hs.trans h) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact le_add_of_nonneg_left (by positivity)

private theorem square_energy_small {β R q r : ℝ} {c x : ℝ × ℝ}
    {f g : ℝ × ℝ → ℝ} (hq : 2 < q) (hx : x ∈ ball c R) (hr : 0 < r) (hrR : r ≤ R)
    (hf : IntegrableOn (fun y => |f y| ^ q) (ball c R)) (hg : IntegrableOn g (ball c R))
    (hg0 : ∀ y, 0 ≤ g y)
    (hdom : ∀ y r, dist y x ≤ r → (f x - f y)^2 ≤ (2*r)^(2+β) * g y) :
    (|f x| / 2) ^ q * r^2 ≤ (∫ y in ball c R, |f y| ^ q) +
      (|f x| / 2) ^ (q - 2) * (2*r) ^ (2+β) * ∫ y in ball c R, g y := by
  obtain ⟨z, hU, hV⟩ := localEnergy_subball hx hr hrR
  let U := ball z (r/2)
  let p := fun y => |f y| ^ q
  let A := (|f x| / 2) ^ q
  let C := (|f x| / 2) ^ (q - 2) * (2*r) ^ (2+β)
  have hc : 0 ≤ C := by unfold C; positivity
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => A) U :=
    integrableOn_const isBounded_ball.measure_lt_top.ne
  have h2 : IntegrableOn (fun y => p y + C * g y) U :=
    (hf.mono_set hU).integrable.add ((hg.mono_set hU).integrable.const_mul C)
  have hle : (∫ _ in U, A) ≤ ∫ y in U, p y + C * g y := by
    exact setIntegral_mono_on h1 h2 measurableSet_ball (fun y hy =>
      half_power_split hq hr (hg0 y) (hdom y _ (mem_ball.mp (hV hy)).le))
  have hup : (∫ y in U, p y) ≤ ∫ y in ball c R, p y :=
    setIntegral_mono_set hf (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) q)
      (Eventually.of_forall fun _ h => hU h)
  have hug : (∫ y in U, g y) ≤ ∫ y in ball c R, g y :=
    setIntegral_mono_set hg (Eventually.of_forall hg0) (Eventually.of_forall fun _ h => hU h)
  rw [setIntegral_const, show volume.real U = r^2 from localEnergy_vol z hr,
    smul_eq_mul, mul_comm (r^2), integral_add (hf.mono_set hU).integrable
      ((hg.mono_set hU).integrable.const_mul C), integral_const_mul] at hle
  exact hle.trans (add_le_add hup (mul_le_mul_of_nonneg_left hug hc))


/-- The physical square-difference density in the two-point variables. -/
def squareJump (β : ℝ) (f : X → ℝ) (x y : X) : ℝ :=
  (f y - f x)^2 * len (y-x) ^ (-(2+β))

theorem squareJump_nonneg (β : ℝ) (f : X → ℝ) (x y : X) :
    0 ≤ squareJump β f x y :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (len_nonneg _) _)

theorem measurable_squareJump {f : X → ℝ} (β : ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (squareJump β f)) :=
  (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).pow_const (2 : ℕ)).mul
    ((measurable_len.comp (measurable_snd.sub measurable_fst)).pow_const (-(2 + β)))

theorem squareJump_dominates {β r : ℝ} (hb : 0 < β) (f : X → ℝ) {x y : X}
    (h : dist y x ≤ r) :
    (f x - f y)^2 ≤ (2*r) ^ (2+β) * squareJump β f x y := by
  rcases eq_or_ne y x with rfl | hne
  · simp [squareJump]
  have hp : 0 < len (y-x) := len_pos (sub_ne_zero.mpr hne)
  have hd : len (y-x) ≤ 2*r := by
    rw [dist_eq_norm] at h
    exact (len_le_two_mul_norm _).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  calc
    _ = len (y-x) ^ (2+β) * squareJump β f x y := by
      unfold squareJump
      rw [Real.rpow_neg hp.le, ← mul_assoc, mul_right_comm, mul_inv_cancel₀
        (Real.rpow_pos_of_pos hp (2+β)).ne', one_mul, sub_sq_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hd (by positivity))
      (squareJump_nonneg _ _ _ _)

variable {β q M R : ℝ} {c x : X} {f ω : X → ℝ}


/-- Critical pointwise estimate on a square. The mass is the raw integral of
the q-th power. Only finiteness of the energy slice at x is required. -/
theorem local_sobolev_pointwise (hb : 0 < β) (hq : 2 < q) (hscale : q * (β / 2) = q - 2)
    (hM : 0 ≤ M) (hR : 0 < R) (hx : x ∈ ball c R)
    (hw : IntegrableOn ω (ball c R)) (hwf : IntegrableOn (fun y => ω y * f y) (ball c R))
    (hw1 : (∫ y in ball c R, ω y) = 1) (hw0 : (∫ y in ball c R, ω y * f y) = 0)
    (hwb : ∀ᵐ y ∂volume.restrict (ball c R), 0 ≤ ω y ∧ ω y ≤ M / R^2)
    (hf : IntegrableOn (fun y => |f y| ^ q) (ball c R))
    (hJ : 0 < ∫ y in ball c R, |f y| ^ q)
    (hg : IntegrableOn (squareJump β f x) (ball c R)) :
    |f x| ^ q ≤ localEnergyC β q M * (∫ y in ball c R, |f y| ^ q) ^ (β / 2) *
      ∫ y in ball c R, squareJump β f x y := by
  have hd : ∀ y r, dist y x ≤ r → (f x - f y)^2 ≤ (2*r)^(2+β) * squareJump β f x y :=
    fun _ _ h => squareJump_dominates hb _ h
  have h1 := square_energy_base hR hx hw hwf hw1 hw0 hwb hg hd
  have hl := balance_square_energy hb hq hscale (by positivity : 0 ≤ |f x| / 2) hJ
    (integral_nonneg (squareJump_nonneg β f x)) hR (by positivity : 0 ≤ M * 4 ^ (2+β))
    h1 (fun r hr hrR => square_energy_small hq hx hr hrR hf hg (squareJump_nonneg β f x) hd)
  calc
    |f x| ^ q = 2 ^ q * (|f x| / 2) ^ q := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), mul_div_cancel₀ _
        (by norm_num : (2:ℝ) ≠ 0)]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) q)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hJ.le]
      unfold localEnergyC
      ring


/-- The sharp-exponent, scale-independent fractional Sobolev bound on a
product-metric ball, for any centered field and bounded averaging density. -/
theorem local_sobolev_centered (hb : 0 < β) (hq : 2 < q) (hscale : q * (β / 2) = q - 2)
    (hM : 0 ≤ M) (hR : 0 < R)
    (hw : IntegrableOn ω (ball c R)) (hwf : IntegrableOn (fun y => ω y * f y) (ball c R))
    (hw1 : (∫ y in ball c R, ω y) = 1) (hw0 : (∫ y in ball c R, ω y * f y) = 0)
    (hwb : ∀ᵐ y ∂volume.restrict (ball c R), 0 ≤ ω y ∧ ω y ≤ M / R^2)
    (hf : IntegrableOn (fun y => |f y| ^ q) (ball c R))
    (hg : Integrable (Function.uncurry (squareJump β f))
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R)))) :
    (∫ y in ball c R, |f y| ^ q) ^ (2/q) ≤
      localEnergyC β q M * ∫ x in ball c R, ∫ y in ball c R, squareJump β f x y := by
  let J := ∫ y in ball c R, |f y| ^ q
  have hJ : 0 ≤ J := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg (f y)) q
  have hq0 : 0 < q := by linarith
  let K := localEnergyC β q M
  let G := fun x => ∫ y in ball c R, squareJump β f x y
  change J ^ (2/q) ≤ K * ∫ x in ball c R, G x
  rcases hJ.eq_or_lt with he | hpos
  · rw [← he, Real.zero_rpow (by positivity : (2:ℝ) / q ≠ 0)]
    exact mul_nonneg (localEnergyC_pos hM).le
      (integral_nonneg fun x => integral_nonneg (squareJump_nonneg β f x))
  have hgi : IntegrableOn G (ball c R) := hg.integral_prod_left
  have hpoint : ∀ᵐ x ∂volume.restrict (ball c R), |f x| ^ q ≤ K * J ^ (β/2) * G x := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := c) (ε := R)),
      hg.prod_right_ae] with x hx hix
    exact local_sobolev_pointwise hb hq hscale hM hR hx hw hwf hw1 hw0 hwb hf hpos hix
  have hint := integral_mono_ae hf.integrable (hgi.integrable.const_mul (K * J ^ (β/2))) hpoint
  rw [integral_const_mul] at hint
  have heq : 2 / q + β / 2 = 1 := by
    apply mul_left_cancel₀ hq0.ne'
    rw [mul_add, mul_div_cancel₀ _ hq0.ne', hscale, mul_one]
    ring
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos (β/2))).mp
  rw [← Real.rpow_add hpos, heq, Real.rpow_one, mul_right_comm K]
  exact hint


/-- The weighted-average version of the local Sobolev bound (S). -/
theorem local_sobolev {m : ℝ} (hb : 0 < β) (hu : β < 1)
    (hq : q = 4 / (2 - β)) (hM : 0 ≤ M) (hR : 0 < R)
    (hw : IntegrableOn ω (ball c R)) (hwf : IntegrableOn (fun y => ω y * f y) (ball c R))
    (hw1 : (∫ y in ball c R, ω y) = 1) (hm : (∫ y in ball c R, ω y * f y) = m)
    (hwb : ∀ᵐ y ∂volume.restrict (ball c R), 0 ≤ ω y ∧ ω y ≤ M / R^2)
    (hf : IntegrableOn (fun y => |f y - m| ^ q) (ball c R))
    (hg : Integrable (Function.uncurry (squareJump β f))
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R)))) :
    (∫ y in ball c R, |f y - m| ^ q) ^ (2/q) ≤
      localEnergyC β q M * ∫ x in ball c R, ∫ y in ball c R, squareJump β f x y := by
  have h2 : 0 < 2 - β := by linarith
  have hq2 : 2 < q := by rw [hq, lt_div_iff₀ h2]; linarith
  have heq : q * (β/2) = q - 2 := by rw [hq]; field_simp; ring
  let v := fun y => f y - m
  have hfun : (fun y => ω y * v y) = fun y => ω y * f y - ω y * m :=
    funext fun _ => mul_sub _ _ _
  have he : squareJump β v = squareJump β f := by
    funext x y
    simp only [squareJump, v, sub_sub_sub_cancel_right]
  have hmi : IntegrableOn (fun y => ω y * v y) (ball c R) := by
    rw [hfun]
    exact hwf.integrable.sub (hw.integrable.mul_const m)
  have hm0 : (∫ y in ball c R, ω y * v y) = 0 := by
    rw [show (∫ y in ball c R, ω y * v y) =
          ∫ y in ball c R, ω y * f y - ω y * m from integral_congr_ae
            (Eventually.of_forall fun y => congrFun hfun y),
      integral_sub hwf.integrable (hw.integrable.mul_const m), integral_mul_const,
      hm, hw1, one_mul, sub_self]
  have hgv : Integrable (Function.uncurry (squareJump β v))
      ((volume.restrict (ball c R)).prod (volume.restrict (ball c R))) := by rwa [he]
  rw [← he]
  exact local_sobolev_centered hb hq2 heq hM hR hw hmi hw1 hm0 hwb hf hgv


/-- The two-point energy is the displacement density before restriction. -/
theorem lintegral_squareJump (β : ℝ) (θ : Scalar) (t : ℝ) (x : X) :
    (∫⁻ y : X, ENNReal.ofReal (squareJump β (θ t) x y)) = density β θ (t,x) := by
  rw [← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (squareJump β (θ t) x y)) x]
  simp only [squareJump, add_sub_cancel_left, density]

/-- Finite integrated density implies actual integrability over the product,
and dominates its nonnegative real integral. -/
theorem squareJump_le_density {θ : Scalar} {t : ℝ} {B : Set X} (hf : Measurable (θ t))
    (hd : (∫⁻ x in B, density β θ (t,x)) < ⊤) :
    Integrable (Function.uncurry (squareJump β (θ t)))
      ((volume.restrict B).prod (volume.restrict B)) ∧
    (∫ x in B, ∫ y in B, squareJump β (θ t) x y) ≤
      (∫⁻ x in B, density β θ (t,x)).toReal := by
  let G := Function.uncurry (squareJump β (θ t))
  let μ := (volume : Measure X).restrict B
  have hm : Measurable G := measurable_squareJump β hf
  have hn : 0 ≤ᵐ[μ.prod μ] G := Eventually.of_forall fun z => squareJump_nonneg _ _ z.1 z.2
  have hle : (∫⁻ z, ENNReal.ofReal (G z) ∂μ.prod μ) ≤ ∫⁻ x in B, density β θ (t,x) := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    apply lintegral_mono
    intro x
    exact (setLIntegral_le_lintegral B _).trans_eq (lintegral_squareJump β θ t x)
  have hi : Integrable G (μ.prod μ) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp (hle.trans_lt hd).ne
  refine ⟨hi, ?_⟩
  have he : (∫ z, G z ∂μ.prod μ) = ∫ x in B, ∫ y in B, squareJump β (θ t) x y :=
    integral_prod _ hi
  rw [← he, integral_eq_lintegral_of_nonneg_ae hn hi.1]
  exact ENNReal.toReal_mono hd.ne hle

/-- The Sobolev estimate in terms of the exact density of the public specification.
Finiteness of that density integral and the slice bound suffice to justify all
Bochner integrals on the left. -/
theorem local_sobolev_density {θ : Scalar} {t m N : ℝ}
    (hb : 0 < β) (hu : β < 1) (hq : q = 4 / (2 - β)) (hM : 0 ≤ M) (hR : 0 < R)
    (hf : Measurable (θ t)) (hN : ∀ᵐ y ∂volume.restrict (ball c R), |θ t y| ≤ N)
    (hw : IntegrableOn ω (ball c R)) (hw1 : (∫ y in ball c R, ω y) = 1)
    (hm : (∫ y in ball c R, ω y * θ t y) = m)
    (hwb : ∀ᵐ y ∂volume.restrict (ball c R), 0 ≤ ω y ∧ ω y ≤ M / R^2)
    (hd : (∫⁻ x in ball c R, density β θ (t,x)) < ⊤) :
    (∫ y in ball c R, |θ t y - m| ^ q) ^ (2/q) ≤
      localEnergyC β q M * (∫⁻ x in ball c R, density β θ (t,x)).toReal := by
  have hwf := hw.integrable.mul_bdd hf.aestronglyMeasurable
    (show ∀ᵐ y ∂volume.restrict (ball c R), ‖θ t y‖ ≤ N by
      simpa only [Real.norm_eq_abs] using hN)
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact div_nonneg (by norm_num) (by linarith)
  have hfi : IntegrableOn (fun y => |θ t y - m| ^ q) (ball c R) := by
    apply IntegrableOn.of_bound isBounded_ball.measure_lt_top
      (((continuous_abs.measurable.comp (hf.sub_const m)).pow_const q).aestronglyMeasurable) ((N + |m|) ^ q)
    filter_upwards [hN] with y hy
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add hy le_rfl)) hq0
  obtain ⟨hi, hle⟩ := squareJump_le_density hf hd
  exact (local_sobolev hb hu hq hM hR hw hwf hw1 hm hwb hfi hi).trans
    (mul_le_mul_of_nonneg_left hle (localEnergyC_pos hM).le)


/-- Joint measurability of the physical square-difference density. -/
theorem measurable_local_density {θ : Scalar} (β : ℝ) (hf : Measurable (Function.uncurry θ)) :
    Measurable (density β θ) := by
  let F := fun z : Z × X =>
    ENNReal.ofReal ((θ z.1.1 (z.1.2 + z.2) - θ z.1.1 z.1.2)^2 * len z.2 ^ (-(2+β)))
  have hm : Measurable F := by
    have hl : Measurable (fun z : Z × X => (z.1.1, z.1.2 + z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_snd)
    exact ((((hf.comp hl).sub (hf.comp measurable_fst)).pow_const (2 : ℕ)).mul
      ((measurable_len.comp measurable_snd).pow_const (-(2+β)))).ennreal_ofReal
  exact hm.lintegral_prod_right'

/-- One common full-measure set of times works for every center and radius.
This is important when the spatial centers are chosen after the time slice. -/
theorem finite_energy_slices {I : Set ℝ} {θ : Scalar} {b : ℝ → X} {s t : ℝ}
    (hf : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b) (hst : s < t)
    (hI : Icc s t ⊆ I) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ᵐ τ ∂volume.restrict (Icc s t),
      (∀ᵐ y : X, |θ τ y| ≤ N) ∧
      ∀ (c : X) (R : ℝ), (∫⁻ x in ball c R, density β θ (τ,x)) < ⊤ := by
  obtain ⟨N,hN,hn,hd⟩ := hs s t hst hI
  have hm := measurable_local_density β hf
  have haux (n : ℕ) : ∀ᵐ τ ∂volume.restrict (Icc s t),
      (∫⁻ x in ball (0 : X) ((n:ℝ)+1), density β θ (τ,x)) < ⊤ := by
    have h := hd ((n:ℝ)+1) (by positivity)
    rw [Measure.volume_eq_prod ℝ X, setLIntegral_prod _ hm.aemeasurable] at h
    exact ae_lt_top hm.lintegral_prod_right' h.ne
  refine ⟨N,hN,?_⟩
  filter_upwards [hn, ae_all_iff.mpr haux] with τ hτ hτ'
  refine ⟨hτ.2, fun c R => ?_⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt (dist c (0:X) + R)
  refine lt_of_le_of_lt (lintegral_mono_set ?_) (hτ' n)
  intro x hx
  exact mem_ball.mpr ((dist_triangle x c 0).trans_lt (by linarith only [mem_ball.mp hx, hn']))

/-- The weighted local Sobolev inequality on every bounded square, almost every
time on a compact time interval of a suitable lift. -/
theorem local_sobolev_suitable {I : Set ℝ} {θ : Scalar} {u : Vector} {s t α : ℝ}
    (hb : 0 < β) (hu : β < 1) (hq : q = 4 / (2 - β))
    (hf : suitableLift I β α θ u) (hst : s < t) (hI : Icc s t ⊆ I) :
    ∀ᵐ τ ∂volume.restrict (Icc s t), ∀ (c : X) (R M m : ℝ) (ω : X → ℝ),
      0 ≤ M → 0 < R → IntegrableOn ω (ball c R) → (∫ y in ball c R, ω y) = 1 →
      (∫ y in ball c R, ω y * θ τ y) = m →
      (∀ᵐ y ∂volume.restrict (ball c R), 0 ≤ ω y ∧ ω y ≤ M / R^2) →
      (∫ y in ball c R, |θ τ y - m| ^ q) ^ (2/q) ≤
        localEnergyC β q M * (∫⁻ x in ball c R, density β θ (τ,x)).toReal := by
  obtain ⟨b, _, hslab, _⟩ := hf.2.2.1
  obtain ⟨N, _, hN⟩ := finite_energy_slices hf.1 hslab hst hI
  filter_upwards [hN] with τ hτ
  intro c R M m ω hM hR hw hw1 hm hwb
  have hmτ : Measurable (θ τ) := hf.1.comp measurable_prodMk_left
  exact local_sobolev_density hb hu hq hM hR hmτ (ae_restrict_of_ae hτ.1)
    hw hw1 hm hwb (hτ.2 c R)

end PartialSQG
