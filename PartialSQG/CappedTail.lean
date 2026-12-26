/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Capped
public import PartialSQG.Mollify
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sublinear growth and the inverse-cubic planar tail

The geometric ratio is 2 raised to the power σ − 1. It does not involve
the order of dissipation. The tail estimates allow unbounded functions
and require integrability on the stated balls.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Metric Set Filter

variable {σ A q R : ℝ} {g : X → ℝ}

def cappedTailC (σ : ℝ) : ℝ := (2:ℝ)^(2+σ) * (1 - (2:ℝ)^(σ-1))⁻¹

theorem cappedTailC_pos (hσ : σ < 1) : 0 < cappedTailC σ := by
  have h := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hσ))
  unfold cappedTailC
  positivity

private def shell (n : ℕ) : Set X :=
  (fun y => max 1 ‖y‖) ⁻¹' Ico ((2:ℝ)^n) ((2:ℝ)^(n+1))

private theorem shell_meas (n : ℕ) : MeasurableSet (shell n) :=
  measurableSet_Ico.preimage (measurable_const.max measurable_norm)

private theorem shell_cover : (⋃ n : ℕ, shell n) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near (le_max_left 1 ‖y‖) (by norm_num : (1:ℝ) < 2)
  exact mem_iUnion.mpr ⟨n, h₁, h₂⟩

private theorem shell_disjoint : Pairwise (fun n m => Disjoint (shell n) (shell m)) := by
  have h : ∀ {n m : ℕ}, n < m → Disjoint (shell n) (shell m) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_iff.mpr hnm)
    exact hy.2.not_ge (he.trans hy'.1)
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h'|h'
  · exact h h'
  · exact (h h').symm

private theorem shell_scale (n : ℕ) :
    A * ((2:ℝ)^(n+1))^(2+σ) * ((2:ℝ)^n)^(-3:ℝ) =
      A * (2:ℝ)^(2+σ) * ((2:ℝ)^(σ-1))^n := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Nat.cast_add, Nat.cast_one,
      mul_assoc A, mul_assoc A, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

private theorem shell_estimate
    (hi : ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun y => |g y|) (ball 0 R))
    (hA : ∀ R : ℝ, 1 ≤ R → (∫ y in ball 0 R, |g y|) ≤ A * R^(2+σ))
    (n : ℕ) :
    IntegrableOn (fun y => |g y| * (max 1 ‖y‖)^(-3:ℝ)) (shell n) ∧
    (∫ y in shell n, |g y| * (max 1 ‖y‖)^(-3:ℝ)) ≤
      A * (2:ℝ)^(2+σ) * ((2:ℝ)^(σ-1))^n := by
  have hR := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n+1)
  have hsub : shell n ⊆ ball (0:X) ((2:ℝ)^(n+1)) := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hy.2)
  have hb := (hi _ hR).mono_set hsub
  have hweight (y : X) (hy : y ∈ shell n) :
      (max 1 ‖y‖)^(-3:ℝ) ≤ ((2:ℝ)^n)^(-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hy.1 (by norm_num)
  have h1 : IntegrableOn (fun y => |g y| * (max 1 ‖y‖)^(-3:ℝ)) (shell n) := by
    apply hb.integrable.mul_bdd (c := ((2:ℝ)^n)^(-3:ℝ))
    · exact ((measurable_const.max measurable_norm).pow_const _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (shell_meas n)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hweight y hy
  refine ⟨h1, ?_⟩
  have hi' : IntegrableOn (fun y => |g y| * ((2:ℝ)^n)^(-3:ℝ)) (shell n) :=
    hb.integrable.mul_const _
  refine (setIntegral_mono_on h1 hi' (shell_meas n)
    (fun y hy => mul_le_mul_of_nonneg_left (hweight y hy) (abs_nonneg _))).trans ?_
  rw [integral_mul_const, ← shell_scale]
  exact mul_le_mul_of_nonneg_right ((setIntegral_mono_set (hi _ hR)
    (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallySubset).trans (hA _ hR)) (by positivity)

/-- The sublinear bound at every large radius controls the entire tail. -/
theorem capped_tail_of_L1 (hσ : σ < 1)
    (hi : ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun y => |g y|) (ball 0 R))
    (hA : ∀ R : ℝ, 1 ≤ R → (∫ y in ball 0 R, |g y|) ≤ A * R^(2+σ)) :
    Integrable (fun y => |g y| * (max 1 ‖y‖)^(-3:ℝ)) ∧
    (∫ y, |g y| * (max 1 ‖y‖)^(-3:ℝ)) ≤ A * cappedTailC σ := by
  have h := shell_estimate hi hA
  have hgeom := (hasSum_geometric_of_lt_one
    (by positivity : 0 ≤ (2:ℝ)^(σ-1))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hσ))).mul_left
      (A * (2:ℝ)^(2+σ))
  have hnorm (y : X) : ‖|g y| * (max 1 ‖y‖)^(-3:ℝ)‖ = |g y| * (max 1 ‖y‖)^(-3:ℝ) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (by positivity))
  have hi' : IntegrableOn (fun y => |g y| * (max 1 ‖y‖)^(-3:ℝ)) (⋃ n, shell n) := by
    refine integrableOn_iUnion_of_summable_integral_norm (fun n => (h n).1) ?_
    simp_rw [hnorm]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => by positivity))
      (fun n => (h n).2) hgeom.summable
  have hh := hasSum_integral_iUnion shell_meas shell_disjoint hi'
  rw [shell_cover, integrableOn_univ] at hi'
  rw [shell_cover, setIntegral_univ] at hh
  refine ⟨hi', ?_⟩
  rw [cappedTailC, ← mul_assoc]
  exact hasSum_le (fun n => (h n).2) hh hgeom

private theorem power_to_linear (hq : 1 ≤ q) (hR : 0 < R) (t : ℝ) :
    |t| ≤ R^σ + R^(σ-q*σ) * |t|^q := by
  have hpos : 0 < R^σ := by positivity
  rcases le_total |t| (R^σ) with ht | ht
  · exact ht.trans (le_add_of_nonneg_right (by positivity))
  have hu : 1 ≤ |t|/R^σ := (one_le_div hpos).mpr ht
  calc
    _ = R^σ * (|t|/R^σ) := by field_simp
    _ ≤ R^σ * (|t|/R^σ)^q :=
      mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hu hq) hpos.le
    _ = R^(σ-q*σ) * |t|^q := by
      rw [Real.div_rpow (abs_nonneg _) hpos.le, ← Real.rpow_mul hR.le,
        Real.rpow_sub hR, mul_comm q σ]
      ring
    _ ≤ _ := le_add_of_nonneg_left hpos.le

/-- Conversion to an integral of the first power at the same growth
exponent. The area of a product-metric ball is 4R². -/
theorem capped_ball_L1 (hq : 1 ≤ q) (hR : 0 < R) (hg : Measurable g)
    (hi : IntegrableOn (fun y => |g y|^q) (ball 0 R))
    (hA : (∫ y in ball 0 R, |g y|^q) ≤ A * R^(2+q*σ)) :
    IntegrableOn (fun y => |g y|) (ball 0 R) ∧
    (∫ y in ball 0 R, |g y|) ≤ (4+A) * R^(2+σ) := by
  have ht : IntegrableOn (fun _ : X => R^σ) (ball 0 R) :=
    integrableOn_const measure_ball_ne_top
  have hu := hi.integrable.const_mul (R^(σ-q*σ))
  have hb : Integrable (fun y => R^σ + R^(σ-q*σ) * |g y|^q) (volume.restrict (ball 0 R)) :=
    ht.integrable.add hu
  have hv : IntegrableOn (fun y => |g y|) (ball 0 R) := by
    apply hb.mono' (continuous_abs.measurable.comp hg).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_abs] using power_to_linear (σ := σ) hq hR (g y)
  refine ⟨hv, (integral_mono hv.integrable hb (fun y => power_to_linear hq hR (g y))).trans ?_⟩
  rw [integral_add ht.integrable hu, setIntegral_const, volume_real_ball_X _ hR.le,
      smul_eq_mul, integral_const_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity))).trans_eq
  have hd : R^(σ-q*σ) * R^(2+q*σ) = R^(2+σ) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have he : R^(2+σ) = R^2 * R^σ := by rw [Real.rpow_add hR, Real.rpow_two]
  rw [mul_left_comm (R^_) A, hd, he]
  ring

theorem capped_tail_of_rpow (hσ : σ < 1) (hq : 1 ≤ q) (hg : Measurable g)
    (hi : ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun y => |g y|^q) (ball 0 R))
    (hA : ∀ R : ℝ, 1 ≤ R → (∫ y in ball 0 R, |g y|^q) ≤ A * R^(2+q*σ)) :
    Integrable (fun y => |g y| * (max 1 ‖y‖)^(-3:ℝ)) ∧
    (∫ y, |g y| * (max 1 ‖y‖)^(-3:ℝ)) ≤ (4+A) * cappedTailC σ := by
  have h (R : ℝ) (hR : 1 ≤ R) :=
    capped_ball_L1 hq (zero_lt_one.trans_le hR) hg (hi _ hR) (hA _ hR)
  exact capped_tail_of_L1 hσ (fun R hR => (h R hR).1) (fun R hR => (h R hR).2)

variable {M ε β ℓ : ℝ} {x h : X}

/-- The input bound is almost everywhere and may depend on the
normalization. Neither that bound nor ε occurs in the tail constant. -/
theorem capped_tail_mollify (hσ : σ < 1) (hq : 1 ≤ q) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hg : Measurable g) (hb : ∀ᵐ y ∂volume, |g y| ≤ M)
    (hA : ∀ R : ℝ, 1 ≤ R → (∫ y in ball 0 R, |g y|^q) ≤ A * R^(2+q*σ)) :
    (∫ y, |mollify ε g y| * (max 1 ‖y‖)^(-3:ℝ)) ≤
      (4+A) * (2:ℝ)^(2+σ) * cappedTailC σ := by
  have hq' := zero_le_one.trans hq
  have hi (R : ℝ) : IntegrableOn (fun y => |g y|^q) (ball 0 R) := by
    refine Integrable.mono' (integrableOn_const (C := M^q) measure_ball_ne_top)
      ((continuous_abs.measurable.comp hg).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hb] with y hy
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy hq'
  have hm (R : ℝ) (_ : 1 ≤ R) : IntegrableOn (fun y => |mollify ε g y|) (ball 0 R) := by
    refine Integrable.mono' (integrableOn_const (C := M) measure_ball_ne_top)
      (mollify_continuous hε hg hb).abs.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_abs] using mollify_abs_le hε hg hb y
  refine (capped_tail_of_L1 hσ hm (A := (4+A)*(2:ℝ)^(2+σ)) ?_).2
  intro R hR
  have hR' : 1 ≤ 2*R := by linarith
  refine (mollify_integral_abs_le hε (hε'.trans hR) hg hb).trans
    ((capped_ball_L1 hq (zero_lt_one.trans_le hR') hg (hi _) (hA _ hR')).2.trans_eq ?_)
  rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hR), mul_assoc]

/-- The finite-difference far term in the maximum argument, obtained
directly from the input power growth before spatial mollification. -/
theorem capped_mollDiff_le (hβ : 0 < β) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hx : ‖x‖ ≤ 24) (hh : ‖h‖ ≤ 8)
    (hσ : σ < 1) (hq : 1 ≤ q) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hg : Measurable g) (hb : ∀ᵐ y ∂volume, |g y| ≤ M)
    (hA : ∀ R : ℝ, 1 ≤ R → (∫ y in ball 0 R, |g y|^q) ≤ A * R^(2+q*σ)) :
    |∫ z, capped β ℓ z * mollDiff ε g h (x-z)| ≤
      cappedC β * ‖h‖ * ℓ^(-(3+β)) * ((4+A) * (2:ℝ)^(2+σ) * cappedTailC σ) := by
  apply (capped_difference_le hβ hℓ hℓ1 hx hh (mollify_continuous hε hg hb).measurable
    ⟨M, mollify_abs_le hε hg hb⟩).trans
  exact mul_le_mul_of_nonneg_left (capped_tail_mollify hσ hq hε hε' hg hb hA)
    (by have := cappedC_pos hβ; positivity)

/-- Absolute convergence of the cancelled integral even for an unbounded
scalar with sublinear integral growth. This does not separate two
potentially divergent convolutions with the undifferenced kernel. -/
theorem capped_cancelled_of_L1 (hβ : 0 < β) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hx : ‖x‖ ≤ 24) (hh : ‖h‖ ≤ 8) (hσ : σ < 1) (hg : Measurable g)
    (hi : ∀ R : ℝ, 1 ≤ R → IntegrableOn (fun y => |g y|) (ball 0 R))
    (hA : ∀ R : ℝ, 1 ≤ R → (∫ y in ball 0 R, |g y|) ≤ A * R^(2+σ)) :
    Integrable (fun y => (capped β ℓ (x+h-y) - capped β ℓ (x-y)) * g y) ∧
    (∫ y, |(capped β ℓ (x+h-y) - capped β ℓ (x-y)) * g y|) ≤
      cappedC β * ‖h‖ * ℓ^(-(3+β)) * (A * cappedTailC σ) := by
  have ht := capped_tail_of_L1 hσ hi hA
  let K := cappedC β * ‖h‖ * ℓ^(-(3+β))
  have hdom (y : X) : |(capped β ℓ (x+h-y) - capped β ℓ (x-y)) * g y| ≤
      K * (|g y| * (max 1 ‖y‖)^(-3:ℝ)) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (capped_shift_le hβ hℓ hℓ1 hx hh y)
      (abs_nonneg (g y))).trans_eq ?_
    unfold K
    ring
  have hm := ht.1.const_mul K
  have hu : Integrable (fun y => (capped β ℓ (x+h-y) - capped β ℓ (x-y)) * g y) := by
    refine hm.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    simpa only [Real.norm_eq_abs] using hdom y
  refine ⟨hu, (integral_mono hu.abs hm hdom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht.2 (by unfold K; have := cappedC_pos hβ; positivity)

end PartialSQG
