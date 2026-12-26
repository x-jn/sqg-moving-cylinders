/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Positivity

/-!
# Averaged speed near points of bounded space-time density

The concentration exponent controls every decrease of the averaging radius.
Integrating the squared jump on a short interval equalizes the power of the
density estimate and the power of the time modulus. Doubling the radius from
any real starting value gives a bound independent of that starting value.
The a.e. version permits merely measurable time representatives. Stopped
trajectories may carry a prescribed error in their velocity.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Metric MeasureTheory

/-- Change of the spatially averaged velocity on doubling its radius. -/
def speedJump (U : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) (r t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  U r t x - U (2 * r) t x

/-- A one-sided interpolation inequality including both endpoints of the time interval. -/
theorem speed_at_left {F : ℝ → ℝ × ℝ} {t h L C a : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (ha : 0 < a) (hC : 0 ≤ C)
    (hlip : ∀ s ∈ Icc t (t + h), ∀ s' ∈ Icc t (t + h),
      ‖F s - F s'‖ ≤ L * |s - s'|)
    (hsmall : (∫ s in Icc t (t + h), ‖F s‖ ^ 2) ≤ h * C * a ^ 2) :
    ‖F t‖ ≤ L * h + (C + 1) * a := by
  let L₀ : NNReal := ⟨L, hL⟩
  have hl : LipschitzOnWith L₀ F (Icc t (t + h)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs s' hs'
    rw [dist_eq_norm, Real.dist_eq]
    exact hlip s hs s' hs'
  have hint : IntegrableOn (fun s => ‖F s‖ ^ 2) (Icc t (t + h)) volume :=
    (hl.continuousOn.norm.pow 2).integrableOn_Icc
  by_contra hc
  have hcontra := lt_of_not_ge hc
  have ht : t ≤ t + h := le_add_of_nonneg_right hh.le
  have hlo : ∀ s ∈ Icc t (t + h), ((C + 1) * a) ^ 2 ≤ ‖F s‖ ^ 2 := by
    intro s hs
    have hd : |t - s| ≤ h := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]
      linarith only [hs.2]
    have hdiff := (norm_sub_norm_le (F t) (F s)).trans
      ((hlip t ⟨le_rfl, ht⟩ s hs).trans (mul_le_mul_of_nonneg_left hd hL))
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hcontra, hdiff]) 2
  have hlow := setIntegral_ge_of_const_le measurableSet_Icc
    (isCompact_Icc.measure_ne_top) hlo hint
  rw [Real.volume_real_Icc_of_le ht, add_sub_cancel_left, smul_eq_mul] at hlow
  have hscalar : C < (C + 1) ^ 2 := by
    nlinarith only [sq_nonneg C, hC]
  have hstrict : h * C * a ^ 2 < h * ((C + 1) * a) ^ 2 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hscalar hh) (by positivity)
  exact (not_lt_of_ge (hlow.trans hsmall)) hstrict

variable {U : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ × ℝ}
  {μ : Measure (ℝ × ℝ × ℝ)} {β ℓ σ γ C M r₀ r t : ℝ} {x : ℝ × ℝ}

/-- The integrated jump and time Lipschitz estimates of the averaged velocity,
at one radius and one position. No time interval smaller than the averaging radius
needs to be supplied to this lemma. -/
theorem speed_jump_decay_for {F : ℝ → ℝ × ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hgap : 3 - β + 3 * γ + σ ≤ ℓ)
    (hdens : μ (ball z (10 * r)) ≤ ENNReal.ofReal (r ^ ℓ))
    (hjump : (∫ s in Icc t (t + r), ‖F s‖ ^ 2) ≤
      C * r ^ (β - 2) * μ.real (ball z (10 * r)))
    (hspike : ∀ s ∈ Icc t (t + r), ∀ s' ∈ Icc t (t + r),
      ‖F s - F s'‖ ≤ C * r ^ (-1 - σ) * |s - s'|) :
    ‖F t‖ ≤ (2 * C + 1) * r ^ γ := by
  let h := r ^ (1 + σ + γ)
  have hh : 0 < h := Real.rpow_pos_of_pos hr _
  have hle : h ≤ r := by
    calc
      h ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      _ = r := Real.rpow_one r
  have hsub : Icc t (t + h) ⊆ Icc t (t + r) := Icc_subset_Icc_right (by linarith)
  have hL : 0 ≤ C * r ^ (-1 - σ) := by positivity
  let L₀ : NNReal := ⟨C * r ^ (-1 - σ), hL⟩
  have hl : LipschitzOnWith L₀ F
      (Icc t (t + r)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs s' hs'
    rw [dist_eq_norm, Real.dist_eq]
    exact hspike s hs s' hs'
  have hint : IntegrableOn (fun s => ‖F s‖ ^ 2) (Icc t (t + r)) volume :=
    (hl.continuousOn.norm.pow 2).integrableOn_Icc
  have hmass : μ.real (ball z (10 * r)) ≤ r ^ ℓ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdens).trans
      (ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)).le
  have hsmall : (∫ s in Icc t (t + h), ‖F s‖ ^ 2) ≤ h * C * (r ^ γ) ^ 2 := by
    calc
      _ ≤ ∫ s in Icc t (t + r), ‖F s‖ ^ 2 :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun s => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx => hsub hx)
      _ ≤ C * r ^ (β - 2) * μ.real (ball z (10 * r)) := hjump
      _ ≤ C * r ^ (β - 2) * r ^ ℓ :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = C * r ^ (β - 2 + ℓ) := by rw [Real.rpow_add hr, mul_assoc]
      _ ≤ C * r ^ (1 + σ + γ + (γ + γ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
          (by linarith only [hgap])) hC
      _ = h * C * (r ^ γ) ^ 2 := by
        rw [Real.rpow_add hr, Real.rpow_add hr γ γ]
        unfold h
        ring
  have hpt := speed_at_left (F := F) hh hL
    (Real.rpow_pos_of_pos hr γ) hC
    (fun s hs s' hs' => hspike s (hsub hs) s' (hsub hs')) hsmall
  have he : C * r ^ (-1 - σ) * h = C * r ^ γ := by
    unfold h
    rw [mul_assoc, ← Real.rpow_add hr, show -1 - σ + (1 + σ + γ) = γ by ring]
  rw [he] at hpt
  exact hpt.trans_eq (by ring)

theorem speed_jump_decay (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hgap : 3 - β + 3 * γ + σ ≤ ℓ)
    (hdens : μ (ball z (10 * r)) ≤ ENNReal.ofReal (r ^ ℓ))
    (hjump : (∫ s in Icc t (t + r), ‖speedJump U r s x‖ ^ 2) ≤
      C * r ^ (β - 2) * μ.real (ball z (10 * r)))
    (hspike : ∀ s ∈ Icc t (t + r), ∀ s' ∈ Icc t (t + r),
      ‖speedJump U r s x - speedJump U r s' x‖ ≤ C * r ^ (-1 - σ) * |s - s'|) :
    ‖speedJump U r t x‖ ≤ (2 * C + 1) * r ^ γ := by
  exact speed_jump_decay_for (F := fun s => speedJump U r s x) hr hr1 hC hσ hγ
    hgap hdens hjump hspike

/-- Dyadic telescoping starting at an arbitrary real radius. Each step stays at
the same space-time point. This applies on an entire layer with the same constants. -/
theorem speed_bound_potential (P : ℝ → ℝ)
    (hjump : ∀ R, 0 < R → R < r₀ → (∃ j : ℕ, R = 2 ^ j * r) →
      (t, x) ∈ ball z (4 * R) → ‖speedJump U R t x‖ ≤ P R - P (2 * R))
    (hlarge : ∀ R, r₀ / 2 ≤ R → R < r₀ → (∃ j : ℕ, R = 2 ^ j * r) →
      (t, x) ∈ ball z (4 * R) → ‖U R t x‖ ≤ P R)
    (hr : 0 < r) (hsmall : r < r₀) (hnear : (t, x) ∈ ball z (4 * r)) :
    ‖U r t x‖ ≤ P r := by
  have hstep : ∀ n : ℕ, ∀ R : ℝ, 0 < R → R < r₀ → (∃ j : ℕ, R = 2 ^ j * r) →
      (t, x) ∈ ball z (4 * R) →
      r₀ < 2 ^ n * R → ‖U R t x‖ ≤ P R := by
    intro n
    induction n with
    | zero =>
      intro R _ hlt _ _ hfin
      rw [pow_zero, one_mul] at hfin
      exact (not_lt_of_ge hfin.le hlt).elim
    | succ n ih =>
      intro R hR hlt hc htx hfin
      by_cases hnext : 2 * R < r₀
      · have hup : (t, x) ∈ ball z (4 * (2 * R)) :=
          ball_subset_ball (by linarith only [hR] : 4 * R ≤ 4 * (2 * R)) htx
        have hfin' : r₀ < 2 ^ n * (2 * R) := by
          rw [← mul_assoc, ← pow_succ]
          exact hfin
        have hc' : ∃ j : ℕ, 2 * R = 2 ^ j * r := by
          obtain ⟨j, hj⟩ := hc
          refine ⟨j + 1, ?_⟩
          rw [hj, pow_succ', mul_assoc]
        have hi := ih (2 * R) (by positivity) hnext hc' hup hfin'
        have hdif : ‖U R t x‖ - ‖U (2 * R) t x‖ ≤ P R - P (2 * R) :=
          (norm_sub_norm_le _ _).trans (hjump R hR hlt hc htx)
        linarith only [hdif, hi]
      · exact hlarge R (by linarith) hlt hc htx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r₀ / r) one_lt_two
  exact hstep n r hr hsmall ⟨0, by simp⟩ hnear ((div_lt_iff₀ hr).mp hn)

/-- Uniformly bounded increments produce the logarithmic velocity bound.
The increment and terminal-scale assumptions concern a single space-time point. -/
theorem speed_log_bound {D : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hj : ∀ R, 0 < R → R < 1 → ‖speedJump U R t x‖ ≤ D)
    (hlarge : ∀ R, 1 / 2 ≤ R → R < 1 → ‖U R t x‖ ≤ M)
    (hr : 0 < r) (hr1 : r < 1) :
    ‖U r t x‖ ≤ (M + D / Real.log 2) * Real.log (Real.exp 1 / r) := by
  let B := D / Real.log 2
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 ≤ B := div_nonneg hD h₂.le
  have he : B * Real.log 2 = D := div_mul_cancel₀ _ h₂.ne'
  have hP : ‖U r t x‖ ≤ M - B * Real.log r := by
    refine speed_bound_potential (z := (t, x)) (fun R => M - B * Real.log R) ?_ ?_
      hr hr1 (mem_ball_self (by positivity))
    · intro R hR hlt _ _
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hR.ne']
      linarith only [he, hj R hR hlt]
    · intro R hR hlt _ _
      exact (hlarge R hR hlt).trans (le_sub_iff_add_le.mpr
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hB
          (Real.log_nonpos (by linarith only [hR]) hlt.le))))
  rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp]
  change ‖U r t x‖ ≤ (M + B) * (1 - Real.log r)
  linarith only [hP, hB, mul_nonpos_of_nonneg_of_nonpos hM (Real.log_nonpos hr.le hr1.le)]

theorem speed_bound_of_chain {B : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ)
    (hjump : ∀ R, 0 < R → R < r₀ → (∃ j : ℕ, R = 2 ^ j * r) →
      (t, x) ∈ ball z (4 * R) → ‖speedJump U R t x‖ ≤ B * R ^ γ)
    (hlarge : ∀ R, r₀ / 2 ≤ R → R < r₀ → (∃ j : ℕ, R = 2 ^ j * r) →
      (t, x) ∈ ball z (4 * R) → ‖U R t x‖ ≤ M)
    (hr : 0 < r) (hsmall : r < r₀) (hnear : (t, x) ∈ ball z (4 * r)) :
    ‖U r t x‖ ≤ M + B * r₀ ^ γ / (2 ^ γ - 1) := by
  let K := B / (2 ^ γ - 1)
  have hd : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ)
  have hK : 0 ≤ K := div_nonneg hB hd.le
  have he : K * ((2 : ℝ) ^ γ - 1) = B := div_mul_cancel₀ _ hd.ne'
  have heq (R : ℝ) (hR : 0 < R) :
      B * R ^ γ + (M + K * (r₀ ^ γ - (2 * R) ^ γ)) = M + K * (r₀ ^ γ - R ^ γ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, ← he]
    ring
  have hpartial : ‖U r t x‖ ≤ M + K * (r₀ ^ γ - r ^ γ) := by
    refine speed_bound_potential (fun R => M + K * (r₀ ^ γ - R ^ γ)) ?_ ?_ hr hsmall hnear
    · intro R hR hlt hc htx
      exact (hjump R hR hlt hc htx).trans_eq (eq_sub_iff_add_eq.mpr (heq R hR))
    · intro R hR hlt hc htx
      exact (hlarge R hR hlt hc htx).trans (le_add_of_nonneg_right
        (mul_nonneg hK (sub_nonneg.mpr
          (Real.rpow_le_rpow ((half_pos (hr.trans hsmall)).le.trans hR)
            hlt.le hγ.le))))
  calc
    ‖U r t x‖ ≤ M + K * (r₀ ^ γ - r ^ γ) := hpartial
    _ ≤ M + K * r₀ ^ γ := by
      have hpos := mul_nonneg hK (Real.rpow_nonneg hr.le γ)
      linarith only [hpos]
    _ = _ := by unfold K; ring

theorem speed_bound_of_jumps {B : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ)
    (hjump : ∀ R, 0 < R → R < r₀ → ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ‖speedJump U R u y‖ ≤ B * R ^ γ)
    (hlarge : ∀ R, r₀ / 2 ≤ R → R < r₀ → ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ‖U R u y‖ ≤ M)
    (hr : 0 < r) (hsmall : r < r₀) (hnear : (t, x) ∈ ball z (4 * r)) :
    ‖U r t x‖ ≤ M + B * r₀ ^ γ / (2 ^ γ - 1) := by
  exact speed_bound_of_chain hB hγ
    (fun R hR hlt _ => hjump R hR hlt t x)
    (fun R hR hlt _ => hlarge R hR hlt t x) hr hsmall hnear

/-- Uniform speed near a point with controlled density. One may take
γ = (ℓ + β - 3 - σ)/3 when ℓ > 3 - β + σ. The time exponent loss σ
is 2/m in the spatial Lᵐ estimate. -/
theorem speed_bound (hr₀ : r₀ ≤ 1)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hgap : 3 - β + 3 * γ + σ ≤ ℓ)
    (hdens : ∀ R, 0 < R → R < r₀ → μ (ball z (10 * R)) ≤ ENNReal.ofReal (R ^ ℓ))
    (hjump : ∀ R, 0 < R → R < r₀ → ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      (∫ s in Icc u (u + R), ‖speedJump U R s y‖ ^ 2) ≤
        C * R ^ (β - 2) * μ.real (ball z (10 * R)))
    (hspike : ∀ R, 0 < R → R < r₀ → ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
      ‖speedJump U R s y - speedJump U R s' y‖ ≤ C * R ^ (-1 - σ) * |s - s'|)
    (hlarge : ∀ R, r₀ / 2 ≤ R → R < r₀ → ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ‖U R u y‖ ≤ M)
    (hr : 0 < r) (hsmall : r < r₀) (hnear : (t, x) ∈ ball z (4 * r)) :
    ‖U r t x‖ ≤ M + (2 * C + 1) * r₀ ^ γ / (2 ^ γ - 1) := by
  refine speed_bound_of_jumps (by positivity : 0 ≤ 2 * C + 1) hγ ?_ hlarge hr hsmall hnear
  intro R hR hRs u y huy
  exact speed_jump_decay hR (hRs.le.trans hr₀) hC hσ hγ hgap (hdens R hR hRs)
    (hjump R hR hRs u y huy) (hspike R hR hRs u y huy)

/-- The measure used in the density test. On a periodic lift one can truncate
the density to a fixed enlarged compact cylinder before forming this measure. -/
def speedMass (D : ℝ × ℝ × ℝ → ℝ) : Measure (ℝ × ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (D z))

variable {D : ℝ × ℝ × ℝ → ℝ}

theorem speedMass_finite (hD : Integrable D) (hpos : ∀ z, 0 ≤ D z) :
    IsFiniteMeasure (speedMass D) := by
  constructor
  unfold speedMass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top]
  exact (lintegral_ofReal_ne_top_iff_integrable hD.aestronglyMeasurable
    (Filter.Eventually.of_forall hpos)).mpr hD

theorem speedMass_real (hD : Integrable D) (hpos : ∀ z, 0 ≤ D z)
    {s : Set (ℝ × ℝ × ℝ)} (hs : MeasurableSet s) :
    (speedMass D).real s = ∫ z in s, D z := by
  unfold speedMass
  rw [withDensity_real_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos)
    hD.integrableOn.aestronglyMeasurable).symm

/-- A velocity-jump observation for times of length r and a spatial ball of
radius 2r is contained in the enlarged space-time ball used for the density test. -/
theorem speed_cylinder_subset (hr : 0 < r) (hnear : (t, x) ∈ ball z (4 * r)) :
    Icc t (t + r) ×ˢ ball x (2 * r) ⊆ ball z (10 * r) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  have hd : dist (s, y) (t, x) ≤ 2 * r := by
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact max_le (by linarith only [hs.2, hr]) (mem_ball.mp hy).le
  have ht := (mem_ball.mp hnear)
  exact mem_ball.mpr ((dist_triangle _ (t, x) _).trans_lt (by linarith only [hd, ht, hr]))

/-- Integrate a jump estimate valid for almost every time. The right-hand
side is a single space-time measure and the same anchor works for all radii. -/
theorem speed_integrated_jump (hD : Integrable D) (hpos : ∀ z, 0 ≤ D z)
    (hr : 0 < r) (hC : 0 ≤ C) (hnear : (t, x) ∈ ball z (4 * r))
    (hj : ∀ᵐ s ∂volume.restrict (Icc t (t + r)),
      ‖speedJump U r s x‖ ^ 2 ≤ C * r ^ (β - 2) * ∫ y in ball x (2 * r), D (s, y)) :
    (∫ s in Icc t (t + r), ‖speedJump U r s x‖ ^ 2) ≤
      C * r ^ (β - 2) * (speedMass D).real (ball z (10 * r)) := by
  let I := Icc t (t + r)
  let B := ball x (2 * r)
  have hprod : IntegrableOn D (I ×ˢ B)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := hD.integrableOn
  have hrest := hprod
  rw [IntegrableOn, ← Measure.prod_restrict] at hrest
  have hint : IntegrableOn (fun s => ∫ y in B, D (s, y)) I volume :=
    hrest.integral_prod_left
  have hset : (∫ y in I ×ˢ B, D y) ≤ ∫ y in ball z (10 * r), D y :=
    setIntegral_mono_set hD.integrableOn (Filter.Eventually.of_forall hpos)
      (Filter.Eventually.of_forall fun _ hy => speed_cylinder_subset hr hnear hy)
  rw [speedMass_real hD hpos measurableSet_ball]
  calc
    _ ≤ ∫ s in I, (C * r ^ (β - 2)) * (∫ y in B, D (s, y)) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hint.integrable.const_mul _) hj
    _ = C * r ^ (β - 2) * ∫ y in I ×ˢ B, D y := by
      rw [integral_const_mul]
      exact congrArg (fun b => C * r ^ (β - 2) * b) (setIntegral_prod D hprod).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hset (by positivity)

/-- Pass from a weak time primitive at a fixed averaged scale to its two-time
Lipschitz estimate. The bound is only required almost everywhere on the slab. -/
theorem speed_spike_of_primitive {F G : ℝ → ℝ × ℝ} {a b L : ℝ}
    (hG : IntegrableOn G (Icc a b))
    (hprim : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, F s - F s' = ∫ t in s'..s, G t)
    (hbound : ∀ᵐ t, t ∈ Icc a b → ‖G t‖ ≤ L) :
    ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ‖F s - F s'‖ ≤ L * |s - s'| := by
  intro s hs s' hs'
  rw [hprim s hs s' hs']
  have hsub : uIoc s' s ⊆ Icc a b := by
    intro t ht
    exact ⟨(le_min hs'.1 hs.1).trans ht.1.le, ht.2.trans (max_le hs'.2 hs.2)⟩
  have hi : IntegrableOn G (uIoc s' s) volume := hG.mono_set hsub
  have hG' : ∀ᵐ t, t ∈ uIoc s' s → ‖G t‖ ≤ L :=
    hbound.mono fun _ ht hmem => ht (hsub hmem)
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  have hmeas : volume (uIoc s' s) ≠ ⊤ := by simp [uIoc, Real.volume_Ioc]
  have hmono : (∫ t in uIoc s' s, ‖G t‖) ≤ ∫ _ in uIoc s' s, L :=
    setIntegral_mono_on_ae hi.integrable.norm (integrableOn_const hmeas) measurableSet_Ioc hG'
  refine (norm_integral_le_integral_norm _).trans (hmono.trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  simp only [uIoc, Real.volume_real_Ioc_of_le inf_le_sup, max_sub_min_eq_abs]

/-- A weighted square estimate for vector averages with an integrable majorant.
The proof uses a scalar supporting line for the square at the output norm. -/
theorem speed_jensen {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w d : X → ℝ} {G : X → ℝ × ℝ}
    (hw : Integrable w ν) (hw1 : (∫ y, w y ∂ν) = 1)
    (hG : Integrable (fun y => w y • G y) ν)
    (hd : Integrable d ν)
    (hpt : ∀ᵐ y ∂ν, 0 ≤ w y ∧ w y * ‖G y‖ ^ 2 ≤ d y) :
    ‖∫ y, w y • G y ∂ν‖ ^ 2 ≤ ∫ y, d y ∂ν := by
  let b := ‖∫ y, w y • G y ∂ν‖
  have hb : 0 ≤ b := norm_nonneg _
  have hcomp :
      (∫ y, (2 * b) * ‖w y • G y‖ ∂ν) ≤ ∫ y, d y + b ^ 2 * w y ∂ν := by
    refine integral_mono_ae (hG.norm.const_mul _) (hd.add (hw.const_mul _)) ?_
    filter_upwards [hpt] with y hy
    show (2 * b) * ‖w y • G y‖ ≤ d y + b ^ 2 * w y
    rw [norm_smul, Real.norm_of_nonneg hy.1]
    nlinarith only [mul_nonneg hy.1 (sq_nonneg (b - ‖G y‖)), hy.2]
  rw [integral_const_mul, integral_add hd (hw.const_mul _), integral_const_mul, hw1,
    mul_one] at hcomp
  have hbn : b ≤ ∫ y, ‖w y • G y‖ ∂ν := norm_integral_le_integral_norm _
  have hmain := (mul_le_mul_of_nonneg_left hbn (by positivity : 0 ≤ 2 * b)).trans hcomp
  change b ^ 2 ≤ ∫ y, d y ∂ν
  linarith only [hmain]

/-- Fractional difference density in the product metric. The diagonal numerator
vanishes. Its integral in the last variable is used only at integrable slices. -/
def speedKernel (β : ℝ) (v : ℝ × ℝ → ℝ × ℝ) (y z : ℝ × ℝ) : ℝ :=
  ‖v y - v z‖ ^ 2 / dist y z ^ (2 + β)

def speedEnergy (β : ℝ) (v : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ) : ℝ :=
  ∫ z, speedKernel β v y z

theorem speedKernel_nonneg (β : ℝ) (v : ℝ × ℝ → ℝ × ℝ) (y z : ℝ × ℝ) :
    0 ≤ speedKernel β v y z :=
  div_nonneg (sq_nonneg _) (Real.rpow_nonneg dist_nonneg _)

theorem speedEnergy_nonneg (β : ℝ) (v : ℝ × ℝ → ℝ × ℝ) (y : ℝ × ℝ) :
    0 ≤ speedEnergy β v y :=
  integral_nonneg (speedKernel_nonneg β v y)

theorem speedKernel_local {v : ℝ × ℝ → ℝ × ℝ} {y z : ℝ × ℝ} (hβ : 0 ≤ β)
    (hy : y ∈ ball x (2 * r)) (hz : z ∈ ball x (2 * r)) :
    ‖v y - v z‖ ^ 2 ≤ (4 * r) ^ (2 + β) * speedKernel β v y z := by
  by_cases he : y = z
  · subst z
    simp [speedKernel]
  have hdist : dist y z ≤ 4 * r :=
    (dist_triangle_right y z x).trans (by linarith only [mem_ball.mp hy, mem_ball.mp hz])
  have hpow := Real.rpow_le_rpow dist_nonneg hdist (by linarith : 0 ≤ 2 + β)
  have hpos := Real.rpow_pos_of_pos (dist_pos.mpr he) (2 + β)
  exact (mul_div_cancel₀ _ hpos.ne').symm.le.trans
    (mul_le_mul_of_nonneg_right hpow (speedKernel_nonneg β v y z))

variable {v : ℝ × ℝ → ℝ × ℝ} {a b : ℝ × ℝ → ℝ} {K : ℝ}

/-- One application of Jensen at the larger averaging radius. -/
theorem speed_jump_inner (hβ : 0 ≤ β) (hr : 0 < r) (hK : 0 ≤ K)
    (hb : IntegrableOn b (ball x (2 * r)))
    (hbv : IntegrableOn (fun z => b z • v z) (ball x (2 * r)))
    (hb1 : (∫ z in ball x (2 * r), b z) = 1)
    (hbh : ∀ z ∈ ball x (2 * r), 0 ≤ b z ∧ b z ≤ K / r ^ 2)
    {y : ℝ × ℝ} (hy : y ∈ ball x (2 * r)) (hi : Integrable (speedKernel β v y)) :
    ‖v y - ∫ z in ball x (2 * r), b z • v z‖ ^ 2 ≤
      (K / r ^ 2) * (4 * r) ^ (2 + β) * speedEnergy β v y := by
  let B := ball x (2 * r)
  let c := (K / r ^ 2) * (4 * r) ^ (2 + β)
  have hbi : IntegrableOn (fun z => b z • v y) B :=
    hb.integrable.smul_const _
  have hG : IntegrableOn (fun z => b z • (v y - v z)) B := by
    simp_rw [smul_sub]
    exact hbi.integrable.sub hbv.integrable
  have hdiff : (∫ z in B, b z • (v y - v z)) = v y - ∫ z in B, b z • v z := by
    simp_rw [smul_sub]
    rw [integral_sub hbi.integrable hbv.integrable, integral_smul_const, hb1, one_smul]
  have hc : 0 ≤ c := by unfold c; positivity
  rw [← hdiff]
  calc
    _ ≤ ∫ z in B, c * speedKernel β v y z := by
      refine speed_jensen hb.integrable hb1 hG.integrable
        (hi.integrableOn.integrable.const_mul c) ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := x) (ε := 2 * r))] with z hz
      obtain ⟨hb0, hbu⟩ := hbh z hz
      refine ⟨hb0, ?_⟩
      calc
        b z * ‖v y - v z‖ ^ 2 ≤
            (K / r ^ 2) * ((4 * r) ^ (2 + β) * speedKernel β v y z) :=
          mul_le_mul hbu (speedKernel_local hβ hy hz) (sq_nonneg _) (by positivity)
        _ = _ := (mul_assoc _ _ _).symm
    _ = c * ∫ z in B, speedKernel β v y z := integral_const_mul _ _
    _ ≤ c * speedEnergy β v y :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
        (Filter.Eventually.of_forall (speedKernel_nonneg β v y))) hc

/-- Local comparison of any two nonnegative averaging weights of total mass one,
supported in the spatial ball of radius 2r with height bounded by K/r². -/
theorem speed_spatial_jump (hβ : 0 ≤ β) (hr : 0 < r) (hK : 0 ≤ K)
    (ha : IntegrableOn a (ball x (2 * r)))
    (hb : IntegrableOn b (ball x (2 * r)))
    (hav : IntegrableOn (fun y => a y • v y) (ball x (2 * r)))
    (hbv : IntegrableOn (fun y => b y • v y) (ball x (2 * r)))
    (ha1 : (∫ y in ball x (2 * r), a y) = 1)
    (hb1 : (∫ y in ball x (2 * r), b y) = 1)
    (hah : ∀ y ∈ ball x (2 * r), 0 ≤ a y ∧ a y ≤ K / r ^ 2)
    (hbh : ∀ y ∈ ball x (2 * r), 0 ≤ b y ∧ b y ≤ K / r ^ 2)
    (hi : ∀ᵐ y ∂volume.restrict (ball x (2 * r)), Integrable (speedKernel β v y))
    (hE : IntegrableOn (speedEnergy β v) (ball x (2 * r))) :
    ‖(∫ y in ball x (2 * r), a y • v y) - ∫ y in ball x (2 * r), b y • v y‖ ^ 2 ≤
      K ^ 2 * 4 ^ (2 + β) * r ^ (β - 2) * ∫ y in ball x (2 * r), speedEnergy β v y := by
  let B := ball x (2 * r)
  let W := ∫ z in B, b z • v z
  let c := (K / r ^ 2) * ((K / r ^ 2) * (4 * r) ^ (2 + β))
  have hconst : c = K ^ 2 * 4 ^ (2 + β) * r ^ (β - 2) := by
    have he : r ^ (2 + β) = r ^ 2 * r ^ 2 * r ^ (β - 2) := by
      rw [← Real.rpow_ofNat r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    unfold c
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le, he]
    field_simp
  have hai : IntegrableOn (fun y => a y • W) B := ha.integrable.smul_const _
  have hG : IntegrableOn (fun y => a y • (v y - W)) B := by
    simp_rw [smul_sub]
    exact hav.integrable.sub hai.integrable
  have hdiff : (∫ y in B, a y • (v y - W)) = (∫ y in B, a y • v y) - W := by
    simp_rw [smul_sub]
    rw [integral_sub hav.integrable hai.integrable, integral_smul_const, ha1, one_smul]
  change ‖(∫ y in B, a y • v y) - W‖ ^ 2 ≤ _
  rw [← hdiff, ← hconst, ← integral_const_mul]
  refine speed_jensen ha.integrable ha1 hG.integrable (hE.integrable.const_mul c) ?_
  filter_upwards [hi, ae_restrict_mem (measurableSet_ball (x := x) (ε := 2 * r))] with y hiy hy
  obtain ⟨ha0, hau⟩ := hah y hy
  refine ⟨ha0, ?_⟩
  calc
    a y * ‖v y - W‖ ^ 2 ≤
        (K / r ^ 2) * ((K / r ^ 2) * (4 * r) ^ (2 + β) * speedEnergy β v y) :=
      mul_le_mul hau (speed_jump_inner hβ hr hK hb hbv hb1 hbh hy hiy)
        (sq_nonneg _) (by positivity)
    _ = c * speedEnergy β v y := (mul_assoc _ _ _).symm

section Tube

open Filter Topology

variable {s₀ s₁ : ℝ} {V : ℝ → ℝ × ℝ → ℝ × ℝ} {X : ℝ → ℝ × ℝ}
  {δ c : ℝ} {B : Set (ℝ × ℝ × ℝ)}

private theorem speed_earlier {s s' u : ℝ} (hv : s' ∈ uIcc u s) (hne : s' ≠ s) :
    dist u s' < dist u s := by
  rcases mem_uIcc.mp hv with h | h
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.1),
      abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith only [h.2.lt_of_ne hne]
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.2),
      abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith only [h.1.lt_of_ne hne.symm]

/-- A stopped path estimate. The time ordering can be either forward or backward.
The velocity bound need only hold at interior points of the spatial ball. -/
theorem speed_path_nearby_ae {v : ℝ → ℝ × ℝ} (hM : 0 ≤ M)
    (hX : ContinuousOn X (uIcc s₀ s₁))
    (hi : IntervalIntegrable v volume s₀ s₁)
    (hpath : ∀ s ∈ uIcc s₀ s₁, X s - X s₀ = ∫ u in s₀..s, v u)
    (hvel : ∀ᵐ s ∂volume.restrict (uIcc s₀ s₁), dist (X s) x < δ → ‖v s‖ ≤ M)
    (hstart : M * dist s₀ s₁ + dist (X s₀) x < δ) :
    dist (X s₁) x < δ := by
  by_contra hbad
  let A := uIcc s₀ s₁ ∩ (fun s => dist (X s) x) ⁻¹' Ici δ
  have hc : ContinuousOn (fun s => dist (X s) x) (uIcc s₀ s₁) :=
    continuous_dist.comp_continuousOn (hX.prodMk continuousOn_const)
  have hclosed : IsClosed A :=
    hc.preimage_isClosed_of_isClosed isClosed_uIcc isClosed_Ici
  have hcompact : IsCompact A :=
    isCompact_uIcc.of_isClosed_subset hclosed inter_subset_left
  have hne : A.Nonempty := ⟨s₁, right_mem_uIcc, not_lt.mp hbad⟩
  obtain ⟨s, hs, hfirst⟩ := hcompact.exists_isMinOn hne
    (f := fun a => dist s₀ a) (continuous_const.dist continuous_id).continuousOn
  have hsub : uIoc s₀ s ⊆ uIcc s₀ s₁ :=
    uIoc_subset_uIcc.trans (uIcc_subset_uIcc_left hs.1)
  have hcontrol : ∀ᵐ a, a ∈ uIoc s₀ s → ‖v a‖ ≤ M := by
    filter_upwards [volume.ae_ne s, (ae_restrict_iff' measurableSet_uIcc).mp hvel] with a ha hv
    intro hmem
    apply hv (hsub hmem)
    by_contra hb
    have haA : a ∈ A := ⟨hsub hmem, not_lt.mp hb⟩
    exact (not_lt.mpr (hfirst haA)) (speed_earlier (uIoc_subset_uIcc hmem) ha)
  have hi' : IntegrableOn v (uIoc s₀ s) volume :=
    ((intervalIntegrable_iff' (by simp)).mp hi).mono_set hsub
  have hmeas : volume (uIoc s₀ s) ≠ ⊤ := by simp [uIoc, Real.volume_Ioc]
  have hbound : dist (X s) (X s₀) ≤ M * dist s₀ s := by
    rw [dist_eq_norm, hpath s hs.1, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    have hmono : (∫ a in uIoc s₀ s, ‖v a‖) ≤ ∫ _ in uIoc s₀ s, M :=
      setIntegral_mono_on_ae hi'.integrable.norm (integrableOn_const hmeas)
        measurableSet_Ioc hcontrol
    refine (norm_integral_le_integral_norm _).trans (hmono.trans_eq ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Real.dist_eq]
    simp only [uIoc, Real.volume_real_Ioc_of_le inf_le_sup, max_sub_min_eq_abs, abs_sub_comm]
  have hdist := hbound.trans (mul_le_mul_of_nonneg_left (Real.dist_left_le_of_mem_uIcc hs.1) hM)
  have hlt : dist (X s) x < δ := by
    linarith only [dist_triangle (X s) (X s₀) x, hdist, hstart]
  exact (not_lt.mpr (show δ ≤ dist (X s) x from hs.2)) hlt

theorem speed_path_nearby (hM : 0 ≤ M)
    (hX : ContinuousOn X (uIcc s₀ s₁))
    (hi : IntegrableOn (fun s => V s (X s)) (uIcc s₀ s₁))
    (hpath : ∀ s ∈ uIcc s₀ s₁, X s - X s₀ = ∫ u in s₀..s, V u (X u))
    (hvel : ∀ s ∈ uIcc s₀ s₁, ∀ y, dist y x < δ → ‖V s y‖ ≤ M)
    (hstart : M * dist s₀ s₁ + dist (X s₀) x < δ) :
    dist (X s₁) x < δ := by
  refine speed_path_nearby_ae hM hX (intervalIntegrable_iff.mpr
    (hi.mono_set uIoc_subset_uIcc)) hpath ?_ hstart
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
  exact hvel s hs (X s)

/-- A bounded error along a numerical trajectory costs the error times the
travel time. Spatial control is needed on the interior of a single ball. -/
theorem speed_path_nearby_approx {ε : ℝ} {v : ℝ → ℝ × ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hX : ContinuousOn X (uIcc s₀ s₁)) (hi : IntervalIntegrable v volume s₀ s₁)
    (hpath : ∀ s ∈ uIcc s₀ s₁, X s - X s₀ = ∫ u in s₀..s, v u)
    (happrox : ∀ᵐ s ∂volume.restrict (uIcc s₀ s₁), ‖v s - V s (X s)‖ ≤ ε)
    (hspeed : ∀ᵐ s, ∀ y, (s, y) ∈ ball (s₁, x) (4 * r) → ‖V s y‖ ≤ M)
    (htime : dist s₀ s₁ < 4 * r) (hδ : δ ≤ 4 * r)
    (hstart : (M + ε) * dist s₀ s₁ + dist (X s₀) x < δ) :
    dist (X s₁) x < δ := by
  refine speed_path_nearby_ae (add_nonneg hM hε) hX hi hpath ?_ hstart
  filter_upwards [happrox, ae_restrict_of_ae hspeed, ae_restrict_mem measurableSet_uIcc]
    with s hs hv hmem
  intro hy
  have hball : (s, X s) ∈ ball (s₁, x) (4 * r) := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((Real.dist_right_le_of_mem_uIcc hmem).trans_lt htime) (hy.trans_le hδ)
  have hdiff := (norm_sub_norm_le (v s) (V s (X s))).trans hs
  linarith only [hdiff, hv (X s) hball]

/-- If an anchor is good and the observation time is in its tube, its averaged
trajectory separates the anchor from the singular point z at that time. -/
def avoidsInTube (U : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) (β c r : ℝ)
    (w z : ℝ × ℝ × ℝ) : Prop :=
  dist w.1 z.1 < c * r ^ β → ∃ X : ℝ → ℝ × ℝ, X w.1 = w.2 ∧
    ContinuousOn X (uIcc w.1 z.1) ∧
    IntegrableOn (fun s => U r s (X s)) (uIcc w.1 z.1) ∧
    (∀ s ∈ uIcc w.1 z.1, X s - X w.1 = ∫ u in w.1..s, U r u (X u)) ∧
    c * r ≤ dist (X z.1) z.2

/-- Separation under a trajectory whose velocity differs from the prescribed
field by at most ε at almost every time on the traveled interval. -/
def avoidsInTubeApprox (U : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ) (β c r ε : ℝ)
    (w z : ℝ × ℝ × ℝ) : Prop :=
  dist w.1 z.1 < c * r ^ β → ∃ X v : ℝ → ℝ × ℝ, X w.1 = w.2 ∧
    ContinuousOn X (uIcc w.1 z.1) ∧
    IntervalIntegrable v volume w.1 z.1 ∧
    (∀ s ∈ uIcc w.1 z.1, X s - X w.1 = ∫ u in w.1..s, v u) ∧
    (∀ᵐ s ∂volume.restrict (uIcc w.1 z.1), ‖v s - U r s (X s)‖ ≤ ε) ∧
    c * r ≤ dist (X z.1) z.2

theorem avoidsInTube.toApprox {w : ℝ × ℝ × ℝ} (hg : avoidsInTube U β c r w z) :
    avoidsInTubeApprox U β c r 0 w z := by
  intro ht
  obtain ⟨X, hi, hc, hint, hpath, hsep⟩ := hg ht
  exact ⟨X, fun s => U r s (X s), hi, hc,
    intervalIntegrable_iff.mpr (hint.mono_set uIoc_subset_uIcc),
    hpath, Eventually.of_forall (by intro s; simp), hsep⟩

/-- The quantitative reduction from a moving cylinder to a product-metric ball. -/
theorem speed_anchor_ball_approx {ε : ℝ} (hβ : β ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hc : 0 < c)
    (hsmall : (M + ε + 1) * δ ≤ min 1 c * r)
    (hspeed : ∀ᵐ s, ∀ y, (s, y) ∈ ball z (4 * r) → ‖U r s y‖ ≤ M)
    (hgood : ∀ w ∈ ball z r, w ∉ B → avoidsInTubeApprox U β c r ε w z) :
    ball z δ ⊆ B := by
  intro w hw
  have hw' := mem_ball.mp hw
  rw [Prod.dist_eq, max_lt_iff] at hw'
  obtain ⟨ht, hx⟩ := hw'
  have hd : 0 < δ := dist_nonneg.trans_lt ht
  have hδ : δ ≤ min 1 c * r :=
    (le_mul_of_one_le_left hd.le (by linarith only [hM, hε] : 1 ≤ M + ε + 1)).trans hsmall
  have hδr := hδ.trans (mul_le_mul_of_nonneg_right (min_le_left 1 c) hr.le)
  rw [one_mul] at hδr
  have hδc := hδ.trans (mul_le_mul_of_nonneg_right (min_le_right 1 c) hr.le)
  have hpow : r ≤ r ^ β := by
    exact (Real.rpow_one r).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hr hr1 hβ)
  by_contra hbad
  obtain ⟨X, v, hinit, hcont, hInt, hpath, happrox, hsep⟩ :=
    hgood w (ball_subset_ball hδr hw) hbad
      (ht.trans_le (hδc.trans (mul_le_mul_of_nonneg_left hpow hc.le)))
  have hstart : (M + ε) * dist w.1 z.1 + dist (X w.1) z.2 < min 1 c * r := by
    rw [hinit]
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ht.le (add_nonneg hM hε)) hx).trans_le
      (by linarith only [hsmall])
  have h₄ : r ≤ 4 * r := by linarith
  have hδ₄ : min 1 c * r ≤ 4 * r := by
    exact (mul_le_mul_of_nonneg_right ((min_le_left 1 c).trans
      (by norm_num : (1 : ℝ) ≤ 4)) hr.le)
  have hlt := speed_path_nearby_approx hM hε hcont hInt hpath happrox
    (x := z.2) (r := r) hspeed (ht.trans_le (hδr.trans h₄)) hδ₄ hstart
  exact not_lt_of_ge hsep
    (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right 1 c) hr.le))

theorem speed_anchor_ball (hβ : β ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hsmall : (M + 1) * δ ≤ min 1 c * r)
    (hspeed : ∀ s y, (s, y) ∈ ball z (4 * r) → ‖U r s y‖ ≤ M)
    (hgood : ∀ w ∈ ball z r, w ∉ B → avoidsInTube U β c r w z) :
    ball z δ ⊆ B := by
  refine speed_anchor_ball_approx hβ hr hr1 hM le_rfl hc ?_ (Eventually.of_forall hspeed) ?_
  · simpa only [add_zero] using hsmall
  · exact fun w hw hbad => (hgood w hw hbad).toApprox

/-- Uniform logarithmic speeds give a covering statement at every anchor. -/
theorem speed_log_anchors_approx {ε : ℝ} {A : Set (ℝ × ℝ × ℝ)} {Bad : ℝ → Set (ℝ × ℝ × ℝ)}
    (hβ : β ≤ 1) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hc : 0 < c)
    (hspeed : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ A, ∀ᵐ s, ∀ y,
      (s, y) ∈ ball z (4 * r) → ‖U r s y‖ ≤ M * Real.log (Real.exp 1 / r))
    (hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ A, ∀ w ∈ ball z r,
      w ∉ Bad r → avoidsInTubeApprox U β c r ε w z) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      thickening (k * r / Real.log (Real.exp 1 / r)) A ⊆ Bad r := by
  let k := min (1 : ℝ) c / (M + ε + 1)
  have hk : 0 < k := by unfold k; positivity
  have hm : (M + ε + 1) * k = min 1 c := mul_div_cancel₀ _ (by positivity)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hspeed, hgood, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with r hspeedR hgoodR hr
  have hrpos : 0 < r := hr.1
  have hrone : r ≤ 1 := hr.2.le
  let L := Real.log (Real.exp 1 / r)
  have hL : 1 ≤ L := by
    have hexp : Real.exp 1 ≤ Real.exp 1 / r :=
      (le_div_iff₀ hrpos).mpr (mul_le_of_le_one_right (Real.exp_pos _).le hrone)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _) hexp)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsmall : (M * L + ε + 1) * (k * r / L) ≤ min 1 c * r := by
    rw [← mul_div_assoc, div_le_iff₀ hLpos]
    calc
      _ ≤ (M * L + ε * L + L) * (k * r) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hL, mul_le_mul_of_nonneg_left hL hε])
          (by positivity)
      _ = (M + ε + 1) * k * r * L := by ring
      _ = _ := by rw [hm]
  intro w hw
  obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp hw
  exact speed_anchor_ball_approx hβ hrpos hrone (mul_nonneg hM hLpos.le) hε hc hsmall
    (hspeedR z hz) (hgoodR z hz) (mem_ball.mpr hdist)

theorem speed_log_anchors {A : Set (ℝ × ℝ × ℝ)} {Bad : ℝ → Set (ℝ × ℝ × ℝ)}
    (hβ : β ≤ 1) (hM : 0 ≤ M) (hc : 0 < c)
    (hspeed : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ A, ∀ s y,
      (s, y) ∈ ball z (4 * r) → ‖U r s y‖ ≤ M * Real.log (Real.exp 1 / r))
    (hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ A, ∀ w ∈ ball z r,
      w ∉ Bad r → avoidsInTube U β c r w z) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      thickening (k * r / Real.log (Real.exp 1 / r)) A ⊆ Bad r := by
  refine speed_log_anchors_approx (U := U) hβ hM le_rfl hc ?_ ?_
  · filter_upwards [hspeed] with r hr
    intro z hz
    exact Eventually.of_forall (hr z hz)
  · filter_upwards [hgood] with r hr
    intro z hz w hw hbad
    exact (hr z hz w hw hbad).toApprox

/-- On any layer with bounded local speeds, the logarithm disappears. -/
theorem speed_local_anchors_approx {ε : ℝ} {Bad : ℝ → Set (ℝ × ℝ × ℝ)}
    (hβ : β ≤ 1) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hc : 0 < c)
    (hspeed : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ s, ∀ y, (s, y) ∈ ball z (4 * r) → ‖U r s y‖ ≤ M)
    (hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w ∈ ball z r, w ∉ Bad r → avoidsInTubeApprox U β c r ε w z) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball z (k * r) ⊆ Bad r := by
  let k := min (1 : ℝ) c / (M + ε + 1)
  have hm : (M + ε + 1) * k = min 1 c := mul_div_cancel₀ _ (by positivity)
  refine ⟨k, by unfold k; positivity, ?_⟩
  filter_upwards [hspeed, hgood, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with r hspeedR hgoodR hr
  exact speed_anchor_ball_approx hβ hr.1 hr.2.le hM hε hc
    (by rw [← mul_assoc, hm]) hspeedR hgoodR

theorem speed_local_anchors {Bad : ℝ → Set (ℝ × ℝ × ℝ)}
    (hβ : β ≤ 1) (hM : 0 ≤ M) (hc : 0 < c)
    (hspeed : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s y, (s, y) ∈ ball z (4 * r) → ‖U r s y‖ ≤ M)
    (hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w ∈ ball z r, w ∉ Bad r → avoidsInTube U β c r w z) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ball z (k * r) ⊆ Bad r := by
  refine speed_local_anchors_approx (U := U) hβ hM le_rfl hc ?_ ?_
  · filter_upwards [hspeed] with r hr
    exact Eventually.of_forall hr
  · filter_upwards [hgood] with r hr
    intro w hw hbad
    exact (hr w hw hbad).toApprox

/-- A local neighborhood of bounded speed from an eventual upper bound on the
density, with no uniform threshold radius assumed across different anchors. -/
theorem speed_local_at (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hgap : 3 - β + 3 * γ + σ ≤ ℓ)
    (hdens : ∀ᶠ R : ℝ in 𝓝[>] 0, μ (ball z (10 * R)) ≤ ENNReal.ofReal (R ^ ℓ))
    (hjump : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      (∫ s in Icc u (u + R), ‖speedJump U R s y‖ ^ 2) ≤
        C * R ^ (β - 2) * μ.real (ball z (10 * R)))
    (hspike : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
      ‖speedJump U R s y - speedJump U R s' y‖ ≤ C * R ^ (-1 - σ) * |s - s'|)
    (hlog : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ‖U R u y‖ ≤ C * Real.log (Real.exp 1 / R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ s y, (s, y) ∈ ball z (4 * R) → ‖U R s y‖ ≤ M := by
  obtain ⟨a, ha, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hdens.and (hjump.and (hspike.and hlog)))
  let r₁ := min 1 a
  have hr₁ : 0 < r₁ := lt_min zero_lt_one (mem_Ioi.mp ha)
  have hsmall (R : ℝ) (hR : 0 < R) (hRs : R < r₁) : R ∈ Ioo 0 a :=
    ⟨hR, hRs.trans_le (min_le_right _ _)⟩
  let M₀ := C * Real.log (Real.exp 1 / (r₁ / 2))
  have hlarge : ∀ R, r₁ / 2 ≤ R → R < r₁ → ∀ s y, (s, y) ∈ ball z (4 * R) →
      ‖U R s y‖ ≤ M₀ := by
    intro R hR hRs s y hsy
    have hRpos : 0 < R := (half_pos hr₁).trans_le hR
    have hle := (hs (hsmall R hRpos hRs)).2.2.2 s y hsy
    exact hle.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left
        (Real.exp_pos _).le (half_pos hr₁) hR)) hC)
  let M := M₀ + (2 * C + 1) * r₁ ^ γ / (2 ^ γ - 1)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₁] with R hR
  intro s y hsy
  refine le_trans ?_ (le_max_left M 0)
  exact speed_bound (min_le_left 1 a) hC hσ hγ hgap
    (fun R hR hRs => (hs (hsmall R hR hRs)).1)
    (fun R hR hRs => (hs (hsmall R hR hRs)).2.1)
    (fun R hR hRs => (hs (hsmall R hR hRs)).2.2.1)
    hlarge hR.1 hR.2 hsy

/-- Local speeds for merely measurable time representatives. At a fixed
radius, almost every starting time admits a common choice of good times for all
spatial centers. No time-null set shared by an uncountable family of radii
is needed. The Lipschitz function F is a representative of the jump alone. -/
theorem speed_local_at_ae (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hγ : 0 < γ)
    (hgap : 3 - β + 3 * γ + σ ≤ ℓ)
    (hdens : ∀ᶠ R : ℝ in 𝓝[>] 0, μ (ball z (10 * R)) ≤ ENNReal.ofReal (R ^ ℓ))
    (hjump : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      (∫ s in Icc u (u + R), ‖speedJump U R s y‖ ^ 2) ≤
        C * R ^ (β - 2) * μ.real (ball z (10 * R)))
    (hspike : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u, y) ∈ ball z (4 * R) →
      ∃ F : ℝ → ℝ × ℝ, F u = speedJump U R u y ∧
        (∀ᵐ s ∂volume.restrict (Icc u (u + R)), F s = speedJump U R s y) ∧
        ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
          ‖F s - F s'‖ ≤ C * R ^ (-1 - σ) * |s - s'|)
    (hlog : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u, y) ∈ ball z (4 * R) →
      ‖U R u y‖ ≤ C * Real.log (Real.exp 1 / R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ s, ∀ y, (s, y) ∈ ball z (4 * R) → ‖U R s y‖ ≤ M := by
  obtain ⟨a, ha, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hdens.and (hjump.and (hspike.and hlog)))
  let r₁ := min 1 a
  have hr₁ : 0 < r₁ := lt_min zero_lt_one (mem_Ioi.mp ha)
  let P (R u : ℝ) := ∀ y : ℝ × ℝ, (u, y) ∈ ball z (4 * R) →
    ‖speedJump U R u y‖ ≤ (2 * C + 1) * R ^ γ ∧
    ‖U R u y‖ ≤ C * Real.log (Real.exp 1 / R)
  have hP (R : ℝ) (hR : 0 < R) (hRs : R < r₁) : ∀ᵐ u, P R u := by
    have hmem : R ∈ Ioo 0 a := ⟨hR, hRs.trans_le (min_le_right _ _)⟩
    obtain ⟨hd, hj, hS, hL⟩ := hs hmem
    filter_upwards [hS, hL] with u hu hu'
    intro y hy
    obtain ⟨F, he, he', hlip⟩ := hu y hy
    refine ⟨?_, hu' y hy⟩
    rw [← he]
    refine speed_jump_decay_for hR (hRs.le.trans (min_le_left _ _)) hC hσ hγ hgap hd ?_ hlip
    apply le_trans _ (hj u y hy)
    exact (integral_congr_ae (he'.mono fun _ hh => by rw [hh])).le
  let M₀ := C * Real.log (Real.exp 1 / (r₁ / 2))
  let M := M₀ + (2 * C + 1) * r₁ ^ γ / (2 ^ γ - 1)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₁] with R hR
  have hRpos : 0 < R := hR.1
  have hd : ∀ᵐ s, ∀ n : ℕ, 2 ^ n * R < r₁ → P (2 ^ n * R) s := by
    rw [ae_all_iff]
    intro n
    by_cases hi : 2 ^ n * R < r₁
    · exact (hP _ (by positivity) hi).mono fun _ hp _ => hp
    · exact Eventually.of_forall fun _ hm => (hi hm).elim
  filter_upwards [hd] with s hsr
  intro y hsy
  refine le_trans ?_ (le_max_left M 0)
  refine speed_bound_of_chain (M := M₀) (by positivity : 0 ≤ 2 * C + 1)
    hγ ?_ ?_ hR.1 hR.2 hsy
  · rintro R' _ hlt ⟨j, rfl⟩ hnear
    exact (hsr j hlt y hnear).1
  · rintro R' hge hlt ⟨j, rfl⟩ hnear
    exact (hsr j hlt y hnear).2.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left
        (Real.exp_pos _).le (half_pos hr₁) hge)) hC)

end Tube

section Averaging

variable {A : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ × ℝ}
  {Ω : Set (ℝ × ℝ × ℝ)}

/-- The physical spatial average. The time variable is left unchanged. -/
def speedAverage (A : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ)
    (f : ℝ → ℝ × ℝ → ℝ × ℝ) (R t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ∫ y, A R x y • f t y

/-- Weights need not be radial. The two ball cutoffs in the definition are
local in space, so the same formula applies to a periodic lift. -/
def speedWeight (K : ℝ) (A : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ x : ℝ × ℝ, Integrable (A R x) ∧ (∫ y, A R x y) = 1 ∧
    (∀ y, y ∉ ball x R → A R x y = 0) ∧
    ∀ y, 0 ≤ A R x y ∧ A R x y ≤ K / R ^ 2

/-- An explicit weight with the sharp height for a square. These weights
witness the normalization and support conditions without smoothness. -/
def speedSquareWeight (R : ℝ) (x : ℝ × ℝ) : ℝ × ℝ → ℝ :=
  (ball x R).indicator (fun _ => (1 / 4 : ℝ) / R ^ 2)

theorem speedWeight_square : speedWeight (1 / 4) speedSquareWeight := by
  intro R hR x
  have hvol : volume.real (ball x R) = (2 * R) * (2 * R) := by
    rw [← ball_prod_same x.1 x.2, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_ball hR.le, Real.volume_real_ball hR.le]
  have hi : IntegrableOn (fun _ : ℝ × ℝ => (1 / 4 : ℝ) / R ^ 2) (ball x R) :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨hi.integrable_indicator measurableSet_ball, ?_, ?_, ?_⟩
  · unfold speedSquareWeight
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hvol]
    field_simp
    norm_num
  · exact fun _ hy => Set.indicator_of_notMem hy _
  · intro y
    by_cases hy : y ∈ ball x R
    · rw [speedSquareWeight, Set.indicator_of_mem hy]
      exact ⟨by positivity, le_rfl⟩
    · rw [speedSquareWeight, Set.indicator_of_notMem hy]
      exact ⟨le_rfl, by positivity⟩

private theorem speed_weight_ball (hK : 0 ≤ K) (hw : speedWeight K A)
    {R : ℝ} (hr : 0 < r) (hR : R ∈ Icc r (2 * r))
    (hv : IntegrableOn (f t) (ball x (2 * r))) :
    IntegrableOn (A R x) (ball x (2 * r)) ∧
    IntegrableOn (fun y => A R x y • f t y) (ball x (2 * r)) ∧
    (∫ y in ball x (2 * r), A R x y) = 1 ∧
    (∀ y ∈ ball x (2 * r), 0 ≤ A R x y ∧ A R x y ≤ K / r ^ 2) ∧
    speedAverage A f R t x = ∫ y in ball x (2 * r), A R x y • f t y := by
  have hRp := hr.trans_le hR.1
  obtain ⟨hi, h1, hs, hbd⟩ := hw R hRp x
  have hs' (y) (hy : y ∉ ball x (2 * r)) : A R x y = 0 :=
    hs y fun h => hy (ball_subset_ball hR.2 h)
  have hb (y) : ‖A R x y‖ ≤ K / R ^ 2 := by
    rw [Real.norm_of_nonneg (hbd y).1]
    exact (hbd y).2
  refine ⟨hi.integrableOn, ?_, ?_, ?_, ?_⟩
  · exact hv.integrable.bdd_smul _ hi.integrableOn.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  · exact (setIntegral_eq_integral_of_forall_compl_eq_zero hs').trans h1
  · intro y _
    exact ⟨(hbd y).1, (hbd y).2.trans
      (div_le_div_of_nonneg_left hK (by positivity)
        (pow_le_pow_left₀ hr.le hR.1 2))⟩
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hs' y hy, zero_smul]

/-- The local L¹ norm of oscillation about a constant controls the difference
of any weighted average at a comparable radius from that constant. -/
theorem speed_average_sub {R : ℝ} (hK : 0 ≤ K) (hw : speedWeight K A)
    (hr : 0 < r) (hR : R ∈ Icc r (2 * r))
    (hv : IntegrableOn (f t) (ball x (2 * r))) (b : ℝ × ℝ) :
    ‖speedAverage A f R t x - b‖ ≤
      K / r ^ 2 * ∫ y in ball x (2 * r), ‖f t y - b‖ := by
  let B := ball x (2 * r)
  obtain ⟨ha, hav, h1, hah, he⟩ := speed_weight_ball hK hw hr hR hv
  have hi : IntegrableOn (fun y => A R x y • b) B := ha.integrable.smul_const _
  have hm : IntegrableOn (fun y => ‖f t y - b‖) B :=
    (hv.integrable.sub (integrableOn_const (C := b) measure_ball_lt_top.ne)).norm
  have hdiff : speedAverage A f R t x - b = ∫ y in B, A R x y • (f t y - b) := by
    simp_rw [smul_sub]
    rw [integral_sub hav.integrable hi.integrable, integral_smul_const, h1, one_smul, he]
  rw [hdiff, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hm.integrable.const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball (x := x) (ε := 2 * r))] with y hy
  have h := hah y hy
  rw [norm_smul, Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)

/-- Logarithmic control from a uniform spatial L¹ oscillation bound and a
single local L¹ velocity bound. The size of the spatial ball is fixed at the
coarse end of the telescoping chain. -/
theorem speed_average_log {D : ℝ} (hK : 0 ≤ K) (hw : speedWeight K A)
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hv : IntegrableOn (f t) (ball x 2))
    (hbase : (∫ y in ball x 2, ‖f t y‖) ≤ M)
    (hosc : ∀ R, 0 < R → R < 1 →
      (∫ y in ball x (2 * R), ‖f t y - speedAverage A f R t x‖) ≤ D * R ^ 2)
    (hr : 0 < r) (hr1 : r < 1) :
    ‖speedAverage A f r t x‖ ≤
      (4 * K * M + K * D / Real.log 2) * Real.log (Real.exp 1 / r) := by
  have hsub (R : ℝ) (hR : R < 1) : ball x (2 * R) ⊆ ball x 2 :=
    ball_subset_ball (by linarith only [hR])
  refine speed_log_bound (mul_nonneg hK hD) (by positivity) ?_ ?_ hr hr1
  · intro R hR hlt
    rw [speedJump, norm_sub_rev]
    have hu : 2 * R ∈ Icc R (2 * R) := ⟨by linarith, le_rfl⟩
    refine (speed_average_sub hK hw hR hu (hv.mono_set (hsub R hlt)) _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hosc R hR hlt) (by positivity)).trans_eq
      (by field_simp)
  · intro R hR hlt
    have hRp : 0 < R := by linarith
    have hu : R ∈ Icc R (2 * R) := ⟨le_rfl, by linarith⟩
    have hb := speed_average_sub hK hw hRp hu (hv.mono_set (hsub R hlt)) 0
    simp only [sub_zero] at hb
    have hloc : (∫ y in ball x (2 * R), ‖f t y‖) ≤ M :=
      (setIntegral_mono_set hv.integrable.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun _ hy => hsub R hlt hy)).trans hbase
    have hcoef : K / R ^ 2 ≤ 4 * K := by
      rw [div_le_iff₀ (by positivity : 0 < R ^ 2)]
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hR 2
      linarith only [mul_le_mul_of_nonneg_left hsq hK]
    exact hb.trans ((mul_le_mul_of_nonneg_left hloc (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef hM))

/-- The jump for a genuine pair of averages, with the square-integrable
fractional difference kernel measured in the product metric. -/
theorem speed_average_jump (hβ : 0 ≤ β) (hr : 0 < r)
    (hK : 0 ≤ K) (hw : speedWeight K A)
    (hv : IntegrableOn (f t) (ball x (2 * r)))
    (hi : ∀ᵐ y ∂volume.restrict (ball x (2 * r)), Integrable (speedKernel β (f t) y))
    (hE : IntegrableOn (speedEnergy β (f t)) (ball x (2 * r))) :
    ‖speedJump (speedAverage A f) r t x‖ ^ 2 ≤
      K ^ 2 * 4 ^ (2 + β) * r ^ (β - 2) *
        ∫ y in ball x (2 * r), speedEnergy β (f t) y := by
  have hr2 : r ≤ 2 * r := by linarith
  obtain ⟨ha, hav, ha1, hah, he⟩ := speed_weight_ball hK hw hr (left_mem_Icc.mpr hr2) hv
  obtain ⟨hb, hbv, hb1, hbh, he'⟩ := speed_weight_ball hK hw hr (right_mem_Icc.mpr hr2) hv
  rw [speedJump, he, he']
  exact speed_spatial_jump hβ hr hK ha hb hav hbv ha1 hb1 hah hbh hi hE

/-- The kernel as a function of a space-time point and a second spatial point. -/
def speedPair (β : ℝ) (f : ℝ → ℝ × ℝ → ℝ × ℝ)
    (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  speedKernel β (f p.1.1) p.1.2 p.2

/-- The unnormalized Euclidean kernel. The two velocity components are squared
separately and the spatial length is Euclidean. -/
def speedPlanePair (β : ℝ) (f : ℝ → ℝ × ℝ → ℝ × ℝ)
    (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  let d := f p.1.1 p.1.2 - f p.1.1 p.2
  let h := p.1.2 - p.2
  (d.1 ^ 2 + d.2 ^ 2) / Real.sqrt (h.1 ^ 2 + h.2 ^ 2) ^ (2 + β)

private theorem speed_sq_bounds (w : ℝ × ℝ) :
    ‖w‖ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |w.1| |w.2| with h | h
  · have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at hs
    rw [max_eq_right h, mul_pow, sq_abs]
    constructor <;> linarith only [hs, sq_nonneg w.1, sq_nonneg w.2]
  · have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at hs
    rw [max_eq_left h, mul_pow, sq_abs]
    constructor <;> linarith only [hs, sq_nonneg w.1, sq_nonneg w.2]

/-- A finite Euclidean velocity energy suffices for the product metric. -/
theorem speedPair_le_plane (hβ : 0 ≤ β) (f : ℝ → ℝ × ℝ → ℝ × ℝ)
    (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) :
    speedPair β f p ≤ 2 ^ (2 + β) * speedPlanePair β f p := by
  rcases p with ⟨⟨s, y⟩, w⟩
  by_cases he : y = w
  · subst w
    simp [speedPair, speedKernel, speedPlanePair]
  let d := f s y - f s w
  let h := y - w
  let L := Real.sqrt (h.1 ^ 2 + h.2 ^ 2)
  have hdist : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hL : 0 < L := hdist.trans_le
    ((Real.le_sqrt hdist.le (by positivity)).mpr (speed_sq_bounds h).1)
  have hupper : L ≤ 2 * ‖h‖ :=
    (Real.sqrt_le_left (by positivity)).mpr (speed_sq_bounds h).2
  have hp := Real.rpow_le_rpow hL.le hupper (by linarith : 0 ≤ 2 + β)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hdist.le] at hp
  change ‖d‖ ^ 2 / dist y w ^ (2 + β) ≤
    2 ^ (2 + β) * ((d.1 ^ 2 + d.2 ^ 2) / L ^ (2 + β))
  rw [dist_eq_norm, ← mul_div_assoc]
  refine (div_le_div_iff₀ (Real.rpow_pos_of_pos hdist _) (Real.rpow_pos_of_pos hL _)).mpr ?_
  exact (mul_le_mul (speed_sq_bounds d).1 hp (by positivity) (by positivity)).trans_eq
    (by unfold h; ring)

theorem speedPair_integrable_of_plane (hβ : 0 ≤ β)
    (hf : Measurable (Function.uncurry f))
    (hp : IntegrableOn (speedPlanePair β f) (Ω ×ˢ univ)) :
    IntegrableOn (speedPair β f) (Ω ×ˢ univ) := by
  have hm : Measurable (speedPair β f) := by
    have h₁ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => f p.1.1 p.1.2) :=
      hf.comp measurable_fst
    have h₂ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => f p.1.1 p.2) :=
      hf.comp (measurable_fst.fst.prodMk measurable_snd)
    exact ((h₁.sub h₂).norm.pow_const (2 : ℕ)).div
      ((measurable_fst.snd.dist measurable_snd).pow_const (2 + β))
  refine (hp.integrable.const_mul ((2 : ℝ) ^ (2 + β))).mono' hm.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro p
  have hnonneg : 0 ≤ speedPair β f p := speedKernel_nonneg _ _ _ _
  rw [Real.norm_of_nonneg hnonneg]
  exact speedPair_le_plane hβ f p

/-- Cut off the first space-time variable, retaining the entire nonlocal tail. -/
def speedDensity (β : ℝ) (f : ℝ → ℝ × ℝ → ℝ × ℝ)
    (Ω : Set (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ → ℝ :=
  Ω.indicator (fun z => speedEnergy β (f z.1) z.2)

theorem speedDensity_nonneg (β : ℝ) (f : ℝ → ℝ × ℝ → ℝ × ℝ)
    (Ω : Set (ℝ × ℝ × ℝ)) (z : ℝ × ℝ × ℝ) : 0 ≤ speedDensity β f Ω z := by
  exact Set.indicator_nonneg (fun _ _ => speedEnergy_nonneg _ _ _) _

theorem speedDensity_integrable (hΩ : MeasurableSet Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ)) :
    Integrable (speedDensity β f Ω) := by
  have hpi : Integrable (speedPair β f)
      ((volume.restrict Ω).prod (volume : Measure (ℝ × ℝ))) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hp
  have hE : IntegrableOn (fun q : ℝ × ℝ × ℝ => speedEnergy β (f q.1) q.2) Ω :=
    hpi.integral_prod_left
  exact hE.integrable_indicator hΩ

theorem speedDensity_finite (hΩ : MeasurableSet Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ)) :
    IsFiniteMeasure (speedMass (speedDensity β f Ω)) :=
  speedMass_finite (speedDensity_integrable hΩ hp) (speedDensity_nonneg β f Ω)

/-- Integrated estimate in the exact form used by speed_jump_decay. Its input
is an integrable difference kernel on a region containing the enlarged ball. -/
theorem speed_average_integrated (hβ : 0 ≤ β) (hr : 0 < r)
    (hK : 0 ≤ K) (hw : speedWeight K A)
    (hΩ : MeasurableSet Ω) (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ))
    (hΩz : ball z (10 * r) ⊆ Ω) (hnear : (t, x) ∈ ball z (4 * r))
    (hv : ∀ᵐ s ∂volume.restrict (Icc t (t + r)), IntegrableOn (f s) (ball x (2 * r))) :
    (∫ s in Icc t (t + r), ‖speedJump (speedAverage A f) r s x‖ ^ 2) ≤
      K ^ 2 * 4 ^ (2 + β) * r ^ (β - 2) *
        (speedMass (speedDensity β f Ω)).real (ball z (10 * r)) := by
  let I := Icc t (t + r)
  let B := ball x (2 * r)
  let ν := (volume.restrict I).prod (volume.restrict B)
  have hsub : I ×ˢ B ⊆ Ω := (speed_cylinder_subset hr hnear).trans hΩz
  have hi : Integrable (speedPair β f) (ν.prod (volume : Measure (ℝ × ℝ))) := by
    unfold ν
    rw [Measure.prod_restrict, Measure.restrict_prod_eq_prod_univ]
    exact hp.mono_set (Set.prod_mono hsub (Subset.refl _))
  have hki : ∀ᵐ p ∂ν, Integrable (speedKernel β (f p.1) p.2) := hi.prod_right_ae
  have hei : Integrable (fun p => speedEnergy β (f p.1) p.2) ν := hi.integral_prod_left
  have hkd : ∀ᵐ s ∂volume.restrict I, ∀ᵐ y ∂volume.restrict B,
      Integrable (speedKernel β (f s) y) := Measure.ae_ae_of_ae_prod hki
  have hed : ∀ᵐ s ∂volume.restrict I, IntegrableOn (speedEnergy β (f s)) B :=
    hei.prod_right_ae
  refine speed_integrated_jump (speedDensity_integrable hΩ hp) (speedDensity_nonneg β f Ω)
    hr (by positivity) hnear ?_
  filter_upwards [hv, hkd, hed, ae_restrict_mem (measurableSet_Icc (a := t) (b := t + r))]
    with s hvs hks hes hs
  have hd : (∫ y in B, speedDensity β f Ω (s, y)) = ∫ y in B, speedEnergy β (f s) y := by
    refine setIntegral_congr_fun measurableSet_ball ?_
    intro y hy
    exact Set.indicator_of_mem (hsub (show (s, y) ∈ I ×ˢ B from ⟨hs, hy⟩)) _
  rw [hd]
  exact speed_average_jump hβ hr hK hw hvs hks hes


open Filter Topology

theorem speed_average_integrated_at (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hw : speedWeight K A) (hΩ : IsOpen Ω) (hz : z ∈ Ω)
    (hv : IntegrableOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2) Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ))
    (hc : K ^ 2 * 4 ^ (2 + β) ≤ C) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      (∫ s in Icc u (u + R), ‖speedJump (speedAverage A f) R s y‖ ^ 2) ≤
        C * R ^ (β - 2) * (speedMass (speedDensity β f Ω)).real (ball z (10 * R)) := by
  obtain ⟨a, ha, hab⟩ := Metric.isOpen_iff.mp hΩ z hz
  filter_upwards [Ioo_mem_nhdsGT (show 0 < a / 10 by positivity)] with R hR
  intro u y huy
  have hsub : ball z (10 * R) ⊆ Ω :=
    (ball_subset_ball (by linarith only [hR.2] : 10 * R ≤ a)).trans hab
  have hv' : IntegrableOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2)
      (Icc u (u + R) ×ˢ ball y (2 * R))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    hv.mono_set ((speed_cylinder_subset hR.1 huy).trans hsub)
  rw [IntegrableOn, ← Measure.prod_restrict] at hv'
  have hRpos : 0 < R := hR.1
  refine (speed_average_integrated hβ hR.1 hK hw hΩ.measurableSet hp hsub huy
    hv'.prod_right_ae).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    measureReal_nonneg

/-- Single-anchor form of the local estimate for a spatial average. The
difference-kernel and velocity hypotheses are on one enlarged region. The
density hypothesis can then be obtained using that same finite measure at
almost every center for Hausdorff measure of any dimension above ℓ. -/
theorem speed_average_local_at (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hw : speedWeight K A) (hΩ : IsOpen Ω) (hz : z ∈ Ω)
    (hv : IntegrableOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2) Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ))
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hgap : 3 - β + σ < ℓ)
    (hdens : ∀ᶠ R : ℝ in 𝓝[>] 0,
      speedMass (speedDensity β f Ω) (ball z (10 * R)) ≤ ENNReal.ofReal (R ^ ℓ))
    (hspike : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
      ‖speedJump (speedAverage A f) R s y - speedJump (speedAverage A f) R s' y‖ ≤
        C * R ^ (-1 - σ) * |s - s'|)
    (hlog : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ (u : ℝ) (y : ℝ × ℝ), (u, y) ∈ ball z (4 * R) →
      ‖speedAverage A f R u y‖ ≤ C * Real.log (Real.exp 1 / R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ s y, (s, y) ∈ ball z (4 * R) →
      ‖speedAverage A f R s y‖ ≤ M := by
  let C' := max C (K ^ 2 * 4 ^ (2 + β))
  have hcc : C ≤ C' := le_max_left _ _
  have hkc : K ^ 2 * 4 ^ (2 + β) ≤ C' := le_max_right _ _
  let γ := (ℓ + β - 3 - σ) / 3
  have hγ : 0 < γ := by unfold γ; linarith only [hgap]
  have hgap' : 3 - β + 3 * γ + σ ≤ ℓ := by unfold γ; linarith
  refine speed_local_at (hC.trans hcc) hσ hγ hgap' hdens ?_ ?_ ?_
  · exact speed_average_integrated_at hβ hK hw hΩ hz hv hp hkc
  · filter_upwards [hspike, self_mem_nhdsWithin] with R hS hR
    intro u y huy s hs s' hs'
    have hRpos : 0 < R := hR
    exact (hS u y huy s hs s' hs').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (by positivity)) (abs_nonneg _))
  · filter_upwards [hlog, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with R hL hR
    intro u y huy
    have hpos : 0 < R := hR.1
    have hlogpos : 0 ≤ Real.log (Real.exp 1 / R) :=
      Real.log_nonneg ((one_le_div hpos).mpr (hR.2.le.trans (Real.one_le_exp (by norm_num))))
    exact (hL u y huy).trans (mul_le_mul_of_nonneg_right hcc hlogpos)

/-- The averaged-speed estimate at almost every time, permitting changes of
representative on a null set depending on the radius. -/
theorem speed_average_local_at_ae (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hw : speedWeight K A) (hΩ : IsOpen Ω) (hz : z ∈ Ω)
    (hv : IntegrableOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2) Ω)
    (hp : IntegrableOn (speedPair β f) (Ω ×ˢ univ))
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hgap : 3 - β + σ < ℓ)
    (hdens : ∀ᶠ R : ℝ in 𝓝[>] 0,
      speedMass (speedDensity β f Ω) (ball z (10 * R)) ≤ ENNReal.ofReal (R ^ ℓ))
    (hspike : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u, y) ∈ ball z (4 * R) →
      ∃ F : ℝ → ℝ × ℝ, F u = speedJump (speedAverage A f) R u y ∧
        (∀ᵐ s ∂volume.restrict (Icc u (u + R)), F s = speedJump (speedAverage A f) R s y) ∧
        ∀ s ∈ Icc u (u + R), ∀ s' ∈ Icc u (u + R),
          ‖F s - F s'‖ ≤ C * R ^ (-1 - σ) * |s - s'|)
    (hlog : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ u, ∀ y, (u, y) ∈ ball z (4 * R) →
      ‖speedAverage A f R u y‖ ≤ C * Real.log (Real.exp 1 / R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᵐ s, ∀ y, (s, y) ∈ ball z (4 * R) →
      ‖speedAverage A f R s y‖ ≤ M := by
  let C' := max C (K ^ 2 * 4 ^ (2 + β))
  have hcc : C ≤ C' := le_max_left _ _
  have hkc : K ^ 2 * 4 ^ (2 + β) ≤ C' := le_max_right _ _
  let γ := (ℓ + β - 3 - σ) / 3
  have hγ : 0 < γ := by unfold γ; linarith only [hgap]
  have hgap' : 3 - β + 3 * γ + σ ≤ ℓ := by unfold γ; linarith
  refine speed_local_at_ae (hC.trans hcc) hσ hγ hgap' hdens ?_ ?_ ?_
  · exact speed_average_integrated_at hβ hK hw hΩ hz hv hp hkc
  · filter_upwards [hspike, self_mem_nhdsWithin] with R hS hR
    filter_upwards [hS] with u hu
    intro y huy
    obtain ⟨F, he, he', hF⟩ := hu y huy
    refine ⟨F, he, he', ?_⟩
    intro s hs s' hs'
    have hRpos : 0 < R := hR
    exact (hF s hs s' hs').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (by positivity)) (abs_nonneg _))
  · filter_upwards [hlog, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with R hL hR
    filter_upwards [hL] with u hu
    intro y huy
    have hpos : 0 < R := hR.1
    have hlogpos : 0 ≤ Real.log (Real.exp 1 / R) :=
      Real.log_nonneg ((one_le_div hpos).mpr (hR.2.le.trans (Real.one_le_exp (by norm_num))))
    exact (hu y huy).trans (mul_le_mul_of_nonneg_right hcc hlogpos)

end Averaging

end PartialSQG
