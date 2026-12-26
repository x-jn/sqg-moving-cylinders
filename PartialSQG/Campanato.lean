/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CampanatoRep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From spatial Campanato estimates to regular space-time points

The comparison constants may depend independently on every time, center
and radius. The proof uses no choice of a measurable family of constants.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace Campanato

variable {q γ C R r s r₀ m : ℝ} {f : X → ℝ} {x y : X}

/-- First-moment majorant adapted to the comparison scale. -/
private theorem scaled_majorant (hq : 1 ≤ q) {a : ℝ} (ha : 0 < a) (z : ℝ) :
    |z| ≤ a + a ^ (1 - q) * |z| ^ q := by
  rcases le_total |z| a with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  calc
    |z| = |z| ^ (1 - q) * |z| ^ q := by
      rw [← Real.rpow_add (ha.trans_le h), sub_add_cancel, Real.rpow_one]
    _ ≤ a ^ (1 - q) * |z| ^ q := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha h (sub_nonpos.mpr hq)) (by positivity)
    _ ≤ _ := le_add_of_nonneg_left ha.le

/-- Reduction to the first moment on an open square. The integrability of the
original function is a conclusion, so its average is well defined. -/
theorem first_moment (hq : 1 ≤ q) (hf : Measurable f) (hr : 0 < r)
    (hi : IntegrableOn (fun y => |f y - m| ^ q) (ball x r))
    (h : (∫ y in ball x r, |f y - m| ^ q) ≤ C * r ^ (2 + γ * q)) :
    IntegrableOn f (ball x r) ∧
    (∫ y in ball x r, |f y - m|) ≤ (4 + C) * r ^ (2 + γ) := by
  let B := ball x r
  let a := r ^ γ
  have ha : 0 < a := Real.rpow_pos_of_pos hr _
  have h₁ : IntegrableOn (fun _ => a) B := integrableOn_const measure_ball_ne_top
  have h₂ := Integrable.const_mul hi (a ^ (1 - q))
  have hG : IntegrableOn (fun y => a + a ^ (1 - q) * |f y - m| ^ q) B :=
    Integrable.add h₁ h₂
  have hd : IntegrableOn (fun y => f y - m) B :=
    Integrable.mono' hG (hf.sub measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => scaled_majorant hq ha _)
  constructor
  · have hm : IntegrableOn (fun _ => m) B := integrableOn_const measure_ball_ne_top
    exact (Integrable.add hd hm).congr (ae_of_all _ fun y => sub_add_cancel (f y) m)
  calc
    _ ≤ ∫ y in B, a + a ^ (1 - q) * |f y - m| ^ q :=
      integral_mono (Integrable.abs hd) hG (fun _ => scaled_majorant hq ha _)
    _ = (2 * r)^2 * a + a ^ (1 - q) * (∫ y in B, |f y - m| ^ q) := by
      rw [integral_add h₁ h₂, setIntegral_const, smul_eq_mul, integral_const_mul,
        volume_open_square x hr]
    _ ≤ (2 * r)^2 * a + a ^ (1 - q) * (C * r ^ (2 + γ * q)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _
    _ = _ := by
      have he : a ^ (1 - q) * r ^ (2 + γ * q) = r ^ (2 + γ) := by
        unfold a
        rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
        congr 1
        ring
      calc
        _ = (2 * r)^2 * a + C * (a ^ (1 - q) * r ^ (2 + γ * q)) := by ring
        _ = _ := by
          rw [he, Real.rpow_add hr, Real.rpow_two]
          unfold a
          ring

private theorem mean_minus_constant (hf : IntegrableOn f (closedBall y s)) (hs : 0 < s) :
    mean f y s - m = (∫ z in closedBall y s, f z - m) / (2 * s)^2 := by
  have hm : IntegrableOn (fun _ => m) (closedBall y s) :=
    integrableOn_const measure_closedBall_lt_top.ne
  rw [mean, setAverage_eq, integral_sub hf hm, setIntegral_const,
    volume_closed_square y hs, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem mean_near_constant (hC : 0 ≤ C) (hr : 0 < r)
    (hs : r / 2 ≤ s) (hsub : closedBall y s ⊆ ball x (4 * r))
    (hf : IntegrableOn f (ball x (4 * r)))
    (h : (∫ z in ball x (4 * r), |f z - m|) ≤ C * (4 * r) ^ (2 + γ)) :
    dist (mean f y s) m ≤ C * 4 ^ (2 + γ) * r ^ γ := by
  have hs' := (half_pos hr).trans_le hs
  have hm : IntegrableOn (fun _ => m) (ball x (4 * r)) := integrableOn_const measure_ball_ne_top
  have hd : IntegrableOn (fun z => |f z - m|) (ball x (4 * r)) :=
    Integrable.abs (Integrable.sub hf hm)
  have hu : |∫ z in closedBall y s, f z - m| ≤ C * (4 * r) ^ (2 + γ) := by
    apply le_trans _ ((setIntegral_mono_set hd
      (ae_of_all _ fun _ => abs_nonneg _) (s := closedBall y s)
      (ae_of_all _ fun _ hz => hsub hz)).trans h)
    exact norm_integral_le_integral_norm (μ := volume.restrict (closedBall y s))
      (fun z => f z - m)
  rw [Real.dist_eq, mean_minus_constant (hf.mono_set hsub) hs', abs_div,
    abs_of_pos (by positivity : 0 < (2 * s)^2), div_le_iff₀ (by positivity)]
  refine hu.trans ?_
  calc
    _ = C * 4 ^ (2 + γ) * r ^ γ * r ^ 2 := by
      rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_add hr, Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (by linarith only [hs]) 2) (by positivity)

/-- Comparison constant for dyadic averages. -/
def comparison (C γ : ℝ) := 2 * ((4 + C) * 4 ^ (2 + γ))

/-- Compare averages about two centers, allowing either the same radius or a
decrease by at most a factor of two. -/
theorem compare_means (hq : 1 ≤ q) (hC : 0 ≤ C) (hf : Measurable f)
    (hr : 0 < r) (hs : r / 2 ≤ s) (hs' : s ≤ r) (hxy : dist x y ≤ r)
    (h : ∃ m : ℝ, IntegrableOn (fun z => |f z - m| ^ q) (ball x (4 * r)) ∧
      (∫ z in ball x (4 * r), |f z - m| ^ q) ≤ C * (4 * r) ^ (2 + γ * q)) :
    dist (mean f x r) (mean f y s) ≤ comparison C γ * r ^ γ := by
  obtain ⟨a, hi, ha⟩ := h
  obtain ⟨hint, hlow⟩ := first_moment hq hf (by positivity) hi ha
  have hx : closedBall x r ⊆ ball x (4 * r) := closedBall_subset_ball (by linarith only [hr])
  have hy : closedBall y s ⊆ ball x (4 * r) := by
    intro z hz
    have hz' := mem_closedBall.mp hz
    exact mem_ball.mpr ((dist_triangle_right z x y).trans_lt
      (by linarith only [hz', hs', hxy, hr]))
  have hu : 0 ≤ 4 + C := by positivity
  have h₁ := mean_near_constant hu hr (half_le_self hr.le) hx hint hlow
  have h₂ := mean_near_constant hu hr hs hy hint hlow
  apply (dist_triangle_right _ _ a).trans
  exact (add_le_add h₁ h₂).trans_eq (by unfold comparison; ring)


/-- Scaling of one dyadic power. -/
theorem radius_power (hr : 0 < r) (n : ℕ) :
    radius r n ^ γ = r ^ γ * ((1 / 2 : ℝ)^γ)^n := by
  rw [radius, Real.mul_rpow hr.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]

private def AtCenter (q γ C r₀ : ℝ) (f : X → ℝ) (x : X) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
    ∃ m : ℝ, IntegrableOn (fun y => |f y - m| ^ q) (ball x ρ) ∧
      (∫ y in ball x ρ, |f y - m| ^ q) ≤ C * ρ ^ (2 + γ * q)

private theorem compare_radius (hq : 1 ≤ q) (hC : 0 ≤ C) (hf : Measurable f)
    (hr : 0 < r) (h4 : 4 * r ≤ r₀) (h : AtCenter q γ C r₀ f x) (n : ℕ) :
    dist (mean f x (radius r n)) (mean f x (radius r (n + 1))) ≤
      (comparison C γ * r ^ γ) * ((1 / 2 : ℝ) ^ γ) ^ n := by
  have hp := radius_pos hr n
  rw [mul_assoc, ← radius_power hr, radius_succ]
  refine compare_means hq hC hf hp le_rfl (half_le_self hp.le) ?_ ?_
  · rw [dist_self]
    exact hp.le
  · exact h _ (by positivity) ((mul_le_mul_of_nonneg_left (radius_le hr n) (by norm_num)).trans h4)

/-- At every center, the dyadic averages converge and have a geometric tail. -/
theorem mean_limit (hq : 1 ≤ q) (hg : 0 < γ) (hC : 0 ≤ C) (hf : Measurable f)
    (hr : 0 < r) (h4 : 4 * r ≤ r₀)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∃ m : ℝ, IntegrableOn (fun y => |f y - m| ^ q) (ball x ρ) ∧
        (∫ y in ball x ρ, |f y - m| ^ q) ≤ C * ρ ^ (2 + γ * q)) :
    Tendsto (fun n => mean f x (radius r n)) atTop (𝓝 (rep r f x)) ∧
    ∀ n, dist (mean f x (radius r n)) (rep r f x) ≤
      comparison C γ / (1 - (1 / 2 : ℝ) ^ γ) * radius r n ^ γ := by
  have hlt : (1 / 2 : ℝ) ^ γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hg
  have hu := compare_radius hq hC hf hr h4 (x := x) h
  let F := fun n => mean f x (radius r n)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (f := F) hlt hu)
  have he : rep r f x = z := hz.limsup_eq
  rw [he]
  refine ⟨hz, fun n => ?_⟩
  apply (dist_le_of_le_geometric_of_tendsto _ _ hlt hu hz n).trans_eq
  rw [radius_power hr]
  ring

private theorem radius_near {d : ℝ} (hr : 0 < r) (hd : 0 < d) (hle : d ≤ r) :
    ∃ n, d ≤ radius r n ∧ radius r n < 2 * d := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hd hr)
    ((div_le_one hr).mpr hle) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have lo : radius r (n + 1) < d := by
    rw [radius, mul_comm]
    exact (lt_div_iff₀ hr).mp hn
  rw [radius_succ] at lo
  exact ⟨n, by rw [radius, mul_comm]; exact (div_le_iff₀ hr).mp hn', by linarith only [lo]⟩

def holderBound (C γ : ℝ) :=
  (comparison C γ / (1 - (1 / 2 : ℝ) ^ γ) + comparison C γ +
    comparison C γ / (1 - (1 / 2 : ℝ) ^ γ)) * 2 ^ γ

theorem holderBound_nonneg (hg : 0 < γ) (hC : 0 ≤ C) : 0 ≤ holderBound C γ := by
  have hlt : 0 < 1 - (1 / 2 : ℝ) ^ γ :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hg)
  unfold holderBound comparison
  positivity

private theorem rep_pointwise (hq : 1 ≤ q) (hg : 0 < γ) (hC : 0 ≤ C) (hf : Measurable f)
    (hr : 0 < r) (h4 : 4 * r ≤ r₀) (hx : AtCenter q γ C r₀ f x) (hy : AtCenter q γ C r₀ f y)
    (hxy : dist x y ≤ r) :
    |rep r f x - rep r f y| ≤ holderBound C γ * dist x y ^ γ := by
  by_cases h : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (holderBound_nonneg hg hC) (Real.rpow_nonneg dist_nonneg _)
  obtain ⟨n, hlo, hhi⟩ := radius_near hr (dist_pos.mpr h) hxy
  have hp := radius_pos hr n
  have hu := (mean_limit hq hg hC hf hr h4 (x := x) hx).2 n
  have hv := (mean_limit hq hg hC hf hr h4 (x := y) hy).2 n
  rw [dist_comm] at hu
  have hw := compare_means hq hC hf hp (half_le_self hp.le) le_rfl hlo
    (hx _ (by positivity) ((mul_le_mul_of_nonneg_left (radius_le hr n) (by norm_num)).trans h4))
  let a := comparison C γ / (1 - (1 / 2 : ℝ) ^ γ)
  have ha : 0 ≤ a := div_nonneg (by unfold comparison; positivity)
    (sub_nonneg.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hg).le)
  have hD : 0 ≤ comparison C γ := by unfold comparison; positivity
  rw [← Real.dist_eq]
  calc
    _ ≤ dist (rep r f x) (mean f x (radius r n)) +
          (dist (mean f x (radius r n)) (mean f y (radius r n)) +
             dist (mean f y (radius r n)) (rep r f y)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ a * radius r n ^ γ + (comparison C γ * radius r n ^ γ + a * radius r n ^ γ) :=
      add_le_add hu (add_le_add hw hv)
    _ = (a + comparison C γ + a) * radius r n ^ γ := by ring
    _ ≤ (a + comparison C γ + a) * (2 * dist x y) ^ γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hhi.le hg.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) dist_nonneg, ← mul_assoc]
      rfl

/-- The spatial estimate is uniform in all points of the smaller ball.
In particular, the limit representative is defined at non-Lebesgue points. -/
theorem spatial_holder (hq : 1 ≤ q) (hg : 0 < γ) (hC : 0 ≤ C) (hf : Measurable f)
    (hr : 0 < r) (h4 : 4 * r ≤ r₀)
    (h : ∀ z ∈ ball x (r / 2), ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∃ m : ℝ, IntegrableOn (fun y => |f y - m| ^ q) (ball z ρ) ∧
        (∫ y in ball z ρ, |f y - m| ^ q) ≤ C * ρ ^ (2 + γ * q)) :
    IntegrableOn f (ball x (r / 2)) ∧
    ∀ z ∈ ball x (r / 2), ∀ y ∈ ball x (r / 2),
      |rep r f z - rep r f y| ≤ holderBound C γ * dist z y ^ γ := by
  constructor
  · obtain ⟨_, hi, hu⟩ := h x (mem_ball_self (half_pos hr)) (r/2) (half_pos hr)
      (by linarith only [hr, h4])
    exact (first_moment hq hf (half_pos hr) hi hu).1
  · intro z hz y hy
    apply rep_pointwise hq hg hC hf hr h4 (h z hz) (h y hy)
    exact (dist_triangle_right z y x).trans (by
      linarith only [mem_ball.mp hz, mem_ball.mp hy])

end Campanato

/-- A spatial Campanato estimate uniform on a full set of times gives a single
jointly measurable Hölder representative on a smaller space-time cylinder. -/
theorem holderAt_of_campanato {β γ q C R r₀ : ℝ} {θ : Scalar} {P : Z}
    (hθ : Measurable (Function.uncurry θ)) (hq : 1 ≤ q) (hg : 0 < γ)
    (hbg : 1 - β < γ) (hg1 : γ < 1) (hC : 0 ≤ C) (hR : 0 < R) (hr₀ : 0 < r₀)
    (h : ∀ᵐ t ∂volume.restrict (ball P.1 R), ∀ x ∈ ball P.2 R, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∃ m : ℝ, IntegrableOn (fun y => |θ t y - m| ^ q) (ball x ρ) ∧
        (∫ y in ball x ρ, |θ t y - m| ^ q) ≤ C * ρ ^ (2 + γ * q)) :
    holderAt β θ P := by
  let r := min R (r₀ / 4)
  have hr : 0 < r := lt_min hR (by positivity)
  have h4 : 4 * r ≤ r₀ := by
    have h₁ : r ≤ r₀ / 4 := min_le_right _ _
    linarith only [h₁]
  have hrR : r / 2 ≤ R := (half_le_self hr.le).trans (min_le_left _ _)
  refine Campanato.holderAt_of_ae_rep hθ hbg hg1 (Campanato.holderBound_nonneg hg hC)
    (half_pos hr) hr ?_
  refine ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) ?_
  filter_upwards [h] with t ht
  have hm : Measurable (θ t) := hθ.comp (measurable_const.prodMk measurable_id)
  exact Campanato.spatial_holder hq hg hC hm hr h4
    (fun z hz => ht z (ball_subset_ball hrR hz))


private theorem measurable_campanato_power {f : X → ℝ} (hf : Measurable f) (m q : ℝ) :
    Measurable (fun y => |f y - m| ^ q) := by
  have hu : Measurable (fun y => f y - m) := hf.sub measurable_const
  simpa only [Real.norm_eq_abs] using hu.norm.pow_const q

/-- Essential boundedness of the slices implies all the integrability facts
needed by the real-valued Campanato criterion. -/
theorem holderAt_of_bounded_campanato {β γ q C R r₀ M : ℝ} {θ : Scalar} {P : Z}
    (hθ : Measurable (Function.uncurry θ)) (hq : 1 ≤ q) (hg : 0 < γ)
    (hbg : 1 - β < γ) (hg1 : γ < 1) (hC : 0 ≤ C) (hR : 0 < R) (hr₀ : 0 < r₀)
    (hM : ∀ᵐ t ∂volume.restrict (ball P.1 R), ∀ᵐ y ∂volume, |θ t y| ≤ M)
    (h : ∀ᵐ t ∂volume.restrict (ball P.1 R), ∀ x ∈ ball P.2 R, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∃ m : ℝ, (∫ y in ball x ρ, |θ t y - m| ^ q) ≤ C * ρ ^ (2 + γ * q)) :
    holderAt β θ P := by
  refine holderAt_of_campanato hθ hq hg hbg hg1 hC hR hr₀ ?_
  filter_upwards [hM, h] with t ht hu
  intro x hx ρ hp hle
  obtain ⟨m, hm⟩ := hu x hx ρ hp hle
  have hf : Measurable (θ t) := hθ.comp (measurable_const.prodMk measurable_id)
  refine ⟨m, ?_, hm⟩
  refine Integrable.mono' (integrableOn_const (C := (M + |m|)^q) measure_ball_ne_top)
    (measurable_campanato_power hf m q).aestronglyMeasurable (ae_restrict_of_ae ?_)
  filter_upwards [ht] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add_left hy _)) (zero_le_one.trans hq)

/-- An extended-nonnegative-integral version. Finiteness of the given upper
bound supplies the needed integrability. -/
theorem holderAt_of_campanato_lintegral {β γ q C R r₀ : ℝ} {θ : Scalar} {P : Z}
    (hθ : Measurable (Function.uncurry θ)) (hq : 1 ≤ q) (hg : 0 < γ)
    (hbg : 1 - β < γ) (hg1 : γ < 1) (hC : 0 ≤ C) (hR : 0 < R) (hr₀ : 0 < r₀)
    (h : ∀ᵐ t ∂volume.restrict (ball P.1 R), ∀ x ∈ ball P.2 R, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ∃ m : ℝ, (∫⁻ y in ball x ρ, ENNReal.ofReal (|θ t y - m| ^ q)) ≤
        ENNReal.ofReal (C * ρ ^ (2 + γ * q))) :
    holderAt β θ P := by
  refine holderAt_of_campanato hθ hq hg hbg hg1 hC hR hr₀ ?_
  filter_upwards [h] with t ht
  intro x hx ρ hp hle
  obtain ⟨m, hm⟩ := ht x hx ρ hp hle
  have hf : Measurable (θ t) := hθ.comp (measurable_const.prodMk measurable_id)
  have hn : 0 ≤ᵐ[volume.restrict (ball x ρ)] (fun y => |θ t y - m| ^ q) :=
    ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (measurable_campanato_power hf m q).aestronglyMeasurable hn).mp
      (ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨m, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm

private theorem nearby_good_center {c x : X} {R ρ : ℝ} {p : X → Prop}
    (hx : x ∈ ball c R) (hρ : 0 < ρ)
    (h : ∀ᵐ y ∂volume.restrict (ball c R), p y) : ∃ y, dist x y < ρ ∧ p y := by
  let d := min ρ (R - dist x c)
  have hd : 0 < d := lt_min hρ (sub_pos.mpr (mem_ball.mp hx))
  have hsub : ball x d ⊆ ball c R := by
    intro y hy
    have hy' := lt_of_lt_of_le (mem_ball.mp hy) (min_le_right ρ (R - dist x c))
    exact mem_ball.mpr ((dist_triangle y x c).trans_lt (by linarith only [hy']))
  have hpos : volume (ball x d) ≠ 0 := by
    intro hz
    have hu := Campanato.volume_open_square x hd
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hu
    exact (show 0 < (2 * d)^2 by positivity).ne hu
  obtain ⟨y, hy, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae_restrict_of_subset hsub h)
  exact ⟨y, by rw [dist_comm]; exact (mem_ball.mp hy).trans_le (min_le_left _ _), hp⟩

private theorem geometric_enlargement {σ r₀ ρ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hle : ρ ≤ r₀ / 2) :
    ∃ n : ℕ, 2 * ρ ≤ r₀ * σ^n ∧ r₀ * σ^n < (2 / σ) * ρ := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one
    (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hρ) hr₀)
    ((div_le_one hr₀).mpr (by linarith only [hle])) hσ hσ'
  have hlo := (div_le_iff₀ hr₀).mp hn'
  have hhi := (lt_div_iff₀ hr₀).mp hn
  rw [pow_succ] at hhi
  refine ⟨n, by rwa [mul_comm r₀], ?_⟩
  rw [div_mul_eq_mul_div, lt_div_iff₀ hσ]
  linarith only [hhi]

/-- Geometric radii suffice even if the exceptional centers and the exceptional
times depend on the scale. An arbitrarily nearby good center gives control on
a smaller open ball by inclusion. This avoids an uncountable intersection of
full-measure sets. -/
theorem holderAt_of_ae_geometric_campanato {β γ q C R r₀ σ : ℝ} {θ : Scalar} {P : Z}
    (hθ : Measurable (Function.uncurry θ)) (hq : 1 ≤ q) (hg : 0 < γ)
    (hbg : 1 - β < γ) (hg1 : γ < 1) (hC : 0 ≤ C) (hR : 0 < R) (hr₀ : 0 < r₀)
    (hσ : 0 < σ) (hσ' : σ < 1)
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (ball P.1 R), ∀ᵐ x ∂volume.restrict (ball P.2 R),
      ∃ m : ℝ, IntegrableOn (fun y => |θ t y - m| ^ q) (ball x (r₀ * σ^n)) ∧
        (∫ y in ball x (r₀ * σ^n), |θ t y - m| ^ q) ≤ C * (r₀ * σ^n) ^ (2 + γ * q)) :
    holderAt β θ P := by
  refine holderAt_of_campanato hθ hq hg hbg hg1
    (C := C * (2/σ) ^ (2 + γ * q)) (by positivity) hR (half_pos hr₀) ?_
  filter_upwards [ae_all_iff.mpr h] with t ht
  intro x hx ρ hp hle
  obtain ⟨n, hlo, hhi⟩ := geometric_enlargement hσ hσ' hr₀ hp hle
  obtain ⟨z, hz, m, hi, hu⟩ := nearby_good_center hx hp (ht n)
  have hsub : ball x ρ ⊆ ball z (r₀ * σ ^ n) := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x z).trans_lt
      (by linarith only [mem_ball.mp hy, hz, hlo]))
  refine ⟨m, hi.mono_set hsub, ?_⟩
  have hq' : 0 < q := zero_lt_one.trans_le hq
  refine (setIntegral_mono_set hi (ae_of_all _ fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _) (ae_of_all _ fun _ hy => hsub hy)).trans (hu.trans ?_)
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hhi.le (by positivity : 0 ≤ 2 + γ * q)) hC).trans_eq
  rw [Real.mul_rpow (by positivity) hp.le, mul_assoc]

end PartialSQG
