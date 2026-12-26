/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.MollifiedLaw
public import PartialSQG.NearPair
public import PartialSQG.Iteration
import PartialSQG.MovingLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transport forcing for differences of mollified solutions

The odd pairing controls the local velocity by the square moment of the
scalar. The remainder needs only its supremum on the support of the test
and the scalar's first moment. No bound for the scalar at infinity enters
the constant in the estimate.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff ENNReal

variable {ε e α β t M P A B : ℝ} {f : Scalar} {v : Vector} {h x : X}

theorem differenceTest_grad (ε : ℝ) (h x y : X) :
    fderiv ℝ (differenceTest ε h x) y =
      fderiv ℝ (mollifier ε (x+h)) y - fderiv ℝ (mollifier ε x) y :=
  fderiv_sub ((mollifier_contDiff ε (x+h)).differentiable (by simp) y)
    ((mollifier_contDiff ε x).differentiable (by simp) y)

theorem differenceTest_grad_zero (hε : 0 < ε) (he : ε ≤ 1)
    (hh : ‖h‖ ≤ 8) (hx : ‖x‖ ≤ 24) (y : X) (hy : y ∉ ball (0:X) 33) :
    fderiv ℝ (differenceTest ε h x) y = 0 := by
  have hout (w : X) (hw : ‖w‖ ≤ 32) : y ∉ ball w ε := by
    intro hm
    apply hy
    rw [mem_ball]
    refine (dist_triangle y w 0).trans_lt ?_
    rw [dist_zero_right]
    linarith only [mem_ball.mp hm, he, hw]
  rw [differenceTest_grad, mollifier_grad_zero hε (hout (x+h)
    ((norm_add_le x h).trans (by linarith only [hh, hx]))),
    mollifier_grad_zero hε (hout x (by linarith only [hx])), sub_self]

theorem differenceTest_grad_bound (hε : 0 < ε) (he : ε ≤ 1) (h x y : X) :
    ‖fderiv ℝ (differenceTest ε h x) y‖ ≤ 2 * mollifierC / ε ^ 4 := by
  rw [differenceTest_grad]
  refine (norm_sub_le _ _).trans ((add_le_add (mollifier_grad hε _ _)
    (mollifier_grad hε _ _)).trans ?_)
  rw [← two_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (zero_le_one.trans mollifierC_one))
    (pow_pos hε 4) (pow_le_pow_of_le_one hε.le he (by norm_num))

theorem differenceTest_grad_lip (hε : 0 < ε) (h x y z : X) :
    ‖fderiv ℝ (differenceTest ε h x) y - fderiv ℝ (differenceTest ε h x) z‖ ≤
      2 * mollifierD / ε ^ 4 * dist y z := by
  rw [differenceTest_grad, differenceTest_grad, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (mollifier_grad_lip hε _ _ _)
    (mollifier_grad_lip hε _ _ _)).trans_eq ?_)
  ring

/-- Constants depend only on the velocity remainder and the second and
first moments on balls of radii 34 and 33, respectively. -/
def differenceFluxC (P A B : ℝ) : ℝ :=
  2 * mollifierD * A * kernelC 1 + P * (2 * mollifierC) * B

theorem differenceFluxC_nonneg (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ differenceFluxC P A B := by
  have hc := zero_le_one.trans mollifierC_one
  have hd := zero_le_one.trans mollifierD_one
  have hk := kernelC_pos one_pos
  unfold differenceFluxC
  positivity

/-- The local transport integral exists and satisfies the uniform forcing
estimate for all indicated spatial centers. -/
theorem differenceFlux_bound {K W w : X → X}
    (hb : 0 < β) (hK : NearKernel K) (hf : Measurable (f t))
    (hM : ∀ᵐ y : X, |f t y| ≤ M) (hd : (∫⁻ y in ball (0:X) 34, density β f (t,y)) < ⊤)
    (hW : Measurable W) (hP : 0 ≤ P) (hWb : ∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P)
    (hw : ∀ᵐ y : X, w y = W y + ∫ z, (f t z - f t y) • K (y-z))
    (hA : (∫ y in ball (0:X) 34, f t y ^ 2) ≤ A)
    (hB : (∫ y in ball (0:X) 33, |f t y|) ≤ B)
    (he : 0 ≤ e) (hε : 0 < ε) (hε' : ε ≤ 1) (hh : ‖h‖ ≤ 8) (hx : ‖x‖ ≤ 24) :
    Integrable (fun y => f t y * fderiv ℝ (differenceTest ε h x) y (w y)) ∧
      |differenceFlux e ε (f t) w h x| ≤ differenceFluxC P A B * e / ε ^ 4 := by
  have hJ : 0 ≤ 2 * mollifierC / ε ^ 4 :=
    div_nonneg (mul_nonneg zero_le_two (zero_le_one.trans mollifierC_one)) (pow_pos hε 4).le
  have hL : 0 ≤ 2 * mollifierD / ε ^ 4 :=
    div_nonneg (mul_nonneg zero_le_two (zero_le_one.trans mollifierD_one)) (pow_pos hε 4).le
  have hR : (33:ℝ) + 1 = 34 := by norm_num
  rw [← hR] at hd hA
  obtain ⟨hi, hu⟩ := velocity_pairing_local hb hK hf hM hd
    ((differenceTest_contDiff ε h x).continuous_fderiv (by simp))
    (differenceTest_grad_zero hε hε' hh hx) hJ (differenceTest_grad_bound hε hε' h x) hL
    (differenceTest_grad_lip hε h x) hW hP hWb hw
  refine ⟨hi, ?_⟩
  rw [differenceFlux, abs_mul, abs_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left (hu.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hL) (kernelC_pos one_pos).le)
    (mul_le_mul_of_nonneg_left hB (mul_nonneg hP hJ)))) he).trans_eq ?_
  unfold differenceFluxC
  ring

namespace Iteration

variable {q σ b s R : ℝ} {K : X → X}

/-- A common upper bound for lower moments on a fixed ball of radius at
least one in a normalized chart. -/
def fluxMoment (q σ R : ℝ) : ℝ := 4 * R^2 + R ^ (2 + σ*q)

theorem fluxMoment_nonneg (q σ : ℝ) (hR : 0 ≤ R) : 0 ≤ fluxMoment q σ R := by
  unfold fluxMoment
  positivity

/-- Split at scalar amplitude one. The fixed-normalization bound serves
only to justify integrability of the two compared moments. -/
theorem chartSize.lower_moment (hf : chartSize β q σ 1 b f)
    (hs : 0 < s) (hsq : s ≤ q) (hR : 1 ≤ R) :
    ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      mass s (f τ) 0 R 0 ≤ fluxMoment q σ R := by
  obtain ⟨N, _, hN⟩ := hf.2.1
  filter_upwards [hN, hf.localMoments_ae (hs.trans_le hsq), hf.2.2.1] with τ hτN hτq hτ
  have hτs := localMoments_of_bounded hs hf.1.of_uncurry_left hτN
  have hm : mass q (f τ) 0 R 0 ≤ R ^ (2 + σ*q) := by
    simpa only [Real.one_rpow, one_mul] using hτ.2 R hR
  have h1 : IntegrableOn (fun _ : X => (1:ℝ)) (ball 0 R) :=
    integrableOn_const measure_ball_ne_top
  have hp (y : X) : |f τ y-0|^s ≤ 1 + |f τ y-0|^q := by
    rcases le_total |f τ y-0| 1 with hy | hy
    · exact (Real.rpow_le_one (abs_nonneg _) hy hs.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le hy hsq).trans
        (le_add_of_nonneg_left zero_le_one)
  have hi : IntegrableOn (fun y => 1 + |f τ y-0|^q) (ball 0 R) :=
    h1.integrable.add (hτq 0 R 0)
  refine (integral_mono (hτs 0 R 0) hi hp).trans ?_
  rw [integral_add h1.integrable (hτq 0 R 0), setIntegral_const, smul_eq_mul, mul_one,
    volume_ball 0 (zero_le_one.trans hR)]
  exact add_le_add le_rfl hm

/-- A single forcing constant for all times and all centers used in the
interior oscillation estimate. -/
def fluxCost (q σ P : ℝ) : ℝ :=
  differenceFluxC P (fluxMoment q σ 34) (fluxMoment q σ 33)

theorem fluxCost_nonneg (q σ : ℝ) (hP : 0 ≤ P) : 0 ≤ fluxCost q σ P :=
  differenceFluxC_nonneg hP (fluxMoment_nonneg _ _ (by norm_num))
    (fluxMoment_nonneg _ _ (by norm_num))

/-- At common good times the estimate holds simultaneously for all
mollification radii, displacements, and spatial centers in the stated ranges. -/
theorem chartSize.differenceFlux_bound (hf : chartSize β q σ 1 b f)
    (hb : 0 < β) (hq : 2 ≤ q) (hK : NearKernel K) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • K (y-z))
    (he : 0 ≤ e) :
    ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ h : X, ‖h‖ ≤ 8 → ∀ x : X, ‖x‖ ≤ 24 →
        Integrable (fun y => f τ y * fderiv ℝ (differenceTest ε h x) y (v τ y)) ∧
        |differenceFlux e ε (f τ) (v τ) h x| ≤ fluxCost q σ P * e / ε ^ 4 := by
  obtain ⟨N, _, hN⟩ := hf.2.1
  filter_upwards [hN, hV, hf.lower_moment zero_lt_two hq (by norm_num : (1:ℝ) ≤ 34),
    hf.lower_moment zero_lt_one (one_le_two.trans hq) (by norm_num : (1:ℝ) ≤ 33)]
    with τ hτN hτV hτ2 hτ1
  obtain ⟨hd, W, hW, hWb, hw⟩ := hτV
  simp only [mass, sub_zero, Real.rpow_two, sq_abs, Real.rpow_one] at hτ2 hτ1
  intro ε hε hε' h hh x hx
  exact PartialSQG.differenceFlux_bound hb hK hf.1.of_uncurry_left hτN hd
    hW hP hWb hw hτ2 hτ1 he hε hε' hh hx

/-- The right-hand side required by the interior oscillation argument. -/
theorem chartSize.mollDiff_forcing (hf : chartSize β q σ 1 b f)
    (hb : 0 < β) (hq : 2 ≤ q) (hK : NearKernel K) (hP : 0 ≤ P)
    (hV : ∀ᵐ τ ∂volume.restrict (Icc (-1) b),
      (∫⁻ y in ball (0:X) 34, density β f (τ,y)) < ⊤ ∧
      ∃ W : X → X, Measurable W ∧ (∀ y ∈ ball (0:X) 33, ‖W y‖ ≤ P) ∧
        ∀ᵐ y : X, v τ y = W y + ∫ z, (f τ z - f τ y) • K (y-z))
    (he : 0 ≤ e) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ h : X, ‖h‖ ≤ 8 → ∀ x ∈ ball (0:X) 24,
      ∀ᵐ τ ∂volume.restrict (Icc (-(3/4)) b),
        |differenceFlux e ε (f τ) (v τ) h x| ≤ fluxCost q σ P * e / ε ^ 4 := by
  intro h hh x hx
  have hs : Icc (-(3/4)) b ⊆ Icc (-1) b :=
    Icc_subset_Icc (by norm_num) le_rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
    (hf.differenceFlux_bound hb hq hK hP hV he)] with τ hτ
  exact (hτ ε hε hε' h hh x (mem_ball_zero_iff.mp hx).le).2

theorem chartSize.mollDiff_law (hf : chartSize β q σ 1 b f)
    (hw : ZeroMeanLaw (Ioo (-1) b) α β e f v)
    (hb : 0 < β) (hu : β < 1) (hε : 0 < ε) (h x : X) :
    WeakTimeDerivative (Ioo (-1) b) (fun τ => mollDiff ε (f τ) h x)
      (fun τ => differenceFlux e ε (f τ) (v τ) h x - α * capDiff β (mollDiff ε (f τ) h) x) := by
  obtain ⟨N, _, hN⟩ := hf.2.1
  refine hw.mollified hb hu hε ?_ h x
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN] with τ hτ
  exact ⟨hf.1.of_uncurry_left, N, hτ⟩

end Iteration

variable {I : Set ℝ} {a b : ℝ}

/-- The spatially unscaled equation on an arbitrary compact time slab
inside the time domain of a suitable lift. -/
theorem suitableLift.zeroMeanLaw (hs : suitableLift I β α f v) (hI : IsOpen I)
    (hab : a < b) (hsub : Icc a b ⊆ I) :
    ZeroMeanLaw (Ioo a b) α β 1 f v := by
  apply zeroMeanLaw_of_balance hab
  intro ψ hψ hc _
  have hw := moving_weak_smooth hI hab hsub hs hψ hc (contDiff_const (c := (0:X)))
  change MovingWeakBalance _ _ _ _ _ (0 : ℝ → X) (deriv (0 : ℝ → X)) _ _ at hw
  rw [deriv_zero] at hw
  simpa only [one_smul] using hw

theorem suitableLift.mollDiff_law (hs : suitableLift I β α f v) (hI : IsOpen I)
    (hab : a < b) (hsub : Icc a b ⊆ I) (hb : 0 < β) (hu : β < 1) (hε : 0 < ε)
    (h x : X) :
    WeakTimeDerivative (Ioo a b) (fun τ => mollDiff ε (f τ) h x)
      (fun τ => differenceFlux 1 ε (f τ) (v τ) h x - α * capDiff β (mollDiff ε (f τ) h) x) := by
  obtain ⟨d, _, hd, _⟩ := hs.2.2.1
  obtain ⟨N, _, hN, _⟩ := hd a b hab hsub
  refine (hs.zeroMeanLaw hI hab hsub).mollified hb hu hε ?_ h x
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hN] with τ hτ
  exact ⟨hs.1.of_uncurry_left, N, hτ.2⟩

private theorem bounded_moment {u : X → ℝ} {q R N : ℝ}
    (hq : 0 < q) (hR : 0 ≤ R) (hu : Measurable u) (hN : ∀ᵐ y : X, |u y| ≤ N) :
    Iteration.mass q u 0 R 0 ≤ 4 * R ^ 2 * N ^ q := by
  have hi := Iteration.localMoments_of_bounded hq hu hN 0 R 0
  have hj : IntegrableOn (fun _ : X => N ^ q) (ball 0 R) :=
    integrableOn_const measure_ball_ne_top
  refine (integral_mono_ae hi.integrable hj.integrable ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae hN] with y hy
    simpa only [sub_zero] using Real.rpow_le_rpow (abs_nonneg _) hy hq.le
  · rw [setIntegral_const, smul_eq_mul, Iteration.volume_ball _ hR]

/-- For a single suitable lift, both the pointwise forcing bound and
absolute integrability hold on one common set of good times. Here the
constant may depend on the full slab bound of the lift. -/
theorem suitableLift.differenceFlux_bound (hs : suitableLift I β α f v)
    (hab : a < b) (hsub : Icc a b ⊆ I) (hb : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ τ ∂volume.restrict (Icc a b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ h : X, ‖h‖ ≤ 8 → ∀ x : X, ‖x‖ ≤ 24 →
        Integrable (fun y => f τ y * fderiv ℝ (differenceTest ε h x) y (v τ y)) ∧
        |differenceFlux 1 ε (f τ) (v τ) h x| ≤ C / ε ^ 4 := by
  obtain ⟨d, _, hd, hg⟩ := hs.2.2.1
  obtain ⟨N, hN, hf⟩ := finite_energy_slices hs.1 hd hab hsub
  obtain ⟨L, hL, hv⟩ := coarse_on_slab hs.1 hd hg hab hsub
  let Q := L + 24 * tailGradC * L * 33 + 24 * L * Real.log (4/1)
  have hl := zero_le_one.trans hL
  have hn := zero_le_one.trans hN
  have ht := tailGradC_pos
  have hQ : 0 ≤ Q := by
    have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/1)
    unfold Q
    positivity
  refine ⟨differenceFluxC Q (4 * 34 ^ 2 * N ^ 2) (4 * 33 ^ 2 * N),
    differenceFluxC_nonneg hQ (by positivity) (by positivity), ?_⟩
  filter_upwards [hf, hv] with τ hτ hτv
  have hw : Continuous (coarse f d 1 τ) :=
    continuous_iff_continuousAt.mpr fun y => (hτv.1 1 one_pos le_rfl y).2.1.continuousAt
  have hw' (y : X) (hy : y ∈ ball (0:X) 33) : ‖coarse f d 1 τ y‖ ≤ Q := by
    refine (hτv.1 1 one_pos le_rfl y).1.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (by positivity)
  have hm : Measurable (f τ) := hs.1.of_uncurry_left
  have hA := bounded_moment zero_lt_two (by norm_num : (0:ℝ) ≤ 34) hm hτ.1
  have hB := bounded_moment zero_lt_one (by norm_num : (0:ℝ) ≤ 33) hm hτ.1
  simp only [Iteration.mass, sub_zero, Real.rpow_two, sq_abs, Real.rpow_one] at hA hB
  intro ε hε hε' h hh x hx
  simpa only [mul_one] using PartialSQG.differenceFlux_bound (w := v τ) hb nearKernel_smooth
    hm hτ.1 (hτ.2 0 34) hw.measurable hQ hw' (hτv.2.mono fun _ hy => (hy 1 one_pos).2.2)
    hA hB zero_le_one hε hε' hh hx

end PartialSQG
