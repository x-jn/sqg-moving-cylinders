/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Normalize
public import PartialSQG.MollifiedLaw
import PartialSQG.MovingEnvelope
import PartialSQG.MovingLaw

/-!
# The normalized equation modulo spatial constants

A zero-mean test cancels the scalar reference in the time moment.
Incompressibility cancels the same reference in the transport moment.
Neither argument differentiates the reference or integrates it in time.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open MeasureTheory Set Filter
open scoped ContDiff

variable {α β κ ν r e t a b : ℝ} {P V : ℝ → X} {θ : Scalar} {u : Vector} {φ : X → ℝ}

/-- Weak time differentiation under the affine change to cylinder time. -/
theorem weakTime_stamp {f q : ℝ → ℝ} (hr : 0 < r) (hν : 0 < ν) (hab : a < b)
    (hf : IntervalIntegrable f volume (stamp β ν r t a) (stamp β ν r t b))
    (hq : IntervalIntegrable q volume (stamp β ν r t a) (stamp β ν r t b))
    (hw : WeakTimeDerivative (Ioo (stamp β ν r t a) (stamp β ν r t b)) f q) (L : ℝ) :
    WeakTimeDerivative (Ioo a b) (fun s => L * f (stamp β ν r t s))
      (fun s => L * (r^β/ν) * q (stamp β ν r t s)) := by
  let T := stamp β ν r t
  let w := r^β/ν
  have hp : 0 < w := by unfold w; positivity
  have hm := stamp_strictMono hr hν β t
  have hi {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (T a) (T b)) (C : ℝ) :
      LocallyIntegrableOn (fun s => C * F (T s)) (Ioo a b) := by
    have hi' : IntegrableOn (fun s => C * F (T s)) (Icc a b) :=
      (integrable_stamp hr hν hab.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (hm hab).le).mp hF)).const_mul C
    exact (hi'.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  refine ⟨hi hf _, hi hq _, ?_⟩
  intro ψ hψ hc hs
  let η : ℝ → ℝ := fun τ => ψ ((τ-t)/w)
  have hη : ContDiff ℝ ∞ η := hψ.comp ((contDiff_id.sub contDiff_const).div_const w)
  have hinv (s : ℝ) : η (T s) = ψ s := by
    change ψ ((t + w*s - t)/w) = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne']
  have hK := (show IsCompact (tsupport ψ) from hc).image (continuous_stamp β ν r t)
  have hsupp : Function.support η ⊆ T '' tsupport ψ := by
    intro τ hτ
    refine ⟨(τ-t)/w, subset_tsupport ψ hτ, ?_⟩
    change t + w * ((τ-t)/w) = τ
    rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  have hsub : tsupport η ⊆ Ioo (T a) (T b) := by
    apply (closure_minimal hsupp hK.isClosed).trans
    rintro _ ⟨s,hss,rfl⟩
    exact ⟨hm (hs hss).1, hm (hs hss).2⟩
  have hh := hw.2.2 η hη (HasCompactSupport.of_support_subset_isCompact hK hsupp) hsub
  have hd (s : ℝ) : deriv ψ s = w * deriv η (T s) := by
    have ht : HasDerivAt T w s := by
      simpa only [T, stamp, w, mul_one] using! (((hasDerivAt_id' s).const_mul w).const_add t)
    have h := ((hη.differentiable (by simp) (T s)).hasDerivAt.scomp s ht).deriv
    rw [show η ∘ T = ψ from funext hinv, smul_eq_mul] at h
    exact h
  have hi' (F : ℝ → ℝ) :
      (∫ s, L * w * F (T s)) = L * ∫ τ, F τ := by
    rw [integral_const_mul, show (∫ s, F (T s)) = w⁻¹ * ∫ τ, F τ from
      integral_stamp_all hr hν β t F, ← mul_assoc, mul_inv_cancel_right₀ hp.ne']
  calc
    _ = ∫ s, L * w * (f (T s) * deriv η (T s)) := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [hd]
      unfold T
      ring
    _ = L * (∫ τ, f τ * deriv η τ) := hi' (fun τ => f τ * deriv η τ)
    _ = -(∫ s, L * w * (q (T s) * η (T s))) := by
      rw [hh, hi' (fun τ => q τ * η τ), mul_neg]
    _ = _ := by
      apply congrArg Neg.neg
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [hinv, ← mul_assoc]

private theorem centered_moment {W F : X → ℝ} (hr : 0 < r) (p : X) (A m : ℝ)
    (hw : Integrable W) (hz : (∫ x, W x) = 0) (hi : Integrable (fun x => W x * F x)) :
    Integrable (fun y => W (p + r • y) * ((F (p + r • y) - m) / A)) ∧
    (∫ y, W (p + r • y) * ((F (p + r • y) - m) / A)) =
      (r^2)⁻¹ / A * ∫ x, W x * F x := by
  have hI : Integrable (fun x => W x * ((F x - m) / A)) := by
    simp_rw [← mul_div_assoc, mul_sub]
    exact (hi.sub (hw.mul_const m)).div_const A
  refine ⟨integrable_space hr p hI, ?_⟩
  rw [integral_space hr p (fun x => W x * ((F x - m) / A))]
  simp_rw [← mul_div_assoc, mul_sub]
  rw [integral_div, integral_sub hi (hw.mul_const m), integral_mul_const, hz]
  ring

private theorem normalized_mass {F : X → ℝ} {p : X} (hr : 0 < r)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : (∫ y, φ y) = 0)
    (hi : Integrable (fun x => scaleTest r φ (x-p) * F x)) (A m : ℝ) :
    Integrable (fun y => φ y * ((F (p + r • y) - m) / A)) ∧
    (∫ y, φ y * ((F (p + r • y) - m) / A)) =
      (r^2)⁻¹ / A * ∫ x, scaleTest r φ (x-p) * F x := by
  let W := fun x => scaleTest r φ (x-p)
  have hw : Integrable W :=
    (measurePreserving_sub_right volume p).integrable_comp_of_integrable
      ((scaleTest_contDiff r hφ).continuous.integrable_of_hasCompactSupport
        (scaleTest_compact hr hc))
  have hw' (y : X) : W (p+r • y) = φ y := by
    rw [show W (p+r • y) = scaleTest r φ (p+r • y-p) from rfl, add_sub_cancel_left,
      scaleTest_apply hr]
  have hz' : (∫ x, W x) = 0 := by
    have hh := integral_space hr p W
    simp_rw [hw', hz] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
  simpa only [hw'] using centered_moment hr p A m hw hz' hi

private theorem normalized_adv {F W D : X → ℝ} {p : X} {w : ℝ} (hr : 0 < r)
    (he : 0 < e) (hd : ∀ y, e * D y = w * W (p + r • y)) (hw : Integrable W) (hz : (∫ x, W x) = 0)
    (hi : Integrable (fun x => W x * F x)) (A m : ℝ) :
    Integrable (fun y => ((F (p + r • y) - m) / A) * D y) ∧
    e * (∫ y, ((F (p + r • y) - m) / A) * D y) =
      (r^2)⁻¹ / A * w * ∫ x, W x * F x := by
  obtain ⟨hint, hmoment⟩ := centered_moment hr p A m hw hz hi
  constructor
  · refine (hint.const_mul (w / e)).congr (Eventually.of_forall fun y => ?_)
    dsimp only
    field_simp
    rw [← hd]
    ring
  calc
    _ = w * ∫ y, W (p + r • y) * ((F (p + r • y) - m) / A) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [mul_comm _ (D y), ← mul_assoc, hd]
      ring
    _ = _ := by rw [hmoment]; ring

private theorem normalized_pair (hr : 0 < r) (β A m : ℝ) (p : X) (F φ : X → ℝ)
    (hi : Integrable (fun z : X × X => (F z.1 - F (z.1 + z.2)) *
      (scaleTest r φ (z.1-p) - scaleTest r φ (z.1 + z.2 - p)) * len z.2 ^ (-(2 + β)))) :
    let f := fun y => (F (p + r • y) - m) / A
    let g := fun z : X × X => (f z.1 - f (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) *
      len z.2 ^ (-(2 + β))
    Integrable g ∧ (∫ z, g z) =
      (r^2)⁻¹ / A * r^β * ∫ z : X × X, (F z.1 - F (z.1 + z.2)) *
        (scaleTest r φ (z.1-p) - scaleTest r φ (z.1 + z.2 - p)) * len z.2 ^ (-(2 + β)) := by
  intro f g
  let G : X × X → ℝ := fun z => (F z.1 - F (z.1 + z.2)) *
    (scaleTest r φ (z.1-p) - scaleTest r φ (z.1 + z.2 - p)) * len z.2 ^ (-(2 + β))
  have hg : g = fun z => ((r^2 * r^β) / A) * G (p + r • z.1, r • z.2) := by
    funext z
    simp only [g, f, G, add_assoc, add_sub_cancel_left, ← smul_add, scaleTest_apply hr,
      scaled_kernel hr, ← sub_div, sub_sub_sub_cancel_right]
    have hb : 0 < r^β := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    field_simp
  rw [hg]
  refine ⟨(integrable_incr hr p hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_incr hr p G]
  change _ = _ * ∫ z, G z
  field_simp

private theorem scaled_rhs {L C D G H : ℝ}
    (h₁ : e * G = L * (r^β/ν) * C) (h₂ : H = L * r^β * D) :
    L * (r^β/ν) * (C - (κ / 2) * D) = e * G - (κ / ν / 2) * H := by
  rw [h₁, h₂]
  ring

/-- All three normalized spatial integrals are absolutely convergent
on a common full-measure set of times for each test. -/
theorem normalized_weak_slices {I : Set ℝ} (hI : IsOpen I) (hs : suitableLift I β κ θ u)
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hα : α + β = 1) (hab : a < b)
    (hsub : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : (∫ x, φ x) = 0)
    (hd : MovingData β θ u (scaleTest r φ) P V id (fun _ => 1)
      (stamp β ν r t a) (stamp β ν r t b)) (m : ℝ → ℝ) :
    let T := stamp β ν r t
    let L := (r^2)⁻¹ / (ν*r^α*e)
    let χ := scaleTest r φ
    let f := physicalField β ν α r e t P m θ
    let v := physicalVelocity β ν α r e t P V u
    ∀ᵐ s ∂volume.restrict (Icc a b),
      let M := fun y => φ y * f s y
      let D := fun y => f s y * fderiv ℝ φ y (v s y)
      let H := fun z : X × X => (f s z.1 - f s (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) *
        len z.2 ^ (-(2 + β))
      Integrable M ∧ Integrable D ∧ Integrable H ∧
        L * movingWeakMass θ χ P (T s) = (∫ y, M y) ∧
        L * (r^β/ν) * movingWeakRHS κ β θ u χ P V (T s) =
          e * (∫ y, D y) - (κ / ν / 2) * ∫ z, H z := by
  intro T L χ f v
  let A := ν*r^α*e
  have ht := stamp_strictMono hr hν β t hab
  have hD := moving_incompressible_all hI ht hsub hs
    (scaleTest_contDiff r hφ) (scaleTest_compact hr hc)
  filter_upwards [ae_stamp hr hν hd.mass.prod_right_ae, ae_stamp hr hν hd.adv.prod_right_ae,
    ae_stamp hr hν hd.pair.prod_right_ae, ae_stamp hr hν hD] with s hms has hps his
  have hd' := his (P (T s)) (V (T s))
  have hm := normalized_mass (F := θ (T s)) (p := P (T s)) hr hφ hc hz hms A (m (T s))
  have ha := normalized_adv (F := θ (T s)) (W := movingDrift u χ P V (T s))
    (D := fun y => fderiv ℝ φ y (v s y)) (p := P (T s)) hr he
    (scaled_drift hr hν he hα hφ t P V u s) hd'.1 hd'.2 has A (m (T s))
  simp only [moveP, mul_one] at hps
  have hp := normalized_pair hr β A (m (T s)) (P (T s)) (θ (T s)) φ hps
  exact ⟨hm.1, ha.1, hp.1, hm.2.symm, scaled_rhs ha.2 hp.2⟩

/-- Transfer signed moving balances to the normalized equation.
The reference can be any function of time. -/
theorem zeroMeanLaw_of_moving {I : Set ℝ} (hI : IsOpen I) (hs : suitableLift I β κ θ u)
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hα : α + β = 1) (hab : a < b)
    (hsub : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hmoving : ∀ χ : X → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      MovingWeakBalance κ β θ u χ P V (stamp β ν r t a) (stamp β ν r t b) ∧
      MovingData β θ u χ P V id (fun _ => 1) (stamp β ν r t a) (stamp β ν r t b))
    (m : ℝ → ℝ) :
    ZeroMeanLaw (Ioo a b) (κ / ν) β e (physicalField β ν α r e t P m θ)
      (physicalVelocity β ν α r e t P V u) := by
  intro ψ hψ hc hz
  let A := ν*r^α*e
  let χ := scaleTest r ψ
  have hχ := scaleTest_contDiff r hψ
  have hcχ := scaleTest_compact hr hc
  have ht := stamp_strictMono hr hν β t hab
  obtain ⟨hw, hd⟩ := hmoving χ hχ hcχ
  have htime := weakTime_stamp hr hν hab hw.mass hw.rhs (hw.weakTimeDerivative ht) ((r^2)⁻¹ / A)
  have h := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (normalized_weak_slices hI hs hr hν he hα hab hsub hψ hc hz hd m)
  exact htime.congr (h.mono fun _ h' => h'.2.2.2.1) (h.mono fun _ h' => h'.2.2.2.2)

/-- The actual moving weak equation on a normalized cylinder. The parameter
κ is the coefficient of the physical singular kernel and ν sets the clock.
The relation α + β = 1 is used solely for the drift coefficient. -/
theorem zeroMeanLaw_physical {I : Set ℝ} (hI : IsOpen I) (hs : suitableLift I β κ θ u)
    (hr : 0 < r) (hν : 0 < ν) (he : 0 < e) (hα : α + β = 1) (hab : a < b)
    (hsub : Icc (stamp β ν r t a) (stamp β ν r t b) ⊆ I)
    (hV : IntegrableOn V (Icc (stamp β ν r t a) (stamp β ν r t b)))
    (hP : ∀ τ ∈ Icc (stamp β ν r t a) (stamp β ν r t b),
      P τ = P (stamp β ν r t a) + ∫ ρ in (stamp β ν r t a)..τ, V ρ)
    (m : ℝ → ℝ) :
    ZeroMeanLaw (Ioo a b) (κ / ν) β e (physicalField β ν α r e t P m θ)
      (physicalVelocity β ν α r e t P V u) := by
  refine zeroMeanLaw_of_moving hI hs hr hν he hα hab hsub ?_ m
  intro χ hχ hc
  have ht := stamp_strictMono hr hν β t hab
  exact ⟨moving_weak_ac hI ht hsub hs hχ hc hV hP,
    moving_data_weak_ac hI ht hsub hs hχ hc hV hP⟩

end PartialSQG.Iteration
