/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CoarseTail
public import PartialSQG.PropagationStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform scaled velocity bounds on the dyadic family

The outer part uses the sublinear growth of the centered masses on larger
balls. The inner part uses the entropy exponent below the change of weight.
Above that transition an eighth moment gives a power gain on the radius.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
namespace Iteration

open Set Filter Topology MeasureTheory Metric Propagation
open scoped ENNReal

variable {q r ξ b M η L : ℝ} {F : Scalar} {s : ℝ} {f : X → ℝ}

def velocityExponent (q b : ℝ) : ℝ := 1 + b - 2/q

def velocityMassCost (q b : ℝ) : ℝ := dyadicCost q * 2^((1+b)*q)

def velocityOuterCost (q b : ℝ) : ℝ :=
  32 * ((4 + velocityMassCost q b) * cappedTailC (velocityExponent q b))

def velocityInnerCost (q b : ℝ) : ℝ :=
  (1 + 2 * tailHolderCost q) * (dyadicCost q * 16^((1+b)*q)) ^ (1/q)

def velocityLargeCost (q : ℝ) : ℝ :=
  2 * 4 ^ (1/q) + 2 * (((2:ℝ)^8 * 32^2) ^ (1/(8:ℝ)) * tailHolderCost 8)

def velocityCost (q b : ℝ) : ℝ :=
  1 + (velocityInnerCost q b + velocityLargeCost q + velocityOuterCost q b)

lemma velocityExponent_lt (hq : 2 < q) (hbq : b*q < 2) : velocityExponent q b < 1 := by
  have h : b < 2/q := (lt_div_iff₀ (by linarith : 0 < q)).mpr hbq
  unfold velocityExponent
  linarith

lemma velocityMassCost_pos (hq : 2 < q) (b : ℝ) : 0 < velocityMassCost q b :=
  mul_pos (dyadicCost_pos hq) (by positivity)

lemma velocityInnerCost_pos (hq : 2 < q) (b : ℝ) : 0 < velocityInnerCost q b := by
  have := dyadicCost_pos hq
  have ht := tailHolderCost_pos (one_lt_two.trans hq)
  unfold velocityInnerCost
  positivity

lemma velocityLargeCost_pos (q : ℝ) : 0 < velocityLargeCost q := by
  have := tailHolderCost_pos (by norm_num : (1:ℝ) < 8)
  unfold velocityLargeCost
  positivity

lemma velocityOuterCost_pos (hq : 2 < q) (hbq : b*q < 2) : 0 < velocityOuterCost q b := by
  have := velocityMassCost_pos hq b
  have hk := cappedTailC_pos (velocityExponent_lt hq hbq)
  unfold velocityOuterCost
  positivity

lemma one_le_velocityCost (hq : 2 < q) (hbq : b*q < 2) : 1 ≤ velocityCost q b :=
  le_add_of_nonneg_right (add_nonneg (add_nonneg (velocityInnerCost_pos hq b).le
    (velocityLargeCost_pos q).le) (velocityOuterCost_pos hq hbq).le)

lemma velocityCost_pos (hq : 2 < q) (hbq : b*q < 2) : 0 < velocityCost q b :=
  one_pos.trans_le (one_le_velocityCost hq hbq)

lemma weight_unmodified (hr : 0 < r) (hb : 0 ≤ b) (hL : 0 < L)
    (hsmall : r * L ≤ r^ξ) : weight r ξ b L = L := by
  have hs := Real.rpow_le_one (by positivity : 0 ≤ r*L/r^ξ)
    ((div_le_one (by positivity : 0 < r^ξ)).mpr hsmall) hb
  rw [weight,max_eq_left hs,mul_one]

lemma weight_majorant (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1) (hb : 0 ≤ b)
    (hL : 1 ≤ L) : weight r ξ b L ≤ L^(1+b) := by
  have hs : r * 1 ≤ r^ξ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 hξ
  have h := weight_dilate ξ hr hb hL one_pos
  rwa [weight_unmodified hr hb one_pos hs, mul_one, mul_one] at h


lemma centered_amplitude (hq : 2 < q) (hL : 0 < L) (hM : 0 ≤ M) (hf : Measurable f)
    (hfm : ∀ᵐ x : X, |f x| ≤ M) :
    ∀ᵐ x : X, |f x - center q cutoff f L| ≤ 2 * M := by
  obtain ⟨_,hi,h₀,h₁,h₂⟩ := cutoff_data hL
  have hm : |center q cutoff f L| ≤ M :=
    (shiftMin_ball hq.le hL hi h₀ h₁ h₂ hf hM (ae_restrict_of_ae hfm)).1
  filter_upwards [hfm] with x hx
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add hx hm)

/-- Arbitrary-radius growth outside the current dyadic patch, with the same
reference value as on the patch. -/
theorem velocity_mass_growth (hq : 2 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hf : Measurable (F s))
    (hfm : ∀ᵐ x : X, |F s x| ≤ M) (hη : 0 < η)
    (hk : ∀ n, entropyRatio q r ξ b F n s ≤ η^q)
    (i : ℕ) (D : ℝ) (hD : dyadic i ≤ D) :
    mass q (F s) 0 D (center q cutoff (F s) (dyadic i)) ≤
      velocityMassCost q b * η^q * D^(2+q*velocityExponent q b) := by
  have hq0 : 0 < q := by linarith
  have hD0 := (dyadic_pos _).trans_le hD
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((dyadic_one i).trans hD) (by norm_num : (1:ℝ)<2)
  have hdn : D < dyadic (n+1) := hn'
  have hnD : dyadic (n+1) ≤ 2*D := by
    rw [dyadic_succ]
    exact mul_le_mul_of_nonneg_left hn zero_le_two
  have hin : i ≤ n+1 := by
    by_contra! h
    exact (not_lt_of_ge ((dyadic_mono h.le).trans hD)) hdn
  have hmass := mass_dyadic hq hr hb hM hf hfm (Real.rpow_nonneg hη.le q) hk hin
  refine (mass_mono (localMoments_of_bounded hq0 hf hfm) (ball_subset_ball hdn.le)).trans
    (hmass.trans ?_)
  have hW := weight_majorant hr hr1 hξ hb (dyadic_one (n+1))
  have hW' := hW.trans (Real.rpow_le_rpow (dyadic_pos _).le hnD (by positivity))
  have hWq := Real.rpow_le_rpow (weight_pos r ξ b (dyadic_pos _)).le hW' hq0.le
  refine (mul_le_mul_of_nonneg_left hWq
    (mul_nonneg (dyadicCost_pos hq).le (by positivity))).trans_eq ?_
  have hpow : 2+q*velocityExponent q b = (1+b)*q := by
    unfold velocityExponent
    field_simp
    ring
  rw [hpow, ← Real.rpow_mul (by positivity : 0 ≤ 2*D),
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) hD0.le, velocityMassCost]
  ring


private lemma root_le_of_pow {J D E : ℝ} (hq : 0 < q) (hj : 0 ≤ J)
    (hd : 0 ≤ D) (he : 0 ≤ E) (h : J ≤ D*E^q) :
    J^(1/q) ≤ D^(1/q)*E := by
  refine (Real.rpow_le_rpow hj h (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [Real.mul_rpow hd (by positivity), ← Real.rpow_mul he,
    mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma velocity_mass_small (hq : 2 < q) (hr : 0 < r)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (hf : Measurable (F s))
    (hfm : ∀ᵐ x : X, |F s x| ≤ M) (hη : 0 < η)
    (hk : ∀ n, entropyRatio q r ξ b F n s ≤ η^q)
    (i : ℕ) (hscale : r * dyadic i ≤ r^ξ) :
    mass q (F s) 0 (16 * dyadic i) (center q cutoff (F s) (dyadic i)) ^ (1/q) ≤
      (dyadicCost q * 16^((1+b)*q)) ^ (1/q) * (η * dyadic i) := by
  have hq0 : 0 < q := by linarith
  have hL := dyadic_pos i
  have hcost := dyadicCost_pos hq
  have hmass := mass_dyadic hq hr hb hM hf hfm (Real.rpow_nonneg hη.le q) hk
    (Nat.le_add_right i 4)
  rw [show dyadic (i+4) = 16 * dyadic i by rw [dyadic,dyadic,pow_add]; ring] at hmass
  have hw := weight_dilate ξ hr hb (by norm_num : (1:ℝ) ≤ 16) hL
  rw [weight_unmodified hr hb hL hscale] at hw
  refine root_le_of_pow hq0 (integral_nonneg (fun _ => by positivity))
    (by positivity) (by positivity) (hmass.trans ?_)
  have hWq := Real.rpow_le_rpow (weight_pos r ξ b (by positivity)).le hw hq0.le
  refine (mul_le_mul_of_nonneg_left hWq
    (mul_nonneg hcost.le (by positivity))).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (16:ℝ)^(1+b)) hL.le,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤16), Real.mul_rpow hη.le hL.le]
  ring

private lemma velocity_amplitude_large (hr : 0 < r) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hη : 0 < η) (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hscale : r^ξ ≤ r*L) :
    M ≤ η * L ^ (3/4:ℝ) ∧ M ≤ η * L := by
  have hL0 := one_pos.trans_le hL
  have h : 1 ≤ r^(1-ξ)*L := by
    rw [Real.rpow_sub hr, Real.rpow_one, div_mul_eq_mul_div]
    exact (one_le_div (by positivity)).mpr hscale
  have h' := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 3/4)
  rw [Real.mul_rpow (by positivity) hL0.le, ← Real.rpow_mul hr.le,
    mul_comm (1-ξ)] at h'
  have h₁ : M ≤ η * L ^ (3/4:ℝ) := by
    refine (le_mul_of_one_le_right hM h').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  refine ⟨h₁,h₁.trans (mul_le_mul_of_nonneg_left ?_ hη.le)⟩
  simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4:ℝ) ≤ 1)


private lemma velocity_power_bound {B : Set X} (hq : 0 < q)
    (hB : volume B < ⊤) (hf : Measurable f) (hm : ∀ᵐ x : X, |f x| ≤ M) :
    IntegrableOn (fun y => |f y| ^ q) B ∧
    (∫ y in B, |f y| ^ q) ≤ M^q * volume.real B := by
  have he : ∀ᵐ x ∂volume.restrict B, |f x|^q ≤ M^q := by
    filter_upwards [ae_restrict_of_ae hm] with x hx
    exact Real.rpow_le_rpow (abs_nonneg _) hx hq.le
  have hi : IntegrableOn (fun y => |f y| ^ q) B := by
    apply IntegrableOn.of_bound hB
      (((continuous_abs.measurable.comp hf).pow_const q).aestronglyMeasurable) (M ^ q)
    filter_upwards [he] with x hx
    rwa [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  refine ⟨hi,(integral_mono_ae hi (integrableOn_const hB.ne) he).trans_eq ?_⟩
  rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma nearMass_large (hq : 0 < q) (hL : 0 < L) (hη : 0 < η)
    (hf : Measurable f) (hfm : ∀ᵐ x : X, |f x| ≤ 2 * M)
    (hm : M ≤ η * L) (x : X) :
    nearMass q f x ^ (1/q) ≤ 2 * 4 ^ (1/q) * (η * L) := by
  have hfin := measure_lt_top_mono (nearDisk_subset_ball x) isBounded_ball.measure_lt_top
    (μ := volume)
  have hb : volume.real (nearDisk x) ≤ 4 := by
    refine (measureReal_mono (nearDisk_subset_ball x) isBounded_ball.measure_lt_top.ne).trans_eq ?_
    rw [volume_real_ball_X _ zero_le_one]
    norm_num
  have he : ∀ᵐ x : X, |f x| ≤ 2 * (η * L) :=
    hfm.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left hm zero_le_two)
  have h := (velocity_power_bound hq hfin hf he).2
  have h' := h.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_comm _ 4] at h'
  exact (root_le_of_pow hq (nearMass_nonneg _ _ _) (by positivity)
    (by positivity) h').trans_eq (by ring)

private lemma eighth_mass_large (hL : 0 < L) (hη : 0 < η)
    (hf : Measurable f) (hfm : ∀ᵐ x : X, |f x| ≤ 2 * M)
    (hm : M ≤ η * L ^ (3/4:ℝ)) :
    IntegrableOn (fun y => |f y| ^ (8:ℝ)) (ball 0 (16*L)) ∧
    (∫ y in ball 0 (16*L), |f y| ^ (8:ℝ)) ^ (1/(8:ℝ)) ≤
      ((2:ℝ)^8 * 32^2) ^ (1/(8:ℝ)) * (η * L) := by
  have he : ∀ᵐ x : X, |f x| ≤ 2 * (η * L^(3/4:ℝ)) :=
    hfm.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left hm zero_le_two)
  obtain ⟨hi,h⟩ := velocity_power_bound (B := ball 0 (16*L))
    (by norm_num : (0:ℝ) < 8) isBounded_ball.measure_lt_top hf he
  refine ⟨hi,root_le_of_pow (by norm_num) (integral_nonneg fun _ => by positivity)
    (by positivity) (by positivity) (h.trans_eq ?_)⟩
  rw [volume_real_ball_X _ (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
    Real.mul_rpow hη.le (by positivity), ← Real.rpow_mul hL.le,
    show 3/4*(8:ℝ)=6 by norm_num]
  norm_num
  ring

private lemma nearMass_le_inner {x : X} (hq : 0 < q) (hL : 1 ≤ L)
    (hi : IntegrableOn (fun y => |f y| ^ q) (ball 0 (16*L)))
    (hx : x ∈ ball 0 (2*L)) :
    nearMass q f x ^ (1/q) ≤ (∫ y in ball 0 (16*L), |f y|^q) ^ (1/q) := by
  have hsub : nearDisk x ⊆ ball 0 (16*L) := fun y hy =>
    mem_ball.mpr ((dist_triangle y x 0).trans_lt (by
      linarith only [mem_ball.mp (nearDisk_subset_ball x hy), mem_ball.mp hx, hL]))
  exact Real.rpow_le_rpow (nearMass_nonneg _ _ _)
    (setIntegral_mono_set hi (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall fun _ h => hsub h)) (by positivity)


/-- Centering controls the near mass and cancels out of the relative velocity.
In the large-radius regime the eighth moment is used only in the regular
part of the velocity. The singular part retains the entropy exponent. -/
theorem dyadic_centered_drift {x : X}
    (hq : 2 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1) (hb : 0 ≤ b)
    (hbq : b*q < 2) (hM : 0 ≤ M) (hf : Measurable (F s))
    (hfm : ∀ᵐ x : X, |F s x| ≤ M) (hη : 0 < η)
    (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hk : ∀ n, entropyRatio q r ξ b F n s ≤ η ^ q)
    (i : ℕ) (hx : x ∈ ball 0 (2 * dyadic i)) :
    nearMass q (fun y => F s y - center q cutoff (F s) (dyadic i)) x ^ (1/q) +
        ‖∫ y, relativeTailIntegrand 1 (F s) x y‖ ≤
      (velocityInnerCost q b + velocityLargeCost q + velocityOuterCost q b) *
        η * dyadic i := by
  let L := dyadic i
  let m := center q cutoff (F s) L
  let w := fun y => F s y - m
  have hL : 1 ≤ L := dyadic_one _
  have hL0 := one_pos.trans_le hL
  have hq1 := one_lt_two.trans hq
  have hq0 := one_pos.trans hq1
  have hw : Measurable w := hf.sub_const m
  have hi (D : ℝ) (_ : 1 ≤ D) : IntegrableOn (fun y => |w y| ^ q) (ball 0 D) :=
    localMoments_of_bounded hq0 hf hfm 0 D m
  obtain ⟨hw₀,hw₁⟩ := outerWeight_control hq1.le (velocityExponent_lt hq hbq) hη
    (velocityMassCost_pos hq b).le hw hi (velocity_mass_growth hq hr hr1 hξ hb hM hf hfm hη hk i)
  have hout : 32 * L * (∫ y in (ball 0 L)ᶜ, outerWeight w y) ≤
      velocityOuterCost q b * η * L := by
    refine (mul_le_mul_of_nonneg_left hw₁ (by positivity : 0 ≤ 32 * L)).trans_eq ?_
    unfold velocityOuterCost
    ring
  have ht : Integrable (relativeTailIntegrand 1 (F s) x) :=
    (relativeTail_integrable one_pos x).1.bdd_smul M hf.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hfm)
  have he : (∫ y, relativeTailIntegrand 1 w x y) =
      ∫ y, relativeTailIntegrand 1 (F s) x y := by
    simpa only [one_mul,one_smul] using (relativeTail_normalize one_pos 1 m ht).2
  rw [← he]
  change nearMass q w x ^ (1/q) + ‖∫ y, relativeTailIntegrand 1 w x y‖ ≤
    (velocityInnerCost q b + velocityLargeCost q + velocityOuterCost q b) * η * L
  rcases le_total (r * L) (r^ξ) with hscale|hscale
  · have hi' := hi (16*L) (by linarith)
    have htail := (relativeTail_split hq1 hL hw hi' hw₀ hx).2
    have hJ : (∫ y in ball 0 (16*L), |w y|^q) ^ (1/q) ≤
        (dyadicCost q * 16^((1+b)*q)) ^ (1/q) * (η * L) :=
      velocity_mass_small hq hr hb hM hf hfm hη hk i hscale
    have hnear := (nearMass_le_inner hq0 hL hi' hx).trans hJ
    have htail' := htail.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hJ (tailHolderCost_pos hq1).le) zero_le_two) hout)
    have hbonus := mul_nonneg (velocityLargeCost_pos q).le (mul_nonneg hη.le hL0.le)
    unfold velocityInnerCost
    linarith only [hnear,htail',hbonus]
  · have hwm : ∀ᵐ y : X, |w y| ≤ 2 * M :=
      centered_amplitude hq hL0 hM hf hfm
    obtain ⟨hlo,hhi⟩ := velocity_amplitude_large hr hM hL hη hsmall hscale
    obtain ⟨hi8,hJ⟩ := eighth_mass_large hL0 hη hw hwm hlo
    have h8 : (1:ℝ) < 8 := by norm_num
    have htail := (relativeTail_split h8 hL hw hi8 hw₀ hx).2
    have htail' := htail.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hJ (tailHolderCost_pos h8).le) zero_le_two) hout)
    have hnear := nearMass_large hq0 hL0 hη hw hwm hhi x
    have hbonus := mul_nonneg (velocityInnerCost_pos hq b).le (mul_nonneg hη.le hL0.le)
    unfold velocityLargeCost
    linarith only [hnear,htail',hbonus]


/-- Uniform estimate (R). Only the deviation from the velocity split enters,
so the bound is independent of the choice of velocity gauge. -/
theorem dyadic_joint_drift {v : X → X}
    (hq : 2 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1) (hb : 0 ≤ b)
    (hbq : b*q < 2) (hM : 0 ≤ M) (hf : Measurable (F s))
    (hfm : ∀ᵐ x : X, |F s x| ≤ M) (hη : 0 < η)
    (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hk : ∀ n, entropyRatio q r ξ b F n s ≤ η ^ q)
    (hv : ∀ᵐ x : X, ‖v x - (∫ y, patchNear 1 (F s) x y) -
      ∫ y, relativeTailIntegrand 1 (F s) x y‖ ≤ η)
    (i : ℕ) : ∀ᵐ x ∂volume.restrict (ball 0 (2*dyadic i)),
      nearMass q (fun y => F s y - center q cutoff (F s) (dyadic i)) x ^ (1/q) +
      ‖v x - ∫ y, patchNear 1 (F s) x y‖ ≤ velocityCost q b * η * dyadic i := by
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hv] with x hx hvx
  have h := dyadic_centered_drift hq hr hr1 hξ hb hbq hM hf hfm hη hsmall hk i hx
  have htr := (norm_sub_norm_le (v x - ∫ y, patchNear 1 (F s) x y)
    (∫ y, relativeTailIntegrand 1 (F s) x y)).trans hvx
  have hδ := le_mul_of_one_le_right hη.le (dyadic_one i)
  unfold velocityCost
  linarith only [h,hδ,htr]

theorem dyadic_drift_cap {v : X → X}
    (hq : 2 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1) (hb : 0 ≤ b)
    (hbq : b*q < 2) (hM : 0 ≤ M) (hf : Measurable (F s))
    (hfm : ∀ᵐ x : X, |F s x| ≤ M) (hη : 0 < η)
    (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hk : ∀ n, entropyRatio q r ξ b F n s ≤ η ^ q)
    (hv : ∀ᵐ x : X, ‖v x - (∫ y, patchNear 1 (F s) x y) -
      ∫ y, relativeTailIntegrand 1 (F s) x y‖ ≤ η)
    (i : ℕ) : driftCap q (velocityCost q b * η) (dyadic i) (F s) v := by
  filter_upwards [dyadic_joint_drift hq hr hr1 hξ hb hbq hM hf hfm hη hsmall hk hv i] with x hx
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hx,
    le_trans (le_add_of_nonneg_left (Real.rpow_nonneg (nearMass_nonneg _ _ _) _)) hx⟩

/-- The exact split delivered by the physical normalization has a single
space-independent error vector, simultaneously for all radii. -/
theorem dyadic_drift_cap_of_split {v : X → X}
    (hq : 2 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1) (hb : 0 ≤ b)
    (hbq : b*q < 2) (hM : 0 ≤ M) (hf : Measurable (F s))
    (hfm : ∀ᵐ x : X, |F s x| ≤ M) (hη : 0 < η)
    (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hk : ∀ n, entropyRatio q r ξ b F n s ≤ η ^ q)
    (hv : ∃ z : X, ‖z‖ ≤ η ∧ ∀ᵐ x : X,
      v x = (∫ y, relativeTailIntegrand 1 (F s) x y) + z + ∫ y, patchNear 1 (F s) x y)
    (i : ℕ) : driftCap q (velocityCost q b * η) (dyadic i) (F s) v := by
  obtain ⟨z,hz,hv⟩ := hv
  refine dyadic_drift_cap hq hr hr1 hξ hb hbq hM hf hfm hη hsmall hk ?_ i
  filter_upwards [hv] with x hx
  rwa [hx,add_sub_cancel_right,add_sub_cancel_left]

/-- The form needed by the time-dependent entropy bootstrap. -/
theorem dyadic_drift_cap_ae {v : ℝ → X → X} {a d : ℝ}
    (hq : 2 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : ξ ≤ 1) (hb : 0 ≤ b)
    (hbq : b*q < 2) (hM : 0 ≤ M) (hf : Measurable (Function.uncurry F))
    (hfm : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x : X, |F t x| ≤ M)
    (hη : 0 < η) (hsmall : M * r ^ ((3/4:ℝ)*(1-ξ)) ≤ η)
    (hv : ∀ᵐ t ∂volume.restrict (Icc a d), ∃ z : X, ‖z‖ ≤ η ∧ ∀ᵐ x : X,
      v t x = (∫ y, relativeTailIntegrand 1 (F t) x y) + z + ∫ y, patchNear 1 (F t) x y)
    (N : ℕ) :
    ∀ᵐ t ∂volume.restrict (Icc a d), (∀ i, entropyRatio q r ξ b F i t ≤ η^q) →
      ∀ i ≤ N, driftCap q (velocityCost q b * η) (dyadic i) (F t) (v t) := by
  filter_upwards [hfm,hv] with t ht hv'
  intro hk i _
  exact dyadic_drift_cap_of_split hq hr hr1 hξ hb hbq hM hf.of_uncurry_left ht hη
    hsmall hk hv' i


/-- The physical amplitude may grow like the inverse critical power.
The change of regime leaves a strictly positive decay exponent. -/
theorem velocity_small_limit {β : ℝ} (A : ℝ) (h : 1-β < (3/4:ℝ)*(1-ξ)) :
    Tendsto (fun r : ℝ => A * r^(-(1-β)) * r^((3/4:ℝ)*(1-ξ))) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : 0 < -(1-β)+(3/4:ℝ)*(1-ξ) := by linarith
  have hu : Tendsto (fun r : ℝ => A * r^(-(1-β)+(3/4:ℝ)*(1-ξ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (ht.rpow_const_nhds_zero hpow).const_mul A
  refine hu.congr' ?_
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hp] with r hr
  rw [Real.rpow_add hr, mul_assoc]

theorem velocity_small_eventually {β : ℝ} (A : ℝ) (hβ : 2/3 ≤ β) (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, A * r^(-(1-β)) * r^((3/4:ℝ)*(1-β/2)) ≤ η := by
  have h : 1-β < (3/4:ℝ)*(1-β/2) := by linarith
  exact (velocity_small_limit A h).eventually (ge_mem_nhds hη)

end Iteration
end PartialSQG
end
