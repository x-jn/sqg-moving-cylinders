/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.CappedTail
public import PartialSQG.MollifyError
public import PartialSQG.EntropyPair

/-!
# The exterior entropy error on radii at most one

At radius ℓ choose an amplitude U ≥ ℓ whose q-th power times ℓ² controls
the mollification error. Dividing the error by U before using its q-th
power avoids a second Hölder estimate. The fixed exterior uses the actual
inverse-cubic moment of the scalar.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open Set Filter MeasureTheory Metric

variable {β q σ μ ε U A D ℓ c B : ℝ} {f : X → ℝ}

/-- Interior growth, the smoothing error, and the fixed exterior. -/
def rawTailCost (β σ A D : ℝ) : ℝ :=
  (2*A+D+1) * kernelC β + 1 + 5 * cappedTailC σ

private theorem error_linear {a : ℝ} (hq : 1 ≤ q) (hU : 0 < U) (ha : 0 ≤ a) :
    a ≤ U + U/U^q * a^q := by
  rcases le_or_gt a U with hs | hs
  · exact hs.trans (le_add_of_nonneg_right (by positivity))
  have hp := Real.rpow_le_rpow hU.le hs.le (sub_nonneg.mpr hq)
  have ha' := hU.trans hs
  rw [Real.rpow_sub_one hU.ne', Real.rpow_sub_one ha'.ne'] at hp
  rw [div_le_div_iff₀ hU ha'] at hp
  apply le_add_of_nonneg_of_le hU.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hp]

private theorem raw_tail_point (hβ : 0 < β) (hq : 1 ≤ q) (hl : 0 < ℓ)
    (hμ : μ ≤ ℓ) (hU : ℓ ≤ U) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h₀ : |mollify ε f 0| ≤ A)
    (hg : ∀ y : X, ‖y‖ ≤ 8 → |mollify ε f y - mollify ε f 0| ≤ A * (‖y‖+μ))
    (hc : |c - mollify ε f 0| ≤ D*U) (y : X) (hy : y ∉ ball (0:X) (4*ℓ)) :
    |f y-c| * len (y-0) ^ (-(3+β)) ≤
      (2*A+D+1)*(U/ℓ) * len y ^ (-β-2) +
      (U/U^q * ℓ^(-(3+β))) * (ball (0:X) 8).indicator
        (fun z => |f z - mollify ε f z|^q) y +
      |f y| * (max 1 ‖y‖)^(-3:ℝ) := by
  rw [sub_zero]
  rw [mem_ball_zero_iff, not_lt] at hy
  have hu := hl.trans_le hU
  have hy' : ℓ ≤ len y := by linarith [norm_le_len y]
  have ht := hl.trans_le hy'
  have hp := Real.rpow_pos_of_pos ht (-(3+β))
  have hs : U ≤ U/ℓ * len y :=
    (div_mul_cancel₀ _ hl.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hy' (by positivity))
  have hn : ‖y‖ ≤ U/ℓ * len y :=
    (norm_le_len _).trans (le_mul_of_one_le_left ht.le ((one_le_div hl).mpr hU))
  have hid : (2*A+D+1)*(U/ℓ) * len y ^ (-β-2) =
      ((2*A+D+1)*(U/ℓ)*len y) * len y^(-(3+β)) := by
    rw [show -β-2 = -(3+β)+1 by ring, Real.rpow_add_one ht.ne']
    ring
  rw [hid]
  by_cases h8 : y ∈ ball (0:X) 8
  · rw [indicator_of_mem h8]
    have hloc : |f y-c| ≤ ((2*A+D+1)*(U/ℓ)*len y) +
        U/U^q * |f y - mollify ε f y|^q := by
      rw [abs_sub_comm] at hc
      have h₁ := abs_sub_le (f y) (mollify ε f y) c
      have h₂ := abs_sub_le (mollify ε f y) (mollify ε f 0) c
      linarith only [h₁,h₂,hc,error_linear hq hu (abs_nonneg (f y - mollify ε f y)),
        hg y (mem_ball_zero_iff.mp h8).le, hs, mul_le_mul_of_nonneg_left hs hD,
        mul_le_mul_of_nonneg_left hn hA, mul_le_mul_of_nonneg_left (hμ.trans (hU.trans hs)) hA]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_of_nonneg_right hloc hp.le).trans
    rw [add_mul]
    exact add_le_add le_rfl (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hl hy' (by linarith)) (by positivity)) (by positivity))
  · rw [indicator_of_notMem h8, mul_zero, add_zero]
    have hy8 : 8 ≤ ‖y‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr h8)
    have h₁ : 1 ≤ ‖y‖ := by linarith
    have hc' : |c| ≤ (2*A+D+1)*(U/ℓ)*len y := by
      have htri := abs_sub_le c (mollify ε f 0) 0
      rw [sub_zero,sub_zero] at htri
      linarith only [htri, h₀, hc, mul_le_mul_of_nonneg_left hs hD, h₁.trans hn,
        mul_le_mul_of_nonneg_left (h₁.trans hn) hA, hA]
    have hk : len y ^ (-(3+β)) ≤ (max 1 ‖y‖)^(-3:ℝ) := by
      rw [max_eq_right h₁]
      exact (Real.rpow_le_rpow_of_exponent_le (h₁.trans (norm_le_len y))
        (show -(3+β) ≤ -3 by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h₁) (norm_le_len _) (by norm_num))
    apply (mul_le_mul_of_nonneg_right (abs_sub (f y) c) hp.le).trans
    rw [add_mul, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right hc' hp.le)
      (mul_le_mul_of_nonneg_left hk (abs_nonneg _))

private theorem error_cost (hl : 0 < ℓ) (hU : 0 < U) (β q : ℝ) :
    (U/U^q * ℓ^(-(3+β))) * (ℓ^2*U^q) = U/ℓ * ℓ^(-β) := by
  rw [Real.rpow_neg hl.le, Real.rpow_add hl, Real.rpow_ofNat, Real.rpow_neg hl.le]
  field_simp

/-- The factor ℓ in the exterior entropy error leaves precisely U ℓ^(-β). -/
theorem raw_tail_bound (hβ : 0 < β) (hq : 1 ≤ q) (hσ : σ < 1)
    (hε : 0 < ε) (hl : 0 < ℓ) (hl' : ℓ ≤ 1) (hμ : μ ≤ ℓ)
    (hU : ℓ ≤ U) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf : Measurable f) (hb : ∀ᵐ y ∂volume, |f y| ≤ B)
    (hx : ∀ R : ℝ, 1 ≤ R → mass q f 0 R 0 ≤ R^(2+σ*q))
    (h₀ : |mollify ε f 0| ≤ A)
    (hg : ∀ y : X, ‖y‖ ≤ 8 → |mollify ε f y - mollify ε f 0| ≤ A * (‖y‖+μ))
    (hc : |c - mollify ε f 0| ≤ D*U) (he : mollError q ε f ≤ ℓ^2*U^q) :
    ℓ * entropyTail β f c 0 ℓ ≤ rawTailCost β σ A D * (U * ℓ^(-β)) := by
  have hu := hl.trans_le hU
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨hWi, hW⟩ := capped_tail_of_rpow (A := 1) hσ hq hf
    (fun R _ => by simpa using localMoments_of_bounded hq' hf hb 0 R 0)
    (fun R hR => by simpa [mass,mul_comm σ q] using hx R hR)
  let S := (ball (0:X) (4*ℓ))ᶜ
  let d := (ball (0:X) 8).indicator (fun y => |f y - mollify ε f y|^q)
  let w := fun y => |f y| * (max 1 ‖y‖)^(-3:ℝ)
  have hd : Integrable d :=
    (mollify_error_integrable hε hq' hf hb _ _).integrable_indicator measurableSet_ball
  have hd₀ : 0 ≤ᵐ[volume] d := Eventually.of_forall
    (indicator_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hder : (∫ y in S, d y) ≤ ℓ^2*U^q := by
    refine (setIntegral_le_integral hd hd₀).trans ?_
    simpa only [mollError,d,integral_indicator measurableSet_ball] using he
  have hw : (∫ y in S, w y) ≤ 5 * cappedTailC σ := by
    refine (setIntegral_le_integral hWi
      (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (by positivity))).trans ?_
    simpa only [show (4:ℝ)+1 = 5 by norm_num] using hW
  have hℓ : 0 < 4*ℓ := by positivity
  have hi := (integrableOn_len_ball_compl hβ hℓ).integrable.const_mul ((2*A+D+1)*(U/ℓ))
  have hj := (hd.integrableOn (s := S)).integrable.const_mul (U/U^q * ℓ^(-(3+β)))
  have hf' := (integrableOn_entropyTail hβ hl hf hb c 0).integrable
  have ht : entropyTail β f c 0 ℓ ≤
      ((2*A+D+1)*(U/ℓ)) * (∫ y in S, len y ^ (-β-2)) +
      (U/U^q * ℓ^(-(3+β))) * (∫ y in S, d y) + ∫ y in S, w y := by
    have hbound := integral_mono_ae hf' ((hi.add hj).add (hWi.integrableOn (s := S)))
      ((ae_restrict_mem (show MeasurableSet S from measurableSet_ball.compl)).mono
        (fun y hy => raw_tail_point hβ hq hl hμ hU hA hD h₀ hg hc y hy))
    rw [integral_add' (hi.add hj) hWi.integrableOn, integral_add' hi hj, integral_const_mul,
      integral_const_mul] at hbound
    exact hbound
  have hk : (∫ y in S, len y ^ (-β-2)) ≤ kernelC β * ℓ^(-β) :=
    (integral_len_ball_compl_le hβ hℓ).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl
        (by linarith : ℓ ≤ 4*ℓ) (neg_nonpos.mpr hβ.le)) (kernelC_pos hβ).le)
  have hj' := mul_le_mul_of_nonneg_left hder
    (show 0 ≤ U/U^q * ℓ^(-(3+β)) by positivity)
  rw [error_cost hl hu] at hj'
  have hscale : 1 ≤ U/ℓ * ℓ^(-β) :=
    one_le_mul_of_one_le_of_one_le ((one_le_div hl).mpr hU)
      ((Real.rpow_zero _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith)))
  have ht' := ht.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) hj')
    (hw.trans (le_mul_of_one_le_right
      (mul_nonneg (by norm_num) (cappedTailC_pos hσ).le) hscale)))
  exact (mul_le_mul_of_nonneg_left ht' hl.le).trans_eq (by
    unfold rawTailCost
    field_simp)

end PartialSQG.Iteration
