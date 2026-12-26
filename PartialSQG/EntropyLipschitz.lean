/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Kernel
public import PartialSQG.MovingTest
public import PartialSQG.EntropyTime

/-!
# Uniform control in the entropy shift for a moving cutoff

Three spacetime integrals control all the fluxes at once. In particular
the exceptional times in the spatial pair estimates are independent of
the shift. The factor multiplying the difference of the cutoffs uses
only one power of the scalar difference, and the other term uses two.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
noncomputable section
namespace PartialSQG

/-- An explicit time-integrable modulus for the dependence on the scalar shift. -/
def movingLip (α β : ℝ) (θ : Scalar) (u : Vector) (q B : ℝ) (φ : X → ℝ)
    (Y v : ℝ → X) (t : ℝ) : ℝ :=
  |q * (B+B) ^ (q-1) * (∫ x, |movingDrift u φ Y v t x|)| +
  |α/2| * |q * (q-1) * ((q-2) * (2*B) ^ (q-3)) *
    (∫ z : X × X, |φ (z.1 - Y t)| * (θ t z.1 - θ t (z.1 + z.2))^2 *
      len z.2 ^ (-(2+β))) +
    q * (q-1) * (2*B) ^ (q-2) *
    (∫ z : X × X, |φ (z.1 - Y t) - φ (z.1 + z.2 - Y t)| *
      |θ t z.1 - θ t (z.1 + z.2)| * len z.2 ^ (-(2+β)))|

variable {α β q B a d : ℝ} {θ : Scalar} {u : Vector} {φ : X → ℝ} {Y v : ℝ → X}

theorem MovingControl.integrable_lip (h : MovingControl β θ u φ Y v a d)
    (α q B : ℝ) : IntegrableOn (movingLip α β θ u q B φ Y v) (Icc a d) := by
  exact (h.drift.abs.integral_prod_left.const_mul _).abs.add
    (((h.energy.integral_prod_left.const_mul _).add
      (h.difference.integral_prod_left.const_mul _)).abs.const_mul _)

private theorem combine_flux_diff {x y z w c D A C : ℝ} (hD : 0 ≤ D)
    (hx : |x-y| ≤ D * A) (hz : |z-w| ≤ D * C) :
    |x - c*z - (y - c*w)| ≤ D * (|A| + |c| * |C|) := by
  rw [show x - c*z - (y - c*w) = (x-y) - c*(z-w) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, mul_add, mul_left_comm D |c|]
  exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left (le_abs_self A) hD))
    (mul_le_mul_of_nonneg_left
      (hz.trans (mul_le_mul_of_nonneg_left (le_abs_self C) hD)) (abs_nonneg _))

/-- Full-measure family of slices supporting the pair integral, the transport
integral and a common shift modulus for the difference of the two fluxes. -/
theorem MovingControl.ae_lip (h : MovingControl β θ u φ Y v a d)
    (α : ℝ) (hq : 3 ≤ q) (hθ : Measurable (Function.uncurry θ)) (hφ : Measurable φ)
    (hb : ∀ᵐ t ∂volume.restrict (Icc a d), ∀ᵐ x, |θ t x| ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc a d),
      Integrable (movingDrift u φ Y v t) ∧
      (∀ p ∈ Icc (-B) B,
        Integrable (fun x => movingDrift u φ Y v t x * |θ t x - p| ^ q) ∧
        Integrable (fun z : X × X =>
          shiftPair q (φ (z.1 - Y t)) (φ (z.1 + z.2 - Y t))
            (θ t z.1) (θ t (z.1 + z.2)) p * len z.2 ^ (-(2+β)))) ∧
      0 ≤ movingLip α β θ u q B φ Y v t ∧
      ∀ p ∈ Icc (-B) B, ∀ r ∈ Icc (-B) B,
        |movingRHS α β θ u q φ Y v p t - movingRHS α β θ u q φ Y v r t| ≤
        |p-r| * movingLip α β θ u q B φ Y v t := by
  have hq' : 2 ≤ q := by linarith
  filter_upwards [hb,h.drift.prod_right_ae,h.energy.prod_right_ae,
    h.difference.prod_right_ae] with t ht hd hs hu
  have hf : Measurable (θ t) := hθ.of_uncurry_left
  have hψ : Measurable (fun x : X => φ (x-Y t)) :=
    hφ.comp (measurable_id.sub measurable_const)
  have h₁ : ∀ᵐ z : X × X, |θ t z.1| ≤ B := Measure.quasiMeasurePreserving_fst.ae ht
  have h₂ : ∀ᵐ z : X × X, |θ t (z.1 + z.2)| ≤ B :=
    (measurePreserving_add_prod (volume : Measure X) (volume : Measure X)).quasiMeasurePreserving.ae h₁
  have hsum : Measurable (fun z : X × X => z.1 + z.2) := measurable_fst.add measurable_snd
  have hp := shiftPair_integral (μ := (volume : Measure (X × X))) hq
    (hψ.comp measurable_fst) (hψ.comp hsum) (hf.comp measurable_fst) (hf.comp hsum)
    ((measurable_len_rpow (-(2+β))).comp measurable_snd) h₁ h₂
    (by simpa only [Function.comp_apply,abs_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)]
      using hs)
    (by simpa only [Function.comp_apply,abs_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)]
      using hu)
  simp only [Function.comp_apply,abs_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)] at hp
  refine ⟨hd, fun p hpb => ⟨integrable_shiftEnergy hq' hd hf ht p,
    (hp.1 p (abs_le.mpr hpb)).1⟩, add_nonneg (abs_nonneg _) (mul_nonneg
      (abs_nonneg _) (abs_nonneg _)), ?_⟩
  intro p hpb r hrb
  exact combine_flux_diff (abs_nonneg (p-r))
    (shiftEnergy_lipschitz_signed hq' hd hf ht (abs_le.mpr hpb) (abs_le.mpr hrb))
    (hp.2 p r (abs_le.mpr hpb) (abs_le.mpr hrb))


/-- A globally measurable representative of the spatial minimizer. Its
definition outside the good slices uses clipping to the essential range. -/
def movingSelector (θ : Scalar) (q B : ℝ) (φ : X → ℝ) (Y : ℝ → X) (t : ℝ) : ℝ :=
  shiftMin volume q (fun x => φ (x-Y t)) (fun x => max (-B) (min B (θ t x)))

theorem movingSelector_eq {t : ℝ} (ht : ∀ᵐ x, |θ t x| ≤ B) (q : ℝ) (φ : X → ℝ)
    (Y : ℝ → X) :
    movingSelector θ q B φ Y t = shiftMin volume q (fun x => φ (x-Y t)) (θ t) := by
  apply shiftMin_congr
  filter_upwards [ht] with x hx
  rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem movingSelector_measurable_bound (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (Function.uncurry θ)) (hY : Measurable Y)
    (hφ : Measurable φ) (hi : Integrable φ) (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x) :
    Measurable (movingSelector θ q B φ Y) ∧ ∀ t, |movingSelector θ q B φ Y t| ≤ B := by
  let g : Scalar := fun t x => max (-B) (min B (θ t x))
  have hg : Measurable (Function.uncurry g) :=
    measurable_const.max (measurable_const.min hθ)
  have hb (t : ℝ) : ∀ᵐ x, |g t x| ≤ B :=
    ae_of_all _ fun _ => abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩
  have hi' (t : ℝ) : Integrable (fun x => φ (x-Y t)) :=
    (measurePreserving_sub_right volume (Y t)).integrable_comp_of_integrable hi
  have h₀' (t : ℝ) : ∀ᵐ x, 0 ≤ φ (x-Y t) := ae_of_all _ fun _ => h₀ _
  have hm' (t : ℝ) : 0 < ∫ x, φ (x-Y t) := by rw [integral_sub_right_eq_self]; exact hm
  refine ⟨?_, fun t => abs_shiftMin_le hq (hi' t) (h₀' t) (hm' t)
    hg.of_uncurry_left hB (hb t)⟩
  apply measurable_of_Iio
  intro p
  have he : movingSelector θ q B φ Y ⁻¹' Iio p =
      (fun t => shiftMoment volume q (fun x => φ (x-Y t)) (g t) p) ⁻¹' Iio 0 := by
    ext t
    exact shiftMin_lt_iff hq (hi' t) (h₀' t) (hm' t) hg.of_uncurry_left hB (hb t) p
  have h : Measurable (fun z : Z => φ (z.2-Y z.1) * shiftSlope q (g z.1 z.2-p)) :=
    (hφ.comp (measurable_snd.sub (hY.comp measurable_fst))).mul
      ((continuous_shiftSlope hq).measurable.comp (hg.sub measurable_const))
  rw [he]
  exact h.stronglyMeasurable.integral_prod_right'.measurable measurableSet_Iio

theorem movingSelector_optimal {t : ℝ} (hq : 2 ≤ q) (hB : 0 ≤ B)
    (hθ : Measurable (θ t)) (ht : ∀ᵐ x, |θ t x| ≤ B)
    (hi : Integrable φ) (h₀ : ∀ x, 0 ≤ φ x) (hm : 0 < ∫ x, φ x) (Y : ℝ → X) :
    let m := movingSelector θ q B φ Y t
    shiftMoment volume q (fun x => φ (x-Y t)) (θ t) m = 0 ∧
      (∀ p, movingMass θ q φ Y m t ≤ movingMass θ q φ Y p t) ∧
      movingMass θ q φ Y m t ≤ (∫ x, φ x) * B ^ q := by
  have hi' : Integrable (fun x => φ (x-Y t)) :=
    (measurePreserving_sub_right volume (Y t)).integrable_comp_of_integrable hi
  have h₀' : ∀ᵐ x, 0 ≤ φ (x-Y t) := ae_of_all _ fun _ => h₀ _
  have hm' : 0 < ∫ x, φ (x-Y t) := by rw [integral_sub_right_eq_self]; exact hm
  rw [movingSelector_eq ht]
  have h := shiftEnergy_shiftMin_le_mass hq hi' h₀' hm' hθ hB ht
  rw [integral_sub_right_eq_self] at h
  exact ⟨shiftMoment_shiftMin hq hi' h₀' hm' hθ hB ht,
    shiftEnergy_shiftMin_le hq hi' h₀' hm' hθ hB ht, h⟩

theorem movingMass_lipschitz {t : ℝ} (hq : 2 ≤ q)
    (hθ : Measurable (θ t)) (ht : ∀ᵐ x, |θ t x| ≤ B)
    (hi : Integrable φ) (h₀ : ∀ x, 0 ≤ φ x) (Y : ℝ → X)
    (p : ℝ) (hp : p ∈ Icc (-B) B) (r : ℝ) (hr : r ∈ Icc (-B) B) :
    |movingMass θ q φ Y p t - movingMass θ q φ Y r t| ≤
      |p-r| * ((∫ x, φ x) * (q * (B+B) ^ (q-1))) := by
  have hi' : Integrable (fun x => φ (x-Y t)) :=
    (measurePreserving_sub_right volume (Y t)).integrable_comp_of_integrable hi
  have h := shiftEnergy_lipschitz hq hi' (ae_of_all _ fun x => h₀ (x-Y t)) hθ ht
    (abs_le.mpr hp) (abs_le.mpr hr)
  rw [integral_sub_right_eq_self, mul_comm _ |p-r|] at h
  exact h

end PartialSQG
