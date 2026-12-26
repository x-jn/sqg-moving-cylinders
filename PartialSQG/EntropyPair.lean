/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EntropyTail
public import PartialSQG.Cutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound for the localized power dissipation

The two-point integral is taken over the whole plane at a single time.
Inside the quadrupled ball we retain a positive power energy and estimate
the cutoff difference by an integrable kernel. The two exterior rectangles
use the exact moment cancellation. Constants are independent of the
radius, the center and the essential bound for the scalar.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Metric MeasureTheory

def entropyGain (q : ℝ) : ℝ := q * (2 : ℝ) ^ (2-q)

def entropyInteriorC (β q L : ℝ) : ℝ :=
  4 * q * L * kernelC (1-β) * (8 : ℝ) ^ (1-β)

def entropyExteriorC (β q : ℝ) : ℝ := 2 * q * dissFarC β

variable {χ f : X → ℝ} {β q L ℓ m B : ℝ} {c : X}

theorem entropyGain_pos (hq : 2 ≤ q) : 0 < entropyGain q := by
  have hq₀ : 0 < q := by linarith
  unfold entropyGain
  positivity

theorem entropyInteriorC_nonneg (hβ : β < 1) (hq : 2 ≤ q) (hL : 0 ≤ L) :
    0 ≤ entropyInteriorC β q L := by
  have hq₀ : 0 < q := by linarith
  have hk := kernelC_pos (sub_pos.mpr hβ)
  unfold entropyInteriorC
  positivity

theorem entropyExteriorC_pos (hβ : 0 < β) (hq : 2 ≤ q) : 0 < entropyExteriorC β q := by
  have hq₀ : 0 < q := by linarith
  have hk := dissFarC_pos hβ
  unfold entropyExteriorC
  positivity

theorem entropyCutoff_cutoff (hℓ : 0 < ℓ) : EntropyCutoff (cutoff ℓ) cutoffC ℓ 0 :=
  ⟨zero_le_one.trans cutoffC_one, (cutoff_contDiff ℓ).continuous.measurable,
    cutoff_nonneg _, cutoff_le_one _, fun _ hx => cutoff_one hℓ hx,
    fun _ hx => cutoff_zero hℓ hx, cutoff_lip hℓ⟩

/-- Symmetric majorization by a product after the change y = x + h. -/
private theorem entropy_product_bound {U K : X → ℝ} {F : X × X → ℝ}
    {D : Set (X × X)} {A : ℝ}
    (hU : Integrable U) (hK : Integrable K) (hU₀ : ∀ x, 0 ≤ U x)
    (hK₀ : ∀ x, 0 ≤ K x) (hA : 0 ≤ A)
    (hF : Measurable F) (hF₀ : ∀ z, 0 ≤ F z) (hD : MeasurableSet D)
    (hdom : ∀ z ∈ D, F z ≤ A * (U z.1 * K (z.2-z.1) + U z.2 * K (z.1-z.2))) :
    IntegrableOn F D ∧
      (∫ z in D, F z) ≤ 2 * A * (∫ x, U x) * ∫ h, K h := by
  let P := fun z : X × X => U z.1 * K (z.2-z.1)
  let Q := fun z : X × X => A * (P z + P z.swap)
  have hp := measurePreserving_prod_sub (volume : Measure X) (volume : Measure X)
  have hi : Integrable P :=
    (hp.integrable_comp (hU.mul_prod hK).aestronglyMeasurable).mpr (hU.mul_prod hK)
  have hs : Integrable (fun z : X × X => P z.swap) := hi.swap
  have hQ : Integrable Q := (hi.add hs).const_mul A
  have hQ₀ : ∀ z, 0 ≤ Q z := fun z => mul_nonneg hA (add_nonneg
    (mul_nonneg (hU₀ z.1) (hK₀ _)) (mul_nonneg (hU₀ z.2) (hK₀ _)))
  have hI : IntegrableOn F D := by
    apply hQ.integrableOn.integrable.mono' hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ z)]
    exact hdom z hz
  have hi' : (∫ z, P z) = (∫ x, U x) * ∫ h, K h := by
    rw [Measure.volume_eq_prod X X] at hi ⊢
    rw [integral_prod P hi]
    simp only [P, integral_const_mul, integral_sub_right_eq_self, integral_mul_const]
  have hs' : (∫ z : X × X, P z.swap) = ∫ z, P z := by
    rw [Measure.volume_eq_prod X X, integral_prod_swap]
  refine ⟨hI, (setIntegral_mono_on hI hQ.integrableOn hD hdom).trans ?_⟩
  refine (setIntegral_le_integral hQ (ae_of_all _ hQ₀)).trans_eq ?_
  unfold Q
  rw [integral_const_mul, integral_add hi hs, hs', hi']
  ring

/-- The only error incurred when using the smaller cutoff at both points. -/
def entropyCutoffError (β q : ℝ) (χ f : X → ℝ) (m : ℝ) (z : X × X) : ℝ :=
  |χ z.1-χ z.2| * (2*q*(|f z.1-m| ^ q + |f z.2-m| ^ q)) * len (z.1-z.2) ^ (-(2+β))

theorem entropyCutoffError_nonneg (hq : 2 ≤ q) (β : ℝ) (χ f : X → ℝ)
    (m : ℝ) (z : X × X) : 0 ≤ entropyCutoffError β q χ f m z := by
  have hq₀ : 0 < q := by linarith
  have hk := len_nonneg (z.1-z.2)
  unfold entropyCutoffError
  positivity

theorem measurable_entropyCutoffError (hχ : Measurable χ) (hf : Measurable f)
    (β q m : ℝ) : Measurable (entropyCutoffError β q χ f m) := by
  have hg : Measurable (fun x => |f x-m| ^ q) :=
    (continuous_abs.measurable.comp (hf.sub measurable_const)).pow_const q
  exact ((continuous_abs.measurable.comp
    ((hχ.comp measurable_fst).sub (hχ.comp measurable_snd))).mul
      (measurable_const.mul ((hg.comp measurable_fst).add (hg.comp measurable_snd)))).mul
        ((measurable_len_rpow _).comp (measurable_fst.sub measurable_snd))

/-- The kernel after one cutoff difference is integrable precisely in
the range needed here. The spatial constant costs ℓ to the power -β. -/
theorem entropyCutoffError_bound (hβ : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B) (m : ℝ) :
    IntegrableOn (entropyCutoffError β q χ f m) (ball c (4*ℓ) ×ˢ ball c (4*ℓ)) ∧
    (∫ z in ball c (4*ℓ) ×ˢ ball c (4*ℓ), entropyCutoffError β q χ f m z) ≤
      entropyInteriorC β q L * ℓ ^ (-β) * Iteration.mass q f c (4*ℓ) m := by
  let U := (ball c (4*ℓ)).indicator (fun x => |f x-m| ^ q)
  let K := (ball (0:X) (8*ℓ)).indicator (fun h => ‖h‖ * len h ^ (-(2+β)))
  let A := 2 * q * (L/ℓ)
  have hq₀ : 0 ≤ q := by linarith
  have hL := hχ.constant
  have hA : 0 ≤ A := by unfold A; positivity
  have hU : Integrable U :=
    (integrableOn_entropy_power hf hb c (4*ℓ) m hq₀).integrable_indicator measurableSet_ball
  have hK : Integrable K :=
    (integrableOn_norm_diss hβ (by positivity : 0 < 8*ℓ)).integrable_indicator measurableSet_ball
  have hU₀ (x : X) : 0 ≤ U x :=
    indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) x
  have hK₀ (x : X) : 0 ≤ K x :=
    indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (len_nonneg _) _)) x
  have h := entropy_product_bound hU hK hU₀ hK₀ hA
    (measurable_entropyCutoffError hχ.measurable hf β q m) (entropyCutoffError_nonneg hq _ _ _ _)
    (show MeasurableSet (ball c (4*ℓ) ×ˢ ball c (4*ℓ)) from measurableSet_ball.prod measurableSet_ball)
    (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      have hxy : x-y ∈ ball (0:X) (8*ℓ) := by
        rw [mem_ball_zero_iff, ← dist_eq_norm]
        rw [mem_ball] at hx hy
        linarith [dist_triangle x c y, dist_comm y c]
      have hyx : y-x ∈ ball (0:X) (8*ℓ) := by
        simpa only [mem_ball_zero_iff, norm_sub_rev y x] using hxy
      simp only [entropyCutoffError, U, K, indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem hxy, indicator_of_mem hyx, norm_sub_rev y x, len_sub_rev y x]
      have h' := hχ.lip x y
      rw [dist_eq_norm] at h'
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h'
        (by positivity)) (Real.rpow_nonneg (len_nonneg _) _)).trans_eq ?_
      unfold A
      ring)
  refine ⟨h.1, h.2.trans ?_⟩
  have hm : 0 ≤ Iteration.mass q f c (4*ℓ) m := Iteration.mass_nonneg _ _ _ _ _
  unfold U K
  rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
  refine (mul_le_mul_of_nonneg_left (integral_norm_diss_le hβ (by positivity : 0 < 8*ℓ))
    (mul_nonneg (by positivity : 0 ≤ 2*A) hm)).trans_eq ?_
  unfold entropyInteriorC A Iteration.mass
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hℓ.le,
    show 1-β = 1 + -β by ring, Real.rpow_add hℓ, Real.rpow_one]
  field_simp
  ring

private def entropyKept (β q : ℝ) (χ f : X → ℝ) (z : X × X) : ℝ :=
  min (χ z.1) (χ z.2) * (q * (2 : ℝ) ^ (2-q) * |f z.1-f z.2| ^ q) *
    len (z.1-z.2) ^ (-(2+β))

/-- Finiteness of the spatial q-energy follows from the signed integral
and the cutoff error. We do not assume its integrability beforehand. -/
theorem entropyPair_interior (hβ : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B)
    (hP : IntegrableOn (entropyPair β q χ f m) (ball c (4*ℓ) ×ˢ ball c (4*ℓ))) :
    Iteration.finitePair β q f c ℓ ∧
    entropyGain q * Iteration.pair β q f c ℓ ≤
      (∫ z in ball c (4*ℓ) ×ˢ ball c (4*ℓ), entropyPair β q χ f m z) +
        entropyInteriorC β q L * ℓ ^ (-β) * Iteration.mass q f c (4*ℓ) m := by
  let S := ball c (4*ℓ) ×ˢ ball c (4*ℓ)
  let T := ball (c,c) ℓ
  have ht : MeasurableSet T := measurableSet_ball
  have hsub : T ⊆ S := by
    unfold T S
    rw [← ball_prod_same]
    exact Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  obtain ⟨he,he'⟩ := entropyCutoffError_bound hβ hq hℓ hχ hf hb m
  have h : IntegrableOn (entropyKept β q χ f) S ∧
      (∫ z in S, entropyKept β q χ f z) ≤ (∫ z in S, entropyPair β q χ f m z) +
        ∫ z in S, entropyCutoffError β q χ f m z :=
    shiftPair_integral_lower hq m (hχ.measurable.comp measurable_fst)
      (hχ.measurable.comp measurable_snd) (hf.comp measurable_fst) (hf.comp measurable_snd)
      ((measurable_len_rpow (-(2+β))).comp (measurable_fst.sub measurable_snd))
      (ae_of_all _ fun _ => hχ.nonneg _) (ae_of_all _ fun _ => hχ.nonneg _)
      (ae_of_all _ fun _ => Real.rpow_nonneg (len_nonneg _) _) hP he
  have hn : ∀ z, 0 ≤ entropyKept β q χ f z := fun z =>
    mul_nonneg (mul_nonneg (le_min (hχ.nonneg _) (hχ.nonneg _))
      (mul_nonneg (entropyGain_pos hq).le (Real.rpow_nonneg (abs_nonneg _) _)))
      (Real.rpow_nonneg (len_nonneg _) _)
  have heq : EqOn (entropyKept β q χ f)
      (fun z => entropyGain q * Function.uncurry (powerJump β q f) z) T := by
    intro z hz
    rw [show T = ball c ℓ ×ˢ ball c ℓ from (ball_prod_same c c ℓ).symm] at hz
    simp only [entropyKept, hχ.inner _ hz.1, hχ.inner _ hz.2, min_self, one_mul,
      entropyGain, Function.uncurry, powerJump, abs_sub_comm (f z.2) (f z.1), mul_assoc]
  have hi := (h.1.mono_set hsub).congr_fun heq ht
  have hi' := hi.integrable.const_mul (entropyGain q)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ (entropyGain_pos hq).ne', one_mul] at hi'
  refine ⟨hi', ?_⟩
  have hlo := setIntegral_mono_set h.1 (ae_of_all _ hn) hsub.eventuallySubset
  rw [setIntegral_congr_fun ht heq, integral_const_mul] at hlo
  exact hlo.trans (h.2.trans (add_le_add le_rfl he'))

/-- Spatial part of the entropy inequality with an arbitrary center.
The input moment is the equation at the minimizing translate. The right
hand side keeps the sign of the original integral. -/
theorem entropyPair_lower (hβ : 0 < β) (hβ' : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable f) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B) (hm : shiftMoment volume q χ f m = 0)
    (hP : Integrable (entropyPair β q χ f m)) :
    Iteration.finitePair β q f c ℓ ∧
    entropyGain q * Iteration.pair β q f c ℓ ≤ (∫ z, entropyPair β q χ f m z) +
      entropyInteriorC β q L * ℓ ^ (-β) * Iteration.mass q f c (4*ℓ) m +
      entropyExteriorC β q * ℓ * Iteration.mass (q-1) f c (2*ℓ) m * entropyTail β f m c ℓ := by
  obtain ⟨hi,hcore⟩ := entropyPair_interior hβ' hq hℓ hχ hf hb hP.integrableOn
  have hfar := entropyPair_exterior hβ hq hℓ hχ hf hB hb hm hP
  refine ⟨hi, ?_⟩
  rw [entropyPair_split hℓ hχ hP]
  unfold entropyExteriorC Iteration.mass
  unfold Iteration.mass at hcore
  linarith only [hcore,hfar]

/-- The kernel and the scalar difference in the input use exactly the
point and increment variables of the suitable entropy law. -/
theorem entropyPair_lower_incr (hβ : 0 < β) (hβ' : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable f) (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B) (hm : shiftMoment volume q χ f m = 0)
    (hP : Integrable (entropyPairIncr β q χ f m)) :
    Iteration.finitePair β q f c ℓ ∧
    entropyGain q * Iteration.pair β q f c ℓ ≤ (∫ z, entropyPairIncr β q χ f m z) +
      entropyInteriorC β q L * ℓ ^ (-β) * Iteration.mass q f c (4*ℓ) m +
      entropyExteriorC β q * ℓ * Iteration.mass (q-1) f c (2*ℓ) m * entropyTail β f m c ℓ := by
  rw [integral_entropyPair_incr hP]
  exact entropyPair_lower hβ hβ' hq hℓ hχ hf hB hb hm
    ((entropyPair_incr_iff hq hχ.measurable hf β m).mp hP)

/-- Specialization to the smooth cutoff and the actual center of the
iteration. The zero moment is obtained from the spatial minimization. -/
theorem entropyPair_lower_cutoff (hβ : 0 < β) (hβ' : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, |f x| ≤ B)
    (hP : Integrable (entropyPairIncr β q (cutoff ℓ) f (Iteration.center q cutoff f ℓ))) :
    let b := Iteration.center q cutoff f ℓ
    Iteration.finitePair β q f 0 ℓ ∧
    entropyGain q * Iteration.pair β q f 0 ℓ ≤ (∫ z, entropyPairIncr β q (cutoff ℓ) f b z) +
      entropyInteriorC β q cutoffC * ℓ ^ (-β) * Iteration.mass q f 0 (4*ℓ) b +
      entropyExteriorC β q * ℓ * Iteration.mass (q-1) f 0 (2*ℓ) b * entropyTail β f b 0 ℓ := by
  have hχ := entropyCutoff_cutoff hℓ
  apply entropyPair_lower_incr hβ hβ' hq hℓ hχ hf hB hb _ hP
  rw [Iteration.center, hχ.shiftMin_restrict]
  exact shiftMoment_shiftMin hq hχ.integrable (ae_of_all _ hχ.nonneg)
    ((sq_pos_of_pos hℓ).trans_le (hχ.mass hℓ)) hf hB hb

/-! ## Obtaining the signed integrability input from the physical density -/

/-- Integrated cutoff variation in the full ordered product. Its scale
is the area of the cutoff times ℓ to the power -β. -/
def entropyVariation (β : ℝ) (χ : X → ℝ) (z : X × X) : ℝ :=
  |χ z.1-χ z.2| * len (z.1-z.2) ^ (-(2+β))

def entropyVariationC (β L : ℝ) : ℝ :=
  32 * (L * kernelC (1-β) + kernelC β)

theorem entropyVariation_bound (hβ : 0 < β) (hβ' : β < 1)
    (hℓ : 0 < ℓ) (hχ : EntropyCutoff χ L ℓ c) :
    Integrable (entropyVariation β χ) ∧
    (∫ z, entropyVariation β χ z) ≤ entropyVariationC β L * ℓ ^ (2-β) := by
  let T := ball c (2*ℓ)
  let U := T.indicator (fun _ => (1:ℝ))
  let K₀ := (ball (0:X) ℓ).indicator (fun h => ‖h‖ * len h ^ (-(2+β)))
  let K₁ := (ball (0:X) ℓ)ᶜ.indicator (fun h => len h ^ (-(2+β)))
  let K := fun h => (L/ℓ) * K₀ h + K₁ h
  have hT : MeasurableSet T := measurableSet_ball
  have hU : Integrable U := (integrableOn_const measure_ball_ne_top).integrable_indicator hT
  have hu (x : X) : 0 ≤ U x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hL := hχ.constant
  have hi₀ : Integrable K₀ := (integrableOn_norm_diss hβ' hℓ).integrable_indicator measurableSet_ball
  have hi₁ : Integrable K₁ := by
    unfold K₁
    rw [show -(2+β) = -β-2 by ring]
    exact (integrableOn_len_ball_compl hβ hℓ).integrable_indicator measurableSet_ball.compl
  have hK : Integrable K := (hi₀.const_mul _).add hi₁
  have hk (h : X) : 0 ≤ K h := add_nonneg (mul_nonneg (div_nonneg hL hℓ.le)
    (indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (len_nonneg _) _)) h))
    (indicator_nonneg (fun _ _ => Real.rpow_nonneg (len_nonneg _) _) h)
  have hv (x y : X) : entropyVariation β χ (x,y) ≤ K (x-y) := by
    by_cases hxy : x-y ∈ ball (0:X) ℓ
    · simp only [entropyVariation, K, K₀, K₁, indicator_of_mem hxy,
        indicator_of_notMem (notMem_compl_iff.mpr hxy), add_zero]
      rw [← mul_assoc, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hχ.lip x y) (Real.rpow_nonneg (len_nonneg _) _)
    · simp only [entropyVariation, K, K₀, K₁, indicator_of_notMem hxy,
        indicator_of_mem (mem_compl hxy), mul_zero, zero_add]
      apply mul_le_of_le_one_left (Real.rpow_nonneg (len_nonneg _) _)
      exact abs_le.mpr ⟨by linarith [hχ.nonneg x, hχ.le_one y],
        by linarith [hχ.nonneg y, hχ.le_one x]⟩
  have hm : Measurable (entropyVariation β χ) :=
    (continuous_abs.measurable.comp
      ((hχ.measurable.comp measurable_fst).sub (hχ.measurable.comp measurable_snd))).mul
      ((measurable_len_rpow _).comp (measurable_fst.sub measurable_snd))
  have h := entropy_product_bound hU hK hu hk zero_le_one hm
    (fun z => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (len_nonneg _) _))
    MeasurableSet.univ (by
      rintro ⟨x,y⟩ _
      change entropyVariation β χ (x,y) ≤ 1 * (U x * K (y-x) + U y * K (x-y))
      rw [one_mul]
      by_cases hx : x ∈ T
      · apply le_add_of_le_of_nonneg _ (mul_nonneg (hu y) (hk _))
        rw [show U x = 1 from indicator_of_mem hx _, one_mul]
        have hs : entropyVariation β χ (x,y) = entropyVariation β χ (y,x) := by
          simp only [entropyVariation, abs_sub_comm (χ x) (χ y), len_sub_rev x y]
        exact hs.le.trans (hv y x)
      by_cases hy : y ∈ T
      · apply le_add_of_nonneg_of_le (mul_nonneg (hu x) (hk _))
        rw [show U y = 1 from indicator_of_mem hy _, one_mul]
        exact hv x y
      simp only [entropyVariation, hχ.outer x hx, hχ.outer y hy, sub_zero,
        abs_zero, zero_mul]
      exact add_nonneg (mul_nonneg (hu x) (hk _)) (mul_nonneg (hu y) (hk _)))
  rw [integrableOn_univ, setIntegral_univ] at h
  have hW : (∫ h, K h) ≤ (L * kernelC (1-β) + kernelC β) * ℓ ^ (-β) := by
    unfold K
    rw [integral_add (hi₀.const_mul _) hi₁, integral_const_mul]
    unfold K₀ K₁
    rw [integral_indicator measurableSet_ball, integral_indicator measurableSet_ball.compl]
    have hf := integral_len_ball_compl_le hβ hℓ
    rw [show -β-2 = -(2+β) by ring] at hf
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (integral_norm_diss_le hβ' hℓ) (div_nonneg hL hℓ.le))
      hf).trans_eq ?_
    rw [show 1-β = 1 + -β by ring, Real.rpow_add hℓ, Real.rpow_one]
    field_simp
  refine ⟨h.1, h.2.trans ?_⟩
  unfold U T
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
    volume_real_ball_X _ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq ?_
  unfold entropyVariationC
  rw [show 2-β = 2 + -β by ring, Real.rpow_add hℓ, Real.rpow_two]
  ring

open scoped ENNReal

/-- Weighted square jumps are controlled by the public energy density
over the doubled ball with no restriction on the second point. -/
theorem entropySquare_bound {θ : Scalar} {t : ℝ} (hχ : EntropyCutoff χ L ℓ c)
    (hf : Measurable (θ t))
    (hd : (∫⁻ x in ball c (2*ℓ), density β θ (t,x)) < ⊤) :
    let J := fun z : X × X => |χ z.1| * squareJump β (θ t) z.1 z.2
    Integrable J ∧ (∫ z, J z) ≤ (∫⁻ x in ball c (2*ℓ), density β θ (t,x)).toReal := by
  let T := ball c (2*ℓ)
  let μ := (volume.restrict T).prod (volume : Measure X)
  let G := Function.uncurry (squareJump β (θ t))
  let U := (T ×ˢ (univ : Set X)).indicator G
  let J := fun z : X × X => |χ z.1| * squareJump β (θ t) z.1 z.2
  have hT : MeasurableSet (T ×ˢ (univ : Set X)) := measurableSet_ball.prod MeasurableSet.univ
  have hg : Measurable G := measurable_squareJump β hf
  have hg₀ : 0 ≤ᵐ[μ] G := ae_of_all _ fun _ => squareJump_nonneg _ _ _ _
  have he : (∫⁻ z, ENNReal.ofReal (G z) ∂μ) = ∫⁻ x in T, density β θ (t,x) := by
    unfold μ
    rw [lintegral_prod _ hg.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun x => lintegral_squareJump β θ t x
  have hi : Integrable G μ :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg₀).mp (he.trans_lt hd).ne
  have hv : μ = volume.restrict (T ×ˢ (univ : Set X)) := by
    rw [Measure.volume_eq_prod X X, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu : Integrable U := by
    unfold U
    rw [integrable_indicator_iff hT, IntegrableOn, ← hv]
    exact hi
  have hm : Measurable J :=
    (continuous_abs.measurable.comp (hχ.measurable.comp measurable_fst)).mul hg
  have hn (z : X × X) : 0 ≤ J z := mul_nonneg (abs_nonneg _) (squareJump_nonneg _ _ _ _)
  have hdom (z : X × X) : J z ≤ U z := by
    by_cases hx : z.1 ∈ T
    · rw [show U z = G z from indicator_of_mem
        (show z ∈ T ×ˢ (univ : Set X) from ⟨hx,mem_univ _⟩) _]
      exact mul_le_of_le_one_left (squareJump_nonneg _ _ _ _)
        (by rw [abs_of_nonneg (hχ.nonneg _)]; exact hχ.le_one _)
    · simp [J, U, hx, hχ.outer _ hx]
  have hj : Integrable J := by
    apply hu.mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    exact hdom z
  refine ⟨hj, (integral_mono hj hu hdom).trans_eq ?_⟩
  unfold U
  rw [integral_indicator hT, ← hv, integral_eq_lintegral_of_nonneg_ae hg₀ hi.1, he]

/-- The scalar bound and the genuine square density give simultaneous
absolute integrability for all bounded shifts and all localized tests.
This estimate does not use a translated entropy inequality. -/
theorem entropyPair_absolute {θ : Scalar} {t : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable (θ t))
    (hb : ∀ᵐ x ∂volume, |θ t x| ≤ B) (hm : |m| ≤ B)
    (hd : (∫⁻ x in ball c (2*ℓ), density β θ (t,x)) < ⊤) :
    Integrable (entropyPair β q χ (θ t) m) ∧
    (∫ z, |entropyPair β q χ (θ t) m z|) ≤
      q * (q-1) * (2*B) ^ (q-2) * (∫⁻ x in ball c (2*ℓ), density β θ (t,x)).toReal +
      q * (2*B) ^ (q-1) * (2*B) * (entropyVariationC β L * ℓ ^ (2-β)) := by
  let J := fun z : X × X => |χ z.1| * squareJump β (θ t) z.1 z.2
  let V := entropyVariation β χ
  let A := q * (q-1) * (2*B) ^ (q-2)
  let D := q * (2*B) ^ (q-1) * (2*B)
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hB : 0 ≤ B := (abs_nonneg m).trans hm
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨hJ,hJ'⟩ := entropySquare_bound hχ hf hd
  obtain ⟨hV,hV'⟩ := entropyVariation_bound hβ hβ' hℓ hχ
  have hi : Integrable (fun z => A * J z + D * V z) :=
    (hJ.const_mul A).add (hV.const_mul D)
  have h₁ : ∀ᵐ z : X × X, |θ t z.1| ≤ B := Measure.quasiMeasurePreserving_fst.ae hb
  have h₂ : ∀ᵐ z : X × X, |θ t z.2| ≤ B := Measure.quasiMeasurePreserving_snd.ae hb
  have hdom : ∀ᵐ z : X × X, |entropyPair β q χ (θ t) m z| ≤ A * J z + D * V z := by
    filter_upwards [h₁,h₂] with z hx hy
    have hk := Real.rpow_nonneg (len_nonneg (z.1-z.2)) (-(2+β))
    rw [entropyPair, abs_mul, abs_of_nonneg hk]
    have h := abs_shiftPair hq (χ z.1) (χ z.2) hx hy hm
    have hl : |θ t z.1-θ t z.2| ≤ 2*B := (abs_sub _ _).trans (by linarith)
    have h' := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ |χ z.1-χ z.2| * (q * (2*B) ^ (q-1)) by positivity)
    refine (mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl h')) hk).trans_eq ?_
    unfold A J D V squareJump entropyVariation
    rw [len_sub_rev z.2 z.1]
    ring
  have hp : Integrable (entropyPair β q χ (θ t) m) := by
    apply hi.mono' (measurable_entropyPair hq hχ.measurable hf β m).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hdom
  refine ⟨hp, (integral_mono_ae hp.abs hi hdom).trans ?_⟩
  rw [integral_add (hJ.const_mul A) (hV.const_mul D), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hJ' hA) (mul_le_mul_of_nonneg_left hV' hD)

/-- A fixed-time density bound suffices to make the whole lower estimate
well-defined at the actual optimizing shift. -/
theorem entropyPair_of_density {θ : Scalar} {t : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hq : 2 ≤ q) (hℓ : 0 < ℓ)
    (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable (θ t))
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, |θ t x| ≤ B)
    (hd : (∫⁻ x in ball c (2*ℓ), density β θ (t,x)) < ⊤) :
    let m := shiftMin volume q χ (θ t)
    Integrable (entropyPairIncr β q χ (θ t) m) ∧ Iteration.finitePair β q (θ t) c ℓ ∧
    entropyGain q * Iteration.pair β q (θ t) c ℓ ≤ (∫ z, entropyPairIncr β q χ (θ t) m z) +
      entropyInteriorC β q L * ℓ ^ (-β) * Iteration.mass q (θ t) c (4*ℓ) m +
      entropyExteriorC β q * ℓ * Iteration.mass (q-1) (θ t) c (2*ℓ) m *
        entropyTail β (θ t) m c ℓ := by
  have hmass := (sq_pos_of_pos hℓ).trans_le (hχ.mass hℓ)
  have hm := abs_shiftMin_le hq hχ.integrable (ae_of_all _ hχ.nonneg) hmass hf hB hb
  have he := shiftMoment_shiftMin hq hχ.integrable (ae_of_all _ hχ.nonneg) hmass hf hB hb
  have hp := (entropyPair_absolute hβ hβ' hq hℓ hχ hf hb hm hd).1
  have hi := (entropyPair_incr_iff hq hχ.measurable hf β _).mpr hp
  exact ⟨hi, entropyPair_lower_incr hβ hβ' hq hℓ hχ hf hB hb he hi⟩

/-- The good times are chosen before the spatial parameters. This applies
at once to arbitrary moving centers on a compact slab of a suitable lift. -/
theorem entropyPair_suitable {θ : Scalar} {u : Vector} {I : Set ℝ} {a d α : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hs : suitableLift I β α θ u)
    (had : a < d) (hI : Icc a d ⊆ I) :
    ∀ᵐ t ∂volume.restrict (Icc a d), ∀ (q ℓ L : ℝ) (c : X) (χ : X → ℝ),
      2 ≤ q → 0 < ℓ → EntropyCutoff χ L ℓ c →
      let m := shiftMin volume q χ (θ t)
      Integrable (entropyPairIncr β q χ (θ t) m) ∧ Iteration.finitePair β q (θ t) c ℓ ∧
      entropyGain q * Iteration.pair β q (θ t) c ℓ ≤ (∫ z, entropyPairIncr β q χ (θ t) m z) +
        entropyInteriorC β q L * ℓ ^ (-β) * Iteration.mass q (θ t) c (4*ℓ) m +
        entropyExteriorC β q * ℓ * Iteration.mass (q-1) (θ t) c (2*ℓ) m *
          entropyTail β (θ t) m c ℓ := by
  obtain ⟨b,_,hslab,_⟩ := hs.2.2.1
  obtain ⟨M,hM,hgood⟩ := finite_energy_slices hs.1 hslab had hI
  filter_upwards [hgood] with t ht
  intro q ℓ L c χ hq hℓ hχ
  exact entropyPair_of_density hβ hβ' hq hℓ hχ hs.1.of_uncurry_left
    (zero_le_one.trans hM) ht.1 (ht.2 c _)

end PartialSQG
