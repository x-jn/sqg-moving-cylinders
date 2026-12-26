/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Kernel
public import PartialSQG.Minimizer
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior interactions for the localized entropy

With arbitrary center c, the two cross terms agree by symmetry. In one
of them the outer point y is fixed. The moment equation cancels the
constant kernel evaluated at y - c before any absolute value is taken.
The remaining kernel variation has an additional power of spatial decay.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Metric MeasureTheory

/-- Spatial cutoff at one time. In a moving frame one takes χ x = φ (x-c). -/
structure EntropyCutoff (χ : X → ℝ) (L ℓ : ℝ) (c : X) : Prop where
  constant : 0 ≤ L
  measurable : Measurable χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  inner : ∀ x ∈ ball c ℓ, χ x = 1
  outer : ∀ x ∉ ball c (2*ℓ), χ x = 0
  lip : ∀ x y, |χ x - χ y| ≤ L / ℓ * dist x y

/-- The spatial pairing at one time, in ordered endpoint variables. -/
def entropyPair (β q : ℝ) (χ f : X → ℝ) (m : ℝ) (z : X × X) : ℝ :=
  shiftPair q (χ z.1) (χ z.2) (f z.1) (f z.2) m * len (z.1-z.2) ^ (-(2+β))

/-- The same pairing in the point and displacement variables of the weak law. -/
def entropyPairIncr (β q : ℝ) (χ f : X → ℝ) (m : ℝ) (z : X × X) : ℝ :=
  shiftPair q (χ z.1) (χ (z.1+z.2)) (f z.1) (f (z.1+z.2)) m * len z.2 ^ (-(2+β))

/-- Tail after cancellation of the kernel constant. -/
def entropyTail (β : ℝ) (f : X → ℝ) (m : ℝ) (c : X) (ℓ : ℝ) : ℝ :=
  ∫ y in (ball c (4*ℓ))ᶜ, |f y-m| * len (y-c) ^ (-(3+β))

variable {χ f : X → ℝ} {β q L ℓ m B : ℝ} {c : X}

theorem EntropyCutoff.translate (hχ : EntropyCutoff χ L ℓ 0) (a : X) :
    EntropyCutoff (fun x => χ (x-a)) L ℓ a := by
  refine ⟨hχ.constant, hχ.measurable.comp (measurable_id.sub measurable_const),
    fun x => hχ.nonneg _, fun x => hχ.le_one _, ?_, ?_, ?_⟩
  · intro x hx
    exact hχ.inner _ (by simpa only [mem_ball, dist_eq_norm, sub_zero] using hx)
  · intro x hx
    exact hχ.outer _ (by simpa only [mem_ball, dist_eq_norm, sub_zero] using hx)
  · intro x y
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hχ.lip (x-a) (y-a)

theorem EntropyCutoff.integrableOn (hχ : EntropyCutoff χ L ℓ c) :
    IntegrableOn χ (ball c (2*ℓ)) := by
  refine (integrableOn_const (C := (1:ℝ)) measure_ball_ne_top).integrable.mono'
    hχ.measurable.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg x)]
  exact hχ.le_one x

theorem EntropyCutoff.integrable (hχ : EntropyCutoff χ L ℓ c) : Integrable χ := by
  apply (hχ.integrableOn.integrable_indicator measurableSet_ball).congr
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ ball c (2*ℓ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hχ.outer x hx]

theorem EntropyCutoff.shiftEnergy_restrict (hχ : EntropyCutoff χ L ℓ c)
    (q : ℝ) (f : X → ℝ) (m : ℝ) :
    shiftEnergy (volume.restrict (ball c (2*ℓ))) q χ f m = shiftEnergy volume q χ f m := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  rw [hχ.outer x hx, zero_mul]

theorem EntropyCutoff.shiftMoment_restrict (hχ : EntropyCutoff χ L ℓ c)
    (q : ℝ) (f : X → ℝ) (m : ℝ) :
    shiftMoment (volume.restrict (ball c (2*ℓ))) q χ f m = shiftMoment volume q χ f m := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  rw [hχ.outer x hx, zero_mul]

theorem EntropyCutoff.shiftMin_restrict (hχ : EntropyCutoff χ L ℓ c)
    (q : ℝ) (f : X → ℝ) :
    shiftMin (volume.restrict (ball c (2*ℓ))) q χ f = shiftMin volume q χ f := by
  classical
  exact congrArg (fun F : ℝ → ℝ => if h : ∃ b, F b = 0 then h.choose else (0 : ℝ))
    (funext (hχ.shiftMoment_restrict q f))

theorem EntropyCutoff.mass (hχ : EntropyCutoff χ L ℓ c) (hℓ : 0 < ℓ) :
    ℓ^2 ≤ ∫ x, χ x := by
  have h := shiftCutoff_mass hℓ hχ.integrableOn (ae_of_all _ hχ.nonneg) hχ.inner
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hχ.outer] at h

theorem entropyPair_swap (β q : ℝ) (χ f : X → ℝ) (m : ℝ) (z : X × X) :
    entropyPair β q χ f m z.swap = entropyPair β q χ f m z := by
  change shiftPair q (χ z.2) (χ z.1) (f z.2) (f z.1) m *
    len (z.2-z.1) ^ (-(2+β)) = _
  rw [shiftPair_symm, len_sub_rev]
  rfl

theorem measurable_entropyPair (hq : 2 ≤ q) (hχ : Measurable χ) (hf : Measurable f)
    (β m : ℝ) : Measurable (entropyPair β q χ f m) := by
  have hG := (continuous_shiftSlope hq).measurable
  exact (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).mul
    (((hχ.comp measurable_fst).mul (hG.comp ((hf.comp measurable_fst).sub measurable_const))).sub
      ((hχ.comp measurable_snd).mul (hG.comp ((hf.comp measurable_snd).sub measurable_const))))).mul
    ((measurable_len_rpow _).comp (measurable_fst.sub measurable_snd))

theorem entropyPair_incr_iff (hq : 2 ≤ q) (hχ : Measurable χ) (hf : Measurable f)
    (β m : ℝ) :
    Integrable (entropyPairIncr β q χ f m) ↔ Integrable (entropyPair β q χ f m) := by
  have hp := measurePreserving_prod_add (volume : Measure X) (volume : Measure X)
  have hi := hp.integrable_comp (measurable_entropyPair hq hχ hf β m).aestronglyMeasurable
  rw [Measure.volume_eq_prod X X]
  simp only [Function.comp_def, entropyPair, sub_add_cancel_left, len_neg] at hi
  exact hi

theorem integral_entropyPair_incr (hP : Integrable (entropyPairIncr β q χ f m)) :
    (∫ z, entropyPairIncr β q χ f m z) = ∫ z, entropyPair β q χ f m z := by
  rw [Measure.volume_eq_prod X X] at hP ⊢
  have hp := measurePreserving_prod_sub (volume : Measure X) (volume : Measure X)
  have hi : Integrable (entropyPair β q χ f m) (volume.prod volume) := by
    have h := (hp.integrable_comp hP.aestronglyMeasurable).mpr hP
    simp only [Function.comp_def, entropyPairIncr, add_sub_cancel,
      len_sub_rev (Prod.snd _) (Prod.fst _)] at h
    exact h
  rw [integral_prod _ hP, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ y, entropyPairIncr β q χ f m (x,y)) = ∫ y, entropyPair β q χ f m (x,y)
  rw [← integral_add_left_eq_self (fun y => entropyPair β q χ f m (x,y)) x]
  simp only [entropyPairIncr, entropyPair, sub_add_cancel_left, len_neg]

/-- For a nonnegative real exponent, a bounded scalar has an integrable
centered power on each finite ball, including exponent zero. -/
theorem integrableOn_entropy_power (hf : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ B)
    (c : X) (r m : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x => |f x-m| ^ p) (ball c r) := by
  apply (integrableOn_const (C := (B+|m|) ^ p) measure_ball_ne_top).integrable.mono'
  · exact ((continuous_abs.measurable.comp (hf.sub measurable_const)).pow_const p).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx le_rfl)) hp

theorem integrableOn_entropyTail (hβ : 0 < β) (hℓ : 0 < ℓ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B) (m : ℝ) (c : X) :
    IntegrableOn (fun y => |f y-m| * len (y-c) ^ (-(3+β))) (ball c (4*ℓ))ᶜ := by
  let K := fun z : X => len z ^ (-(3+β))
  have hK₀ : IntegrableOn K (ball (0:X) (4*ℓ))ᶜ := by
    have h := integrableOn_len_ball_compl (s := 1+β) (r := 4*ℓ)
      (by positivity) (by positivity)
    rwa [show -(1+β)-2 = -(3+β) by ring] at h
  have hK : IntegrableOn (fun y => K (y-c)) (ball c (4*ℓ))ᶜ := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have he : (ball c (4*ℓ))ᶜ.indicator (fun y => K (y-c)) =
        fun y => (ball (0:X) (4*ℓ))ᶜ.indicator K (c-y) := by
      ext y
      simp only [indicator, mem_compl_iff, mem_ball, dist_eq_norm, sub_zero, K,
        len_sub_rev c y, norm_sub_rev c y]
    rw [he, integrable_comp_sub_left]
    exact hK₀.integrable_indicator measurableSet_ball.compl
  apply hK.integrable.bdd_mul (c := B+|m|)
  · exact (continuous_abs.measurable.comp (hf.sub measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hb] with y hy
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add hy le_rfl)

theorem entropyTail_nonneg (β : ℝ) (f : X → ℝ) (m : ℝ) (c : X) (ℓ : ℝ) :
    0 ≤ entropyTail β f m c ℓ :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (len_nonneg _) _)

/-- Split the full pairing into the inner square and the two equal cross
rectangles. On the fourth rectangle the two cutoff values vanish. -/
theorem entropyPair_split (hℓ : 0 < ℓ) (hχ : EntropyCutoff χ L ℓ c)
    (hP : Integrable (entropyPair β q χ f m)) :
    (∫ z, entropyPair β q χ f m z) =
      (∫ z in ball c (4*ℓ) ×ˢ ball c (4*ℓ), entropyPair β q χ f m z) +
      2 * ∫ z in (ball c (4*ℓ))ᶜ ×ˢ ball c (4*ℓ), entropyPair β q χ f m z := by
  let S := ball c (4*ℓ)
  have hs : MeasurableSet S := measurableSet_ball
  have hsub : ball c (2*ℓ) ⊆ S := ball_subset_ball (by linarith)
  have hd : Disjoint (S ×ˢ S) (S ×ˢ Sᶜ) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hd' : Disjoint ((S ×ˢ S) ∪ (S ×ˢ Sᶜ)) (Sᶜ ×ˢ S) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1 (h₁.elim (·.1) (·.1))
  have ht : (∫ z in ((S ×ˢ S) ∪ (S ×ˢ Sᶜ)) ∪ (Sᶜ ×ˢ S), entropyPair β q χ f m z) =
      ∫ z, entropyPair β q χ f m z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    rintro ⟨x,y⟩ hz
    have hx : x ∉ S := by
      intro hx
      by_cases hy : y ∈ S
      · exact hz (.inl (.inl ⟨hx,hy⟩))
      · exact hz (.inl (.inr ⟨hx,hy⟩))
    have hy : y ∉ S := fun hy => hz (.inr ⟨hx,hy⟩)
    simp only [entropyPair, shiftPair, hχ.outer x (fun h => hx (hsub h)),
      hχ.outer y (fun h => hy (hsub h)), zero_mul, sub_zero, mul_zero]
  have hswap : (∫ z in S ×ˢ Sᶜ, entropyPair β q χ f m z) =
      ∫ z in Sᶜ ×ˢ S, entropyPair β q χ f m z := by
    rw [Measure.volume_eq_prod X X, ← setIntegral_prod_swap]
    simp only [entropyPair_swap]
  rw [setIntegral_union hd' (hs.compl.prod hs) hP.integrableOn hP.integrableOn,
    setIntegral_union hd (hs.prod hs.compl) hP.integrableOn hP.integrableOn, hswap] at ht
  exact ht.symm.trans (by rw [two_mul, add_assoc])

/-- One exterior point. No bound on its scalar value is used. -/
theorem entropyPair_exterior_point (hβ : 0 < β) (hq : 2 ≤ q)
    (hℓ : 0 < ℓ) (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable f)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, |f x| ≤ B)
    (hm : shiftMoment volume q χ f m = 0) {y : X} (hy : y ∉ ball c (4*ℓ)) :
    -(q * dissFarC β * ℓ * (∫ x in ball c (2*ℓ), |f x-m| ^ (q-1))) *
      (|f y-m| * len (y-c) ^ (-(3+β))) ≤
      ∫ x in ball c (4*ℓ), entropyPair β q χ f m (y,x) := by
  let T := ball c (2*ℓ)
  let μ := volume.restrict T
  let K := fun x : X => len (x-y) ^ (-(2+β))
  let D := dissFarC β * ℓ * len (y-c) ^ (-(3+β))
  have hsub : T ⊆ ball c (4*ℓ) := ball_subset_ball (by linarith)
  have hy' := hχ.outer y (fun h => hy (hsub h))
  have hK : Measurable K := (measurable_len_rpow _).comp (measurable_id.sub measurable_const)
  have hK₀ : ∀ᵐ x ∂μ, 0 ≤ K x := ae_of_all _ fun _ => Real.rpow_nonneg (len_nonneg _) _
  have hD : ∀ᵐ x ∂μ, |K x - len (y-c) ^ (-(2+β))| ≤ D := by
    filter_upwards [ae_restrict_mem (show MeasurableSet T from measurableSet_ball)] with x hx
    have h := diss_far_variation_le (x := x-c) (y := y-c) hβ hℓ
      (by simpa only [T, mem_ball, dist_eq_norm, sub_zero] using hx)
      (by simpa only [mem_ball, dist_eq_norm, sub_zero] using hy)
    rwa [sub_sub_sub_cancel_right] at h
  have hmass : 0 < ∫ x, χ x ∂μ := (sq_pos_of_pos hℓ).trans_le
    (shiftCutoff_mass hℓ hχ.integrableOn (ae_of_all _ hχ.nonneg) hχ.inner)
  have hb' : ∀ᵐ x ∂μ, |f x| ≤ B := ae_restrict_of_ae hb
  have hm' : shiftMin μ q χ f = m := by
    apply (shiftMoment_strictAnti hq hχ.integrableOn (ae_of_all _ hχ.nonneg) hmass hf hb').injective
    rw [shiftMoment_shiftMin hq hχ.integrableOn (ae_of_all _ hχ.nonneg) hmass hf hB hb',
      hχ.shiftMoment_restrict, hm]
  have hQ := shiftPair_exterior hq hχ.integrableOn (ae_of_all _ hχ.nonneg) hmass hf hB hb'
    hK hK₀ hD (f y)
  dsimp only at hQ
  rw [hm'] at hQ
  have hred : (∫ x in ball c (4*ℓ), entropyPair β q χ f m (y,x)) =
      ∫ x, shiftPair q (χ x) 0 (f x) (f y) m * K x ∂μ := by
    have hz : ∀ x ∉ T, entropyPair β q χ f m (y,x) = 0 := by
      intro x hx
      simp only [entropyPair, shiftPair, hy', hχ.outer x hx, zero_mul, sub_zero, mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hz x fun h => hx (hsub h)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply integral_congr_ae
    filter_upwards with x
    change shiftPair q (χ y) (χ x) (f y) (f x) m * len (y-x) ^ (-(2+β)) = _
    rw [hy', shiftPair_symm, len_sub_rev]
  rw [hred]
  have hw : Integrable (fun x => |f x-m| ^ (q-1)) μ :=
    integrableOn_entropy_power hf hb c (2*ℓ) m (by linarith)
  have hw' : Integrable (fun x => χ x * |f x-m| ^ (q-1)) μ := by
    apply hw.bdd_mul (c := 1) hχ.measurable.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg x)]
    exact hχ.le_one x
  have hle := integral_mono hw' hw (fun x => mul_le_of_le_one_left
    (Real.rpow_nonneg (abs_nonneg _) _) (hχ.le_one x))
  have hD₀ : 0 ≤ D := mul_nonneg (mul_nonneg (dissFarC_pos hβ).le hℓ.le)
    (Real.rpow_nonneg (len_nonneg _) _)
  have hq₀ : 0 ≤ q := by linarith
  apply le_trans _ hQ.2
  apply le_trans _ (neg_le_neg (mul_le_mul_of_nonneg_left hle
    (show 0 ≤ q * D * |f y-m| by positivity)))
  change _ ≤ -(q * (dissFarC β * ℓ * len (y-c) ^ (-(3+β))) * |f y-m| *
    ∫ x in ball c (2*ℓ), |f x-m| ^ (q-1))
  exact le_of_eq (by ring)

/-- Integrating the exterior estimate leaves a product of two independent
real integrals. Finiteness of both is proved before applying comparison. -/
theorem entropyPair_exterior (hβ : 0 < β) (hq : 2 ≤ q)
    (hℓ : 0 < ℓ) (hχ : EntropyCutoff χ L ℓ c) (hf : Measurable f)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, |f x| ≤ B)
    (hm : shiftMoment volume q χ f m = 0) (hP : Integrable (entropyPair β q χ f m)) :
    -(q * dissFarC β * ℓ * (∫ x in ball c (2*ℓ), |f x-m| ^ (q-1))) *
      entropyTail β f m c ℓ ≤
      ∫ z in (ball c (4*ℓ))ᶜ ×ˢ ball c (4*ℓ), entropyPair β q χ f m z := by
  have hp : Integrable (entropyPair β q χ f m)
      ((volume.restrict (ball c (4*ℓ))ᶜ).prod (volume.restrict (ball c (4*ℓ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod X X]
    exact hP.integrableOn
  rw [Measure.volume_eq_prod X X, ← Measure.prod_restrict, integral_prod _ hp,
    entropyTail, ← integral_const_mul]
  apply integral_mono_ae ((integrableOn_entropyTail hβ hℓ hf hb m c).integrable.const_mul _)
    hp.integral_prod_left
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  exact entropyPair_exterior_point hβ hq hℓ hχ hf hB hb hm hy

end PartialSQG
