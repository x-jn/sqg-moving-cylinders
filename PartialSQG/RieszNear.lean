/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.LocalEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Near-field Riesz and scalar estimates at the entropy exponent -/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {β q p r : ℝ}

/-- Local q-mass of a function given in displacement coordinates. -/
def unitMass (q : ℝ) (v : X → ℝ) : ℝ :=
  ∫ h in {h : X | len h < 1}, |v h| ^ q

/-- The compact-range q-variation integrand, including the center value. -/
def variationIntegrand (β q : ℝ) (v : X → ℝ) (h : X) : ℝ :=
  |v h - v 0| ^ q * len h ^ (-(2 + β))

def unitVariation (β q : ℝ) (v : X → ℝ) : ℝ :=
  ∫ h in {h : X | len h < 1}, variationIntegrand β q v h

def unitRiesz (v : X → ℝ) : X :=
  ∫ h in {h : X | len h < 1}, (v h - v 0) • kernel h

theorem variationIntegrand_nonneg (β q : ℝ) (v : X → ℝ) (h : X) :
    0 ≤ variationIntegrand β q v h :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (len_nonneg _) _)

theorem unitMass_nonneg (q : ℝ) (v : X → ℝ) : 0 ≤ unitMass q v :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem unitVariation_nonneg (β q : ℝ) (v : X → ℝ) : 0 ≤ unitVariation β q v :=
  integral_nonneg (variationIntegrand_nonneg β q v)

private theorem memLp_rpow_root {u : X → ℝ} {s : Set X} (hq : 0 < q)
    (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (hi : IntegrableOn u s) :
    MemLp (fun x => u x ^ (1/q)) (ENNReal.ofReal q) (volume.restrict s) := by
  apply (integrable_norm_rpow_iff (hu.pow_const (1/q)).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hq.le]
  simp only [one_div, Real.norm_of_nonneg (Real.rpow_nonneg (hu0 _) _),
    Real.rpow_inv_rpow (hu0 _) hq.ne']
  exact hi

private theorem riesz_holder {v : X → ℝ} {s : Set X} {a b : ℝ}
    (hp : q.HolderConjugate p) (hv : Measurable v)
    (he : a * (1/q) + b * (1/p) = -2)
    (hi : IntegrableOn (fun h => |v h| ^ q * len h ^ a) s)
    (hw : IntegrableOn (fun h => len h ^ b) s) :
    IntegrableOn (fun h => v h • kernel h) s ∧
    ‖∫ h in s, v h • kernel h‖ ≤
      (∫ h in s, |v h| ^ q * len h ^ a) ^ (1/q) * (∫ h in s, len h ^ b) ^ (1/p) := by
  let F := fun h => |v h| ^ q * len h ^ a
  let G := fun h => len h ^ b
  have hf : Measurable F := ((continuous_abs.measurable.comp hv).pow_const q).mul (measurable_len.pow_const a)
  have hg : Measurable G := measurable_len.pow_const b
  have hf0 (h) : 0 ≤ F h := mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg (len_nonneg _) a)
  have hg0 (h) : 0 ≤ G h := Real.rpow_nonneg (len_nonneg _) b
  let f := fun h => F h ^ (1/q)
  let g := fun h => G h ^ (1/p)
  have hf' (h) : 0 ≤ f h := Real.rpow_nonneg (hf0 _) _
  have hg' (h) : 0 ≤ g h := Real.rpow_nonneg (hg0 _) _
  have hfm := memLp_rpow_root hp.pos hf hf0 hi
  have hgm := memLp_rpow_root hp.symm.pos hg hg0 hw
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    hp.ennrealOfReal
  have hm : Integrable (fun h => f h * g h) (volume.restrict s) := hfm.integrable_mul hgm
  have hpoint (h : X) : ‖v h • kernel h‖ ≤ f h * g h := by
    rcases eq_or_ne h 0 with h0 | h0
    · subst h
      rw [kernel_zero, smul_zero,norm_zero]
      exact mul_nonneg (hf' _) (hg' _)
    have hl := len_pos h0
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_kernel_le _) (abs_nonneg _)).trans_eq ?_
    unfold f g F G
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg hl.le a),
      ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le, mul_assoc, ← Real.rpow_add hl, he,
      one_div, Real.rpow_rpow_inv (abs_nonneg _) hp.ne_zero]
  have hvi : IntegrableOn (fun h => v h • kernel h) s :=
    hm.mono' (hv.smul measurable_kernel).aestronglyMeasurable (Eventually.of_forall hpoint)
  refine ⟨hvi, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono hvi.integrable.norm hm hpoint).trans ?_
  have hho := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall hf') (Eventually.of_forall hg') hfm hgm
  simpa only [f, g, one_div, Real.rpow_inv_rpow (hf0 _) hp.ne_zero,
    Real.rpow_inv_rpow (hg0 _) hp.symm.ne_zero, F, G] using hho


private theorem scalar_unit_bound {v : X → ℝ}
    (hb : 0 < β) (hq : 1 < q) (hr : 0 < r) (hr1 : r ≤ 1)
    (hj : IntegrableOn (fun h => |v h| ^ q) {h : X | len h < 1})
    (hd : IntegrableOn (variationIntegrand β q v) {h : X | len h < 1}) :
    (|v 0|/2) ^ q * r^2 ≤ unitMass q v + r ^ (2 + β) * unitVariation β q v := by
  let U := ball (0 : X) (r/2)
  have hU (h : X) (hh : h ∈ U) : len h < r := by
    have hn : ‖h‖ < r / 2 := by simpa [U, mem_ball] using hh
    linarith only [len_le_two_mul_norm h, hn]
  have hsub : U ⊆ {h : X | len h < 1} := fun h hh => (hU _ hh).trans_le hr1
  have hq0 : 0 < q := by linarith
  have hpoint (h : X) (hh : h ∈ U) :
      (|v 0|/2) ^ q ≤ |v h| ^ q + r ^ (2 + β) * variationIntegrand β q v h := by
    have hp : |v h - v 0| ^ q ≤ r ^ (2 + β) * variationIntegrand β q v h := by
      rcases eq_or_ne h 0 with rfl | hne
      · simp [variationIntegrand, Real.zero_rpow hq0.ne']
      have hlen := len_pos hne
      calc
        _ = len h ^ (2+β) * variationIntegrand β q v h := by
          unfold variationIntegrand
          rw [Real.rpow_neg hlen.le, ← mul_assoc, mul_right_comm, mul_inv_cancel₀
            (Real.rpow_pos_of_pos hlen (2+β)).ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlen.le (hU h hh).le
          (by positivity)) (variationIntegrand_nonneg _ _ _ _)
    rcases le_or_gt (|v 0|/2) |v h| with hle | hgt
    · exact (Real.rpow_le_rpow (by positivity) hle hq0.le).trans
        (le_add_of_nonneg_right ((Real.rpow_nonneg (abs_nonneg _) _).trans hp))
    have hdiff : |v 0|/2 ≤ |v h - v 0| := by
      rw [abs_sub_comm]
      linarith only [hgt, abs_sub_abs_le_abs_sub (v 0) (v h)]
    exact ((Real.rpow_le_rpow (by positivity) hdiff hq0.le).trans hp).trans
      (le_add_of_nonneg_left (by positivity))
  have hh : IntegrableOn (fun _ : X => (|v 0|/2) ^ q) U :=
    integrableOn_const isBounded_ball.measure_lt_top.ne
  have hi := setIntegral_mono_on hh ((hj.mono_set hsub).integrable.add
      ((hd.mono_set hsub).integrable.const_mul (r ^ (2+β)))) measurableSet_ball hpoint
  have hu : volume.real U = r^2 := by
    rw [volume_real_ball_X _ (half_pos hr).le, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Pi.add_apply] at hi
  rw [setIntegral_const, hu, smul_eq_mul, mul_comm (r^2),
    integral_add (hj.mono_set hsub).integrable ((hd.mono_set hsub).integrable.const_mul _),
    integral_const_mul] at hi
  refine hi.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact setIntegral_mono_set hj (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) q)
      (Eventually.of_forall fun _ h => hsub h)
  · exact setIntegral_mono_set hd (Eventually.of_forall (variationIntegrand_nonneg _ _ _))
      (Eventually.of_forall fun _ h => hsub h)

private theorem unit_split_inner {v : X → ℝ}
    (hb : 0 < β) (hq : 1 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hv : Measurable v)
    (hd : IntegrableOn (variationIntegrand β q v) {h : X | len h < 1}) :
    IntegrableOn (fun h => (v h - v 0) • kernel h) {h : X | len h < r} ∧
    ‖∫ h in {h : X | len h < r}, (v h - v 0) • kernel h‖ ≤
       (unitVariation β q v * r ^ β) ^ (1/q) *
       kernelC (β/(q-1)) ^ (1/Real.conjExponent q) := by
  let p := Real.conjExponent q
  let s := β / (q - 1)
  have hp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hq0 := hp.pos
  have hm : 0 < q - 1 := by linarith
  have hs : 0 < s := div_pos hb hm
  have he : -(2+β) * (1/q) + (s - 2) * (1/p) = -2 := by
    unfold s p Real.conjExponent
    field_simp
    ring
  have hsub : {x : X | len x < r} ⊆ {x : X | len x < 1} :=
    fun x h => lt_of_lt_of_le h hr1
  obtain ⟨hi, h⟩ := riesz_holder hp (hv.sub measurable_const) he
    (hd.mono_set hsub) (integrableOn_len_near hs hr)
  refine ⟨hi, h.trans ?_⟩
  have hd' : (∫ h in {h : X | len h < r}, variationIntegrand β q v h) ≤ unitVariation β q v :=
    setIntegral_mono_set hd (Eventually.of_forall (variationIntegrand_nonneg _ _ _))
      (Eventually.of_forall fun _ h => hsub h)
  have hs' : s * (1/p) = β * (1/q) := by
    unfold s p Real.conjExponent
    field_simp
  have hk : 0 < kernelC s := kernelC_pos hs
  have h1 := Real.rpow_le_rpow (integral_nonneg (variationIntegrand_nonneg _ _ _)) hd'
    hp.one_div_nonneg
  have h2 := Real.rpow_le_rpow (integral_nonneg fun h => Real.rpow_nonneg (len_nonneg h) _)
    (integral_len_near_le hs hr) hp.symm.one_div_nonneg
  have hnn := unitVariation_nonneg β q v
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg (integral_nonneg fun t =>
    Real.rpow_nonneg (len_nonneg t) _) _) (Real.rpow_nonneg hnn _)).trans_eq ?_
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le, hs',
    Real.mul_rpow hnn (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  change _ = _ * kernelC s ^ (1/p)
  ring


private theorem unit_split_outer {v : X → ℝ}
    (hq : 1 < q) (hr : 0 < r) (hv : Measurable v)
    (hj : IntegrableOn (fun h => |v h| ^ q) {h : X | len h < 1}) :
    IntegrableOn (fun h => (v h - v 0) • kernel h) {h : X | r ≤ len h ∧ len h < 1} ∧
    ‖∫ h in {h : X | r ≤ len h ∧ len h < 1}, (v h - v 0) • kernel h‖ ≤
       (unitMass q v * r ^ (-2 : ℝ)) ^ (1/q) *
       kernelC (2/(q-1)) ^ (1/Real.conjExponent q) := by
  let p := Real.conjExponent q
  let s := 2 / (q - 1)
  let U := {x : X | r ≤ len x ∧ len x < 1}
  have hp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hq0 := hp.pos
  have hm : 0 < q - 1 := by linarith
  have hs : 0 < s := div_pos (by norm_num) hm
  have he : (0:ℝ) * (1/q) + (-s - 2) * (1/p) = -2 := by
    unfold s p Real.conjExponent
    field_simp
    ring
  have hsub : U ⊆ {x : X | len x < 1} := fun _ h => h.2
  have hsub' : U ⊆ {x : X | r ≤ len x} := fun _ h => h.1
  have hi0 : IntegrableOn (fun h => |v h| ^ q * len h ^ (0:ℝ)) U := by
    simpa using hj.mono_set hsub
  obtain ⟨hi, h⟩ := riesz_holder hp hv he hi0 ((integrableOn_len_far hs hr).mono_set hsub')
  simp only [Real.rpow_zero, mul_one] at h
  have hki : IntegrableOn kernel U := integrableOn_kernel_annulus hr (by norm_num)
  have hdiff : (fun h => (v h - v 0) • kernel h) =
      (fun h => v h • kernel h - v 0 • kernel h) := by
    funext h
    exact sub_smul _ _ _
  have hc : IntegrableOn (fun h => v 0 • kernel h) U := hki.integrable.smul (v 0)
  rw [hdiff]
  refine ⟨hi.integrable.sub hc.integrable, ?_⟩
  rw [integral_sub hi.integrable hc.integrable, integral_smul,
    integral_kernel_annulus, smul_zero, sub_zero]
  refine h.trans ?_
  have hj' : (∫ h in U, |v h| ^ q) ≤ unitMass q v :=
    setIntegral_mono_set hj (Eventually.of_forall fun h => Real.rpow_nonneg (abs_nonneg _) q)
      (Eventually.of_forall fun _ h => hsub h)
  have hs' : -s * (1/p) = (-2) * (1/q) := by
    unfold s p Real.conjExponent
    field_simp
  have hk : 0 < kernelC s := kernelC_pos hs
  have hu : (∫ h in U, len h ^ (-s - 2)) ≤ kernelC s * r ^ (-s) :=
    (setIntegral_mono_set (integrableOn_len_far hs hr)
      (Eventually.of_forall fun h => Real.rpow_nonneg (len_nonneg h) _)
      (Eventually.of_forall fun _ h => hsub' h)).trans (integral_len_far_le hs hr)
  have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q)
    hj' hp.one_div_nonneg
  have h2 := Real.rpow_le_rpow (integral_nonneg fun h => Real.rpow_nonneg (len_nonneg h) _)
    hu hp.symm.one_div_nonneg
  have hnn := unitMass_nonneg q v
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg (integral_nonneg fun t =>
    Real.rpow_nonneg (len_nonneg t) _) _) (Real.rpow_nonneg hnn _)).trans_eq ?_
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le, hs',
    Real.mul_rpow hnn (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  change _ = _ * kernelC s ^ (1/p)
  ring

/-- On each annulus the constant counterterm vanishes, and the inner singularity
is treated absolutely by the local q-variation. -/
theorem unitRiesz_split {v : X → ℝ}
    (hb : 0 < β) (hq : 1 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hv : Measurable v)
    (hj : IntegrableOn (fun h => |v h| ^ q) {h : X | len h < 1})
    (hd : IntegrableOn (variationIntegrand β q v) {h : X | len h < 1}) :
    IntegrableOn (fun h => (v h - v 0) • kernel h) {h : X | len h < 1} ∧
    ‖unitRiesz v‖ ≤
       (unitVariation β q v * r ^ β) ^ (1/q) *
          kernelC (β/(q-1)) ^ (1/Real.conjExponent q) +
       (unitMass q v * r ^ (-2 : ℝ)) ^ (1/q) *
          kernelC (2/(q-1)) ^ (1/Real.conjExponent q) := by
  let U := {h : X | len h < r}
  let V := {h : X | r ≤ len h ∧ len h < 1}
  have hdj : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv => not_lt_of_ge hv.1 hu
  have heq : {h : X | len h < 1} = U ∪ V := by
    ext h
    constructor
    · intro hh
      exact (lt_or_ge (len h) r).imp_right fun h' => ⟨h', hh⟩
    · rintro (h' | h')
      · exact lt_of_lt_of_le h' hr1
      · exact h'.2
  obtain ⟨hi, h1⟩ := unit_split_inner hb hq hr hr1 hv hd
  obtain ⟨ho, h2⟩ := unit_split_outer hq hr hv hj
  unfold unitRiesz
  rw [heq, setIntegral_union hdj (measurableSet_len_annulus _ _) hi ho]
  exact ⟨hi.union ho, (norm_add_le _ _).trans (add_le_add h1 h2)⟩


/-- The constants from the two radial integrals in conjugate exponents. -/
def nearFactor (β q : ℝ) : ℝ := kernelC (β/(q-1)) ^ (1/Real.conjExponent q)

def nearPowerC (β q : ℝ) : ℝ :=
  (nearFactor β q + nearFactor 2 q) ^ (q + 1) + (2 * 2 ^ (1/q)) ^ (q + 1)

theorem nearFactor_pos (hb : 0 < β) (hq : 1 < q) : 0 < nearFactor β q :=
  Real.rpow_pos_of_pos (kernelC_pos (div_pos hb (sub_pos.mpr hq))) _

theorem nearPowerC_pos (hb : 0 < β) (hq : 1 < q) : 0 < nearPowerC β q := by
  have h := nearFactor_pos hb hq
  have h' := nearFactor_pos (by norm_num : (0:ℝ) < 2) hq
  unfold nearPowerC
  positivity

/-- An algebraic balancing lemma using a strictly enlarged mass.  This avoids
a nondegeneracy hypothesis on the center or a pointwise differentiation theorem. -/
private theorem near_power_balance_pos {J D A B a b j : ℝ}
    (hq : 0 < q) (hs : 2/q ≤ β) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsplit : ∀ r : ℝ, 0 < r → r ≤ 1 →
      A ≤ (D * r ^ β) ^ (1/q) * a + (J * r ^ (-2:ℝ)) ^ (1/q) * b ∧
      (B/2) ^ q * r^2 ≤ J + r ^ (2+β) * D)
    (hj : J < j) :
    A ^ (q + 1) + B ^ (q + 1) ≤
      ((a+b) ^ (q+1) + (2 * 2 ^ (1/q)) ^ (q+1)) * j ^ (1/q) * (j + D) := by
  have hj0 := hJ.trans_lt hj
  have hsum : 0 < j + D := by positivity
  have hz : 0 < 2 + 2/q := by positivity
  have hp : 0 < 1/q := by positivity
  let r := (j/(j+D)) ^ (2 + 2/q)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hj0 hsum) _
  have hr1 : r ≤ 1 := Real.rpow_le_one (div_pos hj0 hsum).le
    (div_le_one_of_le₀ (le_add_of_nonneg_right hD) hsum.le) (by positivity)
  let Z := r ^ (2/q) * (j+D)
  have hZ : 0 < Z := by unfold Z; positivity
  have hjZ : r^2 * Z = j := by
    unfold Z
    rw [← mul_assoc, ← Real.rpow_two, ← Real.rpow_add hr]
    unfold r
    rw [Real.rpow_inv_rpow (div_pos hj0 hsum).le hz.ne', div_mul_cancel₀ _ hsum.ne']
  have hd : D * r ^ β ≤ Z :=
    (mul_le_mul (le_add_of_nonneg_left hj0.le)
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 hs)
      (Real.rpow_nonneg hr.le _) hsum.le).trans_eq (mul_comm _ _)
  have hj' : J * r ^ (-2:ℝ) ≤ Z := by
    rw [Real.rpow_neg hr.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      mul_comm Z, hjZ]
    exact hj.le
  obtain ⟨h1, h2⟩ := hsplit r hr hr1
  have h1' : A ≤ (a+b) * Z ^ (1/q) := by
    refine h1.trans ?_
    rw [mul_comm (a+b), mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hd hp.le) ha)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hj' hp.le) hb)
  have h2' : (B/2) ^ q ≤ 2 * Z := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    refine h2.trans ?_
    rw [Real.rpow_add hr, Real.rpow_two, mul_assoc, mul_comm (r ^ β)]
    calc
      _ ≤ j + r^2 * Z := add_le_add hj.le (mul_le_mul_of_nonneg_left hd (sq_nonneg r))
      _ = _ := by rw [← hjZ]; ring
  have hB' : B ≤ (2 * 2 ^ (1/q)) * Z ^ (1/q) := by
    have hn := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) q) h2' hp.le
    rw [one_div, Real.rpow_rpow_inv (by positivity) hq.ne',
      Real.mul_rpow (by norm_num) hZ.le] at hn
    rw [one_div, mul_assoc]
    linarith only [hn]
  have hZeq : (Z ^ (1/q)) ^ (q+1) = j ^ (1/q) * (j + D) := by
    have he : j ^ (1/q) = r ^ (2/q) * Z ^ (1/q) := by
      calc
        j ^ (1/q) = (r^2 * Z) ^ (1/q) := congrArg (fun y : ℝ => y ^ (1/q)) hjZ.symm
        _ = _ := by
          rw [Real.mul_rpow (sq_nonneg r) hZ.le, ← Real.rpow_two, ← Real.rpow_mul hr.le,
            ← mul_div_assoc, mul_one]
    rw [← Real.rpow_mul hZ.le, show (1/q)*(q+1) = 1 + 1/q by field_simp, Real.rpow_add hZ,
      Real.rpow_one, he]
    change r ^ (2/q) * (j+D) * Z ^ (1/q) = _
    ring
  have hsum' := add_le_add (Real.rpow_le_rpow hA h1' (show 0 ≤ q + 1 by positivity))
    (Real.rpow_le_rpow hB hB' (show 0 ≤ q + 1 by positivity))
  rw [Real.mul_rpow (add_nonneg ha hb) (Real.rpow_nonneg hZ.le _),
    Real.mul_rpow (by positivity : 0 ≤ 2 * (2:ℝ) ^ (1/q)) (Real.rpow_nonneg hZ.le _),
    hZeq, ← add_mul, ← mul_assoc] at hsum'
  exact hsum'

/-- Exact near-field power bound, valid also at the endpoint β = 2/q
and at centers of zero local mass. -/
theorem unitRiesz_power {v : X → ℝ}
    (hb : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β) (hv : Measurable v)
    (hj : IntegrableOn (fun h => |v h| ^ q) {h : X | len h < 1})
    (hd : IntegrableOn (variationIntegrand β q v) {h : X | len h < 1}) :
    IntegrableOn (fun h => (v h - v 0) • kernel h) {h : X | len h < 1} ∧
    ‖unitRiesz v‖ ^ (q + 1) + |v 0| ^ (q + 1) ≤
      nearPowerC β q * unitMass q v ^ (1/q) * (unitMass q v + unitVariation β q v) := by
  refine ⟨(unitRiesz_split hb hq one_pos le_rfl hv hj hd).1, ?_⟩
  have hq0 : 0 < q := one_pos.trans hq
  have ht : Tendsto (fun j : ℝ => j) (𝓝[>] (unitMass q v)) (𝓝 (unitMass q v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := ((tendsto_const_nhds (x := nearPowerC β q)).mul
    (ht.rpow_const (Or.inr (show 0 ≤ 1/q by positivity)))).mul
      (ht.add_const (unitVariation β q v))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with j hj'
  exact near_power_balance_pos hq0 hs (unitMass_nonneg _ _) (unitVariation_nonneg _ _ _)
    (norm_nonneg _) (abs_nonneg _) (nearFactor_pos hb hq).le
    (nearFactor_pos (by norm_num : (0:ℝ) < 2) hq).le
    (fun _ hr hr1 => ⟨(unitRiesz_split hb hq hr hr1 hv hj hd).2,
      scalar_unit_bound hb hq hr hr1 hj hd⟩) hj'



/-- The physical unit disk.  Product-metric squares appear only in the
outer integration below. -/
def nearDisk (x : X) : Set X := {y : X | len (x-y) < 1}

theorem measurableSet_nearDisk (x : X) : MeasurableSet (nearDisk x) :=
  measurableSet_lt (measurable_len.comp (measurable_const.sub measurable_id)) measurable_const

private theorem untranslate_indicator {E : Type} [Zero E] (x : X) (g : X → E) :
    (fun h => (nearDisk x).indicator g (x-h)) =
      {h : X | len h < 1}.indicator (fun h => g (x-h)) := by
  funext h
  simp [indicator, nearDisk]

private theorem unit_integrable_iff {E : Type} [NormedAddCommGroup E] (x : X) (g : X → E) :
    IntegrableOn (fun h => g (x-h)) {h : X | len h < 1} ↔ IntegrableOn g (nearDisk x) := by
  rw [← integrable_indicator_iff (measurableSet_lt measurable_len measurable_const),
    ← integrable_indicator_iff (measurableSet_nearDisk _), ← untranslate_indicator,
    integrable_comp_sub_left]

private theorem unit_integral_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : X) (g : X → E) :
    (∫ h in {h : X | len h < 1}, g (x-h)) = ∫ y in nearDisk x, g y := by
  rw [← integral_indicator (measurableSet_lt measurable_len measurable_const),
    ← integral_indicator (measurableSet_nearDisk _), ← untranslate_indicator,
    integral_sub_left_eq_self]

/-- Spatial q-energy in the two-point variables. -/
def powerJump (β q : ℝ) (f : X → ℝ) (x y : X) : ℝ :=
  |f y - f x| ^ q * len (x-y) ^ (-(2+β))

theorem powerJump_nonneg (β q : ℝ) (f : X → ℝ) (x y : X) :
    0 ≤ powerJump β q f x y :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (len_nonneg _) _)

theorem measurable_powerJump {f : X → ℝ} (β q : ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (powerJump β q f)) :=
  ((continuous_abs.measurable.comp ((hf.comp measurable_snd).sub (hf.comp measurable_fst))).pow_const q).mul
    ((measurable_len.comp (measurable_fst.sub measurable_snd)).pow_const (-(2+β)))

theorem unitRiesz_eq_nearIntegrand (θ : Scalar) (t : ℝ) (x : X) :
    unitRiesz (fun h => θ t (x-h)) = ∫ y : X, nearIntegrand θ t x y := by
  unfold unitRiesz
  rw [← integral_indicator (measurableSet_lt measurable_len measurable_const),
    ← integral_sub_left_eq_self (nearIntegrand θ t x) (volume : Measure X) x]
  apply integral_congr_ae
  exact Eventually.of_forall fun h => by
    by_cases hh : len h < 1 <;> simp [indicator, nearIntegrand, nearK, hh]

def nearMass (q : ℝ) (f : X → ℝ) (x : X) : ℝ := ∫ y in nearDisk x, |f y| ^ q

theorem nearMass_nonneg (q : ℝ) (f : X → ℝ) (x : X) : 0 ≤ nearMass q f x :=
  integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg (f y)) _)

/-- The physical form of (K) for the near integrand of the public graph. -/
theorem near_power {θ : Scalar} {t : ℝ} {x : X}
    (hb : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β) (hf : Measurable (θ t))
    (hj : IntegrableOn (fun y => |θ t y| ^ q) (nearDisk x))
    (hd : IntegrableOn (powerJump β q (θ t) x) (nearDisk x)) :
    Integrable (nearIntegrand θ t x) ∧
    ‖∫ y, nearIntegrand θ t x y‖ ^ (q+1) + |θ t x| ^ (q+1) ≤
      nearPowerC β q * nearMass q (θ t) x ^ (1/q) *
      (nearMass q (θ t) x + ∫ y in nearDisk x, powerJump β q (θ t) x y) := by
  let v := fun h => θ t (x - h)
  have hv : Measurable v := hf.comp (measurable_const.sub measurable_id)
  have hJ : IntegrableOn (fun h => |v h| ^ q) {h : X | len h < 1} :=
    (unit_integrable_iff _ _).mpr hj
  have hEq : variationIntegrand β q v = fun h => powerJump β q (θ t) x (x-h) := by
    funext h
    simp [variationIntegrand, v, powerJump]
  have hD : IntegrableOn (variationIntegrand β q v) {h : X | len h < 1} := by
    rw [hEq]
    exact (unit_integrable_iff _ _).mpr hd
  obtain ⟨hi, hle⟩ := unitRiesz_power hb hq hs hv hJ hD
  constructor
  · rw [← integrable_indicator_iff (measurableSet_lt measurable_len measurable_const)] at hi
    apply (integrable_comp_sub_left _ x).mp
    refine hi.congr (Eventually.of_forall fun h => ?_)
    by_cases hh : len h < 1 <;> simp [indicator, v, nearIntegrand, nearK, hh]
  · have hmass : unitMass q v = nearMass q (θ t) x :=
      unit_integral_eq x (fun y => |θ t y| ^ q)
    have hvar : unitVariation β q v = ∫ y in nearDisk x, powerJump β q (θ t) x y := by
      unfold unitVariation
      rw [hEq]
      exact unit_integral_eq x _
    have h0 : v 0 = θ t x := by simp [v]
    have hnear : unitRiesz v = ∫ y, nearIntegrand θ t x y := unitRiesz_eq_nearIntegrand θ t x
    rwa [hmass, hvar, h0, hnear] at hle



/-- The unit disk sits in the corresponding unit square. -/
theorem nearDisk_subset_ball (x : X) : nearDisk x ⊆ ball x 1 := by
  intro y hy
  rw [mem_ball, dist_comm, dist_eq_norm]
  exact (norm_le_len _).trans_lt hy

/-- The mass contribution has bounded overlap. The bound is independent of
the two measurable regions once the near disks are nested as specified. -/
theorem nearMass_integral {B C : Set X} {f : X → ℝ}
    (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (hsub : ∀ x ∈ B, nearDisk x ⊆ C)
    (hj : IntegrableOn (fun y => |f y| ^ q) C) :
    IntegrableOn (nearMass q f) B ∧
    (∫ x in B, nearMass q f x) ≤ 4 * ∫ y in C, |f y| ^ q := by
  let μ := (volume : Measure X).restrict B
  let ν := (volume : Measure X).restrict C
  let E := {z : X × X | len (z.1 - z.2) < 1}
  let F := E.indicator (fun z => |f z.2| ^ q)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_len.comp (measurable_fst.sub measurable_snd)) measurable_const
  have hi : Integrable F (μ.prod ν) := (hj.integrable.comp_snd μ).indicator hE
  have heq : (fun x => ∫ y, F (x,y) ∂ν) =ᵐ[μ] nearMass q f := by
    filter_upwards [ae_restrict_mem hB] with x hx
    change (∫ y in C, (nearDisk x).indicator (fun z => |f z| ^ q) y) = nearMass q f x
    rw [setIntegral_indicator (measurableSet_nearDisk x), inter_eq_right.mpr (hsub x hx)]
    rfl
  refine ⟨hi.integral_prod_left.congr heq, ?_⟩
  have hpoint (y : X) : (∫ x in B, F (x,y)) ≤ 4 * |f y| ^ q := by
    let S := {x : X | len (x-y) < 1}
    have hS : MeasurableSet S :=
      measurableSet_lt (measurable_len.comp (measurable_id.sub measurable_const)) measurable_const
    have hb : B ∩ S ⊆ ball y 1 := by
      intro x hx
      rw [mem_ball, dist_eq_norm]
      exact (norm_le_len _).trans_lt hx.2
    have hm : volume.real (B ∩ S) ≤ 4 := by
      refine (measureReal_mono hb isBounded_ball.measure_lt_top.ne).trans_eq ?_
      rw [volume_real_ball_X _ zero_le_one]
      norm_num
    change (∫ x in B, S.indicator (fun _ => |f y| ^ q) x) ≤ _
    rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← integral_congr_ae heq, ← integral_prod F hi, integral_prod_symm F hi,
    ← integral_const_mul]
  exact integral_mono hi.integral_prod_right (hj.integrable.const_mul 4) hpoint

def transportPower (q : ℝ) (θ : Scalar) (t : ℝ) (x : X) : ℝ :=
  ‖∫ y, nearIntegrand θ t x y‖ ^ (q+1) + |θ t x| ^ (q+1)

theorem transportPower_nonneg (q : ℝ) (θ : Scalar) (t : ℝ) (x : X) :
    0 ≤ transportPower q θ t x :=
  add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem measurable_transportPower {θ : Scalar} {t : ℝ} (q : ℝ) (hf : Measurable (θ t)) :
    Measurable (transportPower q θ t) := by
  have hm : Measurable (Function.uncurry (nearIntegrand θ t)) :=
    ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).smul
      (measurable_nearK.comp (measurable_fst.sub measurable_snd))
  have hv : Measurable (fun x => ∫ y, nearIntegrand θ t x y) :=
    hm.stronglyMeasurable.integral_prod_right.measurable
  exact (hv.norm.pow_const (q+1)).add
    ((continuous_abs.measurable.comp hf).pow_const (q+1))

/-- Local (T) on any nested regions.  The essential cap need only hold almost
everywhere, and the proof also supplies integrability of the full power. -/
theorem near_transport_nested {θ : Scalar} {t H L : ℝ} {B C : Set X}
    (hb : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β) (hL : 0 < L) (hH : 0 ≤ H)
    (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) (hBC : B ⊆ C)
    (hsub : ∀ x ∈ B, nearDisk x ⊆ C) (hf : Measurable (θ t))
    (hj : IntegrableOn (fun y => |θ t y| ^ q) C)
    (hd : Integrable (Function.uncurry (powerJump β q (θ t)))
      ((volume.restrict C).prod (volume.restrict C)))
    (hcap : ∀ᵐ x ∂volume.restrict B, nearMass q (θ t) x ^ (1/q) ≤ H * L) :
    IntegrableOn (transportPower q θ t) B ∧
    (∫ x in B, transportPower q θ t x) / L ≤ nearPowerC β q * H *
      (4 * (∫ y in C, |θ t y| ^ q) + ∫ x in C, ∫ y in C, powerJump β q (θ t) x y) := by
  let J := nearMass q (θ t)
  let D := fun x => ∫ y in C, powerJump β q (θ t) x y
  let K := nearPowerC β q * (H * L)
  have hK : 0 ≤ K := mul_nonneg (nearPowerC_pos hb hq).le (mul_nonneg hH hL.le)
  have hD0 (x) : 0 ≤ D x := integral_nonneg (powerJump_nonneg _ _ _ x)
  have hD : IntegrableOn D C := hd.integral_prod_left
  obtain ⟨hJ, hollow⟩ := nearMass_integral hB hfin hsub hj
  have hupper : (∫ x in B, D x) ≤ ∫ x in C, D x :=
    setIntegral_mono_set hD (Eventually.of_forall hD0) (Eventually.of_forall fun _ h => hBC h)
  have hDi : ∀ᵐ x ∂volume.restrict B, IntegrableOn (powerJump β q (θ t) x) C :=
    ae_mono (Measure.restrict_mono hBC le_rfl) hd.prod_right_ae
  have hpoint : ∀ᵐ x ∂volume.restrict B, transportPower q θ t x ≤ K * (J x + D x) := by
    filter_upwards [ae_restrict_mem hB, hcap, hDi] with x hx hcapx hdx
    have hinner : (∫ y in nearDisk x, powerJump β q (θ t) x y) ≤ D x :=
      setIntegral_mono_set hdx (Eventually.of_forall (powerJump_nonneg _ _ _ _))
        (Eventually.of_forall fun _ h => hsub x hx h)
    have hnear := near_power hb hq hs hf (hj.mono_set (hsub x hx)) (hdx.mono_set (hsub x hx))
    refine hnear.2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hcapx (nearPowerC_pos hb hq).le)
      (add_le_add le_rfl hinner) ?_ hK)
    exact add_nonneg (nearMass_nonneg _ _ _) (integral_nonneg (powerJump_nonneg _ _ _ _))
  have hsum : IntegrableOn (fun x => J x + D x) B :=
    hJ.integrable.add (hD.mono_set hBC).integrable
  have hmajor := hsum.integrable.const_mul K
  have hpow : IntegrableOn (transportPower q θ t) B := by
    apply hmajor.mono' (measurable_transportPower q hf).aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rwa [Real.norm_of_nonneg (transportPower_nonneg _ _ _ _)]
  refine ⟨hpow, (div_le_iff₀ hL).mpr ?_⟩
  refine (integral_mono_ae hpow.integrable hmajor hpoint).trans ?_
  rw [integral_const_mul, integral_add hJ.integrable (hD.mono_set hBC).integrable]
  refine (mul_le_mul_of_nonneg_left (add_le_add hollow hupper) hK).trans_eq ?_
  unfold K D
  ring

/-- (T) on the product-metric squares of radii 2L and 4L. -/
theorem near_transport {θ : Scalar} {t H L : ℝ} {c : X}
    (hb : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β) (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hf : Measurable (θ t))
    (hj : IntegrableOn (fun y => |θ t y| ^ q) (ball c (4*L)))
    (hd : Integrable (Function.uncurry (powerJump β q (θ t)))
      ((volume.restrict (ball c (4*L))).prod (volume.restrict (ball c (4*L)))))
    (hcap : ∀ᵐ x ∂volume.restrict (ball c (2*L)), nearMass q (θ t) x ^ (1/q) ≤ H * L) :
    IntegrableOn (transportPower q θ t) (ball c (2*L)) ∧
    (∫ x in ball c (2*L), transportPower q θ t x) / L ≤ nearPowerC β q * H *
      (4 * (∫ y in ball c (4*L), |θ t y| ^ q) +
        ∫ x in ball c (4*L), ∫ y in ball c (4*L), powerJump β q (θ t) x y) := by
  refine near_transport_nested hb hq hs (one_pos.trans_le hL) hH measurableSet_ball
    isBounded_ball.measure_lt_top.ne (ball_subset_ball (by linarith)) ?_ hf hj hd hcap
  intro x hx y hy
  exact mem_ball.mpr ((dist_triangle y x c).trans_lt (by
    linarith only [mem_ball.mp (nearDisk_subset_ball x hy), mem_ball.mp hx, hL]))


/-- Higher variation is controlled by square variation on any bounded slice.
The factor uses the scalar bound only to justify finiteness, and does not
enter the final transport constant. -/
theorem powerJump_le_squareJump {f : X → ℝ} {x y : X} {N : ℝ} (β : ℝ) (hq : 2 ≤ q)
    (hx : |f x| ≤ N) (hy : |f y| ≤ N) :
    powerJump β q f x y ≤ (2*N) ^ (q-2) * squareJump β f x y := by
  have hd : |f y - f x| ≤ 2*N := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hy hx)
  have hr : |f y - f x| ^ q = |f y - f x| ^ (q-2) * (f y-f x)^2 := by
    rw [← sq_abs (f y - f x), ← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _)
      (sub_nonneg.mpr hq) (by norm_num), sub_add_cancel]
  unfold powerJump squareJump
  rw [hr, mul_assoc, len_sub_rev x y]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hd (sub_nonneg.mpr hq)) (squareJump_nonneg _ _ _ _)

theorem integrable_powerJump_of_density {θ : Scalar} {t N : ℝ} {C : Set X}
    (hq : 2 ≤ q) (hf : Measurable (θ t)) (hN : ∀ᵐ y ∂volume.restrict C, |θ t y| ≤ N)
    (hd : (∫⁻ x in C, density β θ (t,x)) < ⊤) :
    Integrable (Function.uncurry (powerJump β q (θ t)))
      ((volume.restrict C).prod (volume.restrict C)) := by
  have hm := (squareJump_le_density hf hd).1.const_mul ((2*N) ^ (q-2))
  apply hm.mono' (measurable_powerJump β q hf).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN,
    Measure.quasiMeasurePreserving_snd.ae hN] with z hx hy
  change ‖powerJump β q (θ t) z.1 z.2‖ ≤ _
  rw [Real.norm_of_nonneg (powerJump_nonneg _ _ _ _ _)]
  exact powerJump_le_squareJump β hq hx hy

/-- The entropy exponent simultaneously meets the Sobolev and transport
constraints when β is at least two thirds, including equality. -/
theorem near_entropy_exponent (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β)) :
    2 < q ∧ 2/q ≤ β := by
  have hp : 0 < 2-β := by linarith
  constructor
  · rw [hq, lt_div_iff₀ hp]
    linarith
  · rw [hq, div_div_eq_mul_div]
    linarith

/-- The graph kernel kills shifts of the scalar by arbitrary spatial constants. -/
theorem nearIntegrand_sub_const (θ : Scalar) (t m : ℝ) (x : X) :
    nearIntegrand (fun s y => θ s y - m) t x = nearIntegrand θ t x := by
  funext y
  simp only [nearIntegrand, sub_sub_sub_cancel_right]

theorem powerJump_sub_const (β q : ℝ) (f : X → ℝ) (m : ℝ) :
    powerJump β q (fun y => f y - m) = powerJump β q f := by
  funext x y
  simp only [powerJump, sub_sub_sub_cancel_right]

/-- Near velocity and scalar growth centered at a freely chosen level. -/
def centeredTransport (q : ℝ) (θ : Scalar) (t m : ℝ) (x : X) : ℝ :=
  ‖∫ y, nearIntegrand θ t x y‖ ^ (q+1) + |θ t x - m| ^ (q+1)

theorem near_transport_density {θ : Scalar} {t H L m N : ℝ} {c : X}
    (hb : 0 < β) (hq : 2 ≤ q) (hs : 2/q ≤ β) (hL : 1 ≤ L) (hH : 0 ≤ H)
    (hf : Measurable (θ t))
    (hN : ∀ᵐ y ∂volume.restrict (ball c (4*L)), |θ t y| ≤ N)
    (hd : (∫⁻ x in ball c (4*L), density β θ (t,x)) < ⊤)
    (hcap : ∀ᵐ x ∂volume.restrict (ball c (2*L)),
      nearMass q (fun y => θ t y - m) x ^ (1/q) ≤ H * L) :
    IntegrableOn (centeredTransport q θ t m) (ball c (2*L)) ∧
    (∫ x in ball c (2*L), centeredTransport q θ t m x) / L ≤
      nearPowerC β q * H * (4 * (∫ y in ball c (4*L), |θ t y - m| ^ q) +
        ∫ x in ball c (4*L), ∫ y in ball c (4*L), powerJump β q (θ t) x y) := by
  let w : Scalar := fun s y => θ s y - m
  have hw : Measurable (w t) := hf.sub_const m
  have hj : IntegrableOn (fun y => |w t y| ^ q) (ball c (4*L)) := by
    apply IntegrableOn.of_bound isBounded_ball.measure_lt_top
      (((continuous_abs.measurable.comp hw).pow_const q).aestronglyMeasurable) ((N + |m|) ^ q)
    filter_upwards [hN] with y hy
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add hy le_rfl)) (by linarith)
  have he : powerJump β q (w t) = powerJump β q (θ t) := powerJump_sub_const β q (θ t) m
  have hi := integrable_powerJump_of_density hq hf hN hd
  rw [← he] at hi
  have h := near_transport hb (one_lt_two.trans_le hq) hs hL hH hw hj hi hcap
  have ht : transportPower q w t = centeredTransport q θ t m := by
    funext x
    simp only [transportPower, w, centeredTransport, nearIntegrand_sub_const]
  rwa [ht, he] at h

/-- (T) for the actual exponent of a suitable lift. All levels, centers, and
scales may be selected on one full-measure set of times, subject only to the
local q-mass cap used in (T). -/
theorem near_transport_suitable {I : Set ℝ} {θ : Scalar} {u : Vector} {s t α : ℝ}
    (hb : 2/3 ≤ β) (hu : β < 1) (hq : q = 4/(2-β))
    (hf : suitableLift I β α θ u) (hst : s < t) (hI : Icc s t ⊆ I) :
    ∀ᵐ τ ∂volume.restrict (Icc s t), ∀ (c : X) (L H m : ℝ), 1 ≤ L → 0 ≤ H →
      (∀ᵐ x ∂volume.restrict (ball c (2*L)),
        nearMass q (fun y => θ τ y - m) x ^ (1/q) ≤ H * L) →
      IntegrableOn (centeredTransport q θ τ m) (ball c (2*L)) ∧
      (∫ x in ball c (2*L), centeredTransport q θ τ m x) / L ≤
        nearPowerC β q * H * (4 * (∫ y in ball c (4*L), |θ τ y - m| ^ q) +
          ∫ x in ball c (4*L), ∫ y in ball c (4*L), powerJump β q (θ τ) x y) := by
  obtain ⟨b, _, hslab, _⟩ := hf.2.2.1
  obtain ⟨N, _, hN⟩ := finite_energy_slices hf.1 hslab hst hI
  obtain ⟨hq2,hs⟩ := near_entropy_exponent hb hu hq
  filter_upwards [hN] with τ hτ
  intro c L H m hL hH hcap
  have hmτ : Measurable (θ τ) := hf.1.comp measurable_prodMk_left
  exact near_transport_density (by linarith) hq2.le hs hL hH hmτ (ae_restrict_of_ae hτ.1)
    (hτ.2 c (4*L)) hcap

end PartialSQG
