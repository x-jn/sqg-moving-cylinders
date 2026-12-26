/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Simultaneous propagation of localized entropy integrals

Index `i` denotes radius `2^i`. The inequality couples that radius to
the supremum over all radii and the dissipation at four times its own
radius. The two outer radii need only a bound for their accumulated
dissipation. All time endpoints belong to a common set of good times.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PartialSQG
namespace Propagation

/-- Integral starting at the first good time. -/
def cum (f : ℝ → ℝ) (a t : ℝ) : ℝ := ∫ x in Icc a t, f x

/-- This supremum is used only where a finite uniform bound holds. -/
def peak (k : ℕ → ℝ → ℝ) (t : ℝ) : ℝ := ⨆ i : ℕ, k i t

/-- Exponential envelope for the scalar and accumulated pair energies. -/
def envelope (A C a t : ℝ) : ℝ := 4 * A * Real.exp ((8*C + 1)*(t-a))

variable {a b t s A C c δ H : ℝ} {G : Set ℝ} {N : ℕ}

lemma envelope_le (hA : 0 ≤ A) (hC : 0 ≤ C) (ht : t ≤ b) :
    envelope A C a t ≤ envelope A C a b := by
  unfold envelope
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht a) (by positivity))) (by positivity)

/-- Absorb the feedback from four times the radius using only the two
outer bounds. No information is needed past the second outer radius. -/
lemma absorb {U V : ℕ → ℝ} (hU : ∀ i, 0 ≤ U i)
    (hV : ∀ i ≤ N+2, 0 ≤ V i)
    (hc : 2 * δ ≤ c)
    (houter : ∀ i, N < i → i ≤ N+2 → U i ≤ A ∧ c * V i ≤ A)
    (hf : ∀ i ≤ N, U i + c * V i ≤ A + δ * V (i+2)) :
    ∀ i ≤ N+2, U i + c * V i ≤ 2 * A := by
  suffices ∀ n i : ℕ, i ≤ N+2 → N+2 ≤ i+n → U i + c * V i ≤ 2*A by
    exact fun i hi => this (N+2) i hi (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi hn
    obtain ⟨hu,hv⟩ := houter i (by omega) hi
    linarith
  | succ n ih =>
    intro i hi hn
    by_cases hi' : i ≤ N
    · have hp := ih (i+2) (by omega) (by omega)
      have hx := mul_le_mul_of_nonneg_right hc (hV (i+2) (by omega))
      linarith [hf i hi', hU (i+2)]
    · obtain ⟨hu,hv⟩ := houter i (by omega) hi
      linarith

/-- The time comparison uses an explicit integral. -/
lemma cum_exp {L R : ℝ} (hL : 0 < L) (hat : a ≤ t) :
    cum (fun x => R * Real.exp (L*(x-a))) a t =
      R * (L⁻¹ * (Real.exp (L*(t-a))-1)) := by
  simp only [cum, mul_sub L]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_comp_mul_sub Real.exp hL.ne', integral_exp,
      sub_self, Real.exp_zero, smul_eq_mul]

/-- The measurable, nonnegative majorant needs to be bounded only at good
times. Neither the time derivative nor its pointwise continuity is used. -/
lemma controlled {f : ℝ → ℝ} (ha : a ∈ G) (hab : a ≤ b)
    (hG : ∀ᵐ u ∂volume.restrict (Icc a b), u ∈ G)
    (hf : IntegrableOn f (Icc a b))
    (hn : ∀ u ∈ G, 0 ≤ f u) (hb : ∀ u ∈ G, u ≤ b → f u ≤ H)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hstep : ∀ u ∈ G, u ∈ Icc a b → f u ≤ 2 * (A + C * cum f a u)) :
    ∀ u ∈ Icc a b, 2 * (A + C * cum f a u) ≤ envelope A C a u := by
  let L := 8 * C + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let w (x : ℝ) := f x / Real.exp (L * (x-a))
  let S := w '' (G ∩ Icc a b)
  let R := sSup S
  have hmem : w a ∈ S := ⟨a,⟨ha,le_rfl,hab⟩,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨H, ?_⟩
    rintro _ ⟨x,⟨hx,hax,hxb⟩,rfl⟩
    have hh : 0 ≤ H := (hn x hx).trans (hb x hx hxb)
    apply (div_le_iff₀ (Real.exp_pos _)).2
    exact (hb x hx hxb).trans
      (le_mul_of_one_le_right hh (Real.one_le_exp (mul_nonneg hL.le (sub_nonneg.mpr hax))))
  have hw (x : ℝ) (hx : x ∈ G) (ht : x ∈ Icc a b) :
      f x ≤ R * Real.exp (L*(x-a)) :=
    (div_le_iff₀ (Real.exp_pos _)).1 (le_csSup hbd (show w x ∈ S from ⟨x,⟨hx,ht⟩,rfl⟩))
  have hR : 0 ≤ R := (show 0 ≤ w a from div_nonneg (hn a ha) (Real.exp_pos _).le).trans
    (le_csSup hbd hmem)
  have hcoef : 2*C*L⁻¹ ≤ (1:ℝ)/2 := by
    rw [mul_inv_le_iff₀ hL]
    dsimp [L]
    linarith
  have hbound (x : ℝ) (ht : x ∈ Icc a b) :
      2 * (A + C * cum f a x) ≤ (2*A + R/2) * Real.exp (L*(x-a)) := by
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hmono : cum f a x ≤ cum (fun y => R * Real.exp (L*(y-a))) a x := by
      have hcont : Continuous (fun y : ℝ => R * Real.exp (L*(y-a))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))
      apply setIntegral_mono_ae_restrict (hf.mono_set hsub) hcont.integrableOn_Icc
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG,
        ae_restrict_mem measurableSet_Icc] with y hy hy'
      exact hw y hy (hsub hy')
    rw [cum_exp hL ht.1] at hmono
    have he := Real.one_le_exp (mul_nonneg hL.le (sub_nonneg.mpr ht.1))
    have hp := mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg hR (sub_nonneg.mpr he))
    have ha' := mul_le_mul_of_nonneg_left he hA
    have hm := mul_le_mul_of_nonneg_left hmono hC
    linarith
  have hs : R ≤ 2*A + R/2 := by
    apply csSup_le ⟨_,hmem⟩
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    exact (div_le_iff₀ (Real.exp_pos _)).2 ((hstep x hx hx').trans (hbound x hx'))
  intro u hut
  exact (hbound u hut).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2*A+R/2 ≤ 4*A) (Real.exp_pos _).le)

/-- A point of the common full-measure set in every open subinterval. -/
lemma exists_good (hG : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G)
    (hs : a ≤ s) (ht : t ≤ b) (hst : s < t) : ∃ u ∈ Ioo s t, u ∈ G := by
  have hpos : volume (Ioo s t) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs ht)) hG)

/-- A one-sided time increment and an improvement up to each good time
propagate to all good times. Jumps down are allowed; the set of good times
need not contain the right endpoint. -/
lemma continue_on_good_times {P Q : ℝ → Prop}
    (hg : G ⊆ Icc a b) (ha : a ∈ G)
    (hG : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G)
    (hinit : Q a) (hprop : ∃ h > (0 : ℝ),
      ∀ s ∈ G, ∀ t ∈ G, s ≤ t → t-s ≤ h → Q s → P t)
    (himp : ∀ t ∈ G, (∀ s ∈ G, s ≤ t → P s) → Q t) :
    ∀ t ∈ G, P t ∧ Q t := by
  obtain ⟨h, hp, hstep⟩ := hprop
  let x (n : ℕ) := a + (n:ℝ)*(h/2)
  have hx (n : ℕ) : a ≤ x n :=
    le_add_of_nonneg_right (by positivity)
  have hx' (n : ℕ) : x (n+1) = x n + h/2 := by
    simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hstart : P a := hstep a ha a ha le_rfl (by linarith) hinit
  have induction_bound (n : ℕ) : ∀ t ∈ G, t ≤ x n → P t := by
    induction n with
    | zero =>
      intro t ht hx0
      have hta : t = a := le_antisymm (by simpa [x] using hx0) (hg ht).1
      exact hta.symm ▸ hstart
    | succ n ih =>
      intro t ht hxt
      by_cases hprev : t ≤ x n
      · exact ih t ht hprev
      have hlt := lt_of_not_ge hprev
      rw [hx'] at hxt
      by_cases hfirst : x n ≤ a
      · exact hstep a ha t ht (hg ht).1 (by linarith) hinit
      have hs : max a (x n - h/2) < x n :=
        max_lt (lt_of_not_ge hfirst) (by linarith)
      obtain ⟨u,hu,hgu⟩ := exists_good hG (le_max_left _ _)
        (hlt.le.trans (hg ht).2) hs
      have hq := himp u hgu fun v hv hvu => ih v hv (hvu.trans hu.2.le)
      have hlu := (le_max_right _ _).trans hu.1.le
      exact hstep u hgu t ht (hu.2.le.trans hlt.le) (by linarith) hq
  obtain ⟨n,hn'⟩ := exists_nat_gt ((b-a)/(h/2))
  have hn := (div_lt_iff₀ (show 0 < h/2 by linarith)).mp hn'
  have hb : b ≤ x n := by dsimp [x]; linarith
  intro t ht
  exact ⟨induction_bound n t ht ((hg ht).2.trans hb),
    himp t ht (fun s hs _ => induction_bound n s hs ((hg hs).2.trans hb))⟩

lemma cum_add {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b))
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    cum f a s + cum f s t = cum f a t := by
  have ha' : IntervalIntegrable f volume a s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).2
      (hf.mono_set (Icc_subset_Icc le_rfl (hst.trans ht)))
  have ht' : IntervalIntegrable f volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2
      (hf.mono_set (Icc_subset_Icc hs ht))
  simpa only [cum, intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_of_le (hs.trans hst), integral_Icc_eq_integral_Ioc]
    using intervalIntegral.integral_add_adjacent_intervals ha' ht'

/-- A common increment comes from the finitely many inner radii, each
having its own integrable upper derivative bound. -/
lemma common_increment {k : ℕ → ℝ → ℝ} (hg : G ⊆ Icc a b) (hH : 0 < H)
    (hincr : ∀ i ≤ N, ∃ g : ℝ → ℝ, IntegrableOn g (Icc a b) ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≤ t → k i t ≤ k i s + cum g s t)
    (htail : ∀ i, N < i → ∀ t ∈ G, k i t ≤ H) :
    ∃ h > (0 : ℝ), ∀ s ∈ G, ∀ t ∈ G, s ≤ t → t-s ≤ h →
      (∀ i, k i s ≤ H/2) → ∀ i, k i t ≤ H := by
  have hall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (N+1),
      ∀ s ∈ G, ∀ t ∈ G, s ≤ t → t-s ≤ h → k i t ≤ k i s + H/2 := by
    apply (Filter.eventually_all_finset _).2
    intro i hi
    obtain ⟨g, hint, hinc⟩ := hincr i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hcont : ContinuousOn (cum g a) (Icc a b) :=
      intervalIntegral.continuousOn_primitive_Icc hint
    obtain ⟨r, hr, hr'⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (H/2) (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with h hh
    intro s hs t ht hst hdiff
    have hst' : dist t s < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact lt_of_le_of_lt hdiff hh
    have htn := hr' t (hg ht) s (hg hs) hst'
    rw [Real.dist_eq] at htn
    have h1 := (abs_lt.mp htn).2
    have h2 := cum_add hint (hg hs).1 hst (hg ht).2
    linarith [hinc s hs t ht hst]
  obtain ⟨h, hh, hstep⟩ :=
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and hall).exists
  refine ⟨h,hh,?_⟩
  intro s hs t ht hst hdiff hsmall i
  by_cases hi : i ≤ N
  · have hu := hstep i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)) s hs t ht hst hdiff
    linarith [hsmall i]
  · exact htail i (lt_of_not_ge hi) t ht

lemma bound_at_end {f : ℝ → ℝ} (hab : a < b)
    (hG : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G)
    (hf : ContinuousOn f (Icc a b)) (hsub : ∀ x ∈ G, f x ≤ H) :
    f b ≤ H := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) (f b-H) (sub_pos.mpr h)
  have hlt : max a (b-r) < b := max_lt hab (by linarith)
  obtain ⟨x,hx,hgx⟩ := exists_good hG (le_max_left _ _) le_rfl hlt
  have hxb : x ≤ b := hx.2.le
  have hxa : a ≤ x := (le_max_left _ _).trans hx.1.le
  have hb' : b-r < x := lt_of_le_of_lt (le_max_right _ _) hx.1
  have hd : dist b x < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxb)]
    linarith
  have hu := hr' b (right_mem_Icc.mpr hab.le) x ⟨hxa,hxb⟩ hd
  rw [Real.dist_eq] at hu
  linarith [(abs_lt.mp hu).2,hsub x hgx]

lemma peak_nonneg {k : ℕ → ℝ → ℝ} (hk : ∀ i, 0 ≤ k i t)
    (htail : ∀ i, N < i → k i t ≤ A) : 0 ≤ peak k t := by
  let f (i : ℕ) := k i t
  obtain ⟨R,hR⟩ := ((Set.finite_Iic N).image f).bddAbove
  have hbd : BddAbove (range f) := by
    refine ⟨max R A, ?_⟩
    rintro _ ⟨i,rfl⟩
    rcases le_or_gt i N with hi | hi
    · exact le_max_of_le_left (hR ⟨i,hi,rfl⟩)
    · exact le_max_of_le_right (htail i hi)
  exact (hk 0).trans (le_ciSup hbd 0)

lemma cum_nonneg {f : ℝ → ℝ} (hG : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G)
    (hn : ∀ t ∈ G, 0 ≤ f t) (ht : t ≤ b) : 0 ≤ cum f a t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc le_rfl ht) hG] with x hx
  exact hn x hx

lemma cum_le_terminal {f : ℝ → ℝ} (hG : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G)
    (hf : IntegrableOn f (Icc a b)) (hn : ∀ t ∈ G, 0 ≤ f t) (ht : t ≤ b) :
    cum f a t ≤ cum f a b := by
  apply setIntegral_mono_set hf _ (Icc_subset_Icc le_rfl ht).eventuallySubset
  filter_upwards [hG] with x hx
  exact hn x hx

/-- Propagation over the entire interval, with all constants independent of
the truncation index `N`. Only the two exterior pair-integral costs enter the
assumptions. The last time `b` need not be a good time. -/
theorem propagate {k d : ℕ → ℝ → ℝ} (hab : a < b)
    (hg : G ⊆ Icc a b) (ha : a ∈ G)
    (hG : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ G)
    (hH : 0 < H) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hδ : 2*δ ≤ c)
    (hsmall : envelope A C a b ≤ H/2)
    (hk : ∀ t ∈ G, ∀ i, 0 ≤ k i t) (hpk : IntegrableOn (peak k) (Icc a b))
    (hd : ∀ i ≤ N+2, IntegrableOn (d i) (Icc a b) ∧ ∀ t ∈ G, 0 ≤ d i t)
    (hini : ∀ i, k i a ≤ A)
    (hbig : ∀ i, N < i → ∀ t ∈ G, k i t ≤ A)
    (hcharge : ∀ i, N < i → i ≤ N+2 → c * cum (d i) a b ≤ A)
    (hincr : ∀ i ≤ N, ∃ g : ℝ → ℝ, IntegrableOn g (Icc a b) ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≤ t → k i t ≤ k i s + cum g s t)
    (hstep : ∀ t ∈ G, (∀ s ∈ G, s ≤ t → ∀ i, k i s ≤ H) → ∀ i ≤ N,
      k i t + c * cum (d i) a t ≤
        k i a + C * cum (peak k) a t + δ * cum (d (i+2)) a t) :
    (∀ t ∈ G, ∀ i, k i t ≤ envelope A C a t) ∧
    (∀ t ∈ G, ∀ i ≤ N+2, k i t + c * cum (d i) a t ≤ envelope A C a t) ∧
    (∀ i ≤ N+2, c * cum (d i) a b ≤ envelope A C a b) := by
  have hpeak (x : ℝ) (hx : x ∈ G) : 0 ≤ peak k x :=
    peak_nonneg (hk x hx) (fun i hi => hbig i hi x hx)
  have hcost (x : ℝ) (hx : x ∈ G) : A ≤ A + C*cum (peak k) a x :=
    le_add_of_nonneg_right (mul_nonneg hC (cum_nonneg hG hpeak (hg hx).2))
  have hdn (x : ℝ) (hx : x ∈ G) (i : ℕ) (hi : i ≤ N+2) :
      0 ≤ cum (d i) a x := cum_nonneg hG (hd i hi).2 (hg hx).2
  have habs (x : ℝ) (hx : x ∈ G) (hpre : ∀ y ∈ G, y ≤ x → ∀ i, k i y ≤ H) :
      ∀ i ≤ N+2, k i x + c * cum (d i) a x ≤ 2*(A+C*cum (peak k) a x) := by
    apply absorb (U := fun i => k i x) (V := fun i => cum (d i) a x) (N := N)
      (hk x hx) (hdn x hx) hδ
    · intro i hi hi'
      refine ⟨(hbig i hi x hx).trans (hcost x hx),?_⟩
      have hbd := mul_le_mul_of_nonneg_left
        (cum_le_terminal hG (hd i hi').1 (hd i hi').2 (hg hx).2) hc.le
      exact hbd.trans ((hcharge i hi hi').trans (hcost x hx))
    · intro i hi
      linarith only [hstep x hx hpre i hi, hini i]
  have hf (x : ℝ) (hx : x ∈ G) (hpre : ∀ y ∈ G, y ≤ x → ∀ i, k i y ≤ H) :
      ∀ i, k i x ≤ 2*(A+C*cum (peak k) a x) := by
    intro i
    by_cases hi : i ≤ N+2
    · exact (le_add_of_nonneg_right (mul_nonneg hc.le (hdn x hx i hi))).trans
        (habs x hx hpre i hi)
    · have hui := hbig i (by omega) x hx
      linarith [hcost x hx]
  have hcmp (x : ℝ) (hx : x ∈ G) (hpre : ∀ y ∈ G, y ≤ x → ∀ i, k i y ≤ H) :
      2*(A+C*cum (peak k) a x) ≤ envelope A C a x := by
    have hax := (hg hx).1
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl (hg hx).2
    refine controlled (H := H) ha hax (ae_restrict_of_ae_restrict_of_subset hsub hG)
      (hpk.mono_set hsub) hpeak (fun y hy hyx => ciSup_le (hpre y hy hyx))
      hA hC ?_ x (right_mem_Icc.mpr hax)
    intro y hy hxy
    exact ciSup_le (hf y hy (fun z hz hzy => hpre z hz (hzy.trans hxy.2)))
  have hAsmall : A ≤ H/2 := by
    have hu := (envelope_le (a := a) hA hC hab.le).trans hsmall
    simp only [envelope, sub_self, mul_zero, Real.exp_zero, mul_one] at hu
    linarith
  have hall : ∀ x ∈ G, (∀ i, k i x ≤ H) ∧ ∀ i, k i x ≤ H/2 := by
    refine continue_on_good_times hg ha hG (fun i => (hini i).trans hAsmall)
      (common_increment hg hH hincr
        (fun i hi t ht => (hbig i hi t ht).trans (by linarith))) ?_
    intro x hx hpre i
    exact (hf x hx hpre i).trans ((hcmp x hx hpre).trans
      ((envelope_le hA hC (hg hx).2).trans hsmall))
  have hglobal (x : ℝ) : ∀ y ∈ G, y ≤ x → ∀ i, k i y ≤ H :=
    fun y hy _ => (hall y hy).1
  have hmain (x : ℝ) (hx : x ∈ G) (i : ℕ) (hi : i ≤ N+2) :
      k i x + c * cum (d i) a x ≤ envelope A C a x :=
    (habs x hx (hglobal x) i hi).trans (hcmp x hx (hglobal x))
  refine ⟨fun x hx i => (hf x hx (hglobal x) i).trans (hcmp x hx (hglobal x)), hmain, ?_⟩
  intro i hi
  have hcont : ContinuousOn (cum (d i) a) (Icc a b) :=
    intervalIntegral.continuousOn_primitive_Icc (hd i hi).1
  apply bound_at_end (f := fun x => c * cum (d i) a x) hab hG
    (continuousOn_const.mul hcont)
  intro x hx
  exact (le_add_of_nonneg_left (hk x hx i)).trans
    ((hmain x hx i hi).trans (envelope_le hA hC (hg hx).2))



/-- Local measurability suffices to integrate the supremum. -/
lemma peak_integrable {k : ℕ → ℝ → ℝ} (hG : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ G)
    (hm : ∀ i, AEMeasurable (k i) (volume.restrict (Icc a b)))
    (hn : ∀ t ∈ G, ∀ i, 0 ≤ k i t) (hb : ∀ t ∈ G, ∀ i, k i t ≤ H) :
    IntegrableOn (peak k) (Icc a b) := by
  have hint : IntegrableOn (fun _ => H) (Icc a b) := integrableOn_const
  refine Integrable.mono' hint (AEMeasurable.iSup hm).aestronglyMeasurable ?_
  filter_upwards [hG] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (peak_nonneg (N := 0) (hn t ht) (fun i _ => hb t ht i))]
  exact ciSup_le (hb t ht)

section Cutoff

/-- Weight at a general positive radius `L` in parent coordinates. -/
def weight (r ξ b₁ L : ℝ) : ℝ := L * max 1 ((r*L / r^ξ) ^ b₁)

/-- The power paying for both truncation errors. -/
def gain (β q ξ b₁ : ℝ) : ℝ := q*β - 2 + q*ξ*b₁

variable {r ξ b₁ L q β : ℝ}

lemma gain_pos (hβ : 2/3 ≤ β) (hq : 3 ≤ q) (hξ : 0 < ξ) (hb₁ : 0 < b₁) :
    0 < gain β q ξ b₁ := by
  have hβ' : 0 < β := by linarith
  have hq' : 0 < q := by linarith
  have h : 2 ≤ q*β := by linarith [mul_le_mul_of_nonneg_right hq hβ'.le]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h) (by positivity)

lemma weight_ge (r ξ b₁ : ℝ) (hL : 0 ≤ L) : L ≤ weight r ξ b₁ L :=
  le_mul_of_one_le_right hL (le_max_left _ _)

lemma weight_pos (r ξ b₁ : ℝ) (hL : 0 < L) : 0 < weight r ξ b₁ L :=
  hL.trans_le (weight_ge _ _ _ hL.le)

/-- Uniform amplitude bound before using decay in `r`. -/
lemma area_le_weight (r ξ b₁ : ℝ) (hL : 1 ≤ L) (hq : 2 ≤ q) :
    L^2 ≤ weight r ξ b₁ L ^ q := by
  have hL₀ : 0 ≤ L := by linarith
  calc
    _ = L ^ (2:ℝ) := (Real.rpow_two L).symm
    _ ≤ L ^ q := Real.rpow_le_rpow_of_exponent_le hL hq
    _ ≤ _ := Real.rpow_le_rpow hL₀ (weight_ge _ _ _ hL₀) (by linarith)

/-- Large normalized radii require no iteration. The amplitude and fixed
physical box estimates have the same gain at and beyond `1/r`. -/
lemma exterior_scale (β ξ : ℝ) (hr : 0 < r) (hL : 0 < L)
    (hscale : 1 ≤ r * L) (hb₁ : 0 ≤ b₁) (hq : 2 ≤ q) :
    r^(-(1-β)*q) * L^2 / weight r ξ b₁ L ^ q ≤ r ^ gain β q ξ b₁ ∧
    r^(-2-(1-β)*q) / weight r ξ b₁ L ^ q ≤ r ^ gain β q ξ b₁ := by
  have hW := weight_pos r ξ b₁ hL
  have hrξ := Real.rpow_pos_of_pos hr ξ
  have hB : 1 ≤ max 1 ((r*L / r^ξ) ^ b₁) * r^(ξ*b₁) := by
    calc
      _ ≤ (r*L)^b₁ := Real.one_le_rpow hscale hb₁
      _ = (r*L / r^ξ) ^ b₁ * r^(ξ*b₁) := by
        rw [Real.rpow_mul hr.le, ← Real.mul_rpow (by positivity) hrξ.le,
          div_mul_cancel₀ _ hrξ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hLW : L ≤ weight r ξ b₁ L * r^(ξ*b₁) := by
    simpa only [weight, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hB hL.le
  have hLWq := Real.rpow_le_rpow hL.le hLW (show 0 ≤ q by linarith)
  rw [Real.mul_rpow hW.le (by positivity), ← Real.rpow_mul hr.le] at hLWq
  have harea : L^2 ≤ L^q * r^(q-2) := by
    calc
      _ ≤ L^2 * (r*L)^(q-2) :=
        le_mul_of_one_le_right (sq_nonneg L) (Real.one_le_rpow hscale (by linarith))
      _ = L^q * r^(q-2) := by
        rw [Real.mul_rpow hr.le hL.le, ← Real.rpow_two, mul_left_comm, ← Real.rpow_add hL,
          show (2:ℝ)+(q-2) = q by ring, mul_comm]
  have hmain : r^(-(1-β)*q) * L^2 ≤ r ^ gain β q ξ b₁ * weight r ξ b₁ L ^ q := by
    calc
      _ ≤ r^(-(1-β)*q) * ((weight r ξ b₁ L ^ q * r^(ξ*b₁*q)) * r^(q-2)) :=
        mul_le_mul_of_nonneg_left
          (harea.trans (mul_le_mul_of_nonneg_right hLWq (by positivity))) (by positivity)
      _ = r ^ gain β q ξ b₁ * weight r ξ b₁ L ^ q := by
        rw [show gain β q ξ b₁ = -(1-β)*q + (ξ*b₁*q + (q-2)) by unfold gain; ring,
          Real.rpow_add hr, Real.rpow_add hr (ξ*b₁*q)]
        ring
  have hgeom : r^(-2-(1-β)*q) ≤ r^(-(1-β)*q) * L^2 := by
    have hi : r⁻¹ ≤ L := by
      rw [← one_div, div_le_iff₀ hr, mul_comm]
      exact hscale
    rw [show -2-(1-β)*q = -(1-β)*q + (-2) by ring,
      Real.rpow_add hr, Real.rpow_neg_eq_inv_rpow r 2, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2) (by positivity)
  have hden : 0 < weight r ξ b₁ L ^ q := by positivity
  exact ⟨(div_le_iff₀ hden).2 hmain,(div_le_iff₀ hden).2 (hgeom.trans hmain)⟩

/-- The first dyadic radius whose physical size reaches one. Its two
successors fit the same fixed physical ball of radius eight. -/
lemma cutoff_index (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ N : ℕ, (∀ i < N, r * (2:ℝ)^i < 1) ∧
      (∀ i ≥ N, 1 ≤ r * (2:ℝ)^i) ∧ (∀ i ≤ N+2, r * (2:ℝ)^i ≤ 8) := by
  have hex : ∃ n : ℕ, 1 ≤ r * (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / r) (show (1:ℝ) < 2 by norm_num)
    exact ⟨n,by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hn |>.le⟩
  let N := Nat.find hex
  have hN : 1 ≤ r * (2:ℝ)^N := Nat.find_spec hex
  have hprev : ∀ i < N, r * (2:ℝ)^i < 1 := fun i hi =>
    lt_of_not_ge (Nat.find_min hex hi)
  have hsmall : r * (2:ℝ)^N ≤ 2 := by
    by_cases h : N = 0
    · rw [h,pow_zero,mul_one]
      linarith
    have hm := hprev (N-1) (by omega)
    have hpow : (2:ℝ)^N = 2^(N-1)*2 :=
      calc
        _ = (2:ℝ)^(N-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ N by omega)]
        _ = _ := pow_succ ..
    rw [hpow, ← mul_assoc]
    linarith
  refine ⟨N,hprev,fun i hi => hN.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hi) hr.le),?_⟩
  intro i hi
  calc
    _ ≤ r * (2:ℝ)^(N+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hr.le
    _ = r * (2:ℝ)^N * 4 := by rw [pow_add]; ring
    _ ≤ 8 := by linarith

end Cutoff

end Propagation
end PartialSQG
