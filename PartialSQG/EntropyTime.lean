/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Monotone.Extension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Time increments of a minimum of entropies

A common full-measure set of good times contains the two prescribed endpoints.
A single integrable upper bound for all the constant-shift fluxes supplies a
monotone correction. Finite nets of shifts give a simultaneous lower bound
on its derivative. The integral of that derivative is at most its increment,
so even a singular part of the correction has the required sign.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
noncomputable section
namespace PartialSQG

/-- The first argument of the entropy I and the flux G is a constant shift.
The measurable choice b minimizes I on the good times. -/
structure EntropyTime (I G : ℝ → ℝ → ℝ) (b L : ℝ → ℝ)
    (B a c : ℝ) (S : Set ℝ) : Prop where
  nonneg : 0 ≤ B
  left : a ∈ S
  right : c ∈ S
  inside : S ⊆ Icc a c
  full : ∀ᵐ t : ℝ, t ∈ Icc a c → t ∈ S
  selector : Measurable b
  range : ∀ t ∈ S, b t ∈ Icc (-B) B
  min : ∀ t ∈ S, ∀ q ∈ Icc (-B) B, I (b t) t ≤ I q t
  measurable : Measurable (Function.uncurry G)
  flux : ∀ q ∈ Icc (-B) B, IntervalIntegrable (G q) volume a c
  bound : IntervalIntegrable L volume a c
  lip : ∀ᵐ t : ℝ, t ∈ Icc a c → 0 ≤ L t ∧
    ∀ q ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |G q t - G p t| ≤ |q-p| * L t
  fixed : ∀ q ∈ Icc (-B) B, ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
    I q y - I q x ≤ ∫ t in x..y, G q t

namespace EntropyTime

variable {I G : ℝ → ℝ → ℝ} {b L : ℝ → ℝ} {B a c : ℝ} {S : Set ℝ}
  (h : EntropyTime I G b L B a c S)

private def cap (G : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (B t : ℝ) : ℝ := G 0 t + B * L t

private def dir (I G : ℝ → ℝ → ℝ) (b L : ℝ → ℝ) (B a t : ℝ) : ℝ :=
  (∫ r in a..t, cap G L B r) - I (b t) t

include h

private theorem ord : a ≤ c := (h.inside h.left).2

private theorem zero : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr h.nonneg, h.nonneg⟩

private theorem zone {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    uIcc x y ⊆ uIcc a c := by
  rw [uIcc_of_le h.ord]
  exact uIcc_subset_Icc (h.inside hx) (h.inside hy)

private theorem intCap : IntervalIntegrable (cap G L B) volume a c :=
  (h.flux 0 h.zero).add (h.bound.const_mul B)

theorem flux_diagonal : IntervalIntegrable (fun t => G (b t) t) volume a c := by
  have hm : Measurable (fun t => G (b t) t) :=
    h.measurable.comp (h.selector.prodMk measurable_id)
  apply ((h.flux 0 h.zero).abs.add (h.bound.const_mul B)).mono_fun' hm.aestronglyMeasurable
  rw [EventuallyLE, uIoc_of_le h.ord, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h.full,h.lip] with t ht hl ht'
  have hi := Ioc_subset_Icc_self ht'
  have hr := h.range t (ht hi)
  have hp := (hl hi).2 _ hr _ h.zero
  rw [sub_zero] at hp
  have hv := hp.trans (mul_le_mul_of_nonneg_right (abs_le.mpr hr) (hl hi).1)
  change ‖G (b t) t‖ ≤ |G 0 t| + B * L t
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2, le_abs_self (G 0 t), neg_le_abs (G 0 t)]

private theorem nondecreasing : MonotoneOn (dir I G b L B a) S := by
  intro x hx y hy hxy
  have hq := h.range x hx
  have hm : (∫ t in x..y, G (b x) t) ≤ ∫ t in x..y, cap G L B t := by
    apply intervalIntegral.integral_mono_ae_restrict hxy
      ((h.flux _ hq).mono_set (h.zone hx hy)) (h.intCap.mono_set (h.zone hx hy))
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.lip] with t hl ht
    have hl' := hl (Icc_subset_Icc (h.inside hx).1 (h.inside hy).2 ht)
    have hp := hl'.2 _ hq _ h.zero
    rw [sub_zero] at hp
    unfold cap
    linarith [le_abs_self (G (b x) t - G 0 t), hp.trans (mul_le_mul_of_nonneg_right (abs_le.mpr hq) hl'.1)]
  rw [← intervalIntegral.integral_interval_sub_left
    (h.intCap.mono_set (h.zone h.left hy)) (h.intCap.mono_set (h.zone h.left hx))] at hm
  unfold dir
  linarith [h.fixed _ hq x hx y hy hxy, h.min y hy _ hq]

private theorem extend : ∃ d : ℝ → ℝ, Monotone d ∧ EqOn (dir I G b L B a) d S :=
  h.nondecreasing.exists_monotone_extension
    ⟨dir I G b L B a a, by rintro _ ⟨t, ht, rfl⟩; exact h.nondecreasing h.left ht (h.inside ht).1⟩
    ⟨dir I G b L B a c, by rintro _ ⟨t, ht, rfl⟩; exact h.nondecreasing ht h.right (h.inside ht).2⟩

/-- The minimum is integrable even without a separate measurability hypothesis on I. -/
theorem minimum_integrable : IntervalIntegrable (fun t => I (b t) t) volume a c := by
  obtain ⟨d, hd, he⟩ := h.extend
  have hc := intervalIntegral.continuousOn_primitive_interval' h.intCap left_mem_uIcc
  apply (hc.intervalIntegrable.sub hd.intervalIntegrable).congr_ae
  rw [EventuallyEq, uIoc_of_le h.ord, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h.full] with t ht ht'
  have eq := he (ht (Ioc_subset_Icc_self ht'))
  change (∫ r in a..t, cap G L B r) - d t = I (b t) t
  rw [← eq, dir]
  simp

private theorem good_right {x : ℝ} (hx : x ∈ Ioo a c) :
    ∃ᶠ y in 𝓝[>] x, x < y ∧ y ∈ S := by
  intro hn
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hpos : 0 < volume (Ioo x (Min.min u c)) :=
    (Measure.measure_Ioo_pos _).mpr (lt_min hu hx.2)
  obtain ⟨y,hy,hgood⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually h.full).exists
  have hy' := lt_min_iff.mp hy.2
  exact hu' ⟨hy.1,hy'.1⟩ ⟨hy.1,hgood ⟨(hx.1.trans hy.1).le,hy'.2.le⟩⟩

private theorem probe {q x y : ℝ} (hq : q ∈ Icc (-B) B)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) :
    I (b y) y - I (b x) x ≤ (∫ t in x..y, G q t) + |b x - q| * ∫ t in x..y, L t := by
  have hr := h.range x hx
  refine le_trans (sub_le_sub (h.min y hy (b x) hr) (le_refl (I (b x) x))) ?_
  refine le_trans (h.fixed _ hr x hx y hy hxy) ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((h.flux _ hq).mono_set (h.zone hx hy))
    ((h.bound.mono_set (h.zone hx hy)).const_mul _)]
  apply intervalIntegral.integral_mono_ae_restrict hxy
    ((h.flux _ hr).mono_set (h.zone hx hy))
    (((h.flux _ hq).mono_set (h.zone hx hy)).add
      ((h.bound.mono_set (h.zone hx hy)).const_mul _))
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h.lip] with t hl ht
  have ht' := Icc_subset_Icc (h.inside hx).1 (h.inside hy).2 ht
  have hp := (hl ht').2 (b x) hr q hq
  change G (b x) t ≤ G q t + |b x-q| * L t
  linarith [le_abs_self (G (b x) t - G q t)]

private theorem compare {d : ℝ → ℝ} (he : EqOn (dir I G b L B a) d S)
    {x q : ℝ} (hx : x ∈ S) (hx' : x ∈ Ioo a c) (hq : q ∈ Icc (-B) B)
    (hd : DifferentiableAt ℝ d x)
    (hm : HasDerivAt (fun y => ∫ t in a..y, cap G L B t) (cap G L B x) x)
    (hl : HasDerivAt (fun y => ∫ t in a..y, L t) (L x) x)
    (hg : HasDerivAt (fun y => ∫ t in a..y, G q t) (G q x) x) :
    cap G L B x - G q x - |b x-q| * L x ≤ deriv d x := by
  have hp := (hm.sub hg).sub (hl.const_mul |b x-q|)
  refine le_of_tendsto_of_tendsto_of_frequently
    (hasDerivAt_iff_tendsto_slope_left_right.mp hp).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2 ?_
  apply (h.good_right hx').mono
  rintro y ⟨hxy,hy⟩
  rw [slope_def_field, slope_def_field]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hxy).le
  have hq' := h.probe hq hx hy hxy.le
  rw [← intervalIntegral.integral_interval_sub_left
    ((h.flux _ hq).mono_set (h.zone h.left hy)) ((h.flux _ hq).mono_set (h.zone h.left hx)),
    ← intervalIntegral.integral_interval_sub_left
      (h.bound.mono_set (h.zone h.left hy)) (h.bound.mono_set (h.zone h.left hx))] at hq'
  rw [← he hy, ← he hx]
  simp only [dir,Pi.sub_apply]
  linarith

omit h in
theorem nets (B : ℝ) :
    ∃ Z : Set ℝ, Z.Countable ∧ Z ⊆ Icc (-B) B ∧
      ∀ q ∈ Icc (-B) B, ∀ ε : ℝ, 0 < ε → ∃ p ∈ Z, |q - p| < ε := by
  have cover (n : ℕ) := finite_cover_balls_of_compact
    (isCompact_Icc (a := -B) (b := B)) (e := 1 / ((n:ℝ)+1)) (by positivity)
  choose F Fs Ff Fc using cover
  refine ⟨⋃ n, F n, countable_iUnion (fun n => (Ff n).countable), iUnion_subset Fs, ?_⟩
  intro q hq ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨p,hp⟩ := mem_iUnion.mp (Fc n hq)
  obtain ⟨hpn,hp⟩ := mem_iUnion.mp hp
  rw [Metric.mem_ball, Real.dist_eq] at hp
  exact ⟨p, mem_iUnion.mpr ⟨n,hpn⟩, hp.trans hn⟩

private theorem ae_comparison {d : ℝ → ℝ} (hd : Monotone d)
    (he : EqOn (dir I G b L B a) d S) :
    (fun t => cap G L B t - G (b t) t) ≤ᵐ[volume.restrict (Icc a c)] deriv d := by
  obtain ⟨Z,hZ,hsub,hclose⟩ := nets B
  have hs : ∀ᵐ x : ℝ, ∀ q ∈ Z, x ∈ uIcc a c →
      HasDerivAt (fun y => ∫ t in a..y, G q t) (G q x) x := by
    rw [ae_ball_iff hZ]
    intro q hq
    filter_upwards [(h.flux q (hsub hq)).ae_hasDerivAt_integral]
      with x hx hx' using hx hx' a left_mem_uIcc
  rw [EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hd.ae_differentiableAt, h.intCap.ae_hasDerivAt_integral,
    h.bound.ae_hasDerivAt_integral, hs, h.full, h.lip] with x hx hm hl hg hf hp hi
  have hi' := Ioo_subset_Icc_self hi
  have hx' := hf hi'
  have hu : x ∈ uIcc a c := by
    rw [uIcc_of_le h.ord]
    exact hi'
  change cap G L B x - G (b x) x ≤ deriv d x
  apply le_of_forall_pos_le_add
  intro ε hε
  have hL := (hp hi').1
  have hp' : 0 < 2 * L x + 1 := by positivity
  obtain ⟨q,hq,hnear⟩ := hclose _ (h.range x hx') _ (div_pos hε hp')
  have h₁ := h.compare he hx' hi (hsub hq) hx (hm hu a left_mem_uIcc)
    (hl hu a left_mem_uIcc) (hg q hq hu)
  have h₂ := (hp hi').2 _ (h.range x hx') _ (hsub hq)
  linarith [(lt_div_iff₀ hp').mp hnear, (abs_le.mp h₂).1, abs_nonneg (b x-q)]

/-- Constant shifts suffice for the integral entropy inequality of the minimum.
Both given endpoint values are retained. No time derivative of the shift occurs. -/
theorem increment :
    I (b c) c - I (b a) a ≤ ∫ t in a..c, G (b t) t := by
  obtain ⟨d, hd, he⟩ := h.extend
  have hm := hd.monotoneOn (uIcc a c)
  have hc := hm.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hd h.ord))] at hc
  have hi := intervalIntegral.integral_mono_ae_restrict h.ord
    (h.intCap.sub h.flux_diagonal) hm.intervalIntegrable_deriv (h.ae_comparison hd he)
  have hi' := hi.trans hc.2
  rw [intervalIntegral.integral_sub h.intCap h.flux_diagonal,
    ← he h.right, ← he h.left] at hi'
  simp only [dir, intervalIntegral.integral_same] at hi'
  linarith

/-- A finite family of shifts controls the time oscillation of the minimum. -/
theorem oscillation_net {K : ℝ} (hK : 0 ≤ K)
    (hI : ∀ t ∈ S, ∀ p ∈ Icc (-B) B, ∀ q ∈ Icc (-B) B,
      |I p t - I q t| ≤ |p-q| * K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ, (∀ q ∈ F, q ∈ Icc (-B) B) ∧
      ∀ x ∈ S, ∀ y ∈ S, |I (b x) x - I (b y) y| ≤
        ε + ∑ q ∈ F, |I q x - I q y| := by
  classical
  have hp : 0 < K + 1 := by positivity
  obtain ⟨T,hT,hfin,hcov⟩ := finite_cover_balls_of_compact
    (isCompact_Icc (a := -B) (b := B)) (div_pos hε hp)
  refine ⟨hfin.toFinset, fun q hq => hT (hfin.mem_toFinset.mp hq), ?_⟩
  have aux (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      I (b x) x - I (b y) y ≤ ε + ∑ q ∈ hfin.toFinset, |I q x - I q y| := by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcov (h.range y hy))
    obtain ⟨hqT,hq⟩ := mem_iUnion.mp hq
    rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hp] at hq
    have hd := (abs_le.mp (hI y hy _ (h.range y hy) q (hT hqT))).1
    have hs := Finset.single_le_sum (s := hfin.toFinset)
      (f := fun q => |I q x - I q y|) (fun _ _ => abs_nonneg _)
      (hfin.mem_toFinset.mpr hqT)
    linarith [h.min x hx q (hT hqT), le_abs_self (I q x - I q y), abs_nonneg (b y-q)]
  intro x hx y hy
  rw [abs_sub_le_iff]
  refine ⟨aux x hx y hy, ?_⟩
  apply (aux y hy x hx).trans
  apply add_le_add le_rfl
  exact le_of_eq (Finset.sum_congr rfl fun q _ => abs_sub_comm (I q y) (I q x))

/-- Common Lebesgue values pass to the minimum on any family of measurable
neighborhoods of finite positive measure in the given time window. -/
theorem minimum_lebesgue {K : ℝ} (hK : 0 ≤ K)
    (hI : ∀ t ∈ S, ∀ p ∈ Icc (-B) B, ∀ q ∈ Icc (-B) B,
      |I p t - I q t| ≤ |p-q| * K)
    (hi : ∀ q ∈ Icc (-B) B, IntervalIntegrable (I q) volume a c)
    {x : ℝ} (hx : x ∈ S) {ι : Type*} {l : Filter ι} {T : ι → Set ℝ}
    (hT : ∀ᶠ i in l, MeasurableSet (T i) ∧ T i ⊆ Icc a c ∧
      volume (T i) ≠ 0 ∧ volume (T i) ≠ ⊤)
    (hl : ∀ q ∈ Icc (-B) B, Tendsto (fun i => ⨍ t in T i, |I q t - I q x|) l (𝓝 0)) :
    Tendsto (fun i => ⨍ t in T i, |I (b t) t - I (b x) x|) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F,hF,hnet⟩ := h.oscillation_net hK hI (half_pos hε)
  have hsum : Tendsto (fun i => ∑ q ∈ F, ⨍ t in T i, |I q t - I q x|) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum F (fun q hq => hl q (hF q hq)))
  filter_upwards [hT, hsum.eventually (gt_mem_nhds (half_pos hε))] with i hs hsmall
  obtain ⟨hm,hsub,hne,hfin⟩ := hs
  have hi' (f : ℝ → ℝ) (hf : IntervalIntegrable f volume a c) :
      Integrable (fun t => |f t - f x|) (volume.restrict (T i)) := by
    have hh := ((intervalIntegrable_iff_integrableOn_Icc_of_le h.ord).mp hf).mono_set hsub
    exact (hh.integrable.sub (integrableOn_const (C := f x) hfin).integrable).abs
  let g (q t : ℝ) := |I q t - I q x|
  have hg : ∀ q ∈ F, Integrable (g q) (volume.restrict (T i)) :=
    fun q hq => hi' _ (hi q (hF q hq))
  have hc : Integrable (fun _ : ℝ => ε / 2) (volume.restrict (T i)) :=
    integrableOn_const hfin
  have hu : (⨍ t in T i, |I (b t) t - I (b x) x|) ≤
      ⨍ t in T i, ε/2 + ∑ q ∈ F, g q t := by
    rw [average_eq,average_eq,smul_eq_mul,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (hi' _ h.minimum_integrable) (hc.add (integrable_finsetSum F hg))
    rw [EventuallyLE,ae_restrict_iff' hm]
    filter_upwards [h.full] with t ht ht' using hnet t (ht (hsub ht')) x hx
  rw [average_fun_add hc (integrable_finsetSum F hg), setAverage_const hne hfin,
    average_fun_finsetSum hg] at hu
  have hn : 0 ≤ ⨍ t in T i, |I (b t) t - I (b x) x| := average_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  apply hu.trans_lt
  exact add_lt_of_lt_sub_left (by rw [sub_half]; exact hsmall)

end EntropyTime

namespace EntropyTime

/-! ## From a distributional inequality to two specified good endpoints -/

open scoped ContDiff

private def ramp (s h t : ℝ) := Real.smoothTransition ((t-s)/h)

private theorem ramp_smooth (s h : ℝ) : ContDiff ℝ ∞ (ramp s h) := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const h)

private theorem ramp_zero {s h t : ℝ} (hh : 0 < h) (ht : t ≤ s) : ramp s h t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hh.le)

private theorem ramp_one {s h t : ℝ} (hh : 0 < h) (ht : s+h ≤ t) : ramp s h t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hh).mpr (by linarith))

private theorem ramp_deriv_support {s h t : ℝ} (hh : 0 < h)
    (ht : t ∉ Icc s (s+h)) : deriv (ramp s h) t = 0 := by
  rcases lt_or_ge t s with hl|hl
  · have e : ramp s h =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
      (gt_mem_nhds hl).mono fun _ hu => ramp_zero hh hu.le
    rw [e.deriv_eq,deriv_const]
  · have hr : s+h < t := lt_of_not_ge fun hu => ht ⟨hl,hu⟩
    have e : ramp s h =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
      (lt_mem_nhds hr).mono fun _ hu => ramp_one hh hu.le
    rw [e.deriv_eq,deriv_const]

private theorem ramp_cost :
    ∃ C : ℝ, ∀ s h t : ℝ, 0 < h → t ∈ Icc s (s+h) → |deriv (ramp s h) t| ≤ C/h := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    hs.continuous_deriv_one.continuousOn
  refine ⟨C,?_⟩
  intro s h t hh ht
  have hp := hs.differentiable (by simp) ((t-s)/h)
  have e := hp.hasDerivAt.scomp t (((hasDerivAt_id' t).sub_const s).div_const h)
  have hd : deriv (ramp s h) t = deriv Real.smoothTransition ((t-s)/h) / h := by
    unfold ramp
    simpa [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using e.deriv
  rw [hd,abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right (hC _ ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,
    (div_le_one hh).mpr (by linarith [ht.2])⟩) hh.le

private theorem ramp_estimate {C : ℝ}
    (hC : ∀ s h t : ℝ, 0 < h → t ∈ Icc s (s+h) → |deriv (ramp s h) t| ≤ C/h)
    {x y s h : ℝ} (hh : 0 < h) (hx : x ≤ s) (hy : s+h ≤ y)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume x y) (v : ℝ) :
    |(∫ t in x..y, f t * deriv (ramp s h) t) - v| ≤
      C * ⨍ t in Icc s (s+h), |f t-v| := by
  have hxy : x ≤ y := by linarith
  have hd := (ramp_smooth s h).continuous_deriv (by simp)
  have hi : IntervalIntegrable (deriv (ramp s h)) volume x y := hd.intervalIntegrable _ _
  have e : (∫ t in x..y, deriv (ramp s h) t) = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (ramp_smooth s h).differentiable (by simp) t) hi,
      ramp_zero hh hx, ramp_one hh hy, sub_zero]
  have eq : (∫ t in x..y, f t * deriv (ramp s h) t) - v =
      ∫ t in x..y, (f t-v) * deriv (ramp s h) t := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hf.mul_continuousOn hd.continuousOn)
      (hi.const_mul v), intervalIntegral.integral_const_mul, e, mul_one]
  rw [eq,intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc]
  have sub := Icc_subset_Icc hx hy
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc sub
    (fun t ht => mul_eq_zero_of_right _ (ramp_deriv_support hh ht.2))]
  have hf' : IntegrableOn (fun t => |f t-v|) (Icc s (s+h)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mp
      ((hf.sub intervalIntegrable_const).abs)).mono_set sub
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hf'.integrable.const_mul (C/h)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s h t hh ht) (abs_nonneg _)
  · rw [integral_const_mul,average_eq,measureReal_def,Measure.restrict_apply_univ,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),add_sub_cancel_left,smul_eq_mul]
    exact le_of_eq (by ring)

private theorem ramp_limit {x y : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume x y) (s : ℝ → ℝ)
    (hw : ∀ᶠ h in 𝓝[>] (0:ℝ), x ≤ s h ∧ s h + h ≤ y) {v : ℝ}
    (hp : Tendsto (fun h => ⨍ t in Icc (s h) (s h+h), |f t-v|) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => ∫ t in x..y, f t * deriv (ramp (s h) h) t) (𝓝[>] (0:ℝ)) (𝓝 v) := by
  obtain ⟨C,hC⟩ := ramp_cost
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun h => C * ⨍ t in Icc (s h) (s h+h), |f t-v|) (𝓝[>] (0:ℝ)) (𝓝 0)
      by simpa using hp.const_mul C)
  filter_upwards [hw,self_mem_nhdsWithin] with h hs hh
  rw [Real.dist_eq]
  exact ramp_estimate hC hh hs.1 hs.2 hf v

private def cutoff (x y h t : ℝ) := ramp x h t - ramp (y-h) h t

private theorem cutoff_smooth (x y h : ℝ) : ContDiff ℝ ∞ (cutoff x y h) :=
  (ramp_smooth x h).sub (ramp_smooth (y-h) h)

private theorem cutoff_support {x y h : ℝ} (hh : 0 < h) (hs : x+h ≤ y) :
    tsupport (cutoff x y h) ⊆ Icc x y := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  change ramp x h t - ramp (y-h) h t ≠ 0 at ht
  refine ⟨le_of_not_gt fun hl => ht ?_,le_of_not_gt fun hr => ht ?_⟩
  · rw [ramp_zero hh hl.le,ramp_zero hh (by linarith),sub_self]
  · rw [ramp_one hh (by linarith),ramp_one hh (by linarith),sub_self]

private theorem cutoff_nonneg {x y h : ℝ} (hh : 0 < h) (hs : x+h ≤ y) (t : ℝ) :
    0 ≤ cutoff x y h t := by
  apply sub_nonneg.mpr
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) hh.le

private theorem cutoff_limit {x y : ℝ} (hxy : x < y) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume x y) :
    Tendsto (fun h => ∫ t in x..y, g t * cutoff x y h t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t in x..y, g t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => |g t|) ?_ ?_ hg.abs ?_
  · exact Eventually.of_forall fun h =>
      (hg.mul_continuousOn (cutoff_smooth x y h).continuous.continuousOn).def'.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hxy))] with h hh hsmall
    change h < y-x at hsmall
    refine Eventually.of_forall fun t _ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_nonneg hh (by linarith) t)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((sub_le_self _
      (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _))
  · rw [uIoc_of_le hxy.le]
    have hy : ∀ᵐ t : ℝ, t ≠ y := by simp [ae_iff, measure_singleton]
    filter_upwards [hy] with t hne ht
    apply tendsto_const_nhds.congr'
    have h₁ := sub_pos.mpr ht.1
    have h₂ := sub_pos.mpr (lt_of_le_of_ne ht.2 hne)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_min h₁ h₂))]
      with h hh hd
    obtain ⟨ha,hb⟩ := lt_min_iff.mp (show h < Min.min (t-x) (y-t) from hd)
    rw [cutoff,ramp_one hh (by linarith),ramp_zero hh (by linarith),sub_zero,mul_one]

/-- Testing against smooth temporal cutoffs recovers the increment at a right
Lebesgue value at x and a left Lebesgue value at y. -/
theorem weak_increment {x y : ℝ} (hxy : x < y) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume x y) (hg : IntervalIntegrable g volume x y)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Icc x y → (∀ t, 0 ≤ φ t) →
      0 ≤ (∫ t in x..y, f t * deriv φ t) + ∫ t in x..y, g t * φ t)
    (hx : Tendsto (fun h => ⨍ t in Icc x (x+h), |f t-f x|) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hy : Tendsto (fun h => ⨍ t in Icc (y-h) y, |f t-f y|) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    f y - f x ≤ ∫ t in x..y, g t := by
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), x+h ≤ y := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hxy))] with h hh
    exact le_of_lt (by linarith [show h < y-x from hh])
  have h₁ := ramp_limit hf (fun _ => x)
    (hsmall.mono fun _ hh => ⟨le_rfl,hh⟩) hx
  have h₂ := ramp_limit hf (fun h => y-h)
    (hsmall.mono fun _ hh => ⟨by linarith,by linarith⟩) (v := f y) (by simpa using hy)
  have hpos : 0 ≤ f x - f y + ∫ t in x..y, g t := by
    apply ge_of_tendsto ((h₁.sub h₂).add (cutoff_limit hxy hg))
    filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hs
    have ih (s : ℝ) := hf.mul_continuousOn
      ((ramp_smooth s h).continuous_deriv (by simp)).continuousOn
    have e : deriv (cutoff x y h) = fun t => deriv (ramp x h) t - deriv (ramp (y-h) h) t := by
      funext t
      exact (((ramp_smooth x h).differentiable (by simp) t).hasDerivAt.sub
        ((ramp_smooth (y-h) h).differentiable (by simp) t).hasDerivAt).deriv
    have ht := hw _ (cutoff_smooth x y h) (cutoff_support hh hs) (cutoff_nonneg hh hs)
    simp only [e,mul_sub,intervalIntegral.integral_sub (ih x) (ih (y-h))] at ht
    exact ht
  linarith


/-- It suffices to verify fixed-shift increments on the countable union
of the finite nets. The common time set may therefore be chosen before
taking the instantaneous minimum. -/
theorem fixed_of_dense {I G : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {B K x y : ℝ} (hxy : x ≤ y) (hK : 0 ≤ K)
    {Z : Set ℝ} (hZ : Z ⊆ Icc (-B) B)
    (hd : ∀ q ∈ Icc (-B) B, ∀ ε : ℝ, 0 < ε → ∃ p ∈ Z, |q-p| < ε)
    (hx : ∀ p ∈ Icc (-B) B, ∀ q ∈ Icc (-B) B, |I p x - I q x| ≤ |p-q| * K)
    (hy : ∀ p ∈ Icc (-B) B, ∀ q ∈ Icc (-B) B, |I p y - I q y| ≤ |p-q| * K)
    (hg : ∀ q ∈ Icc (-B) B, IntervalIntegrable (G q) volume x y)
    (hl : IntervalIntegrable L volume x y)
    (hlip : ∀ᵐ t : ℝ, t ∈ Icc x y →
      ∀ q ∈ Icc (-B) B, ∀ p ∈ Icc (-B) B, |G q t - G p t| ≤ |q-p| * L t)
    (he : ∀ q ∈ Z, I q y - I q x ≤ ∫ t in x..y, G q t) :
    ∀ q ∈ Icc (-B) B, I q y - I q x ≤ ∫ t in x..y, G q t := by
  intro q hq
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < 2 * K + |∫ t in x..y, L t| + 1 := by positivity
  obtain ⟨p,hpZ,hnear⟩ := hd q hq _ (div_pos hε hp)
  have hpB := hZ hpZ
  have hmax : (∫ t in x..y, G p t) ≤ (∫ t in x..y, G q t) +
      |q-p| * ∫ t in x..y, L t := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (hg q hq) (hl.const_mul _)]
    apply intervalIntegral.integral_mono_ae_restrict hxy (hg p hpB)
      ((hg q hq).add (hl.const_mul _))
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hlip] with t ht ht'
    change G p t ≤ G q t + |q-p| * L t
    linarith [(abs_le.mp (ht ht' _ hq _ hpB)).1]
  linarith [(lt_div_iff₀ hp).mp hnear, (abs_le.mp (hx q hq p hpB)).1,
    (abs_le.mp (hy q hq p hpB)).2, he p hpZ, abs_nonneg (q-p),
    mul_le_mul_of_nonneg_left (le_abs_self (∫ t in x..y, L t)) (abs_nonneg (q-p))]

end EntropyTime
end PartialSQG
