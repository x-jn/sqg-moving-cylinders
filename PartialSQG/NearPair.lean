/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.RieszNear
public import PartialSQG.KernelAngle
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the local velocity against an affine function of the scalar

Completing the odd pairing leaves a difference of translates. Its integral
vanishes at fixed displacement, avoiding a split into singular summands.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

def NearKernel (K : X → X) : Prop :=
  Measurable K ∧ (∀ h, K (-h) = -K h) ∧ (∀ h, 1 ≤ len h → K h = 0) ∧
    ∀ h, ‖K h‖ ≤ ‖kernel h‖

theorem nearKernel_nearK : NearKernel nearK := by
  refine ⟨measurable_nearK, nearK_neg, fun h hh => ?_, fun h => ?_⟩
  · simp [nearK, not_lt.mpr hh]
  · unfold nearK
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

theorem nearKernel_smooth : NearKernel (smoothNearK 1) :=
  ⟨measurable_smoothNearK _, smoothNearK_neg _, fun _ hh => smoothNearK_outer zero_lt_one hh,
    norm_smoothNearK_le _⟩

abbrev NearTest := X → (X →L[ℝ] ℝ)

def nearRaw (K : X → X) (f : X → ℝ) (G : NearTest) (a b : ℝ) (z : X × X) : ℝ :=
  (a * f z.1 + b) * G z.1 ((f z.2 - f z.1) • K (z.1-z.2))

/-- The choices (1,0) and (0,1) test transport and the scalar velocity, respectively. -/
def nearSym (K : X → X) (f : X → ℝ) (G : NearTest) (a b : ℝ) (z : X × X) : ℝ :=
  (a * f z.1 * f z.2 + b * (f z.1 + f z.2)) * ((G z.1 - G z.2) (K (z.1-z.2)))

def nearAction (K : X → X) (f : X → ℝ) (G : NearTest) (a b : ℝ) (x : X) : ℝ :=
  (a * f x + b) * G x (∫ y, (f y - f x) • K (x-y))

def nearWeight (a b v : ℝ) : ℝ := |a| / 2 * v^2 + |b| * |v|

theorem nearWeight_nonneg (a b v : ℝ) : 0 ≤ nearWeight a b v := by
  unfold nearWeight
  positivity

theorem nearWeight_dom (a b x y : ℝ) :
    |a * x * y + b * (x + y)| ≤ nearWeight a b x + nearWeight a b y := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  unfold nearWeight
  have hp : |x| * |y| ≤ (x^2 + y^2) / 2 := by
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  linarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg a),
    mul_le_mul_of_nonneg_left (abs_add_le x y) (abs_nonneg b)]


private def nearRadial (s r : ℝ) : X → ℝ :=
  {h : X | len h < r}.indicator (fun h => len h ^ (s-2))

private theorem nearRadial_int {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Integrable (nearRadial s r) := by
  rw [nearRadial, integrable_indicator_iff (measurableSet_lt measurable_len measurable_const)]
  exact integrableOn_len_near hs hr

private theorem nearRadial_bound {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (∫ h, nearRadial s r h) ≤ kernelC s * r ^ s := by
  rw [nearRadial, integral_indicator (measurableSet_lt measurable_len measurable_const)]
  exact integral_len_near_le hs hr

private theorem nearRadial_nonneg (s r : ℝ) (h : X) : 0 ≤ nearRadial s r h := by
  unfold nearRadial
  exact indicator_nonneg (fun x _ => Real.rpow_nonneg (len_nonneg x) _) h

private theorem nearRadial_neg (s r : ℝ) (h : X) :
    nearRadial s r (-h) = nearRadial s r h := by
  simp [nearRadial, indicator]

private theorem nearPair_translate {u k : X → ℝ}
    (hu : Integrable u) (hk : Integrable k) :
    Integrable (fun z : X × X => u z.1 * k (z.2-z.1)) (volume.prod volume) ∧
    (∫ z : X × X, u z.1 * k (z.2-z.1) ∂volume.prod volume) =
      (∫ x, u x) * ∫ h, k h := by
  have hp := measurePreserving_prod_sub (volume : Measure X) (volume : Measure X)
  have hi : Integrable (fun z : X × X => u z.1 * k (z.2-z.1)) (volume.prod volume) :=
    (hp.integrable_comp (hu.mul_prod hk).aestronglyMeasurable).mpr (hu.mul_prod hk)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  rw [integral_mul_const]

private theorem nearPair_on_product {C : Set X} (hC : MeasurableSet C) (hf : volume C ≠ ⊤)
    {k : X → ℝ} (hk : Integrable k) :
    Integrable (fun z : X × X => k (z.2-z.1))
      ((volume.restrict C).prod (volume.restrict C)) := by
  have h1 : IntegrableOn (fun _ : X => (1:ℝ)) C := integrableOn_const hf
  have h := (nearPair_translate (h1.integrable_indicator hC) hk).1
  rw [Measure.prod_restrict]
  refine h.integrableOn.integrable.congr ?_
  filter_upwards [ae_restrict_mem (hC.prod hC)] with z hz
  simp [hz.1]

variable {K : X → X} {θ : Scalar} {G : NearTest} {f : X → ℝ} {t β a b N J L R : ℝ} {c : X}


private theorem integrable_core_box {C : Set X} (hC : MeasurableSet C) (hfin : volume C ≠ ⊤)
    (hb : 0 < β) (hK : NearKernel K) (hf : Measurable (θ t))
    (hd : (∫⁻ x in C, density β θ (t,x)) < ⊤) :
    Integrable (fun z : X × X => (θ t z.2 - θ t z.1) • K (z.1-z.2))
      ((volume.restrict C).prod (volume.restrict C)) := by
  have hi := (squareJump_le_density hf hd).1.add
    (nearPair_on_product hC hfin (nearRadial_int hb zero_lt_one))
  refine hi.mono' (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).smul
    (hK.1.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with z
  change ‖(θ t z.2 - θ t z.1) • K (z.1-z.2)‖ ≤
    squareJump β (θ t) z.1 z.2 + nearRadial β 1 (z.2-z.1)
  by_cases hh : len (z.1-z.2) < 1
  · have h1 : ‖(θ t z.2 - θ t z.1) • K (z.1-z.2)‖ ≤
        ‖(θ t z.2 - θ t z.1) • kernel (z.1-z.2)‖ := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hK.2.2.2 _) (norm_nonneg _)
    refine (h1.trans (norm_smul_kernel_le β _ _)).trans_eq ?_
    simp [squareJump, nearRadial, indicator, len_sub_rev z.2 z.1, hh]
  · rw [hK.2.2.1 _ (not_lt.mp hh), smul_zero, norm_zero]
    exact add_nonneg (squareJump_nonneg _ _ _ _) (nearRadial_nonneg _ _ _)

private theorem nearPair_far {x y : X} (hx : x ∈ ball c R)
    (hy : y ∉ ball c (R+1)) : 1 ≤ len (x-y) := by
  rw [mem_ball] at hx hy
  have hh : 1 ≤ dist x y := by
    linarith only [dist_triangle y x c, dist_comm x y, hx, not_lt.mp hy]
  rw [dist_eq_norm] at hh
  exact hh.trans (norm_le_len _)

private theorem nearRaw_measurable (a b : ℝ) (hK : NearKernel K)
    (hf : Measurable f) (hG : Continuous G) : Measurable (nearRaw K f G a b) := by
  have h : Continuous (fun z : X × X => G z.1 z.2) :=
    (hG.comp continuous_fst).clm_apply continuous_snd
  exact ((hf.comp measurable_fst).const_mul a |>.add_const b).mul
    (h.measurable.comp (measurable_fst.prodMk
      (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).smul
        (hK.1.comp (measurable_fst.sub measurable_snd)))))


private theorem nearRaw_integrable (a b : ℝ) (hb : 0 < β) (hK : NearKernel K)
    (hf : Measurable (θ t)) (hG : Continuous G)
    (hG0 : ∀ x ∉ ball c R, G x = 0) (hGb : ∀ x, ‖G x‖ ≤ J)
    (hN : ∀ᵐ x ∂volume.restrict (ball c (R+1)), |θ t x| ≤ N)
    (hd : (∫⁻ x in ball c (R+1), density β θ (t,x)) < ⊤) :
    Integrable (nearRaw K (θ t) G a b) (volume.prod volume) ∧
    Integrable (nearAction K (θ t) G a b) ∧
    (∫ x, nearAction K (θ t) G a b x) =
      ∫ z, nearRaw K (θ t) G a b z ∂volume.prod volume := by
  let C := ball c (R+1)
  let μ := (volume : Measure X).restrict C
  let F := nearRaw K (θ t) G a b
  let D := fun z : X × X => (θ t z.2 - θ t z.1) • K (z.1-z.2)
  have hC : MeasurableSet C := measurableSet_ball
  have hBC : ball c R ⊆ C := ball_subset_ball (by linarith)
  have h0 (x : X) (hx : x ∈ ball c R) (y : X) (hy : y ∉ C) : D (x,y) = 0 := by
    unfold D
    rw [hK.2.2.1 _ (nearPair_far hx hy), smul_zero]
  have hi : Integrable D (μ.prod μ) :=
    integrable_core_box hC isBounded_ball.measure_lt_top.ne hb hK hf hd
  have hfbox : Integrable F (μ.prod μ) := by
    refine (hi.norm.const_mul ((|a| * N + |b|) * J)).mono'
      (nearRaw_measurable _ _ hK hf hG).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN] with z hz
    change ‖(a * θ t z.1 + b) * G z.1 (D z)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) ?_
    · exact (abs_add_le _ _).trans (add_le_add (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)) le_rfl)
    · exact ((G z.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _))
    · have : 0 ≤ N := (abs_nonneg _).trans hz
      positivity
  have heq : (C ×ˢ C).indicator F = F := by
    funext z
    by_cases hz : z ∈ C ×ˢ C
    · exact indicator_of_mem hz F
    rw [indicator_of_notMem hz]
    change 0 = (a * θ t z.1 + b) * G z.1 (D z)
    by_cases hx : z.1 ∈ ball c R
    · rw [show D z = 0 from h0 _ hx _ (fun hy => hz ⟨hBC hx, hy⟩), map_zero, mul_zero]
    · simp [hG0 _ hx]
  have hfi : Integrable F (volume.prod volume) := by
    rw [← heq, integrable_indicator_iff (hC.prod hC), IntegrableOn, ← Measure.prod_restrict]
    exact hfbox
  have ha : (fun x => ∫ y, F (x,y)) =ᵐ[volume] nearAction K (θ t) G a b := by
    have hdrow := (ae_restrict_iff' hC).mp hi.prod_right_ae
    filter_upwards [hdrow] with x hx
    by_cases hh : x ∈ ball c R
    · have hirow : Integrable (fun y => D (x,y)) := by
        have hdi : IntegrableOn (fun y => D (x,y)) C := hx (hBC hh)
        convert hdi.integrable_indicator hC using 1
        funext y
        by_cases hy : y ∈ C
        · exact (indicator_of_mem hy (fun y => D (x,y))).symm
        · rw [indicator_of_notMem hy]
          exact h0 x hh y hy
      change (∫ y, (a * θ t x + b) * G x (D (x,y))) = _
      rw [integral_const_mul, (G x).integral_comp_comm hirow]
      rfl
    · simp [F, nearAction, nearRaw, hG0 _ hh]
  refine ⟨hfi,hfi.integral_prod_left.congr ha,?_⟩
  rw [integral_prod _ hfi]
  exact integral_congr_ae ha.symm


/-- Sharp annular norm appearing in the scale-sensitive testing estimate. -/
def nearAnnulus (r : ℝ) : X → ℝ :=
  {h : X | r ≤ len h ∧ len h < 1}.indicator (fun h => ‖kernel h‖)

private theorem nearAnnulus_int {r : ℝ} (hr : 0 < r) : Integrable (nearAnnulus r) := by
  rw [nearAnnulus, integrable_indicator_iff (measurableSet_len_annulus _ _)]
  exact (integrableOn_kernel_annulus hr zero_lt_one).norm

theorem nearAnnulus_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ h, nearAnnulus r h) ≤ 8 * Real.log (1/(r/2)) := by
  rw [nearAnnulus, integral_indicator (measurableSet_len_annulus _ _)]
  exact integral_norm_kernel_annulus_le hr hr1

theorem nearAnnulus_one : nearAnnulus 1 = 0 := by
  funext h
  by_cases hl : len h < 1
  · simp [nearAnnulus, indicator, not_le.mpr hl]
  · simp [nearAnnulus, indicator, hl]

private theorem nearAnnulus_nonneg (r : ℝ) (h : X) : 0 ≤ nearAnnulus r h :=
  indicator_nonneg (fun _ _ => norm_nonneg _) h

private theorem nearAnnulus_neg (r : ℝ) (h : X) : nearAnnulus r (-h) = nearAnnulus r h := by
  simp [nearAnnulus, indicator, kernel_neg]

private def nearDuo (u k : X → ℝ) (z : X × X) : ℝ :=
  u z.1 * k (z.2-z.1) + u z.2 * k (z.1-z.2)

private theorem nearDuo_int {u k : X → ℝ} (hu : Integrable u) (hk : Integrable k) :
    Integrable (nearDuo u k) (volume.prod volume) ∧
    (∫ z, nearDuo u k z ∂volume.prod volume) = 2 * ((∫ x, u x) * ∫ h, k h) := by
  obtain ⟨hi,he⟩ := nearPair_translate hu hk
  refine ⟨hi.add hi.swap, ?_⟩
  let F := fun z : X × X => u z.1 * k (z.2-z.1)
  change (∫ z, F z + F z.swap ∂volume.prod volume) = _
  have hF : Integrable F (volume.prod volume) := hi
  have hs : Integrable (fun z => F z.swap) (volume.prod volume) := hF.swap
  rw [integral_add hF hs, integral_prod_swap F, ← two_mul]
  exact congrArg (fun x : ℝ => 2 * x) he

private theorem nearDuo_nonneg {u k : X → ℝ} (hu : ∀ x, 0 ≤ u x) (hk : ∀ x, 0 ≤ k x)
    (z : X × X) : 0 ≤ nearDuo u k z :=
  add_nonneg (mul_nonneg (hu _) (hk _)) (mul_nonneg (hu _) (hk _))

private theorem nearDuo_eq {u k : X → ℝ} (hk : ∀ h, k (-h) = k h) (x y : X) :
    nearDuo u k (x,y) = (u x + u y) * k (x-y) := by
  change u x * k (y-x) + u y * k (x-y) = _
  rw [← neg_sub x y, hk, add_mul]

private theorem nearSym_measurable (a b : ℝ) (hK : NearKernel K)
    (hf : Measurable f) (hG : Continuous G) : Measurable (nearSym K f G a b) := by
  have h : Continuous (fun z : X × X => G z.1 z.2) :=
    (hG.comp continuous_fst).clm_apply continuous_snd
  have hk : Measurable (fun z : X × X => K (z.1-z.2)) :=
    hK.1.comp (measurable_fst.sub measurable_snd)
  have h1 : Measurable (fun z : X × X => f z.1) := hf.comp measurable_fst
  have h2 : Measurable (fun z : X × X => f z.2) := hf.comp measurable_snd
  exact (((h1.const_mul a).mul h2).add ((h1.add h2).const_mul b)).mul
    ((h.measurable.comp (measurable_fst.prodMk hk)).sub
      (h.measurable.comp (measurable_snd.prodMk hk)))

private theorem near_test_diff {x y : X} (hK : NearKernel K) (hL : 0 ≤ L)
    (hlip : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) :
    ‖(G x - G y) (K (x-y))‖ ≤ L * len (x-y) ^ ((1:ℝ)-2) := by
  rcases eq_or_ne x y with rfl | h
  · rw [sub_self, show (0 : X →L[ℝ] ℝ) (K (x-x)) = 0 by rfl, norm_zero]
    exact mul_nonneg hL (Real.rpow_nonneg (len_nonneg _) _)
  have hp := len_pos (sub_ne_zero.mpr h)
  have hn : ‖G x - G y‖ ≤ L * len (x-y) :=
    (hlip x y).trans (mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact norm_le_len _) hL)
  refine ((G x - G y).le_opNorm _).trans ((mul_le_mul hn
    ((hK.2.2.2 _).trans (norm_kernel_le _)) (norm_nonneg _) (mul_nonneg hL hp.le)).trans_eq ?_)
  rw [sub_eq_add_neg (1:ℝ), Real.rpow_add hp, Real.rpow_one, mul_assoc]


private theorem nearWeight_le {x : ℝ} (a b : ℝ) (hx : |x| ≤ N) :
    nearWeight a b x ≤ nearWeight a b N := by
  have hN := (abs_nonneg _).trans hx
  have h2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h2
  unfold nearWeight
  rw [abs_of_nonneg hN]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

private def nearLocal (c : X) (R a b L : ℝ) (f : X → ℝ) : X → ℝ :=
  (ball c R).indicator (fun x => L * nearWeight a b (f x))

private theorem nearLocal_nonneg (c : X) (R a b : ℝ) (hL : 0 ≤ L) (f : X → ℝ) (x : X) :
    0 ≤ nearLocal c R a b L f x :=
  indicator_nonneg (fun _ _ => mul_nonneg hL (nearWeight_nonneg _ _ _)) x

private theorem nearLocal_int (c : X) (R a b L : ℝ)
    (hf : Measurable f) (hN : ∀ᵐ x : X, |f x| ≤ N) :
    Integrable (nearLocal c R a b L f) ∧
    (∫ x, nearLocal c R a b L f x) = L * ∫ x in ball c R, nearWeight a b (f x) := by
  have hw : Measurable (fun x => nearWeight a b (f x)) :=
    ((hf.pow_const (2 : ℕ)).const_mul _).add ((continuous_abs.measurable.comp hf).const_mul _)
  have hi : IntegrableOn (fun x => nearWeight a b (f x)) (ball c R) := by
    refine IntegrableOn.of_bound isBounded_ball.measure_lt_top hw.aestronglyMeasurable
      (nearWeight a b N) ?_
    filter_upwards [ae_restrict_of_ae hN] with x hx
    rw [Real.norm_of_nonneg (nearWeight_nonneg _ _ _)]
    exact nearWeight_le a b hx
  rw [nearLocal, integrable_indicator_iff measurableSet_ball, integral_indicator measurableSet_ball,
    integral_const_mul]
  exact ⟨hi.integrable.const_mul L, rfl⟩

private theorem nearSym_majorize {r : ℝ} (a b : ℝ) (hr : 0 < r) (hK : NearKernel K)
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖G x - G y‖ ≤ L * dist x y)
    (hG0 : ∀ x ∉ ball c R, G x = 0) {x y : X} (hx : |f x| ≤ N) (hy : |f y| ≤ N) :
    ‖nearSym K f G a b (x,y)‖ ≤
      nearDuo (nearLocal c (R+r) a b L f) (nearRadial 1 r) (x,y) +
      nearDuo (fun z => 2 * nearWeight a b N * ‖G z‖) (nearAnnulus r) (x,y) := by
  have hu := nearDuo_nonneg (nearLocal_nonneg c (R+r) a b hL f) (nearRadial_nonneg 1 r) (x,y)
  have hv := nearDuo_nonneg (u := fun z => 2 * nearWeight a b N * ‖G z‖)
    (fun z => mul_nonneg (mul_nonneg zero_le_two (nearWeight_nonneg _ _ _)) (norm_nonneg _))
    (nearAnnulus_nonneg r) (x,y)
  change ‖(a * f x * f y + b * (f x + f y)) * ((G x - G y) (K (x-y)))‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  by_cases h0 : G x - G y = 0
  · rw [h0, show (0 : X →L[ℝ] ℝ) (K (x-y)) = 0 by rfl, norm_zero, mul_zero]
    exact add_nonneg hu hv
  by_cases hn : len (x-y) < r
  · refine le_trans ?_ (le_add_of_nonneg_right hv)
    have hd : dist x y < r := by
      rw [dist_eq_norm]
      exact (norm_le_len _).trans_lt hn
    have hmem : x ∈ ball c (R+r) ∧ y ∈ ball c (R+r) := by
      by_cases hx' : x ∈ ball c R
      · exact ⟨ball_subset_ball (by linarith) hx',mem_ball.mpr ((dist_triangle y x c).trans_lt
          (by linarith only [hd, mem_ball.mp hx', dist_comm x y]))⟩
      by_cases hy' : y ∈ ball c R
      · exact ⟨mem_ball.mpr ((dist_triangle x y c).trans_lt
          (by linarith only [hd, mem_ball.mp hy'])), ball_subset_ball (by linarith) hy'⟩
      exact False.elim (h0 (by rw [hG0 _ hx',hG0 _ hy',sub_zero]))
    rw [nearDuo_eq (nearRadial_neg 1 r), nearLocal, indicator_of_mem hmem.1,
      indicator_of_mem hmem.2, nearRadial, indicator_of_mem (show x-y ∈ {h | len h < r} from hn)]
    refine (mul_le_mul (nearWeight_dom _ _ _ _) (near_test_diff hK hL hlip)
      (norm_nonneg _) (add_nonneg (nearWeight_nonneg _ _ _) (nearWeight_nonneg _ _ _))).trans_eq ?_
    ring
  by_cases ho : 1 ≤ len (x-y)
  · rw [hK.2.2.1 _ ho, map_zero, norm_zero, mul_zero]
    exact add_nonneg hu hv
  refine le_trans ?_ (le_add_of_nonneg_left hu)
  rw [nearDuo_eq (nearAnnulus_neg r), nearAnnulus,
    indicator_of_mem (show x-y ∈ {h | r ≤ len h ∧ len h < 1} from
      ⟨not_lt.mp hn, not_le.mp ho⟩)]
  have hw : |a * f x * f y + b * (f x + f y)| ≤ 2 * nearWeight a b N := by
    rw [two_mul]
    exact (nearWeight_dom _ _ _ _).trans (add_le_add (nearWeight_le _ _ hx) (nearWeight_le _ _ hy))
  have hg := ((G x - G y).le_opNorm (K (x-y))).trans (mul_le_mul (norm_sub_le _ _)
    (hK.2.2.2 _) (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine (mul_le_mul hw hg (norm_nonneg _) (mul_nonneg zero_le_two (nearWeight_nonneg _ _ _))).trans_eq ?_
  ring


private theorem nearTest_integrable (hG : Continuous G)
    (hG0 : ∀ x ∉ ball c R, G x = 0) (hGb : ∀ x, ‖G x‖ ≤ J) :
    Integrable (fun x => ‖G x‖) := by
  have hi : IntegrableOn (fun x => ‖G x‖) (ball c R) :=
    IntegrableOn.of_bound isBounded_ball.measure_lt_top hG.norm.aestronglyMeasurable J
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hGb x)
  exact hi.integrable_of_forall_notMem_eq_zero (fun x hx => by rw [hG0 x hx, norm_zero])

theorem nearSym_estimate {r : ℝ} (a b : ℝ) (hr : 0 < r) (hK : NearKernel K)
    (hf : Measurable f) (hN : ∀ᵐ x : X, |f x| ≤ N) (hG : Continuous G)
    (hG0 : ∀ x ∉ ball c R, G x = 0) (hGb : ∀ x, ‖G x‖ ≤ J)
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) :
    Integrable (nearSym K f G a b) (volume.prod volume) ∧
    (∫ z, ‖nearSym K f G a b z‖ ∂volume.prod volume) ≤
      2 * (L * (∫ x in ball c (R+r), nearWeight a b (f x)) * (kernelC 1 * r)) +
      2 * (2 * nearWeight a b N * (∫ x, ‖G x‖) * ∫ h, nearAnnulus r h) := by
  obtain ⟨hiu,heu⟩ := nearLocal_int c (R+r) a b L hf hN
  have hiv := (nearTest_integrable hG hG0 hGb).const_mul (2 * nearWeight a b N)
  obtain ⟨hi1,he1⟩ := nearDuo_int hiu (nearRadial_int one_pos hr)
  obtain ⟨hi2,he2⟩ := nearDuo_int hiv (nearAnnulus_int hr)
  rw [heu] at he1
  rw [integral_const_mul] at he2
  have hm := hi1.add hi2
  have hdom : ∀ᵐ z ∂(volume.prod volume : Measure (X × X)),
      ‖nearSym K f G a b z‖ ≤
        nearDuo (nearLocal c (R+r) a b L f) (nearRadial 1 r) z +
        nearDuo (fun x => 2 * nearWeight a b N * ‖G x‖) (nearAnnulus r) z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN, Measure.quasiMeasurePreserving_snd.ae hN]
      with z hx hy
    exact nearSym_majorize a b hr hK hL hlip hG0 hx hy
  have hi := hm.mono' (nearSym_measurable a b hK hf hG).aestronglyMeasurable hdom
  refine ⟨hi, ?_⟩
  have hh := integral_mono_ae hi.norm hm hdom
  simp only [Pi.add_apply] at hh
  rw [integral_add hi1 hi2, he1, he2] at hh
  have hr' := nearRadial_bound one_pos hr
  rw [Real.rpow_one] at hr'
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr' (mul_nonneg hL
      (integral_nonneg (fun _ => nearWeight_nonneg _ _ _)))) zero_le_two) le_rfl)

private def nearDiagonal (K : X → X) (f : X → ℝ) (G : NearTest) (a b : ℝ) (h x : X) : ℝ :=
  (a * f x ^ 2 + 2 * b * f x) * G x (K (-h))

private theorem nearDiagonal_int (K : X → X) (a b : ℝ) (h : X)
    (hf : Measurable f) (hN : ∀ᵐ x : X, |f x| ≤ N) (hG : Continuous G)
    (hG0 : ∀ x ∉ ball c R, G x = 0) (hGb : ∀ x, ‖G x‖ ≤ J) :
    Integrable (nearDiagonal K f G a b h) := by
  have hm : Measurable (nearDiagonal K f G a b h) :=
    (((hf.pow_const (2 : ℕ)).const_mul a).add (hf.const_mul (2*b))).mul
      (hG.clm_apply continuous_const).measurable
  have hi := (nearTest_integrable hG hG0 hGb).mul_const ‖K (-h)‖
  refine (hi.const_mul (2 * nearWeight a b N)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hN] with x hx
  unfold nearDiagonal
  rw [norm_mul, Real.norm_eq_abs]
  have hbound : |a * f x ^ 2 + 2 * b * f x| ≤ 2 * nearWeight a b N := by
    rw [show a * f x ^ 2 + 2 * b * f x = a * f x * f x + b * (f x + f x) by ring, two_mul]
    exact (nearWeight_dom _ _ _ _).trans (add_le_add (nearWeight_le _ _ hx) (nearWeight_le _ _ hx))
  exact mul_le_mul hbound ((G x).le_opNorm _) (norm_nonneg _)
    (mul_nonneg zero_le_two (nearWeight_nonneg _ _ _))

private theorem nearDiagonal_eq (a b : ℝ) (f : X → ℝ) (G : NearTest)
    (hK : NearKernel K) (x h : X) :
    nearRaw K f G a b (x,x+h) + nearRaw K f G a b (x+h,x) - nearSym K f G a b (x,x+h) =
      nearDiagonal K f G a b h (x+h) - nearDiagonal K f G a b h x := by
  simp only [nearRaw, nearSym, nearDiagonal, add_sub_cancel_left,
    show x - (x+h) = -h by abel, hK.2.1,
    show ∀ v, (G x - G (x+h)) v = G x v - G (x+h) v from fun _ => rfl,
    map_smul, smul_eq_mul, map_neg]
  ring


/-- An integrable two-point correction with zero integral in the translation
coordinate has zero total integral. No integrability of the separated
translations in both variables is needed. -/
theorem translation_correction_zero {F : X × X → ℝ}
    (hi : Integrable F (volume.prod volume))
    (hz : ∀ h : X, (∫ x : X, F (x,x+h)) = 0) :
    (∫ z, F z ∂volume.prod volume) = 0 := by
  have hp := measurePreserving_prod_add (volume : Measure X) (volume : Measure X)
  let P := fun z : X × X => F (z.1,z.1+z.2)
  have hP : Integrable P (volume.prod volume) :=
    (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, F z ∂volume.prod volume) = ∫ z, P z ∂volume.prod volume := by
    rw [integral_prod _ hi, integral_prod _ hP]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (integral_add_left_eq_self
      (fun y => F (x,y)) x).symm
  rw [he, integral_prod_symm _ hP]
  simp only [P, hz, integral_zero]

/-- The local odd-pairing identity (A), including the associated scalar identity.
Both double integrals and the tested velocity integral converge absolutely. -/
theorem near_pairing (a b : ℝ) (hb : 0 < β) (hK : NearKernel K)
    (hf : Measurable (θ t)) (hN : ∀ᵐ x : X, |θ t x| ≤ N)
    (hd : (∫⁻ x in ball c (R+1), density β θ (t,x)) < ⊤)
    (hG : Continuous G) (hG0 : ∀ x ∉ ball c R, G x = 0)
    (hGb : ∀ x, ‖G x‖ ≤ J) (hL : 0 ≤ L) (hlip : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) :
    Integrable (nearRaw K (θ t) G a b) (volume.prod volume) ∧
    Integrable (nearSym K (θ t) G a b) (volume.prod volume) ∧
    Integrable (nearAction K (θ t) G a b) ∧
    2 * (∫ x, nearAction K (θ t) G a b x) =
      ∫ z, nearSym K (θ t) G a b z ∂volume.prod volume := by
  let F := nearRaw K (θ t) G a b
  let S := nearSym K (θ t) G a b
  let P := fun z => F z + F z.swap - S z
  obtain ⟨hF,hA,he⟩ := nearRaw_integrable a b hb hK hf hG hG0 hGb (ae_restrict_of_ae hN) hd
  have hS := (nearSym_estimate a b zero_lt_one hK hf hN hG hG0 hGb hL hlip).1
  have hF' : Integrable (fun z => F z.swap) (volume.prod volume) := hF.swap
  have hsum : Integrable (fun z => F z + F z.swap) (volume.prod volume) := hF.add hF'
  have hP : Integrable P (volume.prod volume) := hsum.sub hS
  have hp (h : X) : (∫ x : X, P (x,x+h)) = 0 := by
    let D := nearDiagonal K (θ t) G a b h
    have hi : Integrable D := nearDiagonal_int K a b h hf hN hG hG0 hGb
    have heq (x) : P (x,x+h) = D (x+h) - D x := nearDiagonal_eq a b _ _ hK x h
    simp_rw [heq]
    rw [integral_sub (hi.comp_add_right h) hi, integral_add_right_eq_self, sub_self]
  have h0 := translation_correction_zero hP hp
  have hF0 : Integrable F (volume.prod volume) := hF
  have hS0 : Integrable S (volume.prod volume) := hS
  unfold P at h0
  rw [integral_sub hsum hS0, integral_add hF0 hF', integral_prod_swap F,
    ← two_mul, sub_eq_zero] at h0
  refine ⟨hF, hS, hA, ?_⟩
  rw [he]
  exact h0

/-- Estimate for (A) against an affine multiplier. The data bound N does not
appear in the right hand side. -/
theorem near_pairing_bound (a b : ℝ) (hb : 0 < β) (hK : NearKernel K)
    (hf : Measurable (θ t)) (hN : ∀ᵐ x : X, |θ t x| ≤ N)
    (hd : (∫⁻ x in ball c (R+1), density β θ (t,x)) < ⊤)
    (hG : Continuous G) (hG0 : ∀ x ∉ ball c R, G x = 0)
    (hGb : ∀ x, ‖G x‖ ≤ J) (hL : 0 ≤ L) (hlip : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) :
    |∫ x, nearAction K (θ t) G a b x| ≤
      L * (∫ x in ball c (R+1), nearWeight a b (θ t x)) * kernelC 1 := by
  have hpair := (near_pairing a b hb hK hf hN hd hG hG0 hGb hL hlip).2.2.2
  have hest := (nearSym_estimate a b zero_lt_one hK hf hN hG hG0 hGb hL hlip).2
  simp only [nearAnnulus_one, Pi.zero_apply, integral_zero, mul_zero, add_zero, mul_one] at hest
  have h := (norm_integral_le_integral_norm _).trans hest
  rw [← hpair, Real.norm_eq_abs,abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp h


/-- Translation costs the first derivative in L¹. The domain is the product
norm plane. The target may be the space of linear forms used for flux tests. -/
theorem test_translate_l1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : X → E} (h : X) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x : X, ‖g (x+h) - g x‖) ≤ ‖h‖ * ∫ x, ‖fderiv ℝ g x‖ := by
  let p := fun z : X × ℝ => z.1 + z.2 • h
  let A := fun z : X × ℝ => ‖fderiv ℝ g (p z)‖
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hp : Continuous p := continuous_fst.add (continuous_snd.smul continuous_const)
  have hd := hg.continuous_fderiv (by simp)
  have ha : Continuous A := (hd.comp hp).norm
  have hi : Integrable (fun x => ‖fderiv ℝ g x‖) :=
    (hd.integrable_of_hasCompactSupport (hc.fderiv ℝ)).norm
  have hi' (s : ℝ) : Integrable (fun x => A (x,s)) := hi.comp_add_right (s • h)
  have he (s : ℝ) : (∫ x, A (x,s)) = ∫ x, ‖fderiv ℝ g x‖ :=
    integral_add_right_eq_self (fun x => ‖fderiv ℝ g x‖) (s • h)
  have hA : Integrable A (volume.prod ν) := by
    apply (integrable_prod_iff' ha.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi', ?_⟩
    have hnorm (x : X) (s : ℝ) : ‖A (x,s)‖ = A (x,s) := norm_norm _
    simp_rw [hnorm, he]
    exact integrableOn_const (by finiteness)
  have hpoint (x : X) : ‖g (x+h) - g x‖ ≤ ‖h‖ * ∫ s, A (x,s) ∂ν := by
    let d := fun s : ℝ => fderiv ℝ g (x + s • h) h
    have hpc : Continuous (fun s : ℝ => x + s • h) := by fun_prop
    have hdc : Continuous d := (hd.comp hpc).clm_apply continuous_const
    have hdv (s : ℝ) : HasDerivAt (fun s : ℝ => g (x + s • h)) (d s) s := by
      have h₁ : HasDerivAt (fun s : ℝ => x + s • h) h s := by
        simpa only [one_smul] using (((hasDerivAt_id' s).smul_const h).const_add x)
      exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h₁
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hdv s) (hdc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero] at hfund
    rw [← hfund, ← integral_const_mul]
    have hc' : Continuous (fun s : ℝ => A (x,s)) := ha.comp (continuous_const.prodMk continuous_id)
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      hdc.integrableOn_Ioc.integrable.norm (hc'.integrableOn_Ioc.integrable.const_mul _) ?_)
    intro s
    change ‖d s‖ ≤ ‖h‖ * A (x,s)
    rw [mul_comm]
    exact (fderiv ℝ g (x + s • h)).le_opNorm _
  have hg' := hg.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure X)) hc
  have hbound := integral_mono ((hg'.comp_add_right h).sub hg').norm
    (hA.integral_prod_left.const_mul ‖h‖) hpoint
  simp only [Pi.sub_apply, integral_const_mul] at hbound
  rw [← integral_prod _ hA, integral_prod_symm _ hA] at hbound
  simp_rw [he] at hbound
  simpa only [ν, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul]
    using hbound


private theorem test_diff_l1 (h : X) (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    Integrable (fun x => ‖G (x+h) - G x‖) ∧
    (∫ x, ‖G (x+h) - G x‖) ≤ 2 * ∫ x, ‖G x‖ := by
  have hg' := hg.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure X)) hc
  have hi : Integrable (fun x => ‖G (x+h) - G x‖) := ((hg'.comp_add_right h).sub hg').norm
  have hu : Integrable (fun x => ‖G (x+h)‖ + ‖G x‖) := (hg'.comp_add_right h).norm.add hg'.norm
  refine ⟨hi, (integral_mono hi hu (fun _ => norm_sub_le _ _)).trans_eq ?_⟩
  have ht : Integrable (fun x => ‖G (x+h)‖) := (hg'.comp_add_right h).norm
  rw [integral_add ht hg'.norm, integral_add_right_eq_self (fun x => ‖G x‖), two_mul]

private theorem test_diff_scaled {r : ℝ} (h : X) (hK : NearKernel K)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    (∫ x, ‖G (x+h) - G x‖) * ‖K (-h)‖ ≤
      (∫ x, ‖fderiv ℝ G x‖) * nearRadial 1 r h + (2 * ∫ x, ‖G x‖) * nearAnnulus r h := by
  have h0 := integral_nonneg (μ := (volume : Measure X)) (f := fun x => ‖fderiv ℝ G x‖)
    (fun x => norm_nonneg (fderiv ℝ G x))
  have h1 := integral_nonneg (μ := (volume : Measure X)) (f := fun x => ‖G x‖)
    (fun x => norm_nonneg (G x))
  have hK' : ‖K (-h)‖ ≤ ‖kernel h‖ := by
    rw [hK.2.1, norm_neg]
    exact hK.2.2.2 _
  by_cases hs : len h < r
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg zero_le_two h1) (nearAnnulus_nonneg _ _)))
    have hp : ‖h‖ * ‖K (-h)‖ ≤ nearRadial 1 r h := by
      rcases eq_or_ne h 0 with h0' | h0'
      · rw [h0', norm_zero, zero_mul]
        exact nearRadial_nonneg _ _ _
      refine (mul_le_mul (norm_le_len _) (hK'.trans (norm_kernel_le _)) (norm_nonneg _)
        (len_nonneg _)).trans_eq ?_
      rw [nearRadial, indicator_of_mem (show h ∈ {h | len h < r} from hs),
        sub_eq_add_neg (1:ℝ), Real.rpow_add (len_pos h0'), Real.rpow_one]
    refine (mul_le_mul_of_nonneg_right (test_translate_l1 h hg hc) (norm_nonneg _)).trans ?_
    rw [mul_comm ‖h‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp h0
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg h0 (nearRadial_nonneg _ _ _)))
  have hp : ‖K (-h)‖ ≤ nearAnnulus r h := by
    by_cases hh : len h < 1
    · rw [nearAnnulus, indicator_of_mem
        (show h ∈ {z | r ≤ len z ∧ len z < 1} from ⟨not_lt.mp hs, hh⟩)]
      exact hK'
    rw [hK.2.1, hK.2.2.1 h (not_lt.mp hh), neg_zero, norm_zero]
    exact nearAnnulus_nonneg _ _
  exact mul_le_mul (test_diff_l1 h hg hc).2 hp (norm_nonneg _) (mul_nonneg zero_le_two h1)

private theorem nearSym_slice {r : ℝ} (h : X) (a b : ℝ) (hK : NearKernel K)
    (hN : ∀ᵐ x : X, |f x| ≤ N) (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (hi : Integrable (fun x => nearSym K f G a b (x,x+h))) :
    (∫ x, ‖nearSym K f G a b (x,x+h)‖) ≤
      2 * nearWeight a b N * ((∫ x, ‖fderiv ℝ G x‖) * nearRadial 1 r h +
        (2 * ∫ x, ‖G x‖) * nearAnnulus r h) := by
  have ht := ((test_diff_l1 h hg hc).1.mul_const ‖K (-h)‖).const_mul (2 * nearWeight a b N)
  refine (integral_mono_ae hi.norm ht ?_).trans ?_
  · have hh : ∀ᵐ x : X, |f (x+h)| ≤ N :=
      (measurePreserving_add_right (volume : Measure X) h).quasiMeasurePreserving.ae hN
    filter_upwards [hN,hh] with x hx hy
    change ‖(a * f x * f (x+h) + b * (f x + f (x+h))) *
        ((G x - G (x+h)) (K (x-(x+h))))‖ ≤
      2 * nearWeight a b N * (‖G (x+h) - G x‖ * ‖K (-h)‖)
    rw [norm_mul, Real.norm_eq_abs, show x - (x+h) = -h by abel, norm_sub_rev]
    have hq : |a * f x * f (x+h) + b * (f x + f (x+h))| ≤ 2 * nearWeight a b N := by
      rw [two_mul]
      exact (nearWeight_dom _ _ _ _).trans (add_le_add (nearWeight_le _ _ hx) (nearWeight_le _ _ hy))
    exact mul_le_mul hq ((G x - G (x+h)).le_opNorm _) (norm_nonneg _)
      (mul_nonneg zero_le_two (nearWeight_nonneg _ _ _))
  · rw [integral_const_mul, integral_mul_const]
    exact mul_le_mul_of_nonneg_left (test_diff_scaled h hK hg hc)
      (mul_nonneg zero_le_two (nearWeight_nonneg _ _ _))


/-- A scale-sensitive form of (A') for the near term. The nonlinear choice
is (a,b) = (1,0), and the velocity-only choice is (0,1). -/
theorem near_pairing_scaled {r : ℝ} (a b : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : 0 < β) (hK : NearKernel K)
    (hf : Measurable (θ t)) (hN : ∀ᵐ x : X, |θ t x| ≤ N)
    (hd : (∫⁻ x in ball c (R+1), density β θ (t,x)) < ⊤)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (hG0 : ∀ x ∉ ball c R, G x = 0) :
    Integrable (nearAction K (θ t) G a b) ∧
    |∫ x, nearAction K (θ t) G a b x| ≤ nearWeight a b N *
      ((∫ x, ‖fderiv ℝ G x‖) * (kernelC 1 * r) +
        (2 * ∫ x, ‖G x‖) * (8 * Real.log (1/(r/2)))) := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  obtain ⟨J,hj⟩ := hc.exists_bound_of_continuous hg.continuous
  have hlip (x y : X) : ‖G x - G y‖ ≤ (L:ℝ) * dist x y := by
    rw [← dist_eq_norm]
    exact hl.dist_le_mul x y
  obtain ⟨_, hS, hA, hp⟩ := near_pairing a b hb hK hf hN hd hg.continuous hG0 hj
    L.coe_nonneg hlip
  refine ⟨hA, ?_⟩
  let S := nearSym K (θ t) G a b
  let P := fun z : X × X => S (z.1,z.1+z.2)
  have hP : Integrable P (volume.prod volume) :=
    ((measurePreserving_prod_add (volume : Measure X) (volume : Measure X)).integrable_comp
      hS.aestronglyMeasurable).mpr hS
  have htrans : (∫ z, ‖S z‖ ∂volume.prod volume) = ∫ h : X, ∫ x : X, ‖P (x,h)‖ := by
    have he : (∫ z, ‖S z‖ ∂volume.prod volume) = ∫ z, ‖P z‖ ∂volume.prod volume := by
      rw [integral_prod _ hS.norm, integral_prod _ hP.norm]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (integral_add_left_eq_self
        (fun y => ‖S (x,y)‖) x).symm
    rw [he, integral_prod_symm _ hP.norm]
  let I := ∫ x, ‖fderiv ℝ G x‖
  let J₀ := 2 * ∫ x, ‖G x‖
  let W := nearWeight a b N
  have hW : 0 ≤ W := nearWeight_nonneg _ _ _
  have hI : 0 ≤ I := integral_nonneg fun x => norm_nonneg (fderiv ℝ G x)
  have hJ₀ : 0 ≤ J₀ := mul_nonneg zero_le_two (integral_nonneg fun x => norm_nonneg (G x))
  have hu := (nearRadial_int one_pos hr).const_mul I
  have hv := (nearAnnulus_int hr).const_mul J₀
  have hmajor : Integrable (fun h => 2 * W * (I * nearRadial 1 r h + J₀ * nearAnnulus r h)) :=
    (hu.add hv).const_mul _
  have hest : (∫ h : X, ∫ x : X, ‖P (x,h)‖) ≤
      ∫ h, 2 * W * (I * nearRadial 1 r h + J₀ * nearAnnulus r h) := by
    refine integral_mono_ae hP.norm.integral_prod_right hmajor ?_
    filter_upwards [hP.prod_left_ae] with h hh
    exact nearSym_slice h a b hK hN hg hc hh
  rw [integral_const_mul, integral_add hu hv, integral_const_mul, integral_const_mul] at hest
  have hb' := nearRadial_bound one_pos hr
  rw [Real.rpow_one] at hb'
  have hlim := hest.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hb' hI)
    (mul_le_mul_of_nonneg_left (nearAnnulus_bound hr hr1) hJ₀)) (mul_nonneg zero_le_two hW))
  have h := (norm_integral_le_integral_norm S).trans (htrans.le.trans hlim)
  rw [show (∫ z, S z ∂volume.prod volume) =
    2 * (∫ x, nearAction K (θ t) G a b x) from hp.symm,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc 2 W] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp h


/-- Testing the full velocity adds a weighted L¹ cost for the smooth part. -/
theorem velocity_pairing {B v : X → X} {P : ℝ} (a b : ℝ)
    (hf : Measurable f) (hN : ∀ᵐ x : X, |f x| ≤ N)
    (hg : Continuous G) (hG0 : ∀ x ∉ ball c R, G x = 0) (hGb : ∀ x, ‖G x‖ ≤ J)
    (hB : Measurable B) (hBc : ∀ x ∈ ball c R, ‖B x‖ ≤ P)
    (hv : ∀ᵐ x : X, v x = B x + ∫ y, (f y - f x) • K (x-y))
    (hi : Integrable (nearAction K f G a b)) :
    Integrable (fun x => (a * f x + b) * G x (v x)) ∧
    Integrable (fun x => (|a| * |f x| + |b|) * ‖G x‖) ∧
    |∫ x, (a * f x + b) * G x (v x)| ≤ |∫ x, nearAction K f G a b x| +
      P * ∫ x, (|a| * |f x| + |b|) * ‖G x‖ := by
  let A := fun x => (a * f x + b) * G x (B x)
  let W := fun x => (|a| * |f x| + |b|) * ‖G x‖
  have hG := nearTest_integrable hg hG0 hGb
  have hW : Integrable W := by
    have hm : Measurable W :=
      (((continuous_abs.measurable.comp hf).const_mul _).add_const _).mul hg.norm.measurable
    refine (hG.const_mul (|a| * N + |b|)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hN] with x hx
    unfold W
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl) (norm_nonneg _)
  have hdom (x) : ‖A x‖ ≤ P * W x := by
    by_cases hx : x ∈ ball c R
    · unfold A W
      rw [norm_mul, Real.norm_eq_abs]
      have hc : |a * f x + b| ≤ |a| * |f x| + |b| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      refine (mul_le_mul hc (((G x).le_opNorm (B x)).trans
        (mul_le_mul_of_nonneg_left (hBc x hx) (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · simp [A, W, hG0 x hx]
  have hm : Measurable A := by
    have h : Continuous (fun z : X × X => G z.1 z.2) :=
      (hg.comp continuous_fst).clm_apply continuous_snd
    exact ((hf.const_mul _).add_const _).mul (h.measurable.comp (measurable_id.prodMk hB))
  have hA := (hW.const_mul P).mono' hm.aestronglyMeasurable (Eventually.of_forall hdom)
  have he : (fun x => (a * f x + b) * G x (v x)) =ᵐ[volume]
      fun x => nearAction K f G a b x + A x := by
    filter_upwards [hv] with x hx
    unfold nearAction A
    rw [hx,map_add,mul_add,add_comm]
  refine ⟨(hi.add hA).congr he.symm, hW, ?_⟩
  rw [integral_congr_ae he, integral_add hi hA]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hA.norm (hW.const_mul P) hdom)


/-- Local transport testing without a global amplitude in the bound. -/
theorem velocity_pairing_local {B v : X → X} {P : ℝ}
    (hb : 0 < β) (hK : NearKernel K) (hf : Measurable (θ t))
    (hN : ∀ᵐ x : X, |θ t x| ≤ N) (hd : (∫⁻ x in ball c (R+1), density β θ (t,x)) < ⊤)
    (hg : Continuous G) (hG0 : ∀ x ∉ ball c R, G x = 0)
    (_hJ : 0 ≤ J) (hGb : ∀ x, ‖G x‖ ≤ J)
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖G x - G y‖ ≤ L * dist x y)
    (hB : Measurable B) (hP : 0 ≤ P) (hBc : ∀ x ∈ ball c R, ‖B x‖ ≤ P)
    (hv : ∀ᵐ x : X, v x = B x + ∫ y, (θ t y - θ t x) • K (x-y)) :
    Integrable (fun x => θ t x * G x (v x)) ∧
    |∫ x, θ t x * G x (v x)| ≤
      L * (∫ x in ball c (R+1), θ t x ^ 2) * kernelC 1 +
      P * J * ∫ x in ball c R, |θ t x| := by
  have hi := (near_pairing 1 0 hb hK hf hN hd hg hG0 hGb hL hlip).2.2.1
  have hnear := near_pairing_bound 1 0 hb hK hf hN hd hg hG0 hGb hL hlip
  obtain ⟨ht,hw,he⟩ := velocity_pairing 1 0 hf hN hg hG0 hGb hB hBc hv hi
  simp only [one_mul, add_zero, abs_one, abs_zero] at ht hw he
  simp only [nearWeight, abs_one, abs_zero, zero_mul, add_zero, integral_const_mul] at hnear
  refine ⟨ht, he.trans (add_le_add (hnear.trans ?_) ?_)⟩
  · have hn : 0 ≤ ∫ x in ball c (R+1), θ t x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hn]) hL) (kernelC_pos one_pos).le

  · rw [mul_assoc P]
    refine mul_le_mul_of_nonneg_left ?_ hP
    have hj : IntegrableOn (fun x => |θ t x|) (ball c R) := by
      refine IntegrableOn.of_bound isBounded_ball.measure_lt_top
        (continuous_abs.measurable.comp hf).aestronglyMeasurable N ?_
      filter_upwards [ae_restrict_of_ae hN] with x hx
      simpa only [Function.comp_apply, Real.norm_eq_abs,abs_abs] using hx
    let Y := (ball c R).indicator (fun x => |θ t x|)
    have hY : Integrable Y := hj.integrable_indicator measurableSet_ball
    have h0 (x : X) : |θ t x| * ‖G x‖ ≤ J * Y x := by
      by_cases hx : x ∈ ball c R
      · rw [mul_comm, show Y x = |θ t x| from indicator_of_mem hx _]
        exact mul_le_mul_of_nonneg_right (hGb _) (abs_nonneg _)
      · simp [Y,hx,hG0 _ hx]
    refine (integral_mono hw (hY.const_mul J) h0).trans_eq ?_
    rw [integral_const_mul]
    unfold Y
    rw [integral_indicator measurableSet_ball]


/-- The scale-sensitive estimate for the velocity including its regular part. -/
theorem velocity_pairing_scaled {r P : ℝ} {B v : X → X}
    (a b : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hb : 0 < β) (hK : NearKernel K)
    (hf : Measurable (θ t)) (hN : ∀ᵐ x : X, |θ t x| ≤ N)
    (hd : (∫⁻ x in ball c (R+1), density β θ (t,x)) < ⊤)
    (hg : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (hG0 : ∀ x ∉ ball c R, G x = 0)
    (hB : Measurable B) (hP : 0 ≤ P) (hBc : ∀ x ∈ ball c R, ‖B x‖ ≤ P)
    (hv : ∀ᵐ x : X, v x = B x + ∫ y, (θ t y - θ t x) • K (x-y)) :
    Integrable (fun x => (a * θ t x + b) * G x (v x)) ∧
    |∫ x, (a * θ t x + b) * G x (v x)| ≤ nearWeight a b N *
      ((∫ x, ‖fderiv ℝ G x‖) * (kernelC 1 * r) +
        (2 * ∫ x, ‖G x‖) * (8 * Real.log (1/(r/2)))) +
      P * ((|a| * N + |b|) * ∫ x, ‖G x‖) := by
  obtain ⟨J,hj⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨hi, hnear⟩ := near_pairing_scaled a b hr hr1 hb hK hf hN hd hg hc hG0
  obtain ⟨ht,hw,he⟩ := velocity_pairing a b hf hN hg.continuous hG0 hj hB hBc hv hi
  refine ⟨ht, he.trans (add_le_add hnear (mul_le_mul_of_nonneg_left ?_ hP))⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hw ((nearTest_integrable hg.continuous hG0 hj).const_mul _) ?_
  filter_upwards [hN] with x hx
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl) (norm_nonneg _)


/-- On a compact time slab, the local constants for (A') work simultaneously
for all affine multipliers, all compactly supported C¹ tests in a fixed box,
and every real splitting scale in the unit interval. -/
theorem velocity_pairing_suitable {I : Set ℝ} {u : Vector} {s α : ℝ}
    (hb : 0 < β) (hf : suitableLift I β α θ u)
    (hst : s < t) (hI : Icc s t ⊆ I) (c : X) (hR : 0 < R) :
    ∃ N P : ℝ, 1 ≤ N ∧ 0 ≤ P ∧ ∀ᵐ τ ∂volume.restrict (Icc s t),
      ∀ (a b r : ℝ) (G : NearTest), 0 < r → r ≤ 1 →
        ContDiff ℝ 1 G → HasCompactSupport G → (∀ x ∉ ball c R, G x = 0) →
      Integrable (fun x => (a * θ τ x + b) * G x (u τ x)) ∧
      |∫ x, (a * θ τ x + b) * G x (u τ x)| ≤ nearWeight a b N *
        ((∫ x, ‖fderiv ℝ G x‖) * (kernelC 1 * r) +
          (2 * ∫ x, ‖G x‖) * (8 * Real.log (1/(r/2)))) +
        P * ((|a| * N + |b|) * ∫ x, ‖G x‖) := by
  obtain ⟨b₀,_,hslab,hgraph⟩ := hf.2.2.1
  obtain ⟨N,hN,hθ⟩ := finite_energy_slices hf.1 hslab hst hI
  obtain ⟨M,hM,hv⟩ := coarse_on_slab hf.1 hslab hgraph hst hI
  let P := M + 24 * tailGradC * M * (R + ‖c‖) + 24 * M * Real.log (4/1)
  have hm := zero_le_one.trans hM
  have hg := tailGradC_pos
  have hlog := Real.log_nonneg (show 1 ≤ (4:ℝ)/1 by norm_num)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨N,P,hN,hP,?_⟩
  filter_upwards [hθ,hv] with τ hτ hvτ
  intro a b r G hr hr1 hG hc hG0
  let B := coarse θ b₀ 1 τ
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun x =>
    (hvτ.1 1 one_pos le_rfl x).2.1.continuousAt
  have hBc (x) (hx : x ∈ ball c R) : ‖B x‖ ≤ P := by
    have hx' : ‖x‖ ≤ R + ‖c‖ := by
      rw [← dist_zero_right, ← dist_zero_right c]
      exact (dist_triangle _ c _).trans (add_le_add (mem_ball.mp hx).le le_rfl)
    exact (hvτ.1 1 one_pos le_rfl x).1.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx' (by positivity))) le_rfl)
  have hmτ : Measurable (θ τ) := hf.1.comp measurable_prodMk_left
  exact velocity_pairing_scaled a b hr hr1 hb nearKernel_smooth hmτ hτ.1 (hτ.2 c (R+1))
    hG hc hG0 hB.measurable hP hBc (hvτ.2.mono fun _ hx => (hx 1 one_pos).2.2)


/-! ## Removing constants and changing spatial variables in relative velocities -/

/-- Removing a scalar constant from one slice leaves the complete coarse velocity
unchanged, including its prescribed spatially constant drift. -/
theorem coarse_drop_constant {r : ℝ} (hr : 0 < r) (b₀ : ℝ → X) (m : ℝ) (x : X)
    (hi : Integrable (coarseIntegrand θ t r x)) :
    Integrable (coarseIntegrand (fun τ y => θ τ y - m) t r x) ∧
    coarse (fun τ y => θ τ y - m) b₀ r t x = coarse θ b₀ r t x := by
  let U := fun y : X => smoothTailK r (x-y) - farK (-y)
  have hu : Integrable U := integrable_smoothTailK_sub hr x
  have hm : Integrable (fun y => m • U y) := hu.smul m
  have he : coarseIntegrand (fun τ y => θ τ y - m) t r x =
      fun y => coarseIntegrand θ t r x y - m • U y := by
    funext y
    exact sub_smul _ _ _
  unfold coarse
  rw [he]
  refine ⟨hi.sub hm, ?_⟩
  rw [integral_sub hi hm, integral_smul, show (∫ y, U y) = 0 from
    integral_smoothTailK_sub_eq_zero hr x, smul_zero, sub_zero]

/-- Scale the Euclidean plane kernel with its two-dimensional Jacobian. -/
theorem kernel_scale_jacobian {r : ℝ} (hr : 0 < r) (x : X) :
    (r^2) • kernel (r • x) = kernel x := by
  by_cases hx : x = 0
  · simp [hx]
  have hlen := len_pos hx
  have he : ((r • x).2, -(r • x).1) = r • (x.2, -x.1) := by
    ext <;> simp
  rw [kernel, kernel, he, len_smul, abs_of_pos hr, smul_smul, smul_smul]
  congr 1
  field_simp

theorem smoothTailK_scale_jacobian {r : ℝ} (hr : 0 < r) (ρ : ℝ) (x : X) :
    (r^2) • smoothTailK (ρ*r) (r • x) = smoothTailK ρ x := by
  have he : tailWeight (ρ*r) (r • x) = tailWeight ρ x := by
    rw [tailWeight, tailWeight, len_smul, abs_of_pos hr, mul_comm r (len x),
      ← mul_assoc, mul_div_mul_right _ _ hr.ne']
  rw [smoothTailK, smoothTailK, he, smul_comm, kernel_scale_jacobian hr]

theorem smoothNearK_scale_jacobian {r : ℝ} (hr : 0 < r) (ρ : ℝ) (x : X) :
    (r^2) • smoothNearK (ρ*r) (r • x) = smoothNearK ρ x := by
  rw [smoothNearK, smoothNearK, smul_sub, kernel_scale_jacobian hr,
    smoothTailK_scale_jacobian hr]

/-- A translated dilation of the integrand with the physical area element. -/
theorem plane_jacobian {r : ℝ} (hr : 0 < r) (c : X) {F g : X → X}
    (hf : Integrable F) (he : ∀ z, g z = (r^2) • F (c+r • z)) :
    Integrable g ∧ (∫ z, g z) = ∫ y, F y := by
  have htr : Integrable (fun z => F (c+r • z)) := (hf.comp_add_left c).comp_smul hr.ne'
  have hdim : Module.finrank ℝ X = 2 := by simp [X, Module.finrank_prod]
  rw [funext he]
  refine ⟨htr.smul (r^2), ?_⟩
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume
    (fun y => F (c+y)) r (hR := hr.le), hdim,
    integral_add_left_eq_self, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]

/-- The scalar seen from the moving center at a fixed time. -/
def patchScalar (f : X → ℝ) (c : X) (r A m : ℝ) (z : X) : ℝ :=
  A * (f (c+r • z) - m)

/-- The subtraction of the reference tail is performed before integration. -/
def relativeTail (ρ : ℝ) (y z : X) : X := smoothTailK ρ (y-z) - smoothTailK 1 (-z)

def relativeTailIntegrand (ρ : ℝ) (f : X → ℝ) (y z : X) : X :=
  f z • relativeTail ρ y z

theorem relativeTail_integrable {ρ : ℝ} (hρ : 0 < ρ) (y : X) :
    Integrable (relativeTail ρ y) ∧ (∫ z, relativeTail ρ y z) = 0 := by
  let F := fun z : X => smoothTailK ρ (y-z) - farK (-z)
  let H := fun z : X => smoothTailK 1 (0-z) - farK (-z)
  have hF : Integrable F := integrable_smoothTailK_sub hρ y
  have hH : Integrable H := integrable_smoothTailK_sub zero_lt_one 0
  have he : relativeTail ρ y = fun z => F z - H z := by
    funext z
    simp only [relativeTail,F,H,zero_sub,sub_sub_sub_cancel_right]
  rw [he]
  refine ⟨hF.sub hH, ?_⟩
  rw [integral_sub hF hH, show (∫ z, F z) = 0 from integral_smoothTailK_sub_eq_zero hρ y,
    show (∫ z, H z) = 0 from integral_smoothTailK_sub_eq_zero zero_lt_one 0, sub_self]


theorem relativeTail_normalize {ρ : ℝ} (hρ : 0 < ρ) {y : X}
    (A m : ℝ) (hi : Integrable (relativeTailIntegrand ρ f y)) :
    Integrable (relativeTailIntegrand ρ (fun z => A * (f z - m)) y) ∧
    (∫ z, relativeTailIntegrand ρ (fun z => A * (f z - m)) y z) =
      A • ∫ z, relativeTailIntegrand ρ f y z := by
  obtain ⟨hu,hzero⟩ := relativeTail_integrable hρ y
  have hm : Integrable (fun z => m • relativeTail ρ y z) := hu.smul m
  have he : relativeTailIntegrand ρ (fun z => A * (f z - m)) y =
      fun z => A • (relativeTailIntegrand ρ f y z - m • relativeTail ρ y z) := by
    funext z
    rw [relativeTailIntegrand, relativeTailIntegrand, mul_smul, sub_smul]
  rw [he]
  refine ⟨(hi.sub hm).smul A, ?_⟩
  rw [integral_smul, integral_sub hi hm, integral_smul, hzero, smul_zero, sub_zero]

/-- Exact normalized coarse increment (V4), for arbitrary finite scalar level
and arbitrary multiplier. In particular the drift cancels before rescaling. -/
theorem coarse_increment_normalized {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (b₀ : ℝ → X) (c y : X) (A m : ℝ)
    (hi : Integrable (coarseIntegrand θ t (ρ*r) (c+r • y)))
    (hi₀ : Integrable (coarseIntegrand θ t r c)) :
    Integrable (relativeTailIntegrand ρ (patchScalar (θ t) c r A m) y) ∧
    (∫ z, relativeTailIntegrand ρ (patchScalar (θ t) c r A m) y z) =
      A • (coarse θ b₀ (ρ*r) t (c+r • y) - coarse θ b₀ r t c) := by
  let F := fun v => coarseIntegrand θ t (ρ*r) (c+r • y) v - coarseIntegrand θ t r c v
  let g := fun z => θ t (c+r • z)
  have hF : Integrable F := hi.sub hi₀
  have he (z : X) : relativeTailIntegrand ρ g y z = (r^2) • F (c+r • z) := by
    have he₁ : c + r • y - (c + r • z) = r • (y-z) := by rw [add_sub_add_left_eq_sub, smul_sub]
    have he₂ : c - (c+r • z) = r • (-z) := by rw [smul_neg]; abel
    have he₃ : (r^2) • smoothTailK r (r • (-z)) = smoothTailK 1 (-z) := by
      simpa only [one_mul] using smoothTailK_scale_jacobian hr 1 (-z)
    unfold relativeTailIntegrand relativeTail g F coarseIntegrand
    rw [← smul_sub, sub_sub_sub_cancel_right, he₁, he₂, smul_comm (r^2), smul_sub (r^2),
      smoothTailK_scale_jacobian hr, he₃]
  obtain ⟨hj,hj'⟩ := plane_jacobian hr c hF he
  obtain ⟨hw,hw'⟩ := relativeTail_normalize hρ A m hj
  refine ⟨hw, hw'.trans ?_⟩
  rw [hj', show (∫ v, F v) = (∫ v, coarseIntegrand θ t (ρ*r) (c+r • y) v) -
    ∫ v, coarseIntegrand θ t r c v from integral_sub hi hi₀,
    coarse, coarse, add_sub_add_left_eq_sub]


def patchNear (ρ : ℝ) (f : X → ℝ) (y z : X) : X :=
  (f z - f y) • smoothNearK ρ (y-z)

/-- The near velocity transforms covariantly and annihilates constants. -/
theorem patchNear_normalized {r : ℝ} (hr : 0 < r) (ρ : ℝ)
    (c y : X) (A m : ℝ) (hi : Integrable (smoothNearIntegrand θ t (ρ*r) (c+r • y))) :
    Integrable (patchNear ρ (patchScalar (θ t) c r A m) y) ∧
    (∫ z, patchNear ρ (patchScalar (θ t) c r A m) y z) =
      A • ∫ v, smoothNearIntegrand θ t (ρ*r) (c+r • y) v := by
  let F := fun v => A • smoothNearIntegrand θ t (ρ*r) (c+r • y) v
  have hF : Integrable F := hi.smul A
  have he (z : X) : patchNear ρ (patchScalar (θ t) c r A m) y z = (r^2) • F (c+r • z) := by
    have he₁ : c + r • y - (c + r • z) = r • (y-z) := by rw [add_sub_add_left_eq_sub, smul_sub]
    unfold patchNear patchScalar F smoothNearIntegrand
    rw [← mul_sub, sub_sub_sub_cancel_right, mul_smul, he₁, smul_comm (r^2) A,
      smul_comm (r^2), smoothNearK_scale_jacobian hr]
  obtain ⟨hw, hw'⟩ := plane_jacobian hr c hF he
  refine ⟨hw, hw'.trans ?_⟩
  exact integral_smul _ _


/-! ## Transport with the smooth cutoff and a controlled drift -/

def cutoffMassC (q : ℝ) : ℝ := 4 * 4 ^ (1 / Real.conjExponent q)

theorem cutoffMassC_pos (q : ℝ) : 0 < cutoffMassC q := by unfold cutoffMassC; positivity

def driftC (β q : ℝ) : ℝ := 4 * nearPowerC β q + (1 + cutoffMassC q)

theorem driftC_pos {q : ℝ} (hb : 0 < β) (hq : 1 < q) : 0 < driftC β q := by
  have hp := nearPowerC_pos hb hq
  have hc := cutoffMassC_pos q
  unfold driftC
  positivity

theorem nearDisk_l1 {q : ℝ} {x : X} (hq : 1 < q) (hf : Measurable f)
    (hj : IntegrableOn (fun y => |f y| ^ q) (nearDisk x)) :
    IntegrableOn (fun y => |f y|) (nearDisk x) ∧
    (∫ y in nearDisk x, |f y|) ≤ nearMass q f x ^ (1/q) * 4 ^ (1/Real.conjExponent q) := by
  let p := Real.conjExponent q
  have hp : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hfin : volume (nearDisk x) ≠ ⊤ :=
    (measure_lt_top_mono (nearDisk_subset_ball x) isBounded_ball.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (nearDisk x)) := isFiniteMeasure_restrict.mpr hfin
  have hm : MemLp f (ENNReal.ofReal q) (volume.restrict (nearDisk x)) := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp.pos) ENNReal.ofReal_ne_top).mp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp.pos.le, Real.norm_eq_abs] using hj
  have h1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq.le
  refine ⟨by simpa only [IntegrableOn, Real.norm_eq_abs] using (hm.integrable h1).norm, ?_⟩
  have hw := integral_mul_norm_le_Lp_mul_Lq hp hm (memLp_const (1:ℝ))
  simp only [Real.norm_eq_abs, abs_one, mul_one, Real.one_rpow, setIntegral_const,
    smul_eq_mul] at hw
  have hb : volume.real (nearDisk x) ≤ 4 := by
    refine (measureReal_mono (nearDisk_subset_ball x) isBounded_ball.measure_lt_top.ne).trans_eq ?_
    rw [volume_real_ball_X _ zero_le_one]
    norm_num
  exact hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg hb hp.symm.one_div_nonneg)
    (Real.rpow_nonneg (nearMass_nonneg _ _ _) _))

theorem cutoff_mass_bound {q : ℝ} {x : X} (hq : 1 < q) (hf : Measurable f)
    (hj : IntegrableOn (fun y => |f y| ^ q) (nearDisk x)) :
    Integrable (fun y => f y • cutCorrection 1 (x-y)) ∧
    ‖∫ y, f y • cutCorrection 1 (x-y)‖ ≤ cutoffMassC q * nearMass q f x ^ (1/q) := by
  obtain ⟨hi,hle⟩ := nearDisk_l1 hq hf hj
  let F := fun y => f y • cutCorrection 1 (x-y)
  let W := (nearDisk x).indicator (fun y => |f y|)
  have hW : Integrable W := hi.integrable_indicator (measurableSet_nearDisk _)
  have hm : Measurable F :=
    hf.smul ((measurable_cutCorrection _).comp (measurable_const.sub measurable_id))
  have hdom (y) : ‖F y‖ ≤ 4 * W y := by
    by_cases hh : x-y ∈ cutShell 1
    · have h : (1:ℝ)/2 ≤ len (x-y) ∧ len (x-y) < 1 := by
        simpa only [cutShell, Set.mem_ofPred_eq, max_self, min_eq_left (by norm_num : (1:ℝ)/2 ≤ 1)] using hh
      have hk : ‖cutCorrection 1 (x-y)‖ ≤ 4 := by
        refine ((norm_cutCorrection_le _ _).trans (norm_kernel_le _)).trans ?_
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2) h.1
          (by norm_num : (-2:ℝ) ≤ 0)).trans_eq ?_
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/2), Real.rpow_two]
        norm_num
      unfold F W
      rw [norm_smul, Real.norm_eq_abs, indicator_of_mem (show y ∈ nearDisk x from h.2), mul_comm 4]
      exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    unfold F
    rw [cutCorrection_zero zero_lt_one hh, smul_zero, norm_zero]
    exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => abs_nonneg _) _)
  have hF := (hW.const_mul 4).mono' hm.aestronglyMeasurable (Eventually.of_forall hdom)
  refine ⟨hF, (norm_integral_le_integral_norm _).trans ((integral_mono hF.norm
    (hW.const_mul 4) hdom).trans ?_)⟩
  rw [integral_const_mul]
  unfold W
  rw [integral_indicator (measurableSet_nearDisk x)]
  refine (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold cutoffMassC
  ring


theorem patchNear_eq_sharp {q : ℝ} {x : X} (hq : 1 < q) (hf : Measurable f)
    (hj : IntegrableOn (fun y => |f y| ^ q) (nearDisk x))
    (hi : Integrable (fun y => (f y - f x) • nearK (x-y))) :
    Integrable (patchNear 1 f x) ∧
    ‖(∫ y, patchNear 1 f x y) - ∫ y, (f y - f x) • nearK (x-y)‖ ≤
      cutoffMassC q * nearMass q f x ^ (1/q) := by
  obtain ⟨hc,hle⟩ := cutoff_mass_bound hq hf hj
  have hm : Integrable (fun y => f x • cutCorrection 1 (x-y)) :=
    ((integrable_cutCorrection one_pos).comp_sub_left x).smul (f x)
  have he : patchNear 1 f x = fun y =>
      (f y - f x) • nearK (x-y) + f y • cutCorrection 1 (x-y) - f x • cutCorrection 1 (x-y) := by
    funext y
    rw [patchNear, smoothNearK_eq_nearK_add, smul_add, sub_smul _ _ (cutCorrection _ _)]
    abel
  have hsum : Integrable (fun y => (f y - f x) • nearK (x-y) + f y • cutCorrection 1 (x-y)) :=
    hi.add hc
  rw [he]
  refine ⟨hsum.sub hm, ?_⟩
  rw [integral_sub hsum hm, integral_add hi hc, integral_smul, integral_sub_left_eq_self,
    integral_cutCorrection_zero, smul_zero, sub_zero, add_sub_cancel_left]
  exact hle

private theorem drift_scalar {q u v w E : ℝ} (hq : 0 < q) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hV : v ≤ u + E) :
    v * w ^ q ≤ (u ^ (q+1) + w ^ (q+1)) + E * w ^ q := by
  refine (mul_le_mul_of_nonneg_right hV (Real.rpow_nonneg hw _)).trans ?_
  rw [add_mul, Real.rpow_add_of_nonneg hu hq.le zero_le_one,
    Real.rpow_add_of_nonneg hw hq.le zero_le_one, Real.rpow_one, Real.rpow_one, mul_comm u]
  refine add_le_add ?_ le_rfl
  rcases le_total u w with h | h
  · exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hw _)).trans
      (le_add_of_nonneg_left (by positivity))
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw h hq.le) hu).trans
    (le_add_of_nonneg_right (by positivity))


/-- A smooth unit near field with bounded residual drift, including the
borderline exponent.  The level is arbitrary. -/
theorem near_transport_drift {V : X → X} {q H m : ℝ}
    (hb : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β)
    (hL : 1 ≤ L) (hH : 0 ≤ H) (hf : Measurable f) (hV : Measurable V)
    (hj : IntegrableOn (fun y => |f y - m| ^ q) (ball 0 (4*L)))
    (hd : Integrable (Function.uncurry (powerJump β q f))
      ((volume.restrict (ball 0 (4*L))).prod (volume.restrict (ball 0 (4*L)))))
    (hcap : ∀ᵐ x ∂volume.restrict (ball 0 (2*L)),
      nearMass q (fun y => f y - m) x ^ (1/q) ≤ H * L ∧
      ‖V x - ∫ y, patchNear 1 f x y‖ ≤ H * L) :
    IntegrableOn (fun x => ‖V x‖ * |f x - m| ^ q) (ball 0 (2*L)) ∧
    (∫ x in ball 0 (2*L), ‖V x‖ * |f x - m| ^ q) / L ≤ driftC β q * H *
      ((∫ y in ball 0 (4*L), |f y - m| ^ q) +
        ∫ x in ball 0 (4*L), ∫ y in ball 0 (4*L), powerJump β q f x y) := by
  let B := ball (0:X) (2*L)
  let C := ball (0:X) (4*L)
  let w : X → ℝ := fun y => f y - m
  let θ₀ : Scalar := fun _ => w
  let U := transportPower q θ₀ 0
  let E := (1 + cutoffMassC q) * H * L
  let A := ∫ y in C, |w y| ^ q
  let D := ∫ x in C, ∫ y in C, powerJump β q w x y
  have hL0 := zero_lt_one.trans_le hL
  have hE : 0 ≤ E := by unfold E; have := cutoffMassC_pos q; positivity
  have hw : Measurable w := hf.sub_const m
  have he : powerJump β q w = powerJump β q f := powerJump_sub_const β q f m
  rw [← he] at hd ⊢
  have hcap' : ∀ᵐ x ∂volume.restrict B, nearMass q w x ^ (1/q) ≤ H * L :=
    hcap.mono fun _ h => h.1
  obtain ⟨hu,hut⟩ := near_transport (θ := θ₀) (t := 0) hb hq hs hL hH hw hj hd hcap'
  have hBC : B ⊆ C := ball_subset_ball (by linarith)
  have hdi : ∀ᵐ x ∂volume.restrict B, IntegrableOn (powerJump β q w x) C :=
    ae_mono (Measure.restrict_mono hBC le_rfl) hd.prod_right_ae
  have hp : ∀ᵐ x ∂volume.restrict B, ‖V x‖ * |w x| ^ q ≤ U x + E * |w x| ^ q := by
    filter_upwards [hcap, hdi, ae_restrict_mem (measurableSet_ball (x := (0:X)) (ε := 2*L))]
      with x hc hx hxB
    have hsub : nearDisk x ⊆ C := fun y hy => mem_ball.mpr ((dist_triangle y x 0).trans_lt (by
      linarith only [mem_ball.mp (nearDisk_subset_ball x hy), mem_ball.mp hxB, hL]))
    have hi := (near_power (θ := θ₀) (t := 0) hb hq hs hw
      (hj.mono_set hsub) (hx.mono_set hsub)).1
    have hz := (patchNear_eq_sharp (f := w) hq hw (hj.mono_set hsub) hi).2
    have hw' : patchNear 1 w x = patchNear 1 f x := by
      funext y
      simp only [patchNear,w,sub_sub_sub_cancel_right]
    rw [hw'] at hz
    let S := ∫ y, nearIntegrand θ₀ 0 x y
    let P := ∫ y, patchNear 1 f x y
    have hs' : ‖P - S‖ ≤ cutoffMassC q * (H * L) :=
      hz.trans (mul_le_mul_of_nonneg_left hc.1 (cutoffMassC_pos q).le)
    have hv : ‖V x‖ ≤ ‖S‖ + E := by
      have hp' : ‖V x - P‖ ≤ H * L := hc.2
      unfold E
      linarith only [norm_sub_norm_le (V x) P, norm_sub_norm_le P S, hp', hs']
    exact drift_scalar (one_pos.trans hq) (norm_nonneg _) (abs_nonneg _) hv

  have hji : IntegrableOn (fun x => |w x| ^ q) B := hj.mono_set hBC
  have hmaj : IntegrableOn (fun x => U x + E * |w x| ^ q) B :=
    hu.integrable.add (hji.integrable.const_mul E)
  have hi : IntegrableOn (fun x => ‖V x‖ * |w x| ^ q) B := by
    have hm : Measurable (fun x => ‖V x‖ * |w x| ^ q) :=
      hV.norm.mul ((continuous_abs.measurable.comp hw).pow_const q)
    refine hmaj.integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hp] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  have hA : 0 ≤ A := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg (w y)) _
  have hD : 0 ≤ D := integral_nonneg fun x => integral_nonneg (powerJump_nonneg β q w x)
  have hJle : (∫ x in B, |w x| ^ q) ≤ A := setIntegral_mono_set hj
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (w x)) _)
    (Eventually.of_forall fun _ h => hBC h)
  have hU : (∫ x in B, U x) ≤ nearPowerC β q * H * (4 * A + D) * L :=
    (div_le_iff₀ hL0).mp hut
  have hUint : IntegrableOn U B := hu
  refine ⟨hi, (div_le_iff₀ hL0).mpr ?_⟩
  have hfinal := integral_mono_ae hi.integrable hmaj.integrable hp
  rw [integral_add hUint.integrable (hji.integrable.const_mul E), integral_const_mul] at hfinal
  refine (hfinal.trans (add_le_add hU (mul_le_mul_of_nonneg_left hJle hE))).trans ?_
  change _ ≤ driftC β q * H * (A + D) * L
  unfold driftC E
  have hk := nearPowerC_pos hb hq
  have hc := cutoffMassC_pos q
  have hn : 0 ≤ (3 * nearPowerC β q + 1 + cutoffMassC q) * H * D * L := by positivity
  linarith only [hn]


/-- Spatial patch identity with the relative reference scale and the
observation scale kept separate. At ρ = 1 this is (V3). -/
theorem velocity_patch_normalized {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (b₀ : ℝ → X) (c y : X) (A m : ℝ) {v : X}
    (hi : Integrable (coarseIntegrand θ t (ρ*r) (c+r • y)))
    (hi₀ : Integrable (coarseIntegrand θ t r c))
    (hn : Integrable (smoothNearIntegrand θ t (ρ*r) (c+r • y)))
    (hv : v = coarse θ b₀ (ρ*r) t (c+r • y) +
      ∫ z, smoothNearIntegrand θ t (ρ*r) (c+r • y) z) :
    Integrable (patchNear ρ (patchScalar (θ t) c r A m) y) ∧
    Integrable (relativeTailIntegrand ρ (patchScalar (θ t) c r A m) y) ∧
    A • (v - coarse θ b₀ r t c) =
      (∫ z, patchNear ρ (patchScalar (θ t) c r A m) y z) +
      ∫ z, relativeTailIntegrand ρ (patchScalar (θ t) c r A m) y z := by
  obtain ⟨hn',hnv⟩ := patchNear_normalized hr ρ c y A m hn
  obtain ⟨ht,htv⟩ := coarse_increment_normalized hr hρ b₀ c y A m hi hi₀
  refine ⟨hn',ht,?_⟩
  rw [hnv,htv,hv,smul_sub,smul_add,smul_sub]
  abel

theorem patch_ae {r : ℝ} (hr : 0 < r) (c : X) {p : X → Prop}
    (hp : ∀ᵐ x : X, p x) : ∀ᵐ y : X, p (c+r • y) :=
  (Measure.quasiMeasurePreserving_smul (volume : Measure X) hr.ne').ae
    ((measurePreserving_add_left (volume : Measure X) c).quasiMeasurePreserving.ae hp)


/-- Exact transformed velocity on actual solution slices. A common full-measure
set of times works for every spatial chart. For each such chart a common
full-measure set of spatial points works for all cutoff scales and levels. -/
theorem velocity_patch_on_slab {I : Set ℝ} {u : Vector} {b₀ : ℝ → X} {s : ℝ}
    (hf : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hg : graph I θ u b₀) (hst : s < t) (hI : Icc s t ⊆ I) :
    ∀ᵐ τ ∂volume.restrict (Icc s t), ∀ (c : X) (r : ℝ), 0 < r →
      ∀ᵐ y : X, ∀ ρ : ℝ, 0 < ρ → ∀ A m : ℝ,
      Integrable (patchNear ρ (patchScalar (θ τ) c r A m) y) ∧
      Integrable (relativeTailIntegrand ρ (patchScalar (θ τ) c r A m) y) ∧
      A • (u τ (c+r • y) - coarse θ b₀ r τ c) =
        (∫ z, patchNear ρ (patchScalar (θ τ) c r A m) y z) +
        ∫ z, relativeTailIntegrand ρ (patchScalar (θ τ) c r A m) y z := by
  obtain ⟨M,hM,hb,_⟩ := hs s t hst hI
  have hm := zero_le_one.trans hM
  have h := graph_split_on_slab hf hg hI hm (hb.mono fun _ hz => hz.2)
  filter_upwards [hb,h] with τ hτ hv
  intro c r hr
  have hθ : Measurable (θ τ) := hf.comp measurable_prodMk_left
  have hi := integrable_coarseIntegrand hr hθ hm hτ.2 c
  filter_upwards [patch_ae hr c hv] with y hy
  intro ρ hρ A m
  obtain ⟨hn,hw,he⟩ := hy (ρ*r) (mul_pos hρ hr)
  exact velocity_patch_normalized hr hρ b₀ c y A m hw hi hn he

/-- The coarse increment uses no near term, and so holds at every spatial
point of each bounded slice. -/
theorem coarse_increment_on_slab {I : Set ℝ} {b₀ : ℝ → X} {s : ℝ}
    (hf : Measurable (Function.uncurry θ)) (hs : boundedSlab I β θ b₀)
    (hst : s < t) (hI : Icc s t ⊆ I) :
    ∀ᵐ τ ∂volume.restrict (Icc s t), ∀ (c y : X) (r ρ : ℝ), 0 < r → 0 < ρ →
      ∀ A m : ℝ, Integrable (relativeTailIntegrand ρ (patchScalar (θ τ) c r A m) y) ∧
      (∫ z, relativeTailIntegrand ρ (patchScalar (θ τ) c r A m) y z) =
        A • (coarse θ b₀ (ρ*r) τ (c+r • y) - coarse θ b₀ r τ c) := by
  obtain ⟨M,hM,hb,_⟩ := hs s t hst hI
  have hm := zero_le_one.trans hM
  filter_upwards [hb] with τ hτ
  intro c y r ρ hr hρ A m
  have hθ : Measurable (θ τ) := hf.comp measurable_prodMk_left
  exact coarse_increment_normalized hr hρ b₀ c y A m
    (integrable_coarseIntegrand (mul_pos hρ hr) hθ hm hτ.2 _)
    (integrable_coarseIntegrand hr hθ hm hτ.2 _)


end PartialSQG
