/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Spec
public import PartialSQG.Minimizer

/-!
# Moving spatial tests for the weak and entropy laws

The translation parameter of the entropy and the geometric center of the
test are independent. The velocity of a curve is an explicit argument.
-/

@[expose] public section
noncomputable section
namespace PartialSQG

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The test evaluated at a moving center. -/
def movingTest (η : ℝ → ℝ) (φ : X → ℝ) (Y : ℝ → X) (P : Z) : ℝ :=
  η P.1 * φ (P.2 - Y P.1)

/-- Directional derivative against the relative velocity. -/
def movingDrift (u : Vector) (φ : X → ℝ) (Y v : ℝ → X) (t : ℝ) (x : X) : ℝ :=
  fderiv ℝ φ (x - Y t) (u t x - v t)

/-- Entropy at a constant scalar translate. -/
def movingMass (θ : Scalar) (q : ℝ) (φ : X → ℝ) (Y : ℝ → X) (c t : ℝ) : ℝ :=
  shiftEnergy volume q (fun x => φ (x - Y t)) (θ t) c

/-- The localized entropy flux minus the symmetric dissipation form. -/
def movingRHS (α β : ℝ) (θ : Scalar) (u : Vector) (q : ℝ) (φ : X → ℝ)
    (Y v : ℝ → X) (c t : ℝ) : ℝ :=
  (∫ x, movingDrift u φ Y v t x * |θ t x - c| ^ q) -
  (α / 2) * ∫ z : X × X,
    shiftPair q (φ (z.1 - Y t)) (φ (z.1 + z.2 - Y t)) (θ t z.1) (θ t (z.1 + z.2)) c *
      len z.2 ^ (-(2 + β))

def movingWeakMass (θ : Scalar) (φ : X → ℝ) (Y : ℝ → X) (t : ℝ) : ℝ :=
  ∫ x, φ (x - Y t) * θ t x

def movingWeakRHS (α β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ)
    (Y v : ℝ → X) (t : ℝ) : ℝ :=
  (∫ x, movingDrift u φ Y v t x * θ t x) -
  (α / 2) * ∫ z : X × X,
    (θ t z.1 - θ t (z.1 + z.2)) * (φ (z.1 - Y t) - φ (z.1 + z.2 - Y t)) *
      len z.2 ^ (-(2 + β))

/-- Three spatial majorants used when taking the minimum over scalar shifts. -/
structure MovingControl (β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ)
    (Y v : ℝ → X) (a b : ℝ) : Prop where
  drift : Integrable (fun p : Z => movingDrift u φ Y v p.1 p.2)
    ((volume.restrict (Icc a b)).prod volume)
  energy : Integrable (fun p : ℝ × X × X =>
    |φ (p.2.1 - Y p.1)| * (θ p.1 p.2.1 - θ p.1 (p.2.1 + p.2.2)) ^ 2 *
      len p.2.2 ^ (-(2 + β))) ((volume.restrict (Icc a b)).prod volume)
  difference : Integrable (fun p : ℝ × X × X =>
    |φ (p.2.1 - Y p.1) - φ (p.2.1 + p.2.2 - Y p.1)| *
      |θ p.1 p.2.1 - θ p.1 (p.2.1 + p.2.2)| * len p.2.2 ^ (-(2 + β)))
    ((volume.restrict (Icc a b)).prod volume)

/-- Localized entropy inequalities on every subinterval. -/
structure MovingBalance (α β : ℝ) (θ : Scalar) (u : Vector) (q : ℝ) (φ : X → ℝ)
    (Y v : ℝ → X) (a b : ℝ) : Prop where
  mass : ∀ c, IntervalIntegrable (movingMass θ q φ Y c) volume a b
  rhs : ∀ c, IntervalIntegrable (movingRHS α β θ u q φ Y v c) volume a b
  distrib : ∀ c, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Icc x y → (∀ t, 0 ≤ ψ t) →
      0 ≤ (∫ t in x..y, movingMass θ q φ Y c t * deriv ψ t) +
        ∫ t in x..y, movingRHS α β θ u q φ Y v c t * ψ t

/-- The signed weak equation with a moving spatial test. -/
structure MovingWeakBalance (α β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ)
    (Y v : ℝ → X) (a b : ℝ) : Prop where
  mass : IntervalIntegrable (movingWeakMass θ φ Y) volume a b
  rhs : IntervalIntegrable (movingWeakRHS α β θ u φ Y v) volume a b
  distrib : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Icc x y →
      0 = (∫ t in x..y, movingWeakMass θ φ Y t * deriv ψ t) +
        ∫ t in x..y, movingWeakRHS α β θ u φ Y v t * ψ t

variable {I : Set ℝ} {η : ℝ → ℝ} {φ : X → ℝ} {Y v : ℝ → X}
  {θ : Scalar} {u : Vector} {α β q : ℝ}

theorem movingDrift_measurable (hu : Measurable (Function.uncurry u))
    (hφ : ContDiff ℝ ∞ φ) (hY : Measurable Y) (hv : Measurable v) :
    Measurable (Function.uncurry (movingDrift u φ Y v)) := by
  have h : Continuous (fun p : X × X => fderiv ℝ φ p.1 p.2) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  exact h.measurable.comp ((measurable_snd.sub (hY.comp measurable_fst)).prodMk
    (hu.sub (hv.comp measurable_fst)))

theorem movingMass_measurable (hθ : Measurable (Function.uncurry θ))
    (hφ : Continuous φ) (hY : Measurable Y) :
    Measurable (Function.uncurry (movingMass θ q φ Y)) := by
  have h : Measurable (fun p : (ℝ × ℝ) × X =>
      φ (p.2 - Y p.1.2) * |θ p.1.2 p.2 - p.1.1| ^ q) :=
    (hφ.measurable.comp (measurable_snd.sub (hY.comp measurable_fst.snd))).mul
      (((hθ.comp (measurable_fst.snd.prodMk measurable_snd)).sub measurable_fst.fst).norm.pow_const q)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem movingRHS_measurable (hθ : Measurable (Function.uncurry θ))
    (hu : Measurable (Function.uncurry u)) (hφ : ContDiff ℝ ∞ φ)
    (hY : Measurable Y) (hv : Measurable v) :
    Measurable (Function.uncurry (movingRHS α β θ u q φ Y v)) := by
  have ht : Measurable (fun p : (ℝ × ℝ) × X =>
      movingDrift u φ Y v p.1.2 p.2 * |θ p.1.2 p.2 - p.1.1| ^ q) :=
    ((movingDrift_measurable hu hφ hY hv).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (((hθ.comp (measurable_fst.snd.prodMk measurable_snd)).sub measurable_fst.fst).norm.pow_const q)
  have hS : Measurable (shiftSlope q) :=
    (measurable_const.mul measurable_id).mul (measurable_id.norm.pow_const (q - 2))
  have hL : Measurable len :=
    ((measurable_fst.pow_const (2 : ℕ)).add (measurable_snd.pow_const (2 : ℕ))).sqrt
  have hp : Measurable (fun p : (ℝ × ℝ) × X × X =>
      shiftPair q (φ (p.2.1 - Y p.1.2)) (φ (p.2.1 + p.2.2 - Y p.1.2))
        (θ p.1.2 p.2.1) (θ p.1.2 (p.2.1 + p.2.2)) p.1.1 *
      len p.2.2 ^ (-(2 + β))) := by
    have h₁ : Measurable (fun p : (ℝ × ℝ) × X × X => θ p.1.2 p.2.1) :=
      hθ.comp (measurable_fst.snd.prodMk measurable_snd.fst)
    have h₂ : Measurable (fun p : (ℝ × ℝ) × X × X => θ p.1.2 (p.2.1 + p.2.2)) :=
      hθ.comp (measurable_fst.snd.prodMk (measurable_snd.fst.add measurable_snd.snd))
    have h₃ : Measurable (fun p : (ℝ × ℝ) × X × X => Y p.1.2) :=
      hY.comp measurable_fst.snd
    exact ((h₁.sub h₂).mul
      (((hφ.continuous.measurable.comp (measurable_snd.fst.sub h₃)).mul
        (hS.comp (h₁.sub measurable_fst.fst))).sub
      ((hφ.continuous.measurable.comp ((measurable_snd.fst.add measurable_snd.snd).sub h₃)).mul
        (hS.comp (h₂.sub measurable_fst.fst))))).mul
      ((hL.comp measurable_snd.snd).pow_const (-(2 + β)))
  exact ht.stronglyMeasurable.integral_prod_right'.measurable.sub
    (measurable_const.mul hp.stronglyMeasurable.integral_prod_right'.measurable)

/-- Pulling back a spatial test along a smooth path preserves compact support
once the time variable is cut off. The path need not be bounded globally. -/
theorem movingTest_test (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ I) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hY : ContDiff ℝ ∞ Y) :
    test I (movingTest η φ Y) := by
  let T : Z → Z := fun p => (p.1, p.2 + Y p.1)
  have hT : Continuous T :=
    continuous_fst.prodMk (continuous_snd.add (hY.continuous.comp continuous_fst))
  have hK : IsCompact (T '' (tsupport η ×ˢ tsupport φ)) :=
    ((show IsCompact (tsupport η) from hηc).prod hc).image hT
  have hs : Function.support (movingTest η φ Y) ⊆ T '' (tsupport η ×ˢ tsupport φ) := by
    intro p hp
    have hm := mul_ne_zero_iff.mp (show η p.1 * φ (p.2 - Y p.1) ≠ 0 from hp)
    refine ⟨(p.1, p.2 - Y p.1), ⟨subset_tsupport η hm.1, subset_tsupport φ hm.2⟩, ?_⟩
    simp [T]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hK hs, ?_⟩
  · exact (hη.comp contDiff_fst).mul
      (hφ.comp (contDiff_snd.sub (hY.comp contDiff_fst)))
  · apply (closure_minimal hs hK.isClosed).trans
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hηI hp.1, mem_univ _⟩

/-- The path derivative cancels the translating part of the velocity. -/
theorem movingTest_fderiv (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (hY : ContDiff ℝ ∞ Y) (P : Z) (w : X) :
    fderiv ℝ (movingTest η φ Y) P (1, w) =
      φ (P.2 - Y P.1) * deriv η P.1 +
      fderiv ℝ φ (P.2 - Y P.1) (w - deriv Y P.1) * η P.1 := by
  have he := (hη.differentiable (by simp) P.1).hasDerivAt.hasFDerivAt.comp P hasFDerivAt_fst
  have hy := (hY.differentiable (by simp) P.1).hasDerivAt.hasFDerivAt.comp P hasFDerivAt_fst
  have hs := hasFDerivAt_snd.sub hy
  have hψ := (hφ.differentiable (by simp) (P.2 - Y P.1)).hasFDerivAt.comp P hs
  have h := congrArg (fun L : Z →L[ℝ] ℝ => L (1, w)) (he.mul hψ).fderiv
  apply h.trans
  simp [Function.comp_def, ContinuousLinearMap.comp_apply]
  ring

/-! A common integrand for the signed law and for every translated entropy.
The grouping of a pair as (time, space, increment) keeps its time integral
separate without changing either spatial measure. -/

def moveM (θ : Scalar) (φ : X → ℝ) (Y : ℝ → X) (F : ℝ → ℝ) (p : Z) : ℝ :=
  φ (p.2 - Y p.1) * F (θ p.1 p.2)

def moveA (θ : Scalar) (u : Vector) (φ : X → ℝ) (Y v : ℝ → X)
    (F : ℝ → ℝ) (p : Z) : ℝ :=
  movingDrift u φ Y v p.1 p.2 * F (θ p.1 p.2)

def moveP (β : ℝ) (θ : Scalar) (φ : X → ℝ) (Y : ℝ → X)
    (G : ℝ → ℝ) (p : ℝ × X × X) : ℝ :=
  let x := p.2.1
  let h := p.2.2
  let s := θ p.1 x
  let t := θ p.1 (x + h)
  (s - t) * (φ (x - Y p.1) * G s - φ (x + h - Y p.1) * G t) *
    len h ^ (-(2 + β))

def moveI (θ : Scalar) (φ : X → ℝ) (Y : ℝ → X) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, moveM θ φ Y F (t, x)

def moveJ (α β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ) (Y v : ℝ → X)
    (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x, moveA θ u φ Y v F (t, x)) - (α / 2) * ∫ z, moveP β θ φ Y G (t, z)

structure MovingData (β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ) (Y v : ℝ → X)
    (F G : ℝ → ℝ) (a b : ℝ) : Prop where
  mass : Integrable (moveM θ φ Y F) ((volume.restrict (Icc a b)).prod volume)
  adv : Integrable (moveA θ u φ Y v F) ((volume.restrict (Icc a b)).prod volume)
  pair : Integrable (moveP β θ φ Y G) ((volume.restrict (Icc a b)).prod volume)

def movingFunctional (α β : ℝ) (θ : Scalar) (u : Vector) (φ : X → ℝ)
    (Y v : ℝ → X) (F G : ℝ → ℝ) (a b : ℝ) (η : ℝ → ℝ) : ℝ :=
  (∫ p, moveM θ φ Y F p * deriv η p.1 + moveA θ u φ Y v F p * η p.1
      ∂(volume.restrict (Icc a b)).prod volume) -
    (α / 2) * ∫ p, moveP β θ φ Y G p * η p.1 ∂(volume.restrict (Icc a b)).prod volume

end PartialSQG
