/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Local regularity of bounded suitable lifts

Both plane and periodic fields can be described on the whole spatial
plane. The velocity uses a subtracted far kernel with a spatially
constant drift. The positive coefficient α includes the normalization
of the singular integral. Spatial kernels use Euclidean length. For
covering by space-time balls we use the equivalent product metric.
-/

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff
noncomputable section
namespace PartialSQG
abbrev X := ℝ × ℝ
abbrev Z := ℝ × X
abbrev Scalar := ℝ → X → ℝ
abbrev Vector := ℝ → X → X

def upperBoxLE {E : Type*} [MetricSpace E] (S : Set E) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    ∃ F : Finset E, S ⊆ ⋃ x ∈ F, Metric.ball x r ∧
                    (F.card : ℝ) * r ^ s ≤ 1

def zeroContentX (S : Set X) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    volume (Metric.thickening r S) ≤ ENNReal.ofReal (ε * r ^ (2 - d))

def holderAt (β : ℝ) (θ : Scalar) (P : Z) : Prop :=
  ∃ ρ γ C : ℝ, 0 < ρ ∧ 1 - β < γ ∧ γ < 1 ∧ 0 ≤ C ∧
    ∃ f : Scalar, Measurable (Function.uncurry f) ∧
      (∀ᵐ t ∂volume.restrict (Metric.ball P.1 ρ),
        ∀ᵐ x ∂volume.restrict (Metric.ball P.2 ρ), f t x = θ t x) ∧
      (∀ t ∈ Metric.ball P.1 ρ, ∀ x ∈ Metric.ball P.2 ρ,
        ∀ y ∈ Metric.ball P.2 ρ, |f t x - f t y| ≤ C * dist x y ^ γ)

def singular (I : Set ℝ) (β : ℝ) (θ : Scalar) : Set Z :=
  {P | P.1 ∈ I ∧ ¬ holderAt β θ P}

def trace (S : Set Z) (t : ℝ) : Set X := {x | (t,x) ∈ S}

def dimensionalConclusion (I : Set ℝ) (β : ℝ) (θ : Scalar) : Prop :=
  let S := singular I β θ
  Measure.hausdorffMeasure (5 - 3 * β) S = 0 ∧
    (∀ K : Set Z, IsCompact K → K ⊆ I ×ˢ univ →
       upperBoxLE (S ∩ K) (5 - 3 * β)) ∧
    (∀ᵐ t ∂volume.restrict I, ∀ K : Set X, IsCompact K →
       zeroContentX (trace S t ∩ K) (4 - 3 * β))

def len (h : X) : ℝ := Real.sqrt (h.1^2 + h.2^2)
def kernel (h : X) : X :=
  ((2 * Real.pi * (len h)^3)⁻¹ : ℝ) • (h.2,-h.1)
def nearK (h : X) : X := if len h < 1 then kernel h else 0
def farK (h : X) : X := kernel h - nearK h

def nearIntegrand (θ : Scalar) (t : ℝ) (x y : X) : X :=
  (θ t y - θ t x) • nearK (x-y)
def farIntegrand (θ : Scalar) (t : ℝ) (x y : X) : X :=
  θ t y • (farK (x-y) - farK (-y))

def graph (I : Set ℝ) (θ : Scalar) (u : Vector) (b : ℝ → X) : Prop :=
  ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂(volume : Measure X),
    Integrable (nearIntegrand θ t x) ∧ Integrable (farIntegrand θ t x) ∧
    u t x = b t + (∫ y : X, nearIntegrand θ t x y) +
                  (∫ y : X, farIntegrand θ t x y)

def shifted (P : Z) (h : X) : Z := (P.1,P.2+h)
def density (β : ℝ) (θ : Scalar) (P : Z) : ℝ≥0∞ :=
  ∫⁻ h : X, ENNReal.ofReal
    ((θ P.1 (P.2+h) - θ P.1 P.2)^2 * (len h) ^ (-(2+β)))

def boundedSlab (I : Set ℝ) (β : ℝ) (θ : Scalar) (b : ℝ → X) : Prop :=
  ∀ s t : ℝ, s < t → Icc s t ⊆ I →
    ∃ M : ℝ, 1 ≤ M ∧
     (∀ᵐ τ ∂volume.restrict (Icc s t), ‖b τ‖ ≤ M ∧
       ∀ᵐ x ∂(volume : Measure X), |θ τ x| ≤ M) ∧
     ∀ R : ℝ, 0 < R →
       (∫⁻ P in Icc s t ×ˢ Metric.ball (0 : X) R, density β θ P) < ⊤

def test (I : Set ℝ) (ψ : Z → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
  tsupport ψ ⊆ I ×ˢ (univ : Set X)

def flux (θ : Scalar) (u : Vector) (ψ : Z → ℝ)
    (F : ℝ → ℝ) (P : Z) : ℝ :=
  F (θ P.1 P.2) * fderiv ℝ ψ P (1,u P.1 P.2)

def pairTerm (β : ℝ) (θ : Scalar) (ψ : Z → ℝ)
    (G : ℝ → ℝ) (z : Z × X) : ℝ :=
  let P := z.1
  let h := z.2
  let v := θ P.1 P.2
  let w := θ P.1 (P.2+h)
  (v-w) * (ψ P * G v - ψ (shifted P h) * G w) *
     ((len h) ^ (-(2+β)))

def weakLaw (I : Set ℝ) (β α : ℝ) (θ : Scalar) (u : Vector) : Prop :=
  ∀ ψ : Z → ℝ, test I ψ →
    Integrable (flux θ u ψ id) ∧
    Integrable (pairTerm β θ ψ (fun _ => 1)) ∧
    (∫ P, flux θ u ψ id P) =
      (α/2) * ∫ z, pairTerm β θ ψ (fun _ => 1) z

def entropyLaw (I : Set ℝ) (β α q : ℝ) (θ : Scalar) (u : Vector) : Prop :=
  ∀ c : ℝ, ∀ ψ : Z → ℝ, test I ψ → (∀ P, 0 ≤ ψ P) →
    let F := fun v : ℝ => |v-c| ^ q
    let G := fun v : ℝ => q * (v-c) * |v-c| ^ (q-2)
    Integrable (flux θ u ψ F) ∧
    Integrable (pairTerm β θ ψ G) ∧
    (α/2) * (∫ z, pairTerm β θ ψ G z) ≤ ∫ P, flux θ u ψ F P

def incompressible (I : Set ℝ) (u : Vector) : Prop :=
  ∀ ψ : Z → ℝ, test I ψ →
    Integrable (fun P : Z => fderiv ℝ ψ P (0,u P.1 P.2)) ∧
    (∫ P : Z, fderiv ℝ ψ P (0,u P.1 P.2)) = 0

def suitableLift (I : Set ℝ) (β α : ℝ) (θ : Scalar) (u : Vector) : Prop :=
  Measurable (Function.uncurry θ) ∧ Measurable (Function.uncurry u) ∧
  (∃ b : ℝ → X, Measurable b ∧ boundedSlab I β θ b ∧ graph I θ u b) ∧
  incompressible I u ∧ weakLaw I β α θ u ∧
  entropyLaw I β α (4/(2-β)) θ u

def liftTheorem : Prop :=
  ∀ β α : ℝ, (2 : ℝ) / 3 ≤ β → β < 1 → 0 < α →
    ∀ I : Set ℝ, IsOpen I → Set.OrdConnected I →
      ∀ θ : Scalar, ∀ u : Vector, suitableLift I β α θ u →
        dimensionalConclusion I β θ

open Metric

def cBetaIntegrand (β : ℝ) (x : X) : ℝ :=
  (1 - Real.cos x.1) * len x ^ (-(2 + β))
def cBeta (β : ℝ) : ℝ := (∫ x : X, cBetaIntegrand β x)⁻¹

def viscousTheorem : Prop :=
    ∀ β ν : ℝ, (2 : ℝ) / 3 ≤ β → β < 1 → 0 < ν →
    ∀ I : Set ℝ, IsOpen I → Set.OrdConnected I →
      ∀ θ : Scalar, ∀ u : Vector, suitableLift I β (ν*cBeta β) θ u →
        dimensionalConclusion I β θ

def countTheorem : Prop :=
    ∀ {β α : ℝ} {I : Set ℝ} {θ : Scalar} {u : Vector} {F : Set Z},
    2/3 ≤ β → β < 1 → 0 < α → IsOpen I → OrdConnected I → suitableLift I β α θ u →
    IsCompact F → F ⊆ I ×ˢ univ →
    let K := singular I β θ ∩ F
    (∀ r : ℝ, 0 < r → coveringNumber r.toNNReal K ≠ ⊤) ∧
    Tendsto (fun r : ℝ => ((coveringNumber r.toNNReal K).toNat : ℝ) * r ^ (5-3*β) /
      Real.log (Real.exp 1 / r) ^ (3*β-2)) (𝓝[>] 0) (𝓝 0)

def sliceTheorem : Prop :=
    ∀ {β α : ℝ} {I : Set ℝ} {θ : Scalar} {u : Vector} {s : ℝ},
    2/3 ≤ β → β < 1 → 0 < α → IsOpen I → OrdConnected I → suitableLift I β α θ u →
    s < 4-2*β →
    Measure.hausdorffMeasure ((4-2*β-s)/β)
      {t ∈ I | ∃ K : Set X, IsCompact K ∧ ¬ zeroContentX (trace (singular I β θ) t ∩ K) s} = 0

/-! These placeholders are isolated Comparator inputs. -/
theorem moving_cylinders : liftTheorem := by sorry
theorem dissipative_sqg : viscousTheorem := by sorry
theorem covering_count : countTheorem := by sorry
theorem exceptional_times : sliceTheorem := by sorry

end PartialSQG
