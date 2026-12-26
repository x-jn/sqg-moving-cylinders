import Solution
import Mathlib.Tactic.NormNum
open PartialSQG Set MeasureTheory
open scoped Topology ENNReal

namespace LiftAcceptance
theorem exact_spec : PartialSQG.liftTheorem := PartialSQG.moving_cylinders

theorem three_quarters {θ : Scalar} {u : PartialSQG.Vector}
    (hs : suitableLift (Ioo (-1) 1) (3/4) 5 θ u) :
    let S := singular (Ioo (-1) 1) (3/4) θ
    Measure.hausdorffMeasure (11/4) S = 0 ∧
      (∀ K : Set Z, IsCompact K → K ⊆ Ioo (-1:ℝ) 1 ×ˢ univ → upperBoxLE (S ∩ K) (11/4)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1:ℝ) 1), ∀ K : Set X, IsCompact K →
       zeroContentX (trace S t ∩ K) (7/4)) := by
  have h := dimensionalConclusion_of_suitable (by norm_num) (by norm_num) (by norm_num)
    isOpen_Ioo ordConnected_Ioo hs
  unfold dimensionalConclusion at h
  norm_num at h ⊢
  exact h

theorem two_thirds {θ : Scalar} {u : PartialSQG.Vector}
    (hs : suitableLift (Ioi 0) (2/3) 1 θ u) :
    Measure.hausdorffMeasure 3 (singular (Ioi 0) (2/3) θ) = 0 := by
  have h := (dimensionalConclusion_of_suitable (by norm_num) (by norm_num) (by norm_num)
    isOpen_Ioi ordConnected_Ioi hs).1
  norm_num at h
  exact h

#print axioms exact_spec
#print axioms three_quarters
#print axioms two_thirds
#print axioms PartialSQG.Iteration.chartSize.interior
#print axioms PartialSQG.Iteration.seedShift_bound
#print axioms PartialSQG.Iteration.seed_of_symmetric_chart
#print axioms PartialSQG.Iteration.pathsThrough_slab
#print axioms PartialSQG.Iteration.holderAt_of_symmetric_chart
#print axioms PartialSQG.Iteration.criterion_of_symmetric
#print axioms PartialSQG.Iteration.initial_normalized_entropy
#print axioms PartialSQG.Iteration.initial_chart_of_trajectory
#print axioms PartialSQG.Iteration.symmetricTest_of_suitable
#print axioms PartialSQG.Iteration.coarseTube_of_charts
#print axioms PartialSQG.coarseTube_of_suitable
#print axioms PartialSQG.lift_theorem
#print axioms PartialSQG.dimensionalConclusion_of_suitable

end LiftAcceptance

theorem witness_large (ν c : ℝ) (hν : 0 < ν) :
    0 < ν*cBeta (3/4) ∧
    suitableLift univ (3/4) (ν*cBeta (3/4)) (fun _ _ => c) (fun t _ => (t,-t)) ∧
    singular univ (3/4) (fun _ _ => c) = ∅ := by
  exact ⟨mul_pos hν (cBeta_pos (by norm_num) (by norm_num)),
    suitableLift_constant_continuous _ _ _ _ (continuous_id.prodMk continuous_id.neg),
    singular_constant _ (by norm_num) _⟩
example : suitableLift univ (3/4) 1 (fun _ _ => 0) (fun _ _ => 0) :=
  suitableLift_constant _ _ _ _ _
#print axioms graph_constant
#print axioms incompressible_uniform
#print axioms incompressible.constant_weakLaw
#print axioms incompressible.constant_entropyLaw
#print axioms suitableLift_constant_uniform
#print axioms suitableLift_constant_continuous
#print axioms suitableLift_constant
#print axioms suitableLift_nonempty
#print axioms singular_constant
#print axioms witness_large


example {θ : Scalar} {u : PartialSQG.Vector} {ν : ℝ} (hn : 0 < ν)
    (hs : suitableLift (Ioi 0) (3/4) (ν*cBeta (3/4)) θ u) :
    Measure.hausdorffMeasure (11/4) (singular (Ioi 0) (3/4) θ) = 0 := by
  have h := (dissipative_sqg _ _ (by norm_num) (by norm_num) hn _ isOpen_Ioi
    ordConnected_Ioi _ _ hs).1
  norm_num at h
  exact h

#print axioms PartialSQG.cBeta_pos
#print axioms PartialSQG.moving_cylinders
#print axioms PartialSQG.dissipative_sqg
#print axioms PartialSQG.covering_count
#print axioms PartialSQG.exceptional_times
