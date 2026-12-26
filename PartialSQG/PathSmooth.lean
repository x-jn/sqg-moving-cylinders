/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Spec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! # Smooth approximants to absolutely continuous translations

Approximate the velocity on the closed time interval, then integrate the
approximants with the original initial value. The same integral controls
the derivative error and the position error at every time.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
open Set Filter Topology MeasureTheory
open scoped ContDiff

private theorem smooth_velocity {a b ε : ℝ} {v : ℝ → X}
    (hv : IntegrableOn v (Icc a b)) (hε : 0 < ε) :
    ∃ w : ℝ → X, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∫ t in Icc a b, ‖w t - v t‖) ≤ ε := by
  have h₁ : MemLp v 1 (volume.restrict (Icc a b)) := memLp_one_iff_integrable.mpr hv
  obtain ⟨w, hcompact, hw, hdist⟩ :=
    h₁.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hε
  refine ⟨w, hw, hcompact, ?_⟩
  have hm := (hw.continuous.integrableOn_Icc.sub hv).integrable.aestronglyMeasurable
  rw [eLpNorm_sub_comm, eLpNorm_one_eq_lintegral_eNorm hm] at hdist
  change (∫ t in Icc a b, ‖(w - v) t‖) ≤ ε
  rw [integral_norm_eq_lintegral_eNorm hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq
    (ENNReal.toReal_ofReal hε.le)

private theorem path_error {a b t : ℝ} {w v : ℝ → X}
    (hw : Continuous w) (hv : IntegrableOn v (Icc a b)) (ht : t ∈ Icc a b) (Y₀ : X) :
    dist (Y₀ + ∫ s in a..t, v s) (Y₀ + ∫ s in a..t, w s) ≤
      ∫ s in Icc a b, ‖w s - v s‖ := by
  have hs : Ioc a t ⊆ Icc a b := fun _ h => ⟨h.1.le, h.2.trans ht.2⟩
  have hi : IntegrableOn w (Icc a b) := hw.integrableOn_Icc
  rw [dist_comm, dist_eq_norm, add_sub_add_left_eq_sub,
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    ← integral_sub (hi.mono_set hs) (hv.mono_set hs)]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_mono_set (hi.sub hv).integrable.norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hs)

/-- The approximants start at the prescribed point and have compactly
supported velocity. Their derivative errors are genuine integrable functions. -/
theorem smooth_path_with_error {a b ε : ℝ} {v : ℝ → X}
    (hv : IntegrableOn v (Icc a b)) (Y₀ : X) (hε : 0 < ε) :
    ∃ Y : ℝ → X, ContDiff ℝ ∞ Y ∧ Y a = Y₀ ∧ HasCompactSupport (deriv Y) ∧
      IntegrableOn (deriv Y - v) (Icc a b) ∧
      (∫ t in Icc a b, ‖deriv Y t - v t‖) ≤ ε ∧
      ∀ t ∈ Icc a b, dist (Y₀ + ∫ s in a..t, v s) (Y t) ≤ ε := by
  obtain ⟨w, hw, hwc, he⟩ := smooth_velocity hv hε
  let Y := fun t => Y₀ + ∫ s in a..t, w s
  have hd (t : ℝ) : HasDerivAt Y (w t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable a t)
      hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hw.continuous.continuousAt).const_add Y₀
  have hy : deriv Y = w := funext (fun t => (hd t).deriv)
  refine ⟨Y, contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, hy.symm ▸ hw⟩,
    by simp [Y], ?_⟩
  rw [hy]
  exact ⟨hwc, hw.continuous.integrableOn_Icc.sub hv, he,
    fun t ht => (path_error hw.continuous hv ht Y₀).trans he⟩

/-- Joint uniform convergence of the translations and strong L¹
convergence of their velocities on an arbitrary closed time interval. -/
theorem smooth_path_approx {a b : ℝ} (_hab : a ≤ b) {v : ℝ → X}
    (hv : IntegrableOn v (Icc a b)) (Y₀ : X) :
    ∃ Y : ℕ → ℝ → X, (∀ n, ContDiff ℝ ∞ (Y n)) ∧
      TendstoUniformlyOn Y (fun t => Y₀ + ∫ s in a..t, v s) atTop (Icc a b) ∧
      Tendsto (fun n => ∫ t in Icc a b, ‖deriv (Y n) t - v t‖) atTop (𝓝 0) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose Y hs _ _ _ hd hu using fun n : ℕ =>
    smooth_path_with_error hv Y₀ (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  refine ⟨Y, hs, Metric.tendstoUniformlyOn_iff.mpr ?_, ?_⟩
  · intro ε hpos
    filter_upwards [hε.eventually (gt_mem_nhds hpos)] with n hn
    exact fun t ht => (hu n t ht).trans_lt hn
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => integral_nonneg fun _ => norm_nonneg _) hd

end PartialSQG
