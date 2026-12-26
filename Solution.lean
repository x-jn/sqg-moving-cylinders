/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG
import Mathlib.Tactic.Linarith

/-! # Partial regularity for suitable lifts -/
@[expose] public section
noncomputable section
namespace PartialSQG
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal

theorem moving_cylinders : liftTheorem := lift_theorem

theorem dissipative_sqg : viscousTheorem := by
  intro β ν hb hu hn
  exact lift_theorem β _ hb hu
    (mul_pos hn (cBeta_pos (by linarith only [hb]) (by linarith only [hu])))

theorem covering_count : countTheorem := by
  intro β α I θ u F hb hu hα ho hi hs hc hsub
  exact singular_coveringNumber_log hb hu hα ho hi hs hc hsub

theorem exceptional_times : sliceTheorem := by
  intro β α I θ u s hb hu hα ho hi hs hexp
  exact singular_exceptional_times hb hu hα ho hi hs hexp

end PartialSQG
