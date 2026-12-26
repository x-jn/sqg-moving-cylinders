/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An interior weighted maximum on a closed time slab

The time factor in the depth is quadratic. For β ≥ 1/2, its β-th power
is no larger than the available time. A finite left comparison works
at a terminal maximum and requires only an integrated evolution estimate.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Barrier
open Set Filter Topology MeasureTheory Metric

private def depth (t : ℝ) (x : X) : ℝ :=
  min 1 (min (24 - ‖x‖) ((t + 3/4)^2))

private theorem depth_bounds (t : ℝ) (x : X) :
    depth t x ≤ 1 ∧ depth t x ≤ 24 - ‖x‖ ∧ depth t x ≤ (t + 3/4)^2 :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
     (min_le_right _ _).trans (min_le_right _ _)⟩

private theorem cube_weight {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/12) :
    1 ≤ (1 - 2*z)^3 * (1 + 12*z) := by
  have ha : 1 - 6*z ≤ (1 - 2*z)^3 := by
    linarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 12 - 8*z by linarith)]
  calc
    1 ≤ (1 - 6*z)*(1 + 12*z) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)

private theorem time_weight {s t d : ℝ} {x : X}
    (hD : 0 < depth t x) (hd : 0 < d) (hdt : d ≤ t + 3/4)
    (hst : s ≤ t) (hs : t - s ≤ d/12) :
    0 < depth s x ∧ (depth t x)^3 ≤ (depth s x)^3 * (1 + 12*((t-s)/d)) := by
  let z := (t - s)/d
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hst) hd.le
  have hz' : z ≤ 1/12 := (div_le_iff₀ hd).mpr (by linarith)
  have hz₀ : 0 < 1 - 2*z := by linarith
  have hτ : 0 ≤ t + 3/4 := hd.le.trans hdt
  have hδ : t - s ≤ z * (t + 3/4) := by
    simpa [z, hd.ne'] using mul_le_mul_of_nonneg_left hdt hz
  obtain ⟨h1,h2,h3⟩ := depth_bounds t x
  have hsmall : (1 - 2*z) * depth t x ≤ depth t x :=
    mul_le_of_le_one_left hD.le (by linarith)
  have hbound : (1 - 2*z) * depth t x ≤ depth s x := by
    refine le_min (hsmall.trans h1) (le_min (hsmall.trans h2) ?_)
    apply (mul_le_mul_of_nonneg_left h3 hz₀.le).trans
    linarith only [mul_le_mul_of_nonneg_right hδ hτ, sq_nonneg (t-s)]
  have hpos := mul_pos hz₀ hD
  refine ⟨hpos.trans_le hbound, ?_⟩
  calc
    (depth t x)^3 ≤ (depth t x)^3 * ((1-2*z)^3*(1+12*z)) :=
      le_mul_of_one_le_right (by positivity) (cube_weight hz hz')
    _ = ((1-2*z)*depth t x)^3 * (1+12*z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hbound 3)
      (show 0 ≤ 1 + 12*z by positivity)

private theorem left_evolution {F L : ℝ → ℝ} {b t d E κ : ℝ}
    (ht : t ∈ Icc (-(3/4)) b) (hd : 0 < d) (hdt : d ≤ t + 3/4)
    (hc : ContinuousOn L (Icc (-(3/4)) b))
    (he : ∀ s ∈ Icc (-(3/4)) b, s ≤ t →
      F t - F s + (∫ u in s..t, L u) ≤ E * (t-s))
    (hcomp : ∀ s ∈ Icc (-(3/4)) b, s ≤ t → t - s ≤ d/12 →
      F s ≤ F t + κ * (t-s)) : L t - E ≤ κ := by
  by_contra! h
  obtain ⟨m, hm, hm'⟩ := exists_between (show E + κ < L t by linarith)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hc t ht)
    (L t - m) (sub_pos.mpr hm')
  let s := max (t-d/12) (t-δ/2)
  have hs₁ : t-d/12 ≤ s := le_max_left _ _
  have hs₂ : t-δ/2 ≤ s := le_max_right _ _
  have hst : s < t := max_lt (by linarith) (by linarith)
  have hs : s ∈ Icc (-(3/4)) b := ⟨by linarith, hst.le.trans ht.2⟩
  have hsub : Icc s t ⊆ Icc (-(3/4)) b := Icc_subset_Icc hs.1 ht.2
  have hlow (u : ℝ) (hu : u ∈ Icc s t) : m ≤ L u := by
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1,hu.2]
    have hval := hclose (hsub hu) hdist
    rw [Real.dist_eq, abs_lt] at hval
    linarith [hval.1]
  have hint := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => m)
    hst.le intervalIntegrable_const
    ((hc.mono hsub).intervalIntegrable_of_Icc hst.le) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith only [hint, he s hs hst.le, hcomp s hs hst.le (by linarith),
    mul_lt_mul_of_pos_right hm (sub_pos.mpr hst)]

private theorem time_at_max {F L : ℝ → ℝ} {b t β E : ℝ} {x : X}
    (hβ : 1/2 ≤ β) (ht : t ∈ Icc (-(3/4)) b)
    (hD : 0 < depth t x) (hp : 0 < F t)
    (hc : ContinuousOn L (Icc (-(3/4)) b))
    (he : ∀ s ∈ Icc (-(3/4)) b, s ≤ t →
      F t - F s + (∫ u in s..t, L u) ≤ E * (t-s))
    (hm : ∀ s ∈ Icc (-(3/4)) b, (depth s x)^3 * F s ≤ (depth t x)^3 * F t) :
    (depth t x)^β * (L t - E) ≤ 12*F t := by
  obtain ⟨h1,_,h3⟩ := depth_bounds t x
  let d := (depth t x)^β
  have hd : 0 < d := Real.rpow_pos_of_pos hD _
  have hdt : d ≤ t + 3/4 := by
    apply (Real.rpow_le_rpow_of_exponent_ge hD h1 hβ).trans
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨by linarith [ht.1], h3⟩
  rw [mul_comm, ← le_div_iff₀ hd]
  apply left_evolution ht hd hdt hc he
  intro s hs hst hs'
  obtain ⟨hds, hw⟩ := time_weight hD hd hdt hst hs'
  apply le_of_mul_le_mul_left _ (pow_pos hds 3)
  calc
    _ ≤ _ := hm s hs
    _ ≤ _ := mul_le_mul_of_nonneg_right hw hp.le
    _ = (depth s x)^3 * (F t + 12*F t/d*(t-s)) := by field_simp

private theorem space_at_max {H : X → ℝ} {x : X} {t : ℝ}
    (hD : 0 < depth t x) (hp : 0 < H x)
    (hm : ∀ y ∈ closedBall (0:X) 24, (depth t y)^3 * H y ≤ (depth t x)^3 * H x)
    (z : X) (hz : ‖z‖ < depth t x) :
    (depth t x - ‖z‖)^3 * H (x-z) ≤ (depth t x)^3 * H x := by
  obtain ⟨h1,h2,h3⟩ := depth_bounds t x
  have hlow := sub_pos.mpr hz
  have hs : depth t x - ‖z‖ ≤ 24 - ‖x-z‖ := by linarith [norm_sub_le x z]
  have hsub := sub_le_self (depth t x) (norm_nonneg z)
  have hw : depth t x - ‖z‖ ≤ depth t (x-z) :=
    le_min (hsub.trans h1) (le_min hs (hsub.trans h3))
  rcases le_total 0 (H (x-z)) with h|h
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlow.le hw 3) h).trans (hm _ ?_)
    rw [mem_closedBall, dist_zero_right]
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos hlow 3).le h).trans (by positivity)

/-- A positive interior value forces a space-time contact with quantitative
    left evolution and spatial comparison. The terminal time is included. -/
theorem maximum {H L : Scalar} {b β E r : ℝ} {y : X}
    (hβ : 1/2 ≤ β)
    (hH : ContinuousOn (Function.uncurry H) (Icc (-(3/4)) b ×ˢ univ))
    (hL : ∀ x ∈ ball (0:X) 24, ContinuousOn (fun t => L t x) (Icc (-(3/4)) b))
    (he : ∀ x ∈ ball (0:X) 24, ∀ s ∈ Icc (-(3/4)) b, ∀ t ∈ Icc (-(3/4)) b, s ≤ t →
      H t x - H s x + (∫ u in s..t, L u x) ≤ E * (t-s))
    (hr : r ∈ Icc (-(1/2)) b) (hy : ‖y‖ ≤ 16) (hp : 0 < H r y) :
    ∃ t ∈ Icc (-(3/4)) b, ∃ x ∈ ball (0:X) 24, ∃ D : ℝ,
      0 < D ∧ D ≤ 1 ∧ 0 < H t x ∧ H r y ≤ 4096*(D^3*H t x) ∧
      D^β*(L t x-E) ≤ 12*H t x ∧
      ∀ z : X, ‖z‖ < D → (D-‖z‖)^3 * H t (x-z) ≤ D^3 * H t x := by
  let S := Icc (-(3/4)) b ×ˢ closedBall (0:X) 24
  have hyS : (r,y) ∈ S := by
    refine ⟨⟨by linarith [hr.1], hr.2⟩, ?_⟩
    change y ∈ closedBall (0:X) 24
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hdc : Continuous (fun p : Z => (depth p.1 p.2)^3) := by
    unfold depth
    fun_prop
  obtain ⟨⟨t,x⟩, ⟨ht,hx⟩, hm⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0:X) 24)).exists_isMaxOn
      ⟨(r,y), hyS⟩ (hdc.continuousOn.mul (hH.mono (fun _ h => ⟨h.1,mem_univ _⟩)))
  have hm' (s : ℝ) (hs : s ∈ Icc (-(3/4)) b) (z : X) (hz : z ∈ closedBall (0:X) 24) :
      (depth s z)^3 * H s z ≤ (depth t x)^3 * H t x := hm (a := (s,z)) ⟨hs,hz⟩
  have hdy : 1/16 ≤ depth r y := by
    refine le_min (by norm_num) (le_min (by linarith) ?_)
    nlinarith [hr.1]
  have hw := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hdy 3) hp.le).trans (hm' r hyS.1 y hyS.2)
  have hpos : 0 < (depth t x)^3 * H t x := lt_of_lt_of_le (by positivity) hw
  change x ∈ closedBall (0:X) 24 at hx
  have hx' : ‖x‖ ≤ 24 := by simpa [mem_closedBall] using hx
  have hD₀ : 0 ≤ depth t x :=
    le_min (by norm_num) (le_min (by linarith) (sq_nonneg _))
  have hD : 0 < depth t x := hD₀.lt_of_ne (by
    intro hz
    simp [← hz] at hpos)
  have hpt := pos_of_mul_pos_right hpos (pow_pos hD 3).le
  have hball : x ∈ ball (0:X) 24 := by
    rw [mem_ball, dist_zero_right]
    linarith [(depth_bounds t x).2.1]
  refine ⟨t, ht, x, hball, depth t x, hD, (depth_bounds t x).1, hpt,
    by linarith only [hw], ?_, space_at_max hD hpt (hm' t ht)⟩
  exact time_at_max (F := fun s => H s x) (L := fun s => L s x)
    hβ ht hD hpt (hL x hball) (fun s hs => he x hball s hs t ht)
    (fun s hs => hm' s hs x hx)

end PartialSQG.Barrier
