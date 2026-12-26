/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.Euler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Approximate center trajectories with controlled endpoint compression

An interval may be traversed in either direction. The terminal map for
an arbitrary set of anchors is constructed with a common finite time mesh.
Position is frozen on each step. The time variable is integrated exactly.
-/

@[expose] public section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Interval
noncomputable section
namespace PartialSQG

/-- An integral form of the tolerance condition valid on the closed interval.
Velocities need no continuity in the time variable. -/
def EulerTrajectory (B : EulerDrift) (s t ε M : ℝ) (X : ℝ → EulerPoint) : Prop :=
  ContinuousOn X (uIcc s t) ∧ ∃ v : ℝ → EulerPoint,
    IntervalIntegrable v volume s t ∧
    (∀ r ∈ uIcc s t, X r - X s = ∫ u in s..r, v u) ∧
    ∀ᵐ r ∂volume.restrict (uIcc s t), ‖v r‖ ≤ M ∧ ‖v r - B r (X r)‖ ≤ ε

variable {B : EulerDrift} {D : EulerGradient} {s t u ε R M L : ℝ}
  {c x : EulerPoint} {X Y : ℝ → EulerPoint}

theorem EulerTrajectory.subinterval (h : EulerTrajectory B s t ε M X) {a b : ℝ}
    (hab : uIcc a b ⊆ uIcc s t) : EulerTrajectory B a b ε M X := by
  obtain ⟨hc,v,hv,he,hae⟩ := h
  refine ⟨hc.mono hab,v,hv.mono_set hab,?_,ae_restrict_of_ae_restrict_of_subset hab hae⟩
  intro r hr
  have ha := hab left_mem_uIcc
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hv.mono_set (uIcc_subset_uIcc_left ha)) (hv.mono_set (uIcc_subset_uIcc ha (hab hr)))
  rw [← he a ha, ← he r (hab hr)] at hsum
  rw [← sub_sub_sub_cancel_right (X r) (X a) (X s), ← hsum, add_sub_cancel_left]

theorem EulerTrajectory.displacement (h : EulerTrajectory B s t ε M X) :
    dist (X t) (X s) ≤ M * |t - s| := by
  obtain ⟨_,v,_,he,hae⟩ := h
  rw [dist_eq_norm, he t right_mem_uIcc]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc
    (hae.mono fun _ hv => hv.1))

theorem EulerTrajectory.lipschitz (h : EulerTrajectory B s t ε M X) (hM : 0 ≤ M) :
    LipschitzOnWith ⟨M,hM⟩ X (uIcc s t) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [Real.dist_eq]
  exact (h.subinterval (uIcc_subset_uIcc hb ha)).displacement

/-- In particular the approximation holds for the ordinary derivative
at almost every time, including for intervals traversed backward. -/
theorem EulerTrajectory.ae_derivative (h : EulerTrajectory B s t ε M X) :
    ∀ᵐ r ∂volume.restrict (uIcc s t), ∃ w : EulerPoint,
      HasDerivAt X w r ∧ ‖w‖ ≤ M ∧ ‖w - B r (X r)‖ ≤ ε := by
  obtain ⟨_,v,hv,he,hae⟩ := h
  filter_upwards [hae, ae_restrict_mem measurableSet_uIcc,
    ae_restrict_of_ae hv.ae_hasDerivAt_integral,
    ae_restrict_of_ae (volume.ae_ne s), ae_restrict_of_ae (volume.ae_ne t)]
    with r hvel hr hder hrs hrt
  refine ⟨v r, ?_, hvel⟩
  have hnb : uIcc s t ∈ 𝓝 r := by
    rcases mem_uIcc.mp hr with hst|hts
    · rw [uIcc_of_le (hst.1.trans hst.2)]
      exact Icc_mem_nhds (lt_of_le_of_ne hst.1 hrs.symm) (lt_of_le_of_ne hst.2 hrt)
    · rw [uIcc_of_ge (hts.1.trans hts.2)]
      exact Icc_mem_nhds (lt_of_le_of_ne hts.1 hrt.symm) (lt_of_le_of_ne hts.2 hrs)
  apply ((hder hr s left_mem_uIcc).add_const (X s)).congr_of_eventuallyEq
  filter_upwards [hnb] with a ha
  exact sub_eq_iff_eq_add.mp (he a ha)

/-- Freeze the initial position on one step. -/
theorem EulerBounds.trajectory_step (h : EulerBounds B D s t c R M L)
    (hx : dist x c + M * |t - s| < R) (herr : L * (M * |t - s|) ≤ ε) :
    ∃ X : ℝ → EulerPoint, X s = x ∧ X t = eulerStep B s t x ∧
      EulerTrajectory B s t ε M X := by
  have hm := h.speed_nonneg
  have hxin : x ∈ ball c R :=
    mem_ball.mpr ((le_add_of_nonneg_right (mul_nonneg hm (abs_nonneg _))).trans_lt hx)
  let X := fun r => eulerStep B s r x
  have hi := h.speed_int x hxin
  have hinit : X s = x := by simp [X, eulerStep, eulerShift]
  refine ⟨X,hinit,rfl,continuousOn_const.add
    (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc),fun r => B r x,
    hi,?_,?_⟩
  · intro r _
    rw [hinit, show X r = x + (∫ u in s..r, B u x) from rfl, add_sub_cancel_left]
  · filter_upwards [h.good, h.lipschitz, ae_restrict_mem measurableSet_uIcc] with r hr hl hr'
    have hd : ‖X r - x‖ ≤ M * |t - s| := by
      rw [show X r = x + eulerShift B s r x from rfl, add_sub_cancel_left]
      exact ((h.subinterval (uIcc_subset_uIcc_left hr')).shift_le hxin).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr') hm)
    have hball : X r ∈ ball c R := by
      apply mem_ball.mpr
      have htri := dist_triangle (X r) x c
      rw [dist_eq_norm (X r) x] at htri
      linarith only [hd,hx,htri]
    refine ⟨(hr x hxin).1,(hl _ hball _ hxin).trans ?_⟩
    rw [norm_sub_rev x (X r)]
    exact (mul_le_mul_of_nonneg_left hd h.lip_nonneg).trans herr

/-- Combine trajectories without ever sampling the velocity at the
joining time. All positions, including the join, satisfy the integral law. -/
theorem EulerTrajectory.join (hX : EulerTrajectory B s u ε M X)
    (hY : EulerTrajectory B u t ε M Y) (hu : u ∈ uIcc s t) (hXY : X u = Y u) :
    ∃ Z : ℝ → EulerPoint, EqOn Z X (uIcc s u) ∧ EqOn Z Y (uIcc u t) ∧
      EulerTrajectory B s t ε M Z := by
  classical
  obtain ⟨_,v,hv,hve,hva⟩ := hX
  obtain ⟨_,w,hw,hwe,hwa⟩ := hY
  let p : ℝ → EulerPoint := fun r => if r ∈ uIcc s u then v r else w r
  have hl : p =ᵐ[volume.restrict (uIcc s u)] v := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with r hr
    exact ite_eq_left hr
  have hr : p =ᵐ[volume.restrict (uIcc u t)] w := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc,
      ae_restrict_of_ae (volume.ae_ne u)] with r hr hne
    have hn : r ∉ uIcc s u := by
      intro hmem
      apply hne
      rcases mem_uIcc.mp hu with hu|hu
      · rw [uIcc_of_le hu.1] at hmem
        rw [uIcc_of_le hu.2] at hr
        exact le_antisymm hmem.2 hr.1
      · rw [uIcc_of_ge hu.2] at hmem
        rw [uIcc_of_ge hu.1] at hr
        exact le_antisymm hr.2 hmem.1
    exact ite_eq_right hn
  have hil := hv.congr_ae (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hl.symm)
  have hir := hw.congr_ae (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hr.symm)
  have hi := hil.trans hir
  let Z : ℝ → EulerPoint := fun r => (∫ a in s..r, p a) + X s
  have hleft (r) (h : r ∈ uIcc s u) : Z r = X r := by
    unfold Z
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset
        (uIoc_subset_uIcc.trans (uIcc_subset_uIcc_left h)) hl)]
    exact (sub_eq_iff_eq_add.mp (hve r h)).symm
  have hright (r) (h : r ∈ uIcc u t) : Z r = Y r := by
    have hj := hleft u right_mem_uIcc
    unfold Z at hj ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals hil
      (hir.mono_set (uIcc_subset_uIcc_left h)),
      intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset
          (uIoc_subset_uIcc.trans (uIcc_subset_uIcc_left h)) hr),
      add_comm (∫ a in s..u, p a), add_assoc, hj, hXY]
    exact (sub_eq_iff_eq_add.mp (hwe r h)).symm
  have hinit := hleft s left_mem_uIcc
  refine ⟨Z,fun {_} => hleft _,fun {_} => hright _,
    (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).add continuousOn_const,
    p,hi,?_,?_⟩
  · intro r _
    rw [hinit]
    exact add_sub_cancel_right _ _
  · apply ae_restrict_of_ae_restrict_of_subset
      (uIcc_subset_uIcc_union_uIcc (b := u))
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hl,hva,ae_restrict_mem measurableSet_uIcc] with r hp hv' hr'
      rw [hp,hleft r hr']
      exact hv'
    · filter_upwards [hr,hwa,ae_restrict_mem measurableSet_uIcc] with r hp hw' hr'
      rw [hp,hright r hr']
      exact hw'

theorem EulerTrajectory.reverse (h : EulerTrajectory B s t ε M X) :
    EulerTrajectory B t s ε M X := h.subinterval (uIcc_comm t s).subset

theorem EulerTrajectory.remaining_room {y : EulerPoint}
    (hX : EulerTrajectory B s u ε M X) (hu : u ∈ uIcc s t)
    (hx : X s = x) (hy : X u = y) (h : dist x c + M * |t - s| < R) :
    dist y c + M * |t - u| < R := by
  have hsum : |u - s| + |t - u| = |t - s| := by
    rcases mem_uIcc.mp hu with hl|hr
    · rw [abs_of_nonneg (sub_nonneg.mpr hl.1), abs_of_nonneg (sub_nonneg.mpr hl.2),
        abs_of_nonneg (sub_nonneg.mpr (hl.1.trans hl.2))]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hr.1),
        abs_of_nonpos (sub_nonpos.mpr (hr.1.trans hr.2))]
      ring
  have hd := hX.displacement
  rw [hx, hy] at hd
  rw [← hsum, mul_add] at h
  linarith only [h, hd, dist_triangle y x c]

/-- A fixed finite mesh. The loss factor is raised to the number of steps,
not to the number of anchor points. -/
theorem euler_mesh (n : ℕ) {h : ℝ} {S : Set EulerPoint}
    (hb : EulerBounds B D s (s + (n : ℝ) * h) c R M L)
    (hS : ∀ x ∈ S, dist x c + M * |(s + (n : ℝ) * h) - s| < R)
    (hL : L * |h| < 1) (herr : L * (M * |h|) ≤ ε) :
    ∃ F : EulerPoint → EulerPoint,
      (∀ A ⊆ S, (ENNReal.ofReal (1 - 2 * (L * |h|) ^ 2)) ^ n * volume A ≤
        volume (F '' A)) ∧
      ∀ x ∈ S, ∃ X : ℝ → EulerPoint, X s = x ∧ X (s + (n : ℝ) * h) = F x ∧
        EulerTrajectory B s (s + (n : ℝ) * h) ε M X := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
    refine ⟨id, by simp, ?_⟩
    intro y _
    refine ⟨fun _ => y,rfl,rfl,continuousOn_const,fun _ => 0,IntervalIntegrable.refl,?_,?_⟩
    · simp
    · simp [uIcc]
  | succ n ih =>
    let u := s + (n : ℝ) * h
    let t := s + ((n + 1 : ℕ) : ℝ) * h
    have hstep : t - u = h := by
      unfold t u
      push_cast
      ring
    have hu : u ∈ uIcc s t := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rcases le_total 0 h with hh|hh
      · exact mem_uIcc.mpr (.inl ⟨le_add_of_nonneg_right (mul_nonneg hn hh),
          sub_nonneg.mp (show 0 ≤ t - u by rwa [hstep])⟩)
      · exact mem_uIcc.mpr (.inr ⟨sub_nonpos.mp (show t - u ≤ 0 by rwa [hstep]),
          add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hn hh)⟩)
    have hb' := hb.subinterval (uIcc_subset_uIcc_left hu)
    have hb'' := hb.subinterval (uIcc_subset_uIcc_right hu)
    have hS' : ∀ x ∈ S, dist x c + M * |u - s| < R := fun x hx =>
      lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
        (abs_sub_left_of_mem_uIcc hu) hb.speed_nonneg) _) (hS x hx)
    obtain ⟨F,harea,hpath⟩ := ih hb' hS'
    have hnext : ∀ x ∈ S, dist (F x) c + M * |t - u| < R := by
      intro x hx
      obtain ⟨X,hx₀,hx₁,hX⟩ := hpath x hx
      exact hX.remaining_room hu hx₀ hx₁ (hS x hx)
    have hsubset : F '' S ⊆ ball c R := by
      rintro _ ⟨x,hx,rfl⟩
      exact mem_ball.mpr ((le_add_of_nonneg_right (mul_nonneg hb.speed_nonneg
        (abs_nonneg _))).trans_lt (hnext x hx))
    let G := eulerStep B u t
    refine ⟨G ∘ F,?_,?_⟩
    · intro A hA
      have hcomp := hb''.step_compression (by rwa [hstep])
        ((image_mono hA).trans hsubset)
      rw [hstep] at hcomp
      rw [pow_succ', mul_assoc, Set.image_comp]
      exact (mul_le_mul_right (harea A hA) _).trans hcomp
    · intro x hx
      obtain ⟨X,hx₀,hx₁,hX⟩ := hpath x hx
      obtain ⟨Y,hy₀,hy₁,hY⟩ := hb''.trajectory_step (hnext x hx)
        (show L * (M * |t - u|) ≤ ε by rwa [hstep])
      obtain ⟨Z,hz₀,hz₁,hZ⟩ := hX.join hY hu (hx₁.trans hy₀.symm)
      exact ⟨Z,(hz₀ left_mem_uIcc).trans hx₀,(hz₁ right_mem_uIcc).trans hy₁,hZ⟩

/-- Choose the mesh sufficiently fine for injectivity, the prescribed
velocity tolerance and a common area ratio at the two endpoints. -/
theorem euler_choose_mesh (s t L M : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ h : ℝ, s + (n : ℝ) * h = t ∧ L * |h| < 1 ∧
      L * (M * |h|) ≤ ε ∧
      ENNReal.ofReal (max (1/2) (1-ε)) ≤
        (ENNReal.ofReal (1 - 2 * (L * |h|)^2)) ^ n := by
  let δ := min (1/2) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max (1 : ℝ) (max (2 * (L * |t - s|)^2 / δ) (L * (M * |t - s|) / ε)))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  obtain ⟨hc,he⟩ := max_lt_iff.mp hn₂
  have hpos : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  let h := (t - s) / (n : ℝ)
  have hid : (n : ℝ) * h = t - s := mul_div_cancel₀ _ hpos.ne'
  have ha : (n : ℝ) * |h| = |t - s| := by
    rw [← hid, abs_mul, abs_of_pos hpos]
  have hcost : (n : ℝ) * (2 * (L * |h|)^2) ≤ δ := by
    apply le_of_mul_le_mul_left _ hpos
    rw [← ha] at hc
    linarith only [(div_lt_iff₀ hδ).mp hc]
  have hc₁ := hcost.trans (min_le_left _ _)
  have hc₂ := hcost.trans (min_le_right _ _)
  have hc' : 2 * (L * |h|)^2 ≤ 1/2 :=
    (le_mul_of_one_le_left (by positivity) hn₁.le).trans hc₁
  refine ⟨n,h,by rw [hid]; ring,?_,?_,?_⟩
  · nlinarith only [hc',sq_nonneg (L * |h| - 1)]
  · apply le_of_mul_le_mul_left _ hpos
    have he' := (div_lt_iff₀ hε).mp he
    rw [← ha] at he'
    linarith only [he']
  · have hp := one_add_mul_le_pow (a := -(2 * (L * |h|)^2)) (by linarith) n
    have hdet : 0 ≤ 1 - 2 * (L * |h|)^2 := by linarith
    rw [← ENNReal.ofReal_pow hdet]
    apply ENNReal.ofReal_le_ofReal
    rw [sub_eq_add_neg (1 : ℝ) (2 * (L * |h|)^2)]
    exact max_le (by linarith only [hp,hc₁]) (by linarith only [hp,hc₂])

/-- The same finite construction controls all subsets. Its maximum area
deficit goes to zero with the tolerance. -/
theorem euler_uniform (hb : EulerBounds B D s t c R M L) (hε : 0 < ε)
    {S : Set EulerPoint} (hS : ∀ x ∈ S, dist x c + M * |t - s| < R) :
    ∃ F : EulerPoint → EulerPoint,
      (∀ A ⊆ S, ENNReal.ofReal (max (1/2) (1-ε)) * volume A ≤ volume (F '' A)) ∧
      ∀ x ∈ S, ∃ X : ℝ → EulerPoint, X s = x ∧ X t = F x ∧
        EulerTrajectory B s t ε M X := by
  obtain ⟨n,h,he,hL,herr,harea⟩ := euler_choose_mesh s t L M hε
  have hm := euler_mesh (B := B) (D := D) (S := S) (s := s) (h := h)
    (c := c) (R := R) (M := M) (L := L) (ε := ε) n (by rwa [he]) (by rwa [he]) hL herr
  rw [he] at hm
  obtain ⟨F,hF,hpath⟩ := hm
  exact ⟨F,fun A hA => (mul_le_mul_left harea _).trans (hF A hA),hpath⟩

/-- Any bounded set of anchors with enough room for the paths has a
single approximate endpoint map. The compression guarantee holds even
if the original set is not measurable. -/
theorem euler_trajectories (hb : EulerBounds B D s t c R M L) (hε : 0 < ε)
    {S : Set EulerPoint} (hS : ∀ x ∈ S, dist x c + M * |t - s| < R) :
    ∃ F : EulerPoint → EulerPoint,
      (∀ T, MeasurableSet T → F '' S ⊆ T → volume S ≤ ENNReal.ofReal 2 * volume T) ∧
      ∀ x ∈ S, ∃ X : ℝ → EulerPoint, X s = x ∧ X t = F x ∧
        EulerTrajectory B s t ε M X := by
  obtain ⟨F,hF,hpath⟩ := euler_uniform hb hε hS
  refine ⟨F,?_,hpath⟩
  intro T _ hT
  have harea : 1 ≤ ENNReal.ofReal 2 * ENNReal.ofReal (max (1/2) (1-ε)) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [le_max_left (1/2 : ℝ) (1-ε)])
  have hcomp := mul_le_mul_left harea (volume S)
  rw [one_mul, mul_assoc] at hcomp
  exact hcomp.trans (mul_le_mul_right ((hF S Subset.rfl).trans (measure_mono hT)) _)

/-- Start at an interior time `s` of an interval `[a,b]`. Prescribe the
observation time `u` between `s` and `a`. The same path realizing the
compression bound at `u` stays admissible on the full interval. -/
theorem euler_trajectories_at {a b : ℝ} (hb : EulerBounds B D a b c R M L)
    (hs : s ∈ uIcc a b) (hu : u ∈ uIcc s a) (hε : 0 < ε)
    {S : Set EulerPoint} (ha : ∀ x ∈ S, dist x c + M * |a - s| < R)
    (hb' : ∀ x ∈ S, dist x c + M * |b - s| < R) :
    ∃ F : EulerPoint → EulerPoint,
      (∀ T, MeasurableSet T → F '' S ⊆ T → volume S ≤ ENNReal.ofReal 2 * volume T) ∧
      ∀ x ∈ S, ∃ X : ℝ → EulerPoint, X s = x ∧ X u = F x ∧
        EulerTrajectory B a b ε M X := by
  have hba := hb.subinterval (uIcc_subset_uIcc hs left_mem_uIcc)
  have hu' : ∀ x ∈ S, dist x c + M * |u - s| < R := fun x hx =>
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc hu) hb.speed_nonneg) _) (ha x hx)
  obtain ⟨F,hF,hpath⟩ := euler_trajectories
    (hba.subinterval (uIcc_subset_uIcc_left hu)) hε hu'
  have hnext : ∀ y ∈ F '' S, dist y c + M * |a - u| < R := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨X,hx₀,hx₁,hX⟩ := hpath x hx
    exact hX.remaining_room hu hx₀ hx₁ (ha x hx)
  obtain ⟨_,_,hback⟩ := euler_trajectories
    (hba.subinterval (uIcc_subset_uIcc_right hu)) hε hnext
  obtain ⟨_,_,hforward⟩ := euler_trajectories (hb.subinterval (uIcc_subset_uIcc_right hs)) hε hb'
  refine ⟨F,hF,?_⟩
  intro x hx
  obtain ⟨X,hx₀,hx₁,hX⟩ := hpath x hx
  obtain ⟨Y,hy₀,_,hY⟩ := hback (F x) (mem_image_of_mem _ hx)
  obtain ⟨Z,hzx,_,hZ⟩ := hX.join hY hu (hx₁.trans hy₀.symm)
  obtain ⟨W,hw₀,_,hW⟩ := hforward x hx
  have hzs := (hzx left_mem_uIcc).trans hx₀
  obtain ⟨P,hpz,_,hP⟩ := hZ.reverse.join hW hs (hzs.trans hw₀.symm)
  exact ⟨P,(hpz right_mem_uIcc).trans hzs,
    (hpz (by rwa [uIcc_comm])).trans ((hzx right_mem_uIcc).trans hx₁),hP⟩

end PartialSQG
