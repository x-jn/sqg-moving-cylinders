/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.EulerPath
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Choose

/-!
# Exact integral trajectories and endpoint area

The argument uses only spatial differentiability with a uniform bound,
and measurability in time. The approximate trajectories converge directly,
and the endpoint area estimate passes to arbitrary images by outer regularity.
-/

@[expose] public section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Interval
noncomputable section
namespace PartialSQG

variable {B : EulerDrift} {D : EulerGradient} {s t u ε η R M L : ℝ}
  {c x : EulerPoint} {X Y : ℝ → EulerPoint}

theorem EulerTrajectory.inside (hX : EulerTrajectory B s t ε M X)
    (hm : 0 ≤ M) (hx : dist (X s) c + M * |t - s| < R) :
    MapsTo X (uIcc s t) (ball c R) := by
  intro r hr
  have hd := (hX.subinterval (uIcc_subset_uIcc_left hr)).displacement
  have hlen := mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hm
  exact mem_ball.mpr (by linarith only [hx,hd,hlen,dist_triangle (X r) (X s) c])

theorem EulerBounds.compare_short (hb : EulerBounds B D s t c R M L)
    (hlen : L * |t - s| ≤ 1/2) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hX : EulerTrajectory B s t ε M X) (hY : EulerTrajectory B s t η M Y)
    (hx : MapsTo X (uIcc s t) (ball c R)) (hy : MapsTo Y (uIcc s t) (ball c R)) :
    dist (X t) (Y t) ≤ 2 * (1 + |t - s|) * (dist (X s) (Y s) + ε + η) := by
  have hc : ContinuousOn (fun r => dist (X r) (Y r)) (uIcc s t) := by
    simp_rw [dist_eq_norm]
    exact (hX.1.sub hY.1).norm
  obtain ⟨u,hu,hu'⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
  apply le_trans (hu' right_mem_uIcc)
  obtain ⟨_,v,hv,hve,hva⟩ := hX
  obtain ⟨_,w,hw,hwe,hwa⟩ := hY
  have hlen' : ‖(X u - X s) - (Y u - Y s)‖ ≤
      (ε + η + L * dist (X u) (Y u)) * |t - s| := by
    rw [hve u hu,hwe u hu,← intervalIntegral.integral_sub
      (hv.mono_set (uIcc_subset_uIcc_left hu)) (hw.mono_set (uIcc_subset_uIcc_left hu))]
    have hl := hb.lip_nonneg
    apply le_trans _ (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu)
      (show 0 ≤ ε + η + L * dist (X u) (Y u) by positivity))
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    apply ae_imp_of_ae_restrict
    apply ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_uIcc_left hu))
    filter_upwards [hva,hwa,hb.lipschitz,ae_restrict_mem measurableSet_uIcc]
      with r hv' hw' hlip hr
    rw [← dist_eq_norm]
    have h₁ := hv'.2
    have h₂ := hw'.2
    have h₃ := hlip _ (hy hr) _ (hx hr)
    rw [← dist_eq_norm] at h₁ h₂
    rw [← dist_eq_norm,← dist_eq_norm] at h₃
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (hu' hr) hl,
      dist_triangle (v r) (B r (X r)) (w r),
      dist_triangle_right (B r (X r)) (w r) (B r (Y r))]
  have hnorm := norm_sub_norm_le (X u - Y u) (X s - Y s)
  rw [sub_sub_sub_comm, ← dist_eq_norm (X u) (Y u), ← dist_eq_norm (X s) (Y s)] at hnorm
  change dist (X u) (Y u) ≤ _
  linarith only [hlen',hnorm,mul_le_mul_of_nonneg_right hlen (dist_nonneg (x := X u) (y := Y u)),
    mul_nonneg (dist_nonneg (x := X s) (y := Y s)) (abs_nonneg (t-s)), hε,hη]

theorem EulerBounds.stability (hb : EulerBounds B D s t c R M L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : ℝ → EulerPoint} {ε η : ℝ},
      0 ≤ ε → 0 ≤ η → EulerTrajectory B s t ε M X → EulerTrajectory B s t η M Y →
      MapsTo X (uIcc s t) (ball c R) → MapsTo Y (uIcc s t) (ball c R) →
      dist (X t) (Y t) ≤ C * (dist (X s) (Y s) + ε + η) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 * (L * |t - s|)) (show (1 : ℝ) < 2 by norm_num)
  induction n generalizing s t with
  | zero =>
    rw [pow_zero] at hn
    exact ⟨2 * (1 + |t - s|),by positivity,fun {_ _ _ _} => hb.compare_short (by linarith)⟩
  | succ n ih =>
    let u := (s + t) / 2
    have hu : u ∈ uIcc s t := by
      rcases le_total s t with h|h
      · exact mem_uIcc.mpr (.inl (by unfold u; constructor <;> linarith))
      · exact mem_uIcc.mpr (.inr (by unfold u; constructor <;> linarith))
    rw [pow_succ] at hn
    have hp : 2 * (L * |(t - s) / 2|) < 2^n := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith only [hn]
    have hl := uIcc_subset_uIcc_left hu
    have hr := uIcc_subset_uIcc_right hu
    obtain ⟨C,hC,hleft⟩ := ih (hb.subinterval hl)
      (by rwa [show u - s = (t-s)/2 by unfold u; ring])
    obtain ⟨K,hK,hright⟩ := ih (hb.subinterval hr)
      (by rwa [show t - u = (t-s)/2 by unfold u; ring])
    refine ⟨K * (C+1),by positivity,?_⟩
    intro X Y ε η hε hη hX hY hx hy
    have hl' := hleft hε hη (hX.subinterval hl) (hY.subinterval hl)
      (hx.mono_left hl) (hy.mono_left hl)
    apply (hright hε hη (hX.subinterval hr) (hY.subinterval hr)
      (hx.mono_left hr) (hy.mono_left hr)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    linarith only [hl',dist_nonneg (x := X s) (y := Y s)]

theorem EulerBounds.endpoint_unique (hb : EulerBounds B D s t c R M L)
    (hX : EulerTrajectory B s t 0 M X) (hY : EulerTrajectory B s t 0 M Y)
    (hx : MapsTo X (uIcc s t) (ball c R)) (hy : MapsTo Y (uIcc s t) (ball c R))
    (he : X s = Y s) : X t = Y t := by
  obtain ⟨C,_,hC⟩ := hb.stability
  have h := hC le_rfl le_rfl hX hY hx hy
  simpa [he] using h

theorem EulerBounds.tendsto_positions (hb : EulerBounds B D s t c R M L)
    {e : ℕ → ℝ} {Z : ℕ → ℝ → EulerPoint} (he : ∀ n, 0 ≤ e n) (he' : Tendsto e atTop (𝓝 0))
    (hZ : ∀ n, EulerTrajectory B s t (e n) M (Z n)) (hz : ∀ n, Z n s = x)
    (hroom : dist x c + M * |t - s| < R) :
    ∃ X : ℝ → EulerPoint, X s = x ∧
      (∀ r ∈ uIcc s t, Tendsto (fun n => Z n r) atTop (𝓝 (X r))) ∧
      MapsTo X (uIcc s t) (ball c R) := by
  have hb' n := (hZ n).inside (c := c) (R := R) hb.speed_nonneg (by rwa [hz])
  let X r := limUnder atTop (fun n => Z n r)
  have hlim (r : ℝ) (hr : r ∈ uIcc s t) : Tendsto (fun n => Z n r) atTop (𝓝 (X r)) := by
    suffices h : CauchySeq (fun n => Z n r) by
      obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete h
      rwa [show X r = y from hy.limUnder_eq]
    have hsub := uIcc_subset_uIcc_left hr
    obtain ⟨C,_,hC⟩ := (hb.subinterval hsub).stability
    have hnull : Tendsto (fun n => C * e n) atTop (𝓝 0) := by
      simpa only [mul_zero] using he'.const_mul C
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hnull.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨N,?_⟩
    intro m hm n hn
    have hmn := hC (he m) (he n) ((hZ m).subinterval hsub) ((hZ n).subinterval hsub)
      ((hb' m).mono_left hsub) ((hb' n).mono_left hsub)
    rw [hz,hz,dist_self,zero_add,mul_add] at hmn
    exact hmn.trans_lt ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves δ))
  refine ⟨X,tendsto_nhds_unique (hlim s left_mem_uIcc) (by simp [hz]),hlim,?_⟩
  intro r hr
  have hd : dist (X r) x ≤ M * |t - s| := by
    refine le_of_tendsto' ((hlim r hr).dist tendsto_const_nhds) fun n => ?_
    have h := ((hZ n).subinterval (uIcc_subset_uIcc_left hr)).displacement
    rw [hz] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hb.speed_nonneg)
  exact mem_ball.mpr (by linarith only [hd, hroom, dist_triangle (X r) x c])

theorem EulerBounds.tendsto_trajectory (hb : EulerBounds B D s t c R M L)
    {e : ℕ → ℝ} {Z : ℕ → ℝ → EulerPoint} (he : Tendsto e atTop (𝓝 0))
    (hZ : ∀ n, EulerTrajectory B s t (e n) M (Z n))
    (hlim : ∀ r ∈ uIcc s t, Tendsto (fun n => Z n r) atTop (𝓝 (X r)))
    (hx : MapsTo X (uIcc s t) (ball c R)) :
    EulerTrajectory B s t 0 M X := by
  choose v hv heq hv' using fun n => (hZ n).2
  let w r := B r (X r)
  have hw : ∀ᵐ r ∂volume.restrict (uIcc s t), ‖w r‖ ≤ M := by
    filter_upwards [hb.good,ae_restrict_mem measurableSet_uIcc] with r hr hmem
    exact (hr _ (hx hmem)).1
  have ht : ∀ᵐ r ∂volume.restrict (uIcc s t), Tendsto (fun n => v n r) atTop (𝓝 (w r)) := by
    filter_upwards [hb.good,ae_restrict_mem measurableSet_uIcc,ae_all_iff.mpr hv']
      with r hr hmem hw'
    have hB := ((hr _ (hx hmem)).2.1.continuousAt.tendsto).comp (hlim r hmem)
    have hvlim : Tendsto (fun n => v n r - B r (Z n r)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hw' n).2) he
    simpa only [Function.comp_def,sub_add_cancel,zero_add,w] using hvlim.add hB
  have hi : IntervalIntegrable w volume s t := by
    refine (intervalIntegrable_const (c := M)).mono_fun' ?_
      (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hw)
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hv n).def'.aestronglyMeasurable)
      (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc ht)
  have hi' (r) (hr : r ∈ uIcc s t) : X r - X s = ∫ a in s..r, w a := by
    apply tendsto_nhds_unique ((hlim r hr).sub (hlim s left_mem_uIcc))
    simp_rw [fun n => heq n r hr]
    have hsub := uIoc_subset_uIcc.trans (uIcc_subset_uIcc_left hr)
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (.of_forall fun n => ((hv n).mono_set (uIcc_subset_uIcc_left hr)).def'.aestronglyMeasurable)
      (.of_forall fun n => ae_imp_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset hsub ((hv' n).mono fun _ h => h.1)))
      intervalIntegrable_const (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub ht))
  refine ⟨?_,w,hi,hi',hw.mono (fun _ h => ⟨h,by simp [w]⟩)⟩
  exact ((intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).add
    continuousOn_const).congr (fun r hr => sub_eq_iff_eq_add.mp (hi' r hr))

/-- Area lower bounds for pointwise limits, including arbitrary anchor sets.
The approximating maps need not be measurable. -/
theorem euler_area_limit {S : Set EulerPoint} {q : ℕ → ℝ≥0∞}
    {F : ℕ → EulerPoint → EulerPoint} {G : EulerPoint → EulerPoint}
    (hq : Tendsto q atTop (𝓝 1))
    (hF : ∀ n, ∀ A ⊆ S, q n * volume A ≤ volume (F n '' A))
    (hG : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    volume S ≤ volume (G '' S) := by
  rw [Set.measure_eq_iInf_isOpen (G '' S)]
  refine le_iInf fun T => le_iInf fun hT => le_iInf fun ht => ?_
  let A (n : ℕ) := {x | x ∈ S ∧ ∀ k ≥ n, F k x ∈ T}
  have hm : Monotone A :=
    fun _ _ h _ hx => ⟨hx.1, fun k hk => hx.2 k (h.trans hk)⟩
  have hcover : S ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1
      ((hG x hx).eventually (ht.mem_nhds (hT (mem_image_of_mem G hx))))
    exact mem_iUnion.mpr ⟨n,hx,hn⟩
  apply (measure_mono hcover).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  have hlim := ENNReal.Tendsto.mul hq (.inl one_ne_zero)
    (tendsto_const_nhds (x := volume (A n))) (.inr ENNReal.one_ne_top)
  rw [one_mul] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with k hk
  apply (hF k _ (show A n ⊆ S from fun _ hx => hx.1)).trans
  exact measure_mono (image_subset_iff.mpr fun x hx => hx.2 k hk)

/-- A common endpoint map of exact integral trajectories with no loss of
area. The only size restriction prevents paths from leaving the spatial ball. -/
theorem euler_exact_lower (hb : EulerBounds B D s t c R M L)
    {S : Set EulerPoint} (hS : ∀ x ∈ S, dist x c + M * |t - s| < R) :
    ∃ F : EulerPoint → EulerPoint,
      (∀ A ⊆ S, volume A ≤ volume (F '' A)) ∧
      ∀ x ∈ S, ∃ X : ℝ → EulerPoint, X s = x ∧ X t = F x ∧
        EulerTrajectory B s t 0 M X := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have he' : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF hpath using fun n => euler_uniform hb (he n) hS
  let G (x : EulerPoint) := limUnder atTop fun n => F n x
  have hend (x) (hx : x ∈ S) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) ∧
      ∃ X : ℝ → EulerPoint, X s = x ∧ X t = G x ∧ EulerTrajectory B s t 0 M X := by
    choose Z hz hzt hZ using fun n => hpath n x hx
    obtain ⟨X,hinit,hlim,hin⟩ := hb.tendsto_positions (fun n => (he n).le) he' hZ hz (hS x hx)
    have ht : Tendsto (fun n => F n x) atTop (𝓝 (X t)) := by
      simpa only [hzt] using hlim t right_mem_uIcc
    have hGt : G x = X t := ht.limUnder_eq
    exact ⟨hGt.symm ▸ ht,X,hinit,hGt.symm,hb.tendsto_trajectory he' hZ hlim hin⟩
  let q n := ENNReal.ofReal (1 - e n)
  have hq : Tendsto q atTop (𝓝 1) := by
    have h₁ : Tendsto (fun n => 1 - e n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he'
    simpa only [ENNReal.ofReal_one,q,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp h₁
  refine ⟨G,?_,fun x hx => (hend x hx).2⟩
  intro A hA
  refine euler_area_limit hq (F := F) ?_ (fun x hx => (hend x (hA hx)).1)
  intro n U hU
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _).trans
    (hF n U (hU.trans hA))

variable {S : Set EulerPoint} {Z : EulerPoint → ℝ → EulerPoint}

/-- The global room condition can be replaced by staying in the ball on
each short step. The estimate is uniform over arbitrary index sets. -/
private theorem EulerBounds.area_step (hb : EulerBounds B D s t c R M L)
    (hz : ∀ x ∈ S, EulerTrajectory B s t 0 M (Z x))
    (hin : ∀ x ∈ S, MapsTo (Z x) (uIcc s t) (ball c R))
    (hroom : ∀ x ∈ S, dist (Z x s) c + M * |t - s| < R) :
    volume ((fun x => Z x s) '' S) ≤ volume ((fun x => Z x t) '' S) := by
  let A := (fun x => Z x s) '' S
  have ha : ∀ y ∈ A, dist y c + M * |t - s| < R := by
    rintro _ ⟨x,hx,rfl⟩
    exact hroom x hx
  obtain ⟨F,hF,hpath⟩ := euler_exact_lower hb ha
  apply (hF A Subset.rfl).trans
  apply measure_mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨Y,hy₀,hy₁,hY⟩ := hpath (Z x s) (mem_image_of_mem _ hx)
  have hy := hY.inside (R := R) (c := c) hb.speed_nonneg (by rw [hy₀]; exact hroom x hx)
  exact ⟨x,hx,(hb.endpoint_unique (hz x hx) hY (hin x hx) hy hy₀.symm).trans hy₁⟩

private theorem EulerBounds.area_uniform (hb : EulerBounds B D s t c R M L)
    (hz : ∀ x ∈ S, EulerTrajectory B s t 0 M (Z x)) {ρ : ℝ} (hρ : 0 < ρ)
    (hin : ∀ x ∈ S, ∀ r ∈ uIcc s t, dist (Z x r) c + ρ < R) :
    volume ((fun x => Z x s) '' S) ≤ volume ((fun x => Z x t) '' S) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M * |t - s| / ρ) (show (1 : ℝ) < 2 by norm_num)
  replace hn := (div_lt_iff₀ hρ).mp hn
  induction n generalizing s t with
  | zero =>
    rw [pow_zero, one_mul] at hn
    refine hb.area_step hz ?_ ?_
    · exact fun x hx r hr => mem_ball.mpr (by linarith only [hρ,hin x hx r hr])
    · exact fun x hx => by linarith only [hin x hx s left_mem_uIcc, hn]
  | succ n ih =>
    let u := (s + t) / 2
    have hu : u ∈ uIcc s t := by
      rcases le_total s t with h|h
      · exact mem_uIcc.mpr (.inl (by unfold u; constructor <;> linarith))
      · exact mem_uIcc.mpr (.inr (by unfold u; constructor <;> linarith))
    rw [pow_succ] at hn
    have hp : M * |(t - s) / 2| < 2^n * ρ := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith only [hn]
    have hl := uIcc_subset_uIcc_left hu
    have hr := uIcc_subset_uIcc_right hu
    refine le_trans (ih (hb.subinterval hl) (fun x hx => (hz x hx).subinterval hl)
      (fun x hx r h => hin x hx r (hl h)) ?_) (ih (hb.subinterval hr)
      (fun x hx => (hz x hx).subinterval hr) (fun x hx r h => hin x hx r (hr h)) ?_)
    · rwa [show u - s = (t-s)/2 by unfold u; ring]
    · rwa [show t - u = (t-s)/2 by unfold u; ring]

private theorem EulerBounds.area_lower (hb : EulerBounds B D s t c R M L)
    (hz : ∀ x ∈ S, EulerTrajectory B s t 0 M (Z x))
    (hin : ∀ x ∈ S, MapsTo (Z x) (uIcc s t) (ball c R)) :
    volume ((fun x => Z x s) '' S) ≤ volume ((fun x => Z x t) '' S) := by
  let A (n : ℕ) := {x | x ∈ S ∧ ∀ r ∈ uIcc s t, dist (Z x r) c + 1 / ((n : ℝ) + 1) < R}
  have hm : Monotone A := by
    intro m n h x hx
    refine ⟨hx.1, fun r hr => ?_⟩
    exact lt_of_le_of_lt (add_le_add_right
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
        (add_le_add_left (Nat.cast_le.mpr h) _)) _) (hx.2 r hr)
  have hcover : S ⊆ ⋃ n, A n := by
    intro x hx
    have hc : ContinuousOn (fun r => dist (Z x r) c) (uIcc s t) := by
      simp_rw [dist_eq_norm]
      exact ((hz x hx).1.sub continuousOn_const).norm
    obtain ⟨u,hu,hu'⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr (mem_ball.mp (hin x hx hu))))).exists
    exact mem_iUnion.mpr ⟨n,hx,fun r hr => add_lt_of_lt_sub_left
      (hn.trans_le (sub_le_sub_left (hu' hr) _))⟩
  apply (measure_mono (image_mono (f := fun x => Z x s) hcover)).trans
  rw [image_iUnion, Monotone.measure_iUnion (show Monotone
      (fun n => (fun x => Z x s) '' A n) from fun _ _ h => image_mono (hm h))]
  refine iSup_le fun n => ?_
  have hs : A n ⊆ S := fun _ hx => hx.1
  exact (hb.area_uniform (fun x hx => hz x (hs hx)) (by positivity : 0 < 1 / ((n : ℝ)+1))
    (fun _ hx => hx.2)).trans (measure_mono (image_mono hs))

/-- Exact conservation of outer area with only a pointwise room assumption.
Reversal costs no regularity in time. -/
theorem EulerBounds.area (hb : EulerBounds B D s t c R M L)
    (hz : ∀ x ∈ S, EulerTrajectory B s t 0 M (Z x))
    (hin : ∀ x ∈ S, MapsTo (Z x) (uIcc s t) (ball c R)) :
    volume ((fun x => Z x s) '' S) = volume ((fun x => Z x t) '' S) := by
  apply le_antisymm (hb.area_lower hz hin)
  have hsub := (uIcc_comm t s).subset
  exact (hb.subinterval hsub).area_lower (fun x hx => (hz x hx).reverse)
    (fun x hx => (hin x hx).mono_left hsub)

/-- Exact trajectories from an interior anchor time. One family works at
all observation times and preserves the outer area of every anchor subset.
Both ends of the closed interval, and a singleton interval, are allowed. -/
theorem euler_exact_at {a b : ℝ} (hb : EulerBounds B D a b c R M L)
    (hs : s ∈ uIcc a b) (ha : ∀ x ∈ S, dist x c + M * |a - s| < R)
    (hb' : ∀ x ∈ S, dist x c + M * |b - s| < R) :
    ∃ Z : EulerPoint → ℝ → EulerPoint,
      (∀ x ∈ S, Z x s = x ∧ EulerTrajectory B a b 0 M (Z x) ∧
        MapsTo (Z x) (uIcc a b) (ball c R)) ∧
      ∀ u ∈ uIcc a b, ∀ A ⊆ S, volume A = volume ((fun x => Z x u) '' A) := by
  obtain ⟨_,_,hl⟩ := euler_exact_lower (hb.subinterval (uIcc_subset_uIcc hs left_mem_uIcc)) ha
  obtain ⟨_,_,hr⟩ := euler_exact_lower (hb.subinterval (uIcc_subset_uIcc_right hs)) hb'
  have hex (x) (hx : x ∈ S) : ∃ X : ℝ → EulerPoint, X s = x ∧
      EulerTrajectory B a b 0 M X ∧ MapsTo X (uIcc a b) (ball c R) := by
    obtain ⟨Y,hy,_,hY⟩ := hl x hx
    obtain ⟨W,hw,_,hW⟩ := hr x hx
    obtain ⟨X,hxy,hxw,hX⟩ := hY.reverse.join hW hs (hy.trans hw.symm)
    refine ⟨X,(hxw left_mem_uIcc).trans hw,hX,?_⟩
    intro u hu
    rcases uIcc_subset_uIcc_union_uIcc (b := s) hu with hu|hu
    · rw [hxy hu]
      exact hY.inside (c := c) (R := R) hb.speed_nonneg (by rw [hy]; exact ha x hx)
        ((uIcc_comm a s).subset hu)
    · rw [hxw hu]
      exact hW.inside (c := c) (R := R) hb.speed_nonneg (by rw [hw]; exact hb' x hx) hu
  choose! Z hz hZ hin using hex
  refine ⟨Z,fun x hx => ⟨hz x hx,hZ x hx,hin x hx⟩,?_⟩
  intro u hu A hA
  have hsub := uIcc_subset_uIcc hs hu
  have him : (fun x => Z x s) '' A = A :=
    (Set.image_congr (g := id) (fun x hx => hz x (hA hx))).trans (image_id _)
  refine (congrArg volume him.symm).trans ?_
  exact (hb.subinterval hsub).area (S := A)
    (fun x hx => (hZ x (hA hx)).subinterval hsub)
    (fun x hx => (hin x (hA hx)).mono_left hsub)

/-- An exact trajectory can use the prescribed velocity itself in the
integral law. In particular the composition is interval integrable. -/
theorem EulerTrajectory.exact_velocity (h : EulerTrajectory B s t 0 M X) :
    IntervalIntegrable (fun u => B u (X u)) volume s t ∧
    (∀ r ∈ uIcc s t, X r - X s = ∫ u in s..r, B u (X u)) ∧
    ∀ᵐ r ∂volume.restrict (uIcc s t), HasDerivAt X (B r (X r)) r ∧ ‖B r (X r)‖ ≤ M := by
  have hd := h.ae_derivative
  obtain ⟨_,v,hv,he,hv'⟩ := h
  have hsame : v =ᵐ[volume.restrict (uIcc s t)] fun u => B u (X u) :=
    hv'.mono fun _ hr => sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr.2 (norm_nonneg _)))
  refine ⟨hv.congr_ae (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hsame),?_,?_⟩
  · intro r hr
    exact (he r hr).trans (intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans
        (uIcc_subset_uIcc_left hr)) hsame))
  · filter_upwards [hd] with r hr
    obtain ⟨w,hw,hm,hw'⟩ := hr
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hw' (norm_nonneg _)))) ▸ And.intro hw hm

end PartialSQG
