/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.ChartIteration
public import PartialSQG.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Starting a backward iteration at an interior point

A symmetric parent chart controls a backward child chart even when its
terminal point is displaced in both space and time. Keep the same physical
scalar reference. The spatial and temporal Jacobians of the pair integral
then leave only the area ratio and the change of amplitude.
-/

@[expose] public section
noncomputable section
namespace PartialSQG.Iteration
open MeasureTheory Metric Set Filter Propagation
open scoped ENNReal Topology Interval

variable {β α q σ ν μ r t τ A M e e₀ γ C c ε : ℝ} {f θ : Scalar}
  {Y P Q : ℝ → X} {x : X} {B : ℝ → EulerDrift}

/-- The child coordinate is measured from a center at the child time. -/
def interiorField (β μ τ A : ℝ) (Y : ℝ → X) (f : Scalar) : Scalar :=
  fun s => sectionAt μ A (Y s) 0 (f (stamp β 1 μ τ s))

theorem measurable_interiorField (hy : Measurable Y)
    (hf : Measurable (Function.uncurry f)) (β μ τ A : ℝ) :
    Measurable (Function.uncurry (interiorField β μ τ A Y f)) := by
  have ht : Measurable (fun p : ℝ × X => stamp β 1 μ τ p.1) :=
    (continuous_stamp β 1 μ τ).measurable.comp measurable_fst
  have hx : Measurable (fun p : ℝ × X => Y p.1 + μ • p.2) :=
    (hy.comp measurable_fst).add ((measurable_const_smul μ).comp measurable_snd)
  exact measurable_const.mul ((hf.comp (ht.prodMk hx)).sub_const 0)


private theorem interior_ball (hY : ‖x‖ ≤ 1) (hμ : μ ≤ 1) {R : ℝ} (hR : 1 ≤ R) :
    ball x (μ*R) ⊆ ball (0:X) (2*R) := by
  intro y hy
  apply mem_ball.mpr
  have h := dist_triangle y x 0
  rw [dist_zero_right x] at h
  linarith only [h,hY,hR,mem_ball.mp hy,
    mul_le_of_le_one_left (zero_le_one.trans hR) hμ]

private theorem interior_ball_pair (hY : ‖x‖ ≤ 1) (hμ : μ ≤ 1/2) :
    ball x (μ*16) ⊆ ball (0:X) 16 := by
  intro y hy
  apply mem_ball.mpr
  have h := dist_triangle y x 0
  rw [dist_zero_right x] at h
  linarith only [h,hY,hμ,mem_ball.mp hy]

theorem chartSize.interior (hf : chartSize β q σ 1 1 f) (hq : 0 < q) (hσ : 0 ≤ σ)
    (hμ : 0 < μ) (hμ' : μ ≤ 1/2) (hβμ : μ^β ≤ 1/2) (ht : |τ| ≤ 1/2)
    (hA : 0 ≤ A) (hsmall : A^q * (μ^2)⁻¹ * 2^(2+σ*q) ≤ 1)
    (hy : Measurable Y) (hY : ∀ s ∈ Icc (-1) 0, ‖Y s‖ ≤ 1) :
    chartSize β q σ 1 0 (interiorField β μ τ A Y f) := by
  let d := stamp β 1 μ τ
  let H := interiorField β μ τ A Y f
  let p := fun t => pair β q (f t) 0 16
  let K := A^q * (μ^2)⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hK' : K ≤ 1 :=
    (le_mul_of_one_le_right hK (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
      (by positivity : 0 ≤ 2+σ*q))).trans hsmall
  have h₀ : (-1:ℝ) ≤ 0 := by norm_num
  have h₁ : -1 ≤ d (-1) := by unfold d stamp; rw [div_one]; linarith only [(abs_le.mp ht).1,hβμ]
  have h₂ : d 0 ≤ 1 := by unfold d stamp; linarith only [(abs_le.mp ht).2]
  have hd : d (-1) ≤ d 0 := (stamp_strictMono hμ one_pos β τ).monotone h₀
  have hsub : Icc (d (-1)) (d 0) ⊆ Icc (-1) 1 := Icc_subset_Icc h₁ h₂
  have hm : Measurable (Function.uncurry H) := measurable_interiorField hy hf.1 _ _ _ _
  have hp : IntegrableOn p (Icc (d (-1)) (d 0)) := hf.2.2.2.1.mono_set hsub
  have hi : IntegrableOn (fun s => K * μ^β * p (d s)) (Icc (-1) 0) :=
    (integrable_stamp hμ one_pos h₀ hp).const_mul _
  have ha := ae_stamp hμ one_pos (ae_restrict_of_ae_restrict_of_subset hsub hf.2.2.1)
  have hdom : ∀ᵐ s ∂volume.restrict (Icc (-1) 0),
      pair β q (H s) 0 16 ≤ K * μ^β * p (d s) := by
    filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with s hs hs'
    unfold H interiorField
    rw [pair_rescale hμ hA]
    exact mul_le_mul_of_nonneg_left (pair_mono hs.1 (interior_ball_pair (hY s hs') hμ'))
      (by positivity)
  have hpair : IntegrableOn (fun s => pair β q (H s) 0 16) (Icc (-1) 0) := by
    refine hi.mono' (measurable_pair hm measurable_const β q 16).aestronglyMeasurable ?_
    filter_upwards [hdom] with s hs
    rw [Real.norm_of_nonneg (pair_nonneg ..)]
    exact hs
  refine ⟨hm,?_,?_,hpair,?_⟩
  · obtain ⟨N,hN,hn⟩ := hf.2.1
    refine ⟨A*N,mul_nonneg hA hN,?_⟩
    filter_upwards [ae_stamp hμ one_pos (ae_restrict_of_ae_restrict_of_subset hsub hn)] with s hs
    filter_upwards [affine_ae (Y s) hμ hs] with y hy'
    rw [interiorField,sectionAt,sub_zero,abs_mul,abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left hy' hA
  · have hloc := ae_stamp hμ one_pos
      (ae_restrict_of_ae_restrict_of_subset hsub (hf.localMoments_ae hq))
    filter_upwards [ha,hloc,ae_restrict_mem measurableSet_Icc] with s hs hs' hs₀
    refine ⟨finitePair_rescale hμ hA (hs.1.mono (interior_ball_pair (hY s hs₀) hμ')) _,?_⟩
    intro R hR
    rw [interiorField,mass_rescale hμ hA,Real.one_rpow,one_mul]
    have hR' : 0 ≤ R := zero_le_one.trans hR
    have hbound := (mass_mono (b := 0) hs'
      (interior_ball (hY s hs₀) (by linarith only [hμ']) hR)).trans
      (hs.2 (2*R) (by linarith only [hR]))
    rw [Real.one_rpow,one_mul,Real.mul_rpow zero_le_two hR'] at hbound
    refine (mul_le_mul_of_nonneg_left hbound hK).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hsmall
  · rw [Real.one_rpow]
    refine (integral_mono_ae hpair hi hdom).trans ?_
    rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h₀]
    unfold d
    rw [integral_stamp hμ one_pos,div_one,intervalIntegral.integral_of_le hd,
      ← integral_Icc_eq_integral_Ioc,← mul_assoc,mul_assoc K,mul_inv_cancel₀
        (by positivity : μ^β ≠ 0),mul_one]
    have hc : cum p (d (-1)) (d 0) ≤ 1 :=
      (cum_subinterval (ae_restrict_mem measurableSet_Icc) hf.2.2.2.1
        (fun _ _ => pair_nonneg ..) h₁ h₂).trans (hf.2.2.2.2.trans_eq (Real.one_rpow q))
    exact (mul_le_mul_of_nonneg_left hc hK).trans (by simpa using hK')


/-- The time shift is expressed in units of the parent clock. -/
theorem interior_stamp (hμ : 0 < μ) (hr : 0 < r) (hν : 0 < ν) (β t τ s : ℝ) :
    stamp β ν r t (stamp β 1 μ ((τ-t)/(r^β/ν)) s) = stamp β ν (μ*r) τ s := by
  rw [stamp_mul hμ hr]
  unfold stamp
  rw [div_one,mul_add,mul_div_cancel₀ _ (by positivity : r^β/ν ≠ 0)]
  ring

def seedShift (β ν r μ τ : ℝ) (P Q : ℝ → X) (s : ℝ) : X :=
  r⁻¹ • (Q (stamp β ν (μ*r) τ s) - P (stamp β ν (μ*r) τ s))

theorem measurable_seedShift (hP : Measurable P) (hQ : Measurable Q) (β ν r μ τ : ℝ) :
    Measurable (seedShift β ν r μ τ P Q) := by
  have h := (continuous_stamp β ν (μ*r) τ).measurable
  exact (measurable_const_smul r⁻¹).comp ((hQ.comp h).sub (hP.comp h))

theorem physicalField_interior (hμ : 0 < μ) (hr : 0 < r) (hν : 0 < ν)
    (he : 0 < e) (he₀ : 0 < e₀) (β α t τ : ℝ) (P Q : ℝ → X) (m : ℝ → ℝ) (θ : Scalar) :
    physicalField β ν α (μ*r) e₀ τ Q m θ =
    interiorField β μ ((τ-t)/(r^β/ν)) (e/(μ^α*e₀)) (seedShift β ν r μ τ P Q)
      (physicalField β ν α r e t P m θ) := by
  funext s y
  have hspace (v : ℝ) :
      P v + r • (r⁻¹ • (Q v-P v) + μ • y) = Q v + (μ*r) • y := by
    rw [smul_add,smul_inv_smul₀ hr.ne',← mul_smul,mul_comm r μ,← add_assoc,add_sub_cancel]
  simp only [physicalField,interiorField,sectionAt,seedShift,interior_stamp hμ hr hν,
    hspace,sub_zero,Real.mul_rpow hμ.le hr.le]
  field_simp

theorem interior_past (hμ : 0 < μ) (hr : 0 < r) (hν : 0 < ν) (hβμ : μ^β ≤ 1/2)
    (ht : |τ-t| ≤ (r^β/ν)/2) :
    past β ν (μ*r) τ ⊆ Icc (stamp β ν r t (-1)) (stamp β ν r t 1) := by
  apply Icc_subset_Icc
  · rw [stamp_mul hμ hr]
    unfold stamp
    linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_left hβμ
      (by positivity : 0 ≤ r^β/ν)]
  · unfold stamp
    linarith only [(abs_le.mp ht).2,show 0 ≤ r^β/ν by positivity]


/-- On the child time interval the parent and child centers differ by at
most one parent radius. We charge both trajectory errors even when the
parent or child is an exact characteristic. -/
theorem seedShift_bound {U : ℝ} (hr : 0 < r) (hν : 0 < ν)
    (hμ : 0 < μ) (hμ' : μ ≤ 1/2) (hβμ : μ^β ≤ 1/2)
    (ha : 0 ≤ α) (hα : α+β = 1) (he₀ : 0 < e₀) (he : e ≤ e₀)
    (hM : 0 ≤ M) (hsmall : e₀*(M+2) ≤ μ)
    (hP : EulerTrajectory (B r) (stamp β ν r t (-1)) (stamp β ν r t 1) 0 U P)
    (ht : |τ-t| ≤ (r^β/ν)/2) (hx : ‖x-P τ‖ ≤ r/2)
    (hQ : pathAt B β ν α τ (μ*r) e₀ x Q)
    (hv : ∀ᵐ u ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t 1)),
      ∀ y : X, ‖y-P u‖ < r → ‖B (μ*r) u y - B r u (P u)‖ ≤ ν*r^α*e*M) :
    ∀ s ∈ Icc (-1) 0, ‖seedShift β ν r μ τ P Q s‖ ≤ 1 := by
  let J := past β ν (μ*r) τ
  let Z (v : ℝ) := r⁻¹ • (Q v - P v)
  have hsub := interior_past hμ hr hν hβμ ht
  have ht' := (stamp_past_lt hν (mul_pos hμ hr) β τ).le
  have hpar := (stamp_strictMono hr hν β t).monotone (by norm_num : (-1:ℝ) ≤ 1)
  obtain ⟨hpc,v,hv₁,hv₂,hv₃⟩ := hP.subinterval (a := τ) (b := stamp β ν (μ*r) τ (-1))
    (by rw [uIcc_of_ge ht',uIcc_of_le hpar]; exact hsub)
  obtain ⟨_,hqx,_,hqc,w,hw₁,hw₂,hw₃⟩ := hQ
  rw [uIcc_of_ge ht'] at hpc hv₂ hv₃ hqc hw₂ hw₃
  have hz : ContinuousOn Z J := (continuousOn_const (c := r⁻¹)).smul (hqc.sub hpc)
  let V (u : ℝ) := r⁻¹ • (w u-v u)
  have hint (u : ℝ) (hu : u ∈ J) : Z u - Z τ = ∫ s in τ..u, V s := by
    have hI : uIcc τ u ⊆ uIcc τ (stamp β ν (μ*r) τ (-1)) :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_ge ht']; exact hu)
    unfold Z V
    rw [intervalIntegral.integral_smul,intervalIntegral.integral_sub
      (hw₁.mono_set hI) (hv₁.mono_set hI),← hw₂ u hu,← hv₂ u hu,← smul_sub]
    congr 1
    abel
  let L := r⁻¹ * (ν*r^α*e₀*(M+2))
  have hvel : ∀ᵐ u ∂volume.restrict J, ‖Z u‖ < 1 → ‖V u‖ ≤ L := by
    filter_upwards [hv₃,hw₃,ae_restrict_of_ae_restrict_of_subset hsub hv] with u hu hu' hbu
    intro hzu
    rw [show Z u = r⁻¹ • (Q u-P u) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one] at hzu
    have hwerr : ‖w u-B (μ*r) u (Q u)‖ ≤ ν*r^α*e₀*μ^α := by
      exact hu'.2.trans_eq (by rw [Real.mul_rpow hμ.le hr.le]; ring)
    have hverr : ‖v u-B r u (P u)‖ ≤ ν*r^α*e₀ := hu.2.trans (by positivity)
    have hvel' : ‖B (μ*r) u (Q u)-B r u (P u)‖ ≤ ν*r^α*e₀*M :=
      (hbu _ hzu).trans (by gcongr)
    unfold V L
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (relative_velocity (by positivity) hμ
      (by linarith only [hμ']) ha hwerr hverr hvel') (by positivity)
  have hD (u : ℝ) (hu : u ∈ J) : |u-τ| ≤ (r^β/ν)/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
    have h := hu.1
    rw [stamp_mul hμ hr] at h
    unfold stamp at h
    linarith only [h,mul_le_mul_of_nonneg_left hβμ (by positivity : 0 ≤ r^β/ν)]
  have hz₀ : ‖Z τ‖ ≤ 1/2 := by
    rw [show Z τ = r⁻¹ • (Q τ-P τ) from rfl,hqx,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
    linarith only [hx]
  have heq : L * ((r^β/ν)/2) = e₀*(M+2)/2 := by
    have hid : r^α * r^β = r := by rw [← Real.rpow_add hr,hα,Real.rpow_one]
    unfold L
    field_simp
    exact hid
  have hs : 1/2 + L * ((r^β/ν)/2) < 1 := by linarith only [heq,hsmall,hμ']
  have hbound := no_exit (s := τ) (right_mem_Icc.mpr ht') hz hz₀ hint hvel
    (by unfold L; positivity) hD hs
  intro s h
  have hstamp := (stamp_strictMono (mul_pos hμ hr) hν β τ).monotone
  have hmem : stamp β ν (μ*r) τ s ∈ J :=
    ⟨hstamp h.1,(hstamp h.2).trans_eq (by simp [stamp])⟩
  exact (hbound _ hmem).trans hs.le


/-- One positive amplitude works uniformly over every admissible parent. -/
theorem seed_amplitude (hq : 0 < q) (he₀ : 0 < e₀) (α σ μ : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ (e/(μ^α*e₀))^q * (μ^2)⁻¹ * 2^(2+σ*q) ≤ 1 := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hi.div_const (μ^α*e₀)
  rw [zero_div] at h
  have h' := ((h.rpow_const_nhds_zero hq).mul_const ((μ^2)⁻¹)).mul_const (2^(2+σ*q))
  rw [zero_mul,zero_mul] at h'
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r ≤ e₀ ∧ (r/(μ^α*e₀))^q * (μ^2)⁻¹ * 2^(2+σ*q) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds he₀),
      h'.eventually (gt_mem_nhds zero_lt_one)] with r hr hr' hr''
    exact ⟨hr,(show r < e₀ from hr').le,le_of_lt hr''⟩
  exact he.exists

/-- An interior anchor starts the backward cascade with the largest
admissible child tolerance. The input parent chart is symmetric. -/
theorem seed_of_symmetric_chart {U : ℝ} {m : ℝ → ℝ}
    (hr : 0 < r) (hν : 0 < ν) (ha : 0 ≤ α) (hα : α+β = 1) (hq : 0 < q)
    (hσ : 0 ≤ σ) (hM : 0 ≤ M) (had : admissible β q γ σ C c M μ ε e₀)
    (he : 0 < e) (he' : e ≤ e₀)
    (hsmall : (e/(μ^α*e₀))^q * (μ^2)⁻¹ * 2^(2+σ*q) ≤ 1)
    (hmp : Measurable P) (hm : Measurable m)
    (hP : EulerTrajectory (B r) (stamp β ν r t (-1)) (stamp β ν r t 1) 0 U P)
    (hC : chartSize β q σ 1 1 (physicalField β ν α r e t P m θ))
    (ht : |τ-t| ≤ (r^β/ν)/2) (hx : ‖x-P τ‖ ≤ r/2)
    (hpaths : pathsThrough β ν α τ (μ*r) e₀ B x)
    (hv : ∀ᵐ u ∂volume.restrict (Icc (stamp β ν r t (-1)) (stamp β ν r t 1)),
      ∀ y : X, ‖y-P u‖ < r → ‖B (μ*r) u y-B r u (P u)‖ ≤ ν*r^α*e*M) :
    seed β ν α q σ τ (μ*r) e₀ θ B x := by
  obtain ⟨hμ,hμ',_,hw,_,_,_,_,_,he₀,htol⟩ := had
  have hμ₁ : μ ≤ 1/2 := by linarith only [hμ']
  have hμ₂ : μ^β ≤ 1/2 := by linarith only [hw]
  obtain ⟨Q,hQ⟩ := hpaths (μ*r) (mul_pos hμ hr) le_rfl e₀ he₀ le_rfl
  have hy := seedShift_bound hr hν hμ hμ₁ hμ₂ ha hα he₀ he' hM
    (htol e₀ he₀ le_rfl).2.2.2 hP ht hx hQ hv
  have ht' : |(τ-t)/(r^β/ν)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < r^β/ν),div_le_iff₀ (by positivity)]
    linarith only [ht]
  refine ⟨Q,m,hQ,hm,?_⟩
  rw [physicalField_interior hμ hr hν he he₀ β α t τ P]
  exact hC.interior hq hσ hμ hμ₁ hμ₂ ht' (by positivity) hsmall
    (measurable_seedShift hmp hQ.1 _ _ _ _ _) hy

end PartialSQG.Iteration
