/- Copyright (c) 2026 Jianuo Xu. Licensed under CC BY 4.0. -/
module

public import PartialSQG.DyadicStep
public import PartialSQG.NearPair
public import PartialSQG.NormalizeEntropy

/-!
# Propagation from the entropy law and a local bound on the drift

The local estimate uses the actual power pairing and the full normalized
transport. Integration starts at one common good time and does not require
the last time to be good. Only the two extra radii demand an exterior
bound on the accumulated pair energy.
-/

@[expose] public section
noncomputable section
namespace PartialSQG
namespace Iteration
open Set Filter Metric MeasureTheory Propagation

/-- The two quantities controlled at one time by the spatial drift estimate. -/
def driftCap (q η L : ℝ) (f : X → ℝ) (v : X → X) : Prop :=
  ∀ᵐ x ∂volume.restrict (ball 0 (2*L)),
    nearMass q (fun y => f y - center q cutoff f L) x ^ (1/q) ≤ η * L ∧
    ‖v x - ∫ y, patchNear 1 f x y‖ ≤ η * L

/-- Normalization of the positive power dissipation. -/
def entropyCoeff (α ν q : ℝ) : ℝ := α / (2*ν) * entropyGain q

/-- The coefficient of the entropy supremum. -/
def scalarCoeff (α β ν q : ℝ) : ℝ :=
  cutoffC * driftC β q * fourMassCost q +
    α / (2*ν) * (entropyInteriorC β q cutoffC * fourMassCost q +
      entropyExteriorC β q * tailProductCost β q)

/-- The coefficient of the drift threshold in the feedback term. -/
def pairCoeff (β q : ℝ) : ℝ := cutoffC * driftC β q * (4:ℝ)^(q+2)

/-- A sufficient threshold for the drift bounds on the bootstrap interval. -/
def driftThreshold (α β ν q : ℝ) : ℝ :=
  min 1 (entropyCoeff α ν q / (2 * pairCoeff β q))

variable {α β ν q η L M r ξ b K H : ℝ}

lemma entropyCoeff_pos (hα : 0 < α) (hν : 0 < ν) (hq : 2 < q) :
    0 < entropyCoeff α ν q := mul_pos (by positivity) (entropyGain_pos hq.le)

lemma scalarCoeff_nonneg (hα : 0 < α) (hβ : 0 < β) (hβ' : β < 1)
    (hν : 0 < ν) (hq : 2 < q) : 0 ≤ scalarCoeff α β ν q := by
  have hχ := zero_le_one.trans cutoffC_one
  have hi := entropyInteriorC_nonneg hβ' hq.le hχ
  have he := entropyExteriorC_pos hβ hq.le
  have ht := tailProductCost_pos hβ hq
  have hD := driftC_pos hβ (by linarith : 1 < q)
  have hF := fourMassCost_pos hq
  unfold scalarCoeff
  positivity

lemma pairCoeff_pos (hβ : 0 < β) (hq : 2 < q) : 0 < pairCoeff β q :=
  mul_pos (mul_pos (zero_lt_one.trans_le cutoffC_one)
    (driftC_pos hβ (by linarith))) (by positivity)

lemma driftThreshold_pos (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (hq : 2 < q) :
    0 < driftThreshold α β ν q :=
  lt_min zero_lt_one (div_pos (entropyCoeff_pos hα hν hq)
    (mul_pos zero_lt_two (pairCoeff_pos hβ hq)))

lemma driftThreshold_absorb (hβ : 0 < β) (hq : 2 < q)
    (hη : η ≤ driftThreshold α β ν q) :
    2 * (pairCoeff β q * η) ≤ entropyCoeff α ν q := by
  have h := (le_div_iff₀ (mul_pos zero_lt_two (pairCoeff_pos hβ hq))).mp
    (hη.trans (min_le_right _ _))
  rwa [← mul_assoc, mul_comm _ η]

/-- The cutoff derivative contributes exactly one inverse length.
The ball containing the pair energy has radius four times the tested radius. -/
lemma normAdv_bound {f : X → ℝ} {v : X → X}
    (hβ : 0 < β) (hq : 1 < q) (hs : 2/q ≤ β) (hL : 1 ≤ L) (hη : 0 ≤ η)
    (hf : Measurable f) (hfm : ∀ᵐ x ∂volume, |f x| ≤ M)
    (hv : Measurable v) (hi : Integrable (normAdv q L f v))
    (hp : finitePair β q f 0 (4*L)) (hcap : driftCap q η L f v) :
    (∫ x, normAdv q L f v x) ≤ cutoffC * driftC β q * η *
      (mass q f 0 (4*L) (center q cutoff f L) + pair β q f 0 (4*L)) := by
  let m := center q cutoff f L
  have hL' := zero_lt_one.trans_le hL
  have hp' := hp
  unfold finitePair IntegrableOn at hp'
  rw [← ball_prod_same, Measure.volume_eq_prod X X, ← Measure.prod_restrict] at hp'
  obtain ⟨hd,hd'⟩ := near_transport_drift hβ hq hs hL hη hf hv
    (integrableOn_entropy_power hf hfm 0 (4*L) m (by linarith : 0 ≤ q)) hp' hcap
  have hz : ∀ x ∉ ball (0:X) (2*L), normAdv q L f v x = 0 := by
    intro x hx
    simp [normAdv, cutoff_grad_outer hL' hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (integral_mono hi.integrableOn (hd.const_mul (cutoffC/L)) (fun x => ?_)).trans ?_
  · dsimp only [normAdv]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (((fderiv ℝ (cutoff L) x).le_opNorm (v x)).trans
        (mul_le_mul_of_nonneg_right (cutoff_grad hL' x) (norm_nonneg _))))
  · rw [integral_const_mul, pair_eq_iterated hp]
    convert mul_le_mul_of_nonneg_left hd' (zero_le_one.trans cutoffC_one) using 1
    · ring
    · unfold mass m
      ring


private lemma collect_costs {T E P Q m x I Z D U W J B Y ρ p R : ℝ}
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hI : 0 ≤ I) (hZ : 0 ≤ Z) (hW : 0 < W)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hl : ρ ≤ 1) (hm : 0 ≤ m)
    (hT : T ≤ D * η * (m + Q))
    (hP : J * P ≤ E + I * ρ * m + Z * x)
    (hB : m ≤ B * K * W) (hY : x ≤ Y * K * W)
    (hQ : Q ≤ R * p * W) :
    (T - U * E)/W + U * J * (P/W) ≤
      (D * B + U * (I * B + Z * Y)) * K + D * R * η * p := by
  have ht : T ≤ D * (B * K * W) + D * η * (R * p * W) := by
    rw [mul_add] at hT
    refine hT.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hQ (mul_nonneg hD hη)))
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD hη') hm).trans
      (mul_le_mul_of_nonneg_left hB hD)
  have hp : J * P ≤ E + I * (B * K * W) + Z * (Y * K * W) := by
    refine hP.trans (add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left hY hZ))
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hI hl) hm).trans
      (mul_le_mul_of_nonneg_left hB hI)
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ hW]
  linarith only [ht, mul_le_mul_of_nonneg_left hp hU]

variable {f : Scalar} {v : Vector} {s : ℝ} {i : ℕ}

lemma pairRatio_nonneg (β q r ξ b : ℝ) (f : Scalar) (i : ℕ) (s : ℝ) :
    0 ≤ pairRatio β q r ξ b f i s :=
  div_nonneg (pair_nonneg _ _ _ _ _) (Real.rpow_nonneg (weight_pos r ξ b (dyadic_pos i)).le _)

private lemma four_pair_bound (β ξ : ℝ) (hq : 0 ≤ q) (hr : 0 < r)
    (hb : 0 ≤ b) (hbq : b*q ≤ 2) (f : Scalar) (i : ℕ) (s : ℝ) :
    pair β q (f s) 0 (4*dyadic i) ≤
      (4:ℝ)^(q+2) * pairRatio β q r ξ b f (i+2) s * weight r ξ b (dyadic i)^q := by
  have h := mul_le_mul_of_nonneg_left
    (weight_growth ξ hr hb hq hbq (by norm_num : (1:ℝ) ≤ 4) (dyadic_pos i))
    (pairRatio_nonneg β q r ξ b f (i+2) s)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [pairRatio,dyadic_add_two]
  have hW := Real.rpow_pos_of_pos
    (weight_pos r ξ b (mul_pos (by norm_num : (0:ℝ) < 4) (dyadic_pos i))) q
  rw [div_mul_cancel₀ _ hW.ne']

/-- A normalized entropy derivative divided by the dyadic weight. -/
def fluxRatio (α β ν q r ξ b : ℝ) (f : Scalar) (v : Vector) (i : ℕ) (s : ℝ) : ℝ :=
  normFlux α β ν q 1 (dyadic i) f v s / weight r ξ b (dyadic i)^q

/-- The spatial estimate before integration. The bound `K` controls
all dyadic entropy ratios at this one time. -/
theorem fluxRatio_step (hα : 0 < α) (hν : 0 < ν) (hβ : 0 < β) (hβ' : β < 1)
    (hq : 2 < q) (hs : 2/q ≤ β) (hr : 0 < r) (hb : 0 ≤ b) (hbq : b*q ≤ 2)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hM : 0 ≤ M)
    (hf : Measurable (f s)) (hfm : ∀ᵐ x ∂volume, |f s x| ≤ M)
    (hv : Measurable (v s)) (hi : Integrable (normAdv q (dyadic i) (f s) (v s)))
    (hp : Integrable (entropyPairIncr β q (cutoff (dyadic i)) (f s)
      (center q cutoff (f s) (dyadic i))))
    (hd : finitePair β q (f s) 0 (4*dyadic i))
    (hk : ∀ n, entropyRatio q r ξ b f n s ≤ K)
    (hcap : driftCap q η (dyadic i) (f s) (v s)) :
    fluxRatio α β ν q r ξ b f v i s +
        entropyCoeff α ν q * pairRatio β q r ξ b f i s ≤
      scalarCoeff α β ν q * K + pairCoeff β q * η * pairRatio β q r ξ b f (i+2) s := by
  have hK := (entropyRatio_nonneg q r ξ b f i s).trans (hk i)
  have hL := dyadic_pos i
  have hT := normAdv_bound hβ (by linarith : 1 < q) hs (dyadic_one i) hη hf hfm hv hi hd hcap
  have hP := (entropyPair_lower_cutoff hβ hβ' hq.le hL hf hM hfm hp).2
  have hi' := entropyInteriorC_nonneg hβ' hq.le (zero_le_one.trans cutoffC_one)
  have he := (entropyExteriorC_pos hβ hq.le).le
  have hD := mul_nonneg (zero_le_one.trans cutoffC_one)
    (driftC_pos hβ (by linarith : 1 < q)).le
  have hB := dyadic_four_mass hq hr hb hbq hM hf hfm hK hk i
  have hY := dyadic_tail_product hβ hq hr hb hbq hM hf hfm hK hk i
  have hQ := four_pair_bound β ξ (by linarith : 0 ≤ q) hr hb hbq f i s
  have hW := Real.rpow_pos_of_pos (weight_pos r ξ b hL) q
  have hℓ := Real.rpow_le_one_of_one_le_of_nonpos (dyadic_one i) (neg_nonpos.mpr hβ.le)
  rw [fluxRatio,normFlux,one_mul,entropyCoeff,scalarCoeff,pairCoeff]
  refine collect_costs (by positivity : 0 ≤ α / (2*ν)) hD hi' he hW hη hη' hℓ
    (mass_nonneg _ _ _ _ _) hT ?_ hB hY hQ
  simpa only [mul_assoc] using hP


variable {a d t A : ℝ} {G : Set ℝ} {N : ℕ}

/-- One integrable majorant at a given radius works without any bootstrap
hypothesis. Its sign is immaterial. -/
theorem entropyRatio_increment (r ξ b : ℝ)
    (hE : NormalizedEntropyOn α β ν q 1 (dyadic i) a d f v G) :
    IntegrableOn (fluxRatio α β ν q r ξ b f v i) (Icc a d) ∧
    ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
      entropyRatio q r ξ b f i t ≤ entropyRatio q r ξ b f i s +
        cum (fluxRatio α β ν q r ξ b f v i) s t := by
  refine ⟨hE.int.integrable.div_const _, ?_⟩
  intro s hs t ht hst
  have hw := Real.rpow_pos_of_pos (weight_pos r ξ b (dyadic_pos i)) q
  have hinc := div_le_div_of_nonneg_right (hE.incr s hs t ht hst) hw.le
  rw [sub_div] at hinc
  unfold entropyRatio cum fluxRatio
  rw [integral_div]
  exact (sub_le_iff_le_add'.mp hinc)

theorem entropyRatio_hincr (r ξ b : ℝ)
    (hE : ∀ i ≤ N, NormalizedEntropyOn α β ν q 1 (dyadic i) a d f v G) :
    ∀ i ≤ N, ∃ g : ℝ → ℝ, IntegrableOn g (Icc a d) ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≤ t →
        entropyRatio q r ξ b f i t ≤ entropyRatio q r ξ b f i s + cum g s t :=
  fun i hi => ⟨_, entropyRatio_increment r ξ b (hE i hi)⟩

private lemma integrate_step {g z y k : ℝ → ℝ} {c C δ : ℝ}
    (hg : IntegrableOn g (Icc a t)) (hz : IntegrableOn z (Icc a t))
    (hy : IntegrableOn y (Icc a t)) (hk : IntegrableOn k (Icc a t))
    (h : ∀ᵐ s ∂volume.restrict (Icc a t), g s + c*z s ≤ C*k s + δ*y s) :
    cum g a t + c * cum z a t ≤ C * cum k a t + δ * cum y a t := by
  have h' := integral_mono_ae (hg.integrable.add (hz.const_mul c))
    ((hk.const_mul C).add (hy.const_mul δ)) h
  simpa only [cum, Pi.add_apply, integral_add hg.integrable (hz.const_mul c),
    integral_add (hk.const_mul C) (hy.const_mul δ), integral_const_mul] using h'


/-- The bootstrap inequality of finite propagation. The only hypothesis
involving the drift threshold is a spatial estimate at individual times.
No time regularity of the velocity, the minimizer or the peak is needed. -/
theorem entropyRatio_hstep (hα : 0 < α) (hν : 0 < ν) (hβ : 0 < β) (hβ' : β < 1)
    (hq : 2 < q) (hs : 2/q ≤ β) (hr : 0 < r) (hb : 0 ≤ b) (hbq : b*q ≤ 2)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hM : 0 ≤ M)
    (hf : Measurable (Function.uncurry f))
    (hfm : ∀ᵐ s ∂volume.restrict (Icc a d), ∀ᵐ x ∂volume, |f s x| ≤ M)
    (hv : ∀ᵐ s ∂volume.restrict (Icc a d), Measurable (v s))
    (hE : ∀ i ≤ N, NormalizedEntropyOn α β ν q 1 (dyadic i) a d f v G)
    (ha : a ∈ G)
    (hpk : IntegrableOn (peak (entropyRatio q r ξ b f)) (Icc a d))
    (hd : ∀ i ≤ N+2, IntegrableOn (pairRatio β q r ξ b f i) (Icc a d))
    (hp : ∀ᵐ s ∂volume.restrict (Icc a d), ∀ i ≤ N+2, finitePair β q (f s) 0 (dyadic i))
    (hR : ∀ᵐ s ∂volume.restrict (Icc a d), (∀ i, entropyRatio q r ξ b f i s ≤ H) →
      ∀ i ≤ N, driftCap q η (dyadic i) (f s) (v s)) :
    ∀ t ∈ G, (∀ s ∈ G, s ≤ t → ∀ i, entropyRatio q r ξ b f i s ≤ H) → ∀ i ≤ N,
      entropyRatio q r ξ b f i t + entropyCoeff α ν q * cum (pairRatio β q r ξ b f i) a t ≤
        entropyRatio q r ξ b f i a +
          scalarCoeff α β ν q * cum (peak (entropyRatio q r ξ b f)) a t +
          pairCoeff β q * η * cum (pairRatio β q r ξ b f (i+2)) a t := by
  intro t ht hpre i hi
  have hEi := hE i hi
  have hsub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl (hEi.sub ht).2
  obtain ⟨hg,hincr⟩ := entropyRatio_increment r ξ b hEi
  have hinc := hincr a ha t ht (hEi.sub ht).1
  have hstep : cum (fluxRatio α β ν q r ξ b f v i) a t +
        entropyCoeff α ν q * cum (pairRatio β q r ξ b f i) a t ≤
      scalarCoeff α β ν q * cum (peak (entropyRatio q r ξ b f)) a t +
        pairCoeff β q * η * cum (pairRatio β q r ξ b f (i+2)) a t := by
    apply integrate_step (hg.mono_set hsub) ((hd i (by omega)).mono_set hsub)
      ((hd (i+2) (by omega)).mono_set hsub) (hpk.mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hEi.full,
      ae_restrict_of_ae_restrict_of_subset hsub hEi.adv,
      ae_restrict_of_ae_restrict_of_subset hsub hEi.pair,
      ae_restrict_of_ae_restrict_of_subset hsub hfm,
      ae_restrict_of_ae_restrict_of_subset hsub hv,
      ae_restrict_of_ae_restrict_of_subset hsub hp,
      ae_restrict_of_ae_restrict_of_subset hsub hR] with s hst hsg hadv hpair hfs hvs hps hrs
    have hbd := hpre s hsg hst.2
    have hupper : BddAbove (range (fun n => entropyRatio q r ξ b f n s)) :=
      ⟨H, forall_mem_range.mpr hbd⟩
    have h4 := hps (i+2) (by omega)
    rw [dyadic_add_two] at h4
    exact fluxRatio_step hα hν hβ hβ' hq hs hr hb hbq hη hη' hM
      hf.of_uncurry_left hfs hvs hadv hpair h4 (fun n => le_ciSup hupper n) (hrs hbd i hi)
  linarith only [hinc,hstep]


/-- The measurable choice of center agrees with the true minimizer on
every bounded slice. Only almost every time slice needs to be bounded. -/
lemma entropyRatio_aemeasurable (r ξ b : ℝ) (hq : 2 ≤ q) (hM : 0 ≤ M)
    (hf : Measurable (Function.uncurry f))
    (hfm : ∀ᵐ s ∂volume.restrict (Icc a d), ∀ᵐ x ∂volume, |f s x| ≤ M) (i : ℕ) :
    AEMeasurable (entropyRatio q r ξ b f i) (volume.restrict (Icc a d)) := by
  have hL := dyadic_pos i
  obtain ⟨hχ,hi,h₀,h₁,_⟩ := cutoff_data hL
  have hm := (sq_pos_of_pos hL).trans_le (shiftCutoff_mass hL hi h₀ h₁)
  obtain ⟨z,hz,_,he⟩ := exists_measurable_shiftMin hq hχ hi.integrable h₀ hm hf hM
  have h := measurable_shiftEnergy (μ := volume.restrict (ball (0:X) (2*dyadic i))) hq hχ hf hz
  refine (h.div_const (weight r ξ b (dyadic i)^q)).aemeasurable.congr ?_
  filter_upwards [hfm] with s hs
  rw [entropyRatio,entropy,center,← he s (ae_restrict_of_ae hs)]

/-- The supremum in propagation is finite almost everywhere and time
integrable. Uniformity in the scalar bound is unnecessary in this lemma. -/
theorem entropyRatio_peak (r ξ b : ℝ) (hq : 2 < q) (hM : 0 ≤ M)
    (hf : Measurable (Function.uncurry f))
    (hfm : ∀ᵐ s ∂volume.restrict (Icc a d), ∀ᵐ x ∂volume, |f s x| ≤ M) :
    IntegrableOn (peak (entropyRatio q r ξ b f)) (Icc a d) := by
  let S := {s | ∀ᵐ x ∂volume, |f s x| ≤ M}
  refine peak_integrable (G := S) (H := 16*M^q) hfm
    (entropyRatio_aemeasurable r ξ b hq.le hM hf hfm)
    (fun s _ i => entropyRatio_nonneg _ _ _ _ _ i s) ?_
  intro s hs i
  have hW := Real.rpow_pos_of_pos (weight_pos r ξ b (dyadic_pos i)) q
  rw [entropyRatio, div_le_iff₀ hW]
  exact (entropy_amplitude hq (dyadic_pos i) hf.of_uncurry_left hM hs).trans
    (mul_le_mul_of_nonneg_left (area_le_weight r ξ b (dyadic_one i) hq.le) (by positivity))

end Iteration
end PartialSQG
