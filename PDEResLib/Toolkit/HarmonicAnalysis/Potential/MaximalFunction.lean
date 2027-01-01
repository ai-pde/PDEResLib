import Mathlib.MeasureTheory.Covering.Vitali
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# The centred maximal function on a finite-dimensional normed space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`. For `f : E → ℝ≥0∞` the **centred maximal function** is
`M f (x) = sup_{r > 0} μ(B(x, r))⁻¹ ∫_{B(x, r)} f dμ` (`PDEResLib.maximalFunction`), with the open
balls of the norm of `E`. This file proves its weak type `(1, 1)` and its strong type `(p, p)`,
`1 < p ≤ ∞`, with explicit constants depending only on `n` and `p`.

## Main results

* `PDEResLib.lowerSemicontinuous_maximalFunction`: `M f` is lower semicontinuous (for every `f`),
  hence measurable (`PDEResLib.measurable_maximalFunction`).
* `PDEResLib.mul_measure_lt_maximalFunction_le`: **weak type `(1, 1)`**,
  `t · μ{M f > t} ≤ 3ⁿ ∫ f` for every `f` and every `t` (Vitali covering lemma).
* `PDEResLib.lintegral_maximalFunction_rpow_le`: **strong type `(p, p)`** (the maximal theorem of
  Hardy–Littlewood and Wiener), `∫ (M f)ᵖ ≤ 2ᵖ 3ⁿ p/(p-1) ∫ fᵖ` for `1 < p < ∞` and
  a.e.-measurable `f`; `PDEResLib.eLpNorm_maximalFunction_le` is the norm form
  `‖M f‖_{Lᵖ} ≤ 2 (3ⁿ p/(p-1))^{1/p} ‖f‖_{Lᵖ}`, and `PDEResLib.eLpNorm_maximalFunction_top_le`
  the case `p = ∞` with constant `1`.
* `PDEResLib.lintegral_rpow_eq_lintegral_meas_lt`: the **layer-cake formula** for
  `ℝ≥0∞`-valued functions, `∫ Gᵖ = ∫_{(0,∞)} μ{G > s} p s^{p-1} ds` (`G` may take the value `∞`).

Auxiliary: `PDEResLib.lintegral_ball_le_measure_mul_maximalFunction`
(`∫_{B(x,r)} f ≤ μ(B(x,r)) M f (x)`), `PDEResLib.maximalFunction_le_of_forall`,
`PDEResLib.maximalFunction_congr_ae`, `PDEResLib.maximalFunction_le_add`,
`PDEResLib.lintegral_Ioi_indicator_rpow` (`∫_{(0,∞)} 1_{s < a} p s^{p-1} ds = aᵖ`).

## Implementation notes

* Weak type: by inner regularity it suffices to bound `μ(K)` for compact `K ⊆ {M f > t}`. A finite
  subfamily of the balls with mean `> t` covers `K`, and Mathlib's Vitali lemma
  (`Vitali.exists_disjoint_subfamily_covering_enlargement_ball`) extracts a disjoint subfamily
  whose `τ`-fold enlargements cover, for every `τ > 3`; letting `τ → 3` gives the constant `3ⁿ`.
  No measurability of `f` is needed.
* Strong type: `M f ≤ M (f 1_{f > s}) + s`, so `μ{M f > 2s} ≤ 3ⁿ s⁻¹ ∫_{f > s} f`; the
  layer-cake formula and Tonelli give the bound (Stein, *Singular integrals*, I.1.3).
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### The layer-cake formula for `ℝ≥0∞`-valued functions -/

section LayerCake

/-- `∫_{(0,∞)} 1_{s < a} p s^{p-1} ds = aᵖ` for every `a ∈ [0, ∞]` and `p > 0`. -/
theorem lintegral_Ioi_indicator_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < a}.indicator
      (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) s = a ^ p := by
  have key : ∀ g : ℝ, 0 < g →
      ∫⁻ s in Ioo 0 g, ENNReal.ofReal (p * s ^ (p - 1)) = ENNReal.ofReal (g ^ p) := by
    intro g hg
    simp_rw [ENNReal.ofReal_mul hp.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow (by linarith) hg,
      ← ENNReal.ofReal_mul hp.le, sub_add_cancel, mul_div_cancel₀ _ hp.ne']
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp only [ENNReal.ofReal_lt_top, ofPred_true, indicator_univ, ENNReal.top_rpow_of_pos hp]
    refine top_le_iff.1 (le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_rpow_atTop hp)) ((eventually_gt_atTop 0).mono fun g hg ↦ ?_))
    exact (key g hg).symm.trans_le (lintegral_mono_set Ioo_subset_Ioi_self)
  obtain ⟨g, hg0, rfl⟩ : ∃ g : ℝ, 0 ≤ g ∧ ENNReal.ofReal g = a :=
    ⟨a.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha⟩
  rcases hg0.eq_or_lt with rfl | hg
  · simp [ENNReal.zero_rpow_of_pos hp]
  have hset : {s : ℝ | ENNReal.ofReal s < ENNReal.ofReal g} = Iio g := by
    ext s; simp [ENNReal.ofReal_lt_ofReal_iff hg]
  rw [hset, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio, key g hg,
    ENNReal.ofReal_rpow_of_nonneg hg.le hp.le]

variable {α : Type*} [MeasurableSpace α]

/-- **The layer-cake formula** for an a.e.-measurable `G : α → ℝ≥0∞` (which may take the value `∞`)
and `p > 0`: `∫ Gᵖ dν = ∫_{(0,∞)} ν{G > s} p s^{p-1} ds`. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {ν : Measure α} [SFinite ν] {G : α → ℝ≥0∞}
    (hG : AEMeasurable G ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, G x ^ p ∂ν =
      ∫⁻ s in Ioi (0 : ℝ), ν {x | ENNReal.ofReal s < G x} * ENNReal.ofReal (p * s ^ (p - 1)) := by
  simp_rw [← lintegral_Ioi_indicator_rpow _ hp]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun s ↦ ?_
    rw [mul_comm, ← lintegral_indicator_const₀ (nullMeasurableSet_lt aemeasurable_const hG)]
    rfl
  · exact ((by fun_prop : Measurable fun q : α × ℝ ↦ ENNReal.ofReal
      (p * q.2 ^ (p - 1))).aemeasurable).indicator₀
        (nullMeasurableSet_lt (by fun_prop) hG.comp_fst)

end LayerCake

/-! ### The maximal function -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The **centred maximal function** `M f (x) = sup_{r > 0} μ(B(x, r))⁻¹ ∫_{B(x, r)} f dμ` of
`f : E → ℝ≥0∞`, over the open balls of the norm of `E`. -/
def maximalFunction (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ

variable {μ}

omit [BorelSpace E] in
/-- `∫_{B(x,r)} f ≤ μ(B(x,r)) M f (x)` for `r > 0`. -/
theorem lintegral_ball_le_measure_mul_maximalFunction (f : E → ℝ≥0∞) (x : E) {r : ℝ}
    (hr : 0 < r) : ∫⁻ y in ball x r, f y ∂μ ≤ μ (ball x r) * maximalFunction μ f x := by
  have h0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have ht : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc ∫⁻ y in ball x r, f y ∂μ
      = μ (ball x r) * ((μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ)
          r hr

omit [BorelSpace E] in
/-- `M f (x) > t` if and only if `t μ(B(x,r)) < ∫_{B(x,r)} f` for some `r > 0`. -/
theorem lt_maximalFunction_iff {f : E → ℝ≥0∞} {x : E} {t : ℝ≥0∞} :
    t < maximalFunction μ f x ↔ ∃ r > 0, t * μ (ball x r) < ∫⁻ y in ball x r, f y ∂μ := by
  simp only [maximalFunction, lt_iSup_iff, exists_prop]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [← ENNReal.div_eq_inv_mul, ENNReal.lt_div_iff_mul_lt (Or.inl (measure_ball_pos μ x hr).ne')
    (Or.inl measure_ball_lt_top.ne)]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `∫_{B(x,r)} f ≤ c μ(B(x,r))` for every `r > 0`, then `M f (x) ≤ c`. -/
theorem maximalFunction_le_of_forall [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ≥0∞} {x : E} {c : ℝ≥0∞}
    (h : ∀ r > 0, ∫⁻ y in ball x r, f y ∂μ ≤ c * μ (ball x r)) : maximalFunction μ f x ≤ c := by
  refine iSup₂_le fun r hr ↦ ?_
  have h0 : μ (ball x r) ≠ 0 := (measure_ball_pos μ x hr).ne'
  have ht : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  calc (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, f y ∂μ ≤ (μ (ball x r))⁻¹ * (c * μ (ball x r)) := by
        gcongr; exact h r hr
    _ = c := by rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The maximal function only depends on the a.e. class of `f`. -/
theorem maximalFunction_congr_ae {f g : E → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    maximalFunction μ f = maximalFunction μ g := by
  ext x
  simp only [maximalFunction]
  congr! 4 with r hr
  exact lintegral_congr_ae (ae_restrict_of_ae h)

/-- **Lower semicontinuity** of the maximal function (for every `f`). -/
theorem lowerSemicontinuous_maximalFunction (f : E → ℝ≥0∞) :
    LowerSemicontinuous (maximalFunction μ f) := by
  intro x t ht
  obtain ⟨r, hr0, hr⟩ := lt_maximalFunction_iff.1 ht
  have hc : Continuous fun s : ℝ ↦ t * (ENNReal.ofReal (s ^ finrank ℝ E) * μ (ball (0 : E) 1)) :=
    (ENNReal.continuous_const_mul ht.ne_top).comp ((ENNReal.continuous_mul_const
      measure_ball_lt_top.ne).comp (ENNReal.continuous_ofReal.comp (continuous_pow _)))
  rw [Measure.addHaar_ball_of_pos μ x hr0] at hr
  obtain ⟨s, hst, hrs : r < s⟩ := (((hc.tendsto r).eventually (gt_mem_nhds hr)).filter_mono
    nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] r)
  filter_upwards [ball_mem_nhds x (sub_pos.2 hrs)] with x' hx'
  refine lt_maximalFunction_iff.2 ⟨s, hr0.trans hrs, ?_⟩
  rw [Measure.addHaar_ball_of_pos μ x' (hr0.trans hrs)]
  refine hst.trans_le (lintegral_mono_set (ball_subset ?_))
  rw [dist_comm]
  exact (mem_ball.1 hx').le

/-- The maximal function is measurable (for every `f`). -/
@[fun_prop]
theorem measurable_maximalFunction (f : E → ℝ≥0∞) : Measurable (maximalFunction μ f) :=
  (lowerSemicontinuous_maximalFunction f).measurable

/-! ### Weak type `(1, 1)` -/

/-- Weak type `(1, 1)` with the constant `τⁿ`, for every `τ > 3`. -/
private theorem mul_measure_lt_maximalFunction_le_of_three_lt (f : E → ℝ≥0∞) (t : ℝ≥0∞) {τ : ℝ}
    (hτ : 3 < τ) :
    t * μ {x | t < maximalFunction μ f x} ≤
      ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ x, f x ∂μ := by
  have hU := (lowerSemicontinuous_maximalFunction (μ := μ) f).isOpen_preimage t
  change t * μ (maximalFunction μ f ⁻¹' Ioi t) ≤ _
  simp_rw [hU.measure_eq_iSup_isCompact μ, ENNReal.mul_iSup]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
  choose! r hr0 hr using fun x (hx : x ∈ K) ↦ lt_maximalFunction_iff.1 (hKU hx)
  obtain ⟨s, hsK, hKs⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr0 x hx)
  obtain ⟨u, hus, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (s : Set E) id r _ (fun a ha ↦ Finset.single_le_sum (fun x hx ↦ (hr0 x (hsK x hx)).le) ha) τ hτ
  have hu : u.Countable := s.countable_toSet.mono hus
  have hsub : K ⊆ ⋃ b ∈ u, ball b (τ * r b) := hKs.trans <| iUnion₂_subset fun a ha ↦
    let ⟨b, hb, hab⟩ := hcov a ha
    hab.trans (subset_biUnion_of_mem (u := fun b ↦ ball b (τ * r b)) hb)
  calc t * μ K ≤ t * ∑' b : u, μ (ball (b : E) (τ * r b)) := by
        gcongr; exact (measure_mono hsub).trans (measure_biUnion_le μ hu _)
    _ = ENNReal.ofReal (τ ^ finrank ℝ E) * ∑' b : u, t * μ (ball (b : E) (r b)) := by
        simp_rw [Measure.addHaar_ball_mul_of_pos μ _ (show 0 < τ by linarith),
          Measure.addHaar_ball_center μ _ (r _), ENNReal.tsum_mul_left]
        ring
    _ ≤ ENNReal.ofReal (τ ^ finrank ℝ E) * ∑' b : u, ∫⁻ y in ball (b : E) (r b), f y ∂μ := by
        gcongr with b
        exact (hr b (hsK b (hus b.2))).le
    _ ≤ _ := by
        gcongr
        exact (lintegral_biUnion hu (fun _ _ ↦ measurableSet_ball) hdisj f).symm.trans_le
          (setLIntegral_le_lintegral _ _)

/-- **Weak type `(1, 1)` of the maximal function**: `t · μ{M f > t} ≤ 3ⁿ ∫ f` for every
`f : E → ℝ≥0∞` (not necessarily measurable) and every `t`, `n = dim E`. -/
theorem mul_measure_lt_maximalFunction_le (f : E → ℝ≥0∞) (t : ℝ≥0∞) :
    t * μ {x | t < maximalFunction μ f x} ≤ 3 ^ finrank ℝ E * ∫⁻ x, f x ∂μ := by
  have hlim : Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (τ ^ finrank ℝ E) * ∫⁻ x, f x ∂μ) (𝓝[>] 3)
      (𝓝 (ENNReal.ofReal (3 ^ finrank ℝ E) * ∫⁻ x, f x ∂μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
    exact (ENNReal.tendsto_ofReal ((continuous_pow _).tendsto 3)).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦
    mul_measure_lt_maximalFunction_le_of_three_lt f t (μ := μ) hτ)
  rwa [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h

/-! ### Strong type `(p, p)` -/

omit [BorelSpace E] in
/-- `M f ≤ M (f 1_{f > s}) + s`. -/
theorem maximalFunction_le_add {f : E → ℝ≥0∞} (s : ℝ≥0∞) (x : E) :
    maximalFunction μ f x ≤ maximalFunction μ ({y | s < f y}.indicator f) x + s := by
  refine maximalFunction_le_of_forall fun r hr ↦ ?_
  calc ∫⁻ y in ball x r, f y ∂μ ≤ ∫⁻ y in ball x r, ({y | s < f y}.indicator f y + s) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : s < f y
        · rw [indicator_of_mem (show y ∈ {y | s < f y} from hy)]; exact le_self_add
        · exact (not_lt.1 hy).trans le_add_self
    _ = ∫⁻ y in ball x r, {y | s < f y}.indicator f y ∂μ + s * μ (ball x r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ maximalFunction μ ({y | s < f y}.indicator f) x * μ (ball x r) + s * μ (ball x r) := by
        gcongr
        rw [mul_comm]
        exact lintegral_ball_le_measure_mul_maximalFunction _ x hr
    _ = _ := by ring

/-- The good-λ form of the weak type: `μ{M f > 2s} ≤ 3ⁿ s⁻¹ ∫_{f > s} f`. -/
private theorem measure_lt_maximalFunction_div_two_le (f : E → ℝ≥0∞) (s : ℝ≥0∞) :
    s * μ {x | s < maximalFunction μ f x / 2} ≤
      3 ^ finrank ℝ E * ∫⁻ x, {y | s < f y}.indicator f x ∂μ := by
  refine le_trans (mul_le_mul' le_rfl (measure_mono fun x hx ↦ ?_))
    (mul_measure_lt_maximalFunction_le _ s)
  rw [mem_ofPred_eq, ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    mul_two] at hx
  exact lt_of_add_lt_add_right (hx.trans_le (maximalFunction_le_add s x))

omit [BorelSpace E] in
/-- Tonelli for the strong-type bound: `∫_{(0,∞)} (∫_{g > s} g) p s^{p-2} ds = p/(p-1) ∫ gᵖ`. -/
private theorem lintegral_Ioi_lintegral_indicator_mul {g : E → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ s in Ioi (0 : ℝ), (∫⁻ x, {y | ENNReal.ofReal s < g y}.indicator g x ∂μ) *
      ENNReal.ofReal (p * s ^ (p - 2)) = ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, g x ^ p ∂μ := by
  have hp1 : 0 < p - 1 := by linarith
  have h := lintegral_rpow_eq_lintegral_meas_lt (ν := μ.withDensity g)
    (hg.mono_ac (withDensity_absolutelyContinuous μ g)) hp1
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg (hg.pow_const _)] at h
  have hg1 : ∀ x, g x ^ p = (g * fun x ↦ g x ^ (p - 1)) x := fun x ↦ by
    conv_lhs => rw [← add_sub_cancel 1 p]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le, ENNReal.rpow_one, Pi.mul_apply]
  simp_rw [hg1, h]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s ↦ ?_
  have hm : NullMeasurableSet {y | ENNReal.ofReal s < g y} μ :=
    nullMeasurableSet_lt aemeasurable_const hg
  rw [lintegral_indicator₀ hm, withDensity_apply₀ _ hm, mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring_nf

/-- **Strong type `(p, p)` of the maximal function** (maximal theorem): for `1 < p < ∞` and
a.e.-measurable `f : E → ℝ≥0∞`, `∫ (M f)ᵖ ≤ 2ᵖ 3ⁿ p/(p-1) ∫ fᵖ`, `n = dim E`. -/
theorem lintegral_maximalFunction_rpow_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ x, maximalFunction μ f x ^ p ∂μ ≤
      2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, f x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  calc ∫⁻ x, maximalFunction μ f x ^ p ∂μ
      = 2 ^ p * ∫⁻ x, (maximalFunction μ f x / 2) ^ p ∂μ := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top)]
        simp_rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ 2 ^ p * ∫⁻ s in Ioi (0 : ℝ), 3 ^ finrank ℝ E *
          ((∫⁻ x, {y | ENNReal.ofReal s < f y}.indicator f x ∂μ) *
            ENNReal.ofReal (p * s ^ (p - 2))) := by
        rw [lintegral_rpow_eq_lintegral_meas_lt (by fun_prop) hp0]
        gcongr 2 ^ p * ?_
        refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        rw [show p * s ^ (p - 1) = s * (p * s ^ (p - 2)) by
          rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hs.ne']; ring,
          ENNReal.ofReal_mul hs.le, ← mul_assoc, ← mul_assoc, mul_comm (μ _)]
        exact mul_le_mul' (measure_lt_maximalFunction_div_two_le f _) le_rfl
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_Ioi_lintegral_indicator_mul hf hp]
        ring

/-- **Strong type `(p, p)` of the maximal function, norm form**: for `1 < p < ∞` and
a.e.-measurable `f : E → ℝ≥0∞`, `‖M f‖_{Lᵖ} ≤ 2 (3ⁿ p/(p-1))^{1/p} ‖f‖_{Lᵖ}`, `n = dim E`. -/
theorem eLpNorm_maximalFunction_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ⊤) :
    eLpNorm (maximalFunction μ f) p μ ≤ 2 * (3 ^ finrank ℝ E *
      ENNReal.ofReal (p.toReal / (p.toReal - 1))) ^ (1 / p.toReal) * eLpNorm f p μ := by
  have hP : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hpt hp
  have hP0 : 0 < p.toReal := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_maximalFunction f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable, one_div,
    ENNReal.rpow_inv_le_iff hP0, ENNReal.mul_rpow_of_nonneg _ _ hP0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ENNReal.rpow_inv_rpow hP0.ne',
    ENNReal.rpow_inv_rpow hP0.ne', ← mul_assoc]
  exact lintegral_maximalFunction_rpow_le hf hP

/-- **The maximal function on `L^∞`**: `‖M f‖_{L^∞} ≤ ‖f‖_{L^∞}` for a.e.-measurable
`f : E → ℝ≥0∞`. -/
theorem eLpNorm_maximalFunction_top_le {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm (maximalFunction μ f) ⊤ μ ≤ eLpNorm f ⊤ μ := by
  rw [eLpNorm_exponent_top (measurable_maximalFunction f).aestronglyMeasurable,
    eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦
    maximalFunction_le_of_forall fun r _ ↦ ?_)
  rw [← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f)))

end PDEResLib
