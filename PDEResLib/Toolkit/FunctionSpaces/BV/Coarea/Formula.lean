import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Smooth
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Exhaustion
import PDEResLib.Toolkit.FunctionSpaces.BV.Coarea.LevelSets
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# The coarea formula

For every real-valued function `u`, locally integrable on an open set `Ω`,

  `|Du|(Ω) = ∫ P({u > t}; Ω) dt`

(`PDEResLib.variation_eq_lintegral_perimeter`; Fleming–Rishel, Evans–Gariepy §5.5, Theorem 1). Both
sides may be infinite.

## Consequences

* `PDEResLib.HasWeakFDeriv.lintegral_eNorm_eq_lintegral_perimeter`: `∫_Ω |Du| = ∫ P({u > t}; Ω) dt`
  for weakly differentiable `u`, and `PDEResLib.lintegral_eNorm_fderiv_eq_lintegral_perimeter` for
  `u` of class `C¹`.
* `PDEResLib.MemBV.ae_perimeter_superlevel_lt_top`: almost all superlevel sets of a function of
  bounded variation have finite perimeter.
* `PDEResLib.exists_mem_Ioo_perimeter_superlevel_le`: every interval `(a, b)` contains a level `t`
  with `(b - a) P({u > t}; Ω) ≤ |Du|(Ω)`.

## Proof

* `≤`: for a test field `Φ`, `∫_Ω div Φ = 0`, so by the layer cake representation of `u` and
  Fubini's theorem `∫_Ω u div Φ = ∫ (∫_{u > t} div Φ) dt ≤ ∫ P({u > t}; Ω) dt`.
* `≥` for weakly differentiable `u`: the truncations `min((u - t)⁺, h) / h` converge to `1_{u > t}`
  as `h → 0`, and have variation `h⁻¹ ∫_{t < u < t + h} |Du|`, whose integral over `t` is
  `∫_Ω |Du|`. Conclude with the lower semicontinuity of the perimeter and Fatou's lemma.
* `≥` for `u ∈ L¹(Ω)`: approximate by functions of `W^{1,1}(Ω)` with convergence of the variation.
  For a subsequence, almost all superlevel sets converge in measure. Again conclude with lower
  semicontinuity and Fatou's lemma.
* `≥` in general: exhaust `Ω` and use monotone convergence.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal RealInnerProductSpace Distributions symmDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {u : E → ℝ}

/-! ### The variation is at most the integral of the perimeters -/

/-- `ofReal (∫ h) ≤ ∫⁻ ofReal h`, for every real function `h`. -/
theorem ofReal_integral_le_lintegral_ofReal {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (h : X → ℝ) : ENNReal.ofReal (∫ x, h x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν := by
  by_cases hi : Integrable h ν
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · simp [integral_undef hi]

/-- The integral of the divergence of a test field, paired with a constant, is `0`. -/
theorem setIntegral_inner_const_fieldDiv_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c : F) (Φ : 𝓓(Ω, HSHom E F)) :
    ∫ x in Ω, ⟪c, fieldDiv Φ x⟫ ∂μ = 0 := by
  have h : HasWeakFDeriv μ Ω (fun _ : E ↦ c) (fderiv ℝ fun _ : E ↦ c) :=
    hasWeakFDeriv_of_contDiffOn contDiffOn_const
  rw [h.setIntegral_inner_fieldDiv_eq_neg]
  simp

/-- One half of the coarea formula: `|Du|(Ω) ≤ ∫ P({u > t}; Ω) dt`. -/
theorem variation_le_lintegral_perimeter (hu : LocallyIntegrableOn u Ω μ) :
    variation μ Ω u ≤ ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have hum : AEStronglyMeasurable u (μ.restrict Ω) := hu.aestronglyMeasurable
  have hψ1 : Integrable (fieldDiv Φ) (μ.restrict Ω) := by
    have h := (integrable_inner_fieldDiv
      ((locallyIntegrable_const (μ := μ) (1 : ℝ)).locallyIntegrableOn _) Φ).integrableOn
        (s := (Ω : Set E))
    simp only [conj_trivial, RCLike.inner_apply, mul_one] at h
    exact h
  have hψ0 : ∫ x in Ω, fieldDiv Φ x ∂μ = 0 := by
    have h := setIntegral_inner_const_fieldDiv_eq_zero (μ := μ) (Ω := Ω) (1 : ℝ) Φ
    simpa using h
  have hi : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b ↦ mul_comm _ _
  have huψ : Integrable (fun x ↦ u x * fieldDiv Φ x) (μ.restrict Ω) :=
    (integrable_inner_fieldDiv hu Φ).integrableOn.congr (.of_forall fun x ↦ hi _ _)
  simp only [hi]
  rw [integral_mul_eq_integral_superlevel hum hψ1 hψ0 huψ]
  refine (ofReal_integral_le_lintegral_ofReal _).trans (lintegral_mono fun t ↦ ?_)
  have h := ofReal_integral_le_variation (u := {x | t < u x}.indicator fun _ ↦ (1 : ℝ)) (μ := μ)
    Φ hΦ
  simp only [hi] at h
  exact h

/-! ### Weakly differentiable functions -/

/-- The variation of the normalised truncation `min((u - t)⁺, h) / h` is
`h⁻¹ ∫_{t < u < t + h} |Du|`. -/
private theorem variation_truncation {Du : E → E →L[ℝ] ℝ} (hD : HasWeakFDeriv μ Ω u Du)
    (t h : ℝ) :
    variation μ Ω (h⁻¹ • fun x ↦ min (max (u x - t) 0) (t + h - t)) =
      ‖h⁻¹‖ₑ * ∫⁻ x in Ω, {x | t < u x ∧ u x < t + h}.indicator (fun x ↦ ‖Du x‖ₑ) x ∂μ := by
  rw [variation_const_smul, (hD.min_max_sub_const t (t + h)).variation_eq_real]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ {x | t < u x ∧ u x < t + h}
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ← ofReal_norm, norm_zero,
      ENNReal.ofReal_zero]

/-- The perimeter of a superlevel set as a lower limit of integrals of `|Du|` over thin layers. -/
private theorem perimeter_superlevel_le_liminf {Du : E → E →L[ℝ] ℝ} (hD : HasWeakFDeriv μ Ω u Du)
    {h : ℕ → ℝ} (h0 : ∀ k, 0 < h k) (hh : Tendsto h atTop (𝓝 0)) (t : ℝ) :
    perimeter μ Ω {x | t < u x} ≤ liminf (fun k ↦ ‖(h k)⁻¹‖ₑ *
      ∫⁻ x in Ω, {x | t < u x ∧ u x < t + h k}.indicator (fun x ↦ ‖Du x‖ₑ) x ∂μ) atTop := by
  have hu : LocallyIntegrableOn u Ω μ := (hD.2 0).1
  have hum : AEStronglyMeasurable u (μ.restrict Ω) := hu.aestronglyMeasurable
  simp only [← variation_truncation hD]
  have hw : ∀ k, LocallyIntegrableOn
      ((h k)⁻¹ • fun x ↦ min (max (u x - t) 0) (t + h k - t)) Ω μ := fun k ↦
    ((hD.min_max_sub_const t (t + h k)).2 0).1.smul _
  refine variation_le_liminf hw
    (locallyIntegrableOn_indicator_one (nullMeasurableSet_superlevel hum t)) fun K hK hKc ↦ ?_
  have hle : μ.restrict K ≤ μ.restrict Ω := Measure.restrict_mono hK le_rfl
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  have hlim : Tendsto (fun k ↦ t + h k) atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hh.const_add t, .of_forall fun k ↦ ?_⟩
    simpa using h0 k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_measure_lt_and_le (hum.mono_measure hle) t).comp hlim) (fun _ ↦ zero_le) fun k ↦ ?_
  have hS : NullMeasurableSet {x | t < u x ∧ u x ≤ t + h k} (μ.restrict K) :=
    (nullMeasurableSet_superlevel (hum.mono_measure hle) t).inter
      (nullMeasurableSet_le (hum.mono_measure hle).aemeasurable aemeasurable_const)
  have hm : AEStronglyMeasurable (((h k)⁻¹ • fun x ↦ min (max (u x - t) 0) (t + h k - t)) -
      {x | t < u x}.indicator fun _ ↦ (1 : ℝ)) (μ.restrict K) :=
    ((hw k).aestronglyMeasurable.mono_measure hle).sub (aestronglyMeasurable_const.indicator₀
      (nullMeasurableSet_superlevel (hum.mono_measure hle) t))
  rw [Function.comp_apply, ← lintegral_eNorm_indicator_one hS,
    ← eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_const.indicator₀ hS)]
  refine eLpNorm_mono hm fun x ↦ ?_
  have hk := h0 k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  by_cases h1 : t < u x
  · by_cases h2 : u x ≤ t + h k
    · rw [indicator_of_mem (show x ∈ {x | t < u x} from h1),
        indicator_of_mem (show x ∈ {x | t < u x ∧ u x ≤ t + h k} from ⟨h1, h2⟩),
        max_eq_left (by linarith), min_eq_left (by linarith), norm_one, Real.norm_eq_abs, abs_le]
      have h3 : 0 ≤ (h k)⁻¹ * (u x - t) := mul_nonneg (inv_pos.2 hk).le (by linarith)
      have h4 : (h k)⁻¹ * (u x - t) ≤ 1 := by
        rw [← div_eq_inv_mul, div_le_one hk]
        linarith
      constructor <;> linarith
    · rw [indicator_of_mem (show x ∈ {x | t < u x} from h1), max_eq_left (by linarith),
        min_eq_right (by linarith), inv_mul_cancel₀ hk.ne', sub_self, norm_zero]
      exact norm_nonneg _
  · rw [indicator_of_notMem (show x ∉ {x | t < u x} from h1), max_eq_right (by linarith),
      min_eq_left hk.le, mul_zero, sub_self, norm_zero]
    exact norm_nonneg _

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The integral over `t` of the integral of `|Du|` over the layer `{t < u < t + h}`, divided by
`h`, is `∫_Ω |Du|`. -/
private theorem lintegral_layer_eq [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Du : E → E →L[ℝ] ℝ} (hD : HasWeakFDeriv μ Ω u Du) {h : ℝ}
    (h0 : 0 < h) :
    AEMeasurable (fun t : ℝ ↦ ‖h⁻¹‖ₑ *
      ∫⁻ x in Ω, {x | t < u x ∧ u x < t + h}.indicator (fun x ↦ ‖Du x‖ₑ) x ∂μ) ∧
    ∫⁻ t : ℝ, ‖h⁻¹‖ₑ *
      ∫⁻ x in Ω, {x | t < u x ∧ u x < t + h}.indicator (fun x ↦ ‖Du x‖ₑ) x ∂μ =
        ∫⁻ x in Ω, ‖Du x‖ₑ ∂μ := by
  have hum : AEStronglyMeasurable u (μ.restrict Ω) := (hD.2 0).1.aestronglyMeasurable
  have hDm : AEMeasurable (fun x ↦ ‖Du x‖ₑ) (μ.restrict Ω) :=
    hD.locallyIntegrableOn_deriv.aestronglyMeasurable.eNorm
  set S : Set (ℝ × E) := {p | p.1 < u p.2} ∩ {p | u p.2 < p.1 + h}
  have hS : NullMeasurableSet S ((volume : Measure ℝ).prod (μ.restrict Ω)) :=
    (nullMeasurableSet_lt measurable_fst.aemeasurable hum.comp_snd.aemeasurable).inter
      (nullMeasurableSet_lt hum.comp_snd.aemeasurable (measurable_fst.add_const h).aemeasurable)
  have hG : AEMeasurable (S.indicator fun p ↦ ‖Du p.2‖ₑ)
      ((volume : Measure ℝ).prod (μ.restrict Ω)) := hDm.comp_snd.indicator₀ hS
  have e : ∀ t x, {x | t < u x ∧ u x < t + h}.indicator (fun x ↦ ‖Du x‖ₑ) x =
      S.indicator (fun p ↦ ‖Du p.2‖ₑ) (t, x) := fun _ _ ↦ rfl
  simp only [e]
  have hGt := hG.lintegral_prod_right'
  refine ⟨hGt.const_mul _, ?_⟩
  rw [lintegral_const_mul'' _ hGt, lintegral_lintegral_swap (f := fun t x ↦
    S.indicator (fun p ↦ ‖Du p.2‖ₑ) (t, x)) hG]
  have h1 : ∀ x, ∫⁻ t : ℝ, S.indicator (fun p ↦ ‖Du p.2‖ₑ) (t, x) =
      ENNReal.ofReal h * ‖Du x‖ₑ := fun x ↦ by
    have h2 : (fun t : ℝ ↦ S.indicator (fun p ↦ ‖Du p.2‖ₑ) (t, x)) =
        (Ioo (u x - h) (u x)).indicator fun _ ↦ ‖Du x‖ₑ := funext fun t ↦ by
      have h3 : (t, x) ∈ S ↔ t ∈ Ioo (u x - h) (u x) :=
        ⟨fun hx ↦ ⟨sub_lt_iff_lt_add.2 hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, sub_lt_iff_lt_add.1 hx.1⟩⟩
      by_cases ht : (t, x) ∈ S
      · rw [indicator_of_mem ht, indicator_of_mem (h3.1 ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt h3.2 ht)]
    rw [h2, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_sub_cancel, mul_comm]
  simp only [h1]
  rw [lintegral_const_mul'' _ hDm, ← mul_assoc, ← ofReal_norm, Real.norm_of_nonneg
    (inv_pos.2 h0).le, ← ENNReal.ofReal_mul (inv_pos.2 h0).le, inv_mul_cancel₀ h0.ne',
    ENNReal.ofReal_one, one_mul]

/-- The other half of the coarea formula, for weakly differentiable functions. -/
private theorem lintegral_perimeter_le_of_hasWeakFDeriv {Du : E → E →L[ℝ] ℝ}
    (hD : HasWeakFDeriv μ Ω u Du) :
    ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} ≤ variation μ Ω u := by
  set h : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have h0 : ∀ k, 0 < h k := fun k ↦ Nat.one_div_pos_of_nat
  have hlayer := fun k ↦ lintegral_layer_eq hD (h0 k)
  refine (lintegral_mono fun t ↦ perimeter_superlevel_le_liminf hD h0
    tendsto_one_div_add_atTop_nhds_zero_nat t).trans ?_
  refine (lintegral_liminf_le' fun k ↦ (hlayer k).1).trans ?_
  simp only [(hlayer _).2, liminf_const]
  exact hD.variation_eq_real.ge

/-! ### Integrable functions -/

/-- The other half of the coarea formula, for functions in `L¹(Ω)`. -/
private theorem lintegral_perimeter_le_of_memLp (hu : MemLp u 1 (μ.restrict Ω)) :
    ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} ≤ variation μ Ω u := by
  rcases eq_or_ne (variation μ Ω u) ⊤ with ht | ht
  · rw [ht]
    exact le_top
  obtain ⟨g, -, hgW, hg1, hgV⟩ :=
    MemBV.exists_memWkp_tendsto_variation (μ := μ) (Ω := Ω) ⟨hu, ht.lt_top⟩
  have hum := hu.aestronglyMeasurable
  have hgm := fun n ↦ (hgW n).memLp.aestronglyMeasurable
  -- a subsequence converging fast
  have hsub : ∀ k : ℕ, ∃ n, k ≤ n ∧ eLpNorm (g n - u) 1 (μ.restrict Ω) < 2⁻¹ ^ k := fun k ↦
    ((eventually_ge_atTop k).and (hg1.eventually_lt_const
      (ENNReal.pow_pos (by simp) k))).exists
  choose N hNk hN using hsub
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hNk tendsto_id
  set d : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ μ.restrict Ω ({x | t < g (N k) x} ∆ {x | t < u x})
  have hdm : ∀ k, AEMeasurable (d k) := fun k ↦ by
    have hS : NullMeasurableSet ({p : ℝ × E | p.1 < g (N k) p.2} ∆ {p | p.1 < u p.2})
        ((volume : Measure ℝ).prod (μ.restrict Ω)) :=
      (nullMeasurableSet_lt measurable_fst.aemeasurable (hgm (N k)).comp_snd.aemeasurable).symmDiff
        (nullMeasurableSet_lt measurable_fst.aemeasurable hum.comp_snd.aemeasurable)
    refine (aemeasurable_one.indicator₀ hS :
      AEMeasurable (indicator _ (1 : ℝ × E → ℝ≥0∞)) _).lintegral_prod_right'.congr
        (.of_forall fun t ↦ ?_)
    dsimp only [d]
    rw [← lintegral_indicator_one₀ ((nullMeasurableSet_superlevel (hgm (N k)) t).symmDiff
      (nullMeasurableSet_superlevel hum t))]
    rfl
  have hdt : ∀ᵐ t : ℝ, Tendsto (fun k ↦ d k t) atTop (𝓝 0) := by
    have h1 : ∫⁻ t : ℝ, ∑' k, d k t ≠ ⊤ := by
      rw [lintegral_tsum hdm]
      refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_ (tsum_le_tsum fun k ↦ ?_)
      · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.ofNat_ne_top
      · rw [lintegral_measure_symmDiff_superlevel (hgm (N k)) hum]
        exact (hN k).le
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hdm) h1] with t ht
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have hP : ∀ᵐ t : ℝ, perimeter μ Ω {x | t < u x} ≤
      liminf (fun k ↦ perimeter μ Ω {x | t < g (N k) x}) atTop := by
    filter_upwards [hdt] with t ht
    refine perimeter_le_liminf (fun k ↦ nullMeasurableSet_superlevel (hgm (N k)) t)
      (nullMeasurableSet_superlevel hum t) fun K hK _ ↦ ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun k ↦ Measure.restrict_mono hK le_rfl _
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le fun k ↦
    measurable_perimeter_superlevel (hgm (N k))).trans ?_)
  rw [← (hgV.comp hNt).liminf_eq]
  exact liminf_le_liminf (.of_forall fun k ↦
    lintegral_perimeter_le_of_hasWeakFDeriv ((hgW (N k)).hasWeakFDeriv_weakFDeriv le_rfl))

/-! ### The formula -/

/-- **The coarea formula in `BV`** (Fleming–Rishel): for `u` real-valued and locally integrable on
the open set `Ω`, `|Du|(Ω) = ∫ P({u > t}; Ω) dt`. -/
theorem variation_eq_lintegral_perimeter (hu : LocallyIntegrableOn u Ω μ) :
    variation μ Ω u = ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} := by
  refine (variation_le_lintegral_perimeter hu).antisymm ?_
  obtain ⟨U, hUm, hUc, hUΩ, hUK⟩ := exists_opens_exhaustion Ω
  have hle : ∀ k, U k ≤ Ω := fun k ↦ subset_closure.trans (hUΩ k)
  have hLp : ∀ k, MemLp u 1 (μ.restrict (U k)) := fun k ↦ memLp_one_iff_integrable.2
    ((hu.integrableOn_compact_subset (hUΩ k) (hUc k)).mono_set subset_closure)
  have e : ∀ t : ℝ, perimeter μ Ω {x | t < u x} = ⨆ k, perimeter μ (U k) {x | t < u x} := fun t ↦
    variation_eq_iSup_of_exhaustion hle hUK _
  simp only [e]
  rw [lintegral_iSup (fun k ↦ measurable_perimeter_superlevel (hLp k).aestronglyMeasurable)
    fun i j hij t ↦ perimeter_mono (hUm hij)]
  exact iSup_le fun k ↦ (lintegral_perimeter_le_of_memLp (hLp k)).trans (variation_mono (hle k))

/-- **The coarea formula for weakly differentiable functions**:
`∫_Ω |Du| = ∫ P({u > t}; Ω) dt`. -/
theorem HasWeakFDeriv.lintegral_eNorm_eq_lintegral_perimeter {Du : E → E →L[ℝ] ℝ}
    (hD : HasWeakFDeriv μ Ω u Du) :
    ∫⁻ x in Ω, ‖Du x‖ₑ ∂μ = ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} := by
  rw [← hD.variation_eq_real, variation_eq_lintegral_perimeter (hD.2 0).1]

/-- **The coarea formula for `C¹` functions**: `∫_Ω |Du| = ∫ P({u > t}; Ω) dt`. -/
theorem lintegral_eNorm_fderiv_eq_lintegral_perimeter (hu : ContDiffOn ℝ 1 u Ω) :
    ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ ∂μ = ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} :=
  (hasWeakFDeriv_of_contDiffOn hu).lintegral_eNorm_eq_lintegral_perimeter

/-! ### Consequences -/

/-- **Almost all superlevel sets of a function of bounded variation have finite perimeter.** -/
theorem MemBV.ae_perimeter_superlevel_lt_top (hu : MemBV μ Ω u) :
    ∀ᵐ t : ℝ, perimeter μ Ω {x | t < u x} < ⊤ := by
  refine ae_lt_top (measurable_perimeter_superlevel hu.memLp.aestronglyMeasurable) ?_
  rw [← variation_eq_lintegral_perimeter hu.locallyIntegrableOn]
  exact hu.2.ne

/-- A function of `L¹(Ω)` has bounded variation iff the perimeters of its superlevel sets have a
finite integral. -/
theorem memBV_iff_lintegral_perimeter_lt_top (hu : MemLp u 1 (μ.restrict Ω)) :
    MemBV μ Ω u ↔ ∫⁻ t : ℝ, perimeter μ Ω {x | t < u x} < ⊤ := by
  rw [← variation_eq_lintegral_perimeter
    (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hu))]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩

/-- **Choice of a good level**: every interval `(a, b)` contains a level `t` with
`(b - a) P({u > t}; Ω) ≤ |Du|(Ω)`. -/
theorem exists_mem_Ioo_perimeter_superlevel_le (hu : LocallyIntegrableOn u Ω μ) {a b : ℝ}
    (hab : a < b) :
    ∃ t ∈ Ioo a b, ENNReal.ofReal (b - a) * perimeter μ Ω {x | t < u x} ≤ variation μ Ω u := by
  have h0 : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by simp [hab]
  have ht : (volume : Measure ℝ) (Ioo a b) ≠ ⊤ := by simp
  obtain ⟨t, htab, hle⟩ := exists_le_setLAverage h0 ht
    (measurable_perimeter_superlevel hu.aestronglyMeasurable).aemeasurable
  refine ⟨t, htab, ?_⟩
  rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht), Real.volume_Ioo,
    mul_comm] at hle
  refine hle.trans ?_
  rw [variation_eq_lintegral_perimeter hu]
  exact setLIntegral_le_lintegral _ _

end PDEResLib
