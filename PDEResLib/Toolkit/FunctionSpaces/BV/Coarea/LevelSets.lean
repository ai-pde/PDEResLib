import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Basic

/-!
# The perimeter of the superlevel sets

Let `u` be real-valued and locally integrable on the open set `Ω`. This file contains the
preparations for the coarea formula:

* `PDEResLib.measurable_perimeter_superlevel`: the perimeter `t ↦ P({u > t}; Ω)` of the superlevel
  sets is a Borel function of `t`. It is lower semicontinuous from the right, since
  `1_{u > t} → 1_{u > s}` in `L¹_loc` as `t ↓ s`.
* `PDEResLib.integral_mul_eq_integral_superlevel`: `∫ u ψ = ∫ (∫_{u > t} ψ) dt` if `∫ ψ = 0`, and
  `PDEResLib.lintegral_measure_symmDiff_superlevel`: the integral over `t` of the measure of
  `{u > t} ∆ {v > t}` is `‖u - v‖_{L¹}`.
* `PDEResLib.integral_layer` and `PDEResLib.integral_abs_layer`: the layer cake representation
  `a = ∫ (1_{t < a} - 1_{t < 0}) dt` of a real number `a`, and `|a| = ∫ |1_{t < a} - 1_{t < 0}| dt`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal symmDiff

noncomputable section

namespace PDEResLib

/-! ### The layer cake representation of a real number -/

/-- The function `1_{t < a} - 1_{t < 0}` of `t`, whose integral is `a`. -/
def layer (a t : ℝ) : ℝ := (Iio a).indicator 1 t - (Iio 0).indicator 1 t

/-- For `a ≥ 0`, `layer a` is the indicator function of `[0, a)`. -/
theorem layer_of_nonneg {a : ℝ} (ha : 0 ≤ a) : layer a = (Ico 0 a).indicator 1 := by
  funext t
  by_cases h0 : t < 0
  · simp [layer, h0, h0.trans_le ha, not_le.2 h0]
  · by_cases h1 : t < a <;> simp [layer, h0, h1, not_lt.1 h0]

/-- For `a ≤ 0`, `layer a` is minus the indicator function of `[a, 0)`. -/
theorem layer_of_nonpos {a : ℝ} (ha : a ≤ 0) : layer a = -(Ico a 0).indicator 1 := by
  funext t
  by_cases h1 : t < a
  · simp [layer, h1, h1.trans_le ha, not_le.2 h1]
  · by_cases h0 : t < 0 <;> simp [layer, h0, h1, not_lt.1 h1]

/-- `layer a` is integrable. -/
theorem integrable_layer (a : ℝ) : Integrable (layer a) := by
  have h : ∀ b c : ℝ, Integrable ((Ico b c).indicator (1 : ℝ → ℝ)) := fun b c ↦
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  rcases le_total 0 a with ha | ha
  · rw [layer_of_nonneg ha]
    exact h _ _
  · rw [layer_of_nonpos ha]
    exact (h _ _).neg

/-- **The layer cake representation of a real number**: `∫ (1_{t < a} - 1_{t < 0}) dt = a`. -/
theorem integral_layer (a : ℝ) : ∫ t, layer a t = a := by
  rcases le_total 0 a with ha | ha
  · rw [layer_of_nonneg ha, integral_indicator_one measurableSet_Ico]
    simp [ha]
  · rw [layer_of_nonpos ha]
    simp only [Pi.neg_apply]
    rw [integral_neg, integral_indicator_one measurableSet_Ico]
    simp [ha]

/-- `∫ |1_{t < a} - 1_{t < 0}| dt = |a|`. -/
theorem integral_abs_layer (a : ℝ) : ∫ t, |layer a t| = |a| := by
  have h : ∀ (b c t : ℝ), |(Ico b c).indicator (1 : ℝ → ℝ) t| = (Ico b c).indicator 1 t :=
    fun b c t ↦ abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  rcases le_total 0 a with ha | ha
  · rw [layer_of_nonneg ha]
    simp only [h]
    rw [integral_indicator_one measurableSet_Ico]
    simp [ha, abs_of_nonneg ha]
  · rw [layer_of_nonpos ha]
    simp only [Pi.neg_apply, abs_neg, h]
    rw [integral_indicator_one measurableSet_Ico]
    simp [ha, abs_of_nonpos ha]

/-! ### Superlevel sets -/

section Measure

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u v : X → ℝ}

/-- The superlevel sets of an a.e. measurable function are a.e. measurable. -/
theorem nullMeasurableSet_superlevel (hu : AEStronglyMeasurable u ν) (t : ℝ) :
    NullMeasurableSet {x | t < u x} ν :=
  nullMeasurableSet_lt aemeasurable_const hu.aemeasurable

/-- `ν {s < u ≤ t} → 0` as `t ↓ s`, for a finite measure `ν`. -/
theorem tendsto_measure_lt_and_le [IsFiniteMeasure ν] (hu : AEStronglyMeasurable u ν) (s : ℝ) :
    Tendsto (fun t ↦ ν {x | s < u x ∧ u x ≤ t}) (𝓝[>] s) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := ν) (s := fun t : ℝ ↦ {x | s < u x ∧ u x ≤ t}) (a := s)
    (fun t _ ↦ (nullMeasurableSet_superlevel hu s).inter
      (nullMeasurableSet_le hu.aemeasurable aemeasurable_const))
    (fun i j _ hij x hx ↦ ⟨hx.1, hx.2.trans hij⟩) ⟨s + 1, by simp, measure_ne_top _ _⟩
  have e : (⋂ r > s, {x | s < u x ∧ u x ≤ r}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    simp only [mem_iInter, mem_ofPred_eq] at hx
    have h1 := (hx (s + 1) (by simp)).1
    exact h1.not_ge (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ (hx r hr).2)
  rw [e, measure_empty] at h
  exact h

/-- **The layer cake formula for the `L¹` distance**: the integral over `t` of the measure of
`{u > t} ∆ {v > t}` is `‖u - v‖_{L¹}`. -/
theorem lintegral_measure_symmDiff_superlevel [SFinite ν] (hu : AEStronglyMeasurable u ν)
    (hv : AEStronglyMeasurable v ν) :
    ∫⁻ t : ℝ, ν ({x | t < u x} ∆ {x | t < v x}) = eLpNorm (u - v) 1 ν := by
  set S : Set (ℝ × X) := {p | p.1 < u p.2} ∆ {p | p.1 < v p.2}
  have hS : NullMeasurableSet S ((volume : Measure ℝ).prod ν) :=
    (nullMeasurableSet_lt measurable_fst.aemeasurable hu.comp_snd.aemeasurable).symmDiff
      (nullMeasurableSet_lt measurable_fst.aemeasurable hv.comp_snd.aemeasurable)
  have h1 : ∀ t : ℝ, ν ({x | t < u x} ∆ {x | t < v x}) = ∫⁻ x, S.indicator 1 (t, x) ∂ν := fun t ↦ by
    rw [← lintegral_indicator_one₀
      ((nullMeasurableSet_superlevel hu t).symmDiff (nullMeasurableSet_superlevel hv t))]
    rfl
  have hSm : AEMeasurable (Function.uncurry fun (t : ℝ) (x : X) ↦
      S.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) ((volume : Measure ℝ).prod ν) :=
    aemeasurable_one.indicator₀ hS
  simp only [h1]
  rw [lintegral_lintegral_swap hSm, eLpNorm_one_eq_lintegral_eNorm (hu.sub hv)]
  refine lintegral_congr fun x ↦ ?_
  have h2 : (fun t : ℝ ↦ S.indicator (1 : ℝ × X → ℝ≥0∞) (t, x)) =
      (Ico (min (u x) (v x)) (max (u x) (v x))).indicator 1 := funext fun t ↦ by
    have : (t, x) ∈ S ↔ t ∈ Ico (min (u x) (v x)) (max (u x) (v x)) := by
      simp only [S, mem_symmDiff, mem_ofPred_eq, mem_Ico, min_le_iff, lt_max_iff, not_lt]
      constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨.inr h', .inl h⟩
        · exact ⟨.inl h', .inr h⟩
      · rintro ⟨h | h, h' | h'⟩
        · exact absurd h' (not_lt.2 h)
        · exact .inr ⟨h', h⟩
        · exact .inl ⟨h', h⟩
        · exact absurd h' (not_lt.2 h)
    by_cases ht : (t, x) ∈ S
    · rw [indicator_of_mem ht, indicator_of_mem (this.1 ht)]
      rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt this.2 ht)]
  rw [h2, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, max_sub_min_eq_abs',
    ← Real.norm_eq_abs, ofReal_norm]
  rfl

/-- **The layer cake formula for a weighted integral**: if `∫ ψ = 0`, then
`∫ u ψ = ∫ (∫_{u > t} ψ) dt`. -/
theorem integral_mul_eq_integral_superlevel [SFinite ν] {ψ : X → ℝ} (hu : AEStronglyMeasurable u ν)
    (hψ : Integrable ψ ν) (hψ0 : ∫ x, ψ x ∂ν = 0) (huψ : Integrable (fun x ↦ u x * ψ x) ν) :
    ∫ x, u x * ψ x ∂ν =
      ∫ t : ℝ, ∫ x, {x | t < u x}.indicator (fun _ ↦ (1 : ℝ)) x * ψ x ∂ν := by
  have h1 : NullMeasurableSet {p : ℝ × X | p.1 < u p.2} ((volume : Measure ℝ).prod ν) :=
    nullMeasurableSet_lt measurable_fst.aemeasurable hu.comp_snd.aemeasurable
  have h2 : MeasurableSet {p : ℝ × X | p.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have hlm : AEStronglyMeasurable (fun p : ℝ × X ↦ layer (u p.2) p.1)
      ((volume : Measure ℝ).prod ν) :=
    (((aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ h1).sub
      ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator h2)).congr (.of_forall fun p ↦ rfl)
  have hfm : AEStronglyMeasurable (fun p : ℝ × X ↦ layer (u p.2) p.1 * ψ p.2)
      ((volume : Measure ℝ).prod ν) := hlm.mul hψ.aestronglyMeasurable.comp_snd
  have hn : ∀ x, ∫ t, ‖layer (u x) t * ψ x‖ = ‖u x * ψ x‖ := fun x ↦ by
    simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integral_abs_layer]
  have hfi : Integrable (fun p : ℝ × X ↦ layer (u p.2) p.1 * ψ p.2)
      ((volume : Measure ℝ).prod ν) := by
    refine (integrable_prod_iff' hfm).2
      ⟨.of_forall fun x ↦ (integrable_layer (u x)).mul_const (ψ x), ?_⟩
    exact huψ.norm.congr (.of_forall fun x ↦ (hn x).symm)
  calc ∫ x, u x * ψ x ∂ν = ∫ x, (∫ t, layer (u x) t * ψ x) ∂ν := by
        simp only [integral_mul_const, integral_layer]
    _ = ∫ t : ℝ, ∫ x, layer (u x) t * ψ x ∂ν :=
        (integral_integral_swap (f := fun t x ↦ layer (u x) t * ψ x) hfi).symm
    _ = _ := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        have hi : Integrable (fun x ↦ {x | t < u x}.indicator (fun _ ↦ (1 : ℝ)) x * ψ x) ν :=
          (hψ.indicator₀ (nullMeasurableSet_superlevel hu t)).congr (.of_forall fun x ↦ by
            by_cases hx : t < u x <;> simp [hx])
        have e : ∀ x, layer (u x) t * ψ x = {x | t < u x}.indicator (fun _ ↦ (1 : ℝ)) x * ψ x -
            (Iio (0 : ℝ)).indicator 1 t * ψ x := fun x ↦ by
          rw [← sub_mul]
          rfl
        simp only [e]
        rw [integral_sub hi (hψ.const_mul _), integral_const_mul, hψ0, mul_zero, sub_zero]

end Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E}
  {u : E → ℝ}

/-- **The perimeter of the superlevel sets is a Borel function of the level.** -/
theorem measurable_perimeter_superlevel (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    Measurable fun t : ℝ ↦ perimeter μ Ω {x | t < u x} := by
  refine measurable_of_Ioi fun c ↦ .of_mem_nhdsGT fun s (hs : c < _) ↦ ?_
  have h : perimeter μ Ω {x | s < u x} ≤
      liminf (fun t : ℝ ↦ perimeter μ Ω {x | t < u x}) (𝓝[>] s) := by
    refine perimeter_le_liminf (fun t ↦ nullMeasurableSet_superlevel hu t)
      (nullMeasurableSet_superlevel hu s) fun K hK hKc ↦ ?_
    have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    refine (tendsto_measure_lt_and_le
      (hu.mono_measure (Measure.restrict_mono hK le_rfl)) s).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    congr 1
    ext x
    simp only [mem_symmDiff, mem_ofPred_eq, not_lt]
    constructor
    · exact fun hx ↦ .inr hx
    · rintro (hx | hx)
      · exact absurd (ht.trans hx.1) (not_lt.2 hx.2)
      · exact hx
  exact eventually_lt_of_lt_liminf (hs.trans_le h)

end PDEResLib
