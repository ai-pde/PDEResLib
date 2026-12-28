import Mathlib.MeasureTheory.Function.Floor
import PDEResLib.Toolkit.PDE.WeakLimits.Oscillation.Periodic

/-!
# Oscillation between two values

For every `θ ∈ (0, 1)` there are measurable sets `Pₙ` in a finite dimensional space such that the
indicator functions of `Pₙ` converge weakly-* to the constant `θ`. Functions which take the value
`a` on `Pₙ` and `b` elsewhere converge weakly to `θ a + (1 - θ) b`.

## Main results

* `PDEResLib.exists_seq_tendsto_setIntegral`: the sets `Pₙ`.
* `PDEResLib.tendsto_integral_piecewise`: the weak limit of functions with two values.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
/-- The fractional part with respect to a lattice is measurable. -/
theorem measurable_zspan_fract {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    Measurable (ZSpan.fract b) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hb (i : ι) : Measurable fun x ↦ b.repr x i := by
    have : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    exact this.measurable
  have h (x : E) : ZSpan.fract b x = x - ∑ i, (⌊b.repr x i⌋ : ℝ) • b i := by
    rw [ZSpan.fract_apply]
    congr 1
    simp [ZSpan.floor, Int.cast_smul_eq_zsmul]
  rw [funext h]
  refine measurable_id.sub (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact (measurable_from_top.comp (hb i).floor).smul_const (b i)

variable (μ) in
/-- **Sets with a prescribed weak density**: for `0 < θ < 1` there are measurable sets `Pₙ` such
that `∫_{Pₙ} φ → θ ∫ φ` for every integrable `φ`. -/
theorem exists_seq_tendsto_setIntegral [Nontrivial E] {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ P : ℕ → Set E, (∀ n, MeasurableSet (P n)) ∧ ∀ φ : E → ℝ, Integrable φ μ →
      Tendsto (fun n ↦ ∫ x in P n, φ x ∂μ) atTop (𝓝 (θ * ∫ x, φ x ∂μ)) := by
  set b := Module.finBasis ℝ E
  set Y := ZSpan.fundamentalDomain b
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  set c : ℝ := θ ^ (1 / (Module.finrank ℝ E : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h0 _
  have hc1 : c < 1 := Real.rpow_lt_one h0.le h1 (by positivity)
  have hcn : c ^ Module.finrank ℝ E = θ := by
    rw [hc, one_div, Real.rpow_inv_natCast_pow h0.le hd]
  have hYm : MeasurableSet Y := ZSpan.fundamentalDomain_measurableSet b
  have hY0 : μ Y ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have hY : μ Y ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hYr : μ.real Y ≠ 0 := (ENNReal.toReal_pos hY0 hY).ne'
  set A : Set E := c • Y
  have hAm : MeasurableSet A := hYm.const_smul₀ c
  have hAY : A ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩
    rw [ZSpan.mem_fundamentalDomain] at hy ⊢
    intro i
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc0.le (hy i).1, by nlinarith [(hy i).1, (hy i).2]⟩
  have hA : μ.real A = θ * μ.real Y := by
    rw [Measure.real, Measure.addHaar_smul, hcn, abs_of_pos h0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h0.le, Measure.real]
  set P : Set E := ZSpan.fract b ⁻¹' A
  have hP : MeasurableSet P := measurable_zspan_fract b hAm
  set g : E → ℝ := P.indicator 1
  have hg : StronglyMeasurable g := stronglyMeasurable_one.indicator hP
  have hgM (x : E) : ‖g x‖ ≤ 1 := by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    simp
  have hper (i) (x : E) : g (b i + x) = g x := by
    have : b i + x ∈ P ↔ x ∈ P := by
      simp only [P, mem_preimage, ZSpan.fract_zSpan_add b x (Submodule.subset_span ⟨i, rfl⟩)]
    by_cases hx : x ∈ P
    · simp only [g, indicator_of_mem hx, indicator_of_mem (this.2 hx), Pi.one_apply]
    · simp only [g, indicator_of_notMem hx, indicator_of_notMem (mt this.1 hx)]
  have hav : ⨍ y in Y, g y ∂μ = θ := by
    have hPY : P ∩ Y = A := by
      ext x
      constructor
      · rintro ⟨hx, hxY⟩
        rwa [mem_preimage, ZSpan.fract_eq_self.2 hxY] at hx
      · intro hx
        exact ⟨by rwa [mem_preimage, ZSpan.fract_eq_self.2 (hAY hx)], hAY hx⟩
    rw [setAverage_eq, integral_indicator_one hP, measureReal_restrict_apply hP, hPY, hA,
      smul_eq_mul]
    field_simp
  refine ⟨fun n ↦ (fun x ↦ (n : ℝ) • x) ⁻¹' P, fun n ↦ (measurable_const_smul _) hP,
    fun φ hφ ↦ ?_⟩
  have := (tendsto_integral_smul_comp_smul_of_periodic b hg hgM hper hφ).comp
    tendsto_natCast_atTop_atTop
  rw [hav, smul_eq_mul, mul_comm] at this
  refine this.congr fun n ↦ ?_
  rw [Function.comp_apply, ← integral_indicator ((measurable_const_smul _) hP)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : (n : ℝ) • x ∈ P <;> simp [g, hx]

/-- If `∫_{Pₙ} φ → θ ∫ φ`, then the functions with value `a` on `Pₙ` and `b` elsewhere, tested
with `φ`, converge to `θ a + (1 - θ) b`. -/
theorem tendsto_integral_piecewise {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {P : ℕ → Set α}
    (hP : ∀ n, MeasurableSet (P n)) {φ : α → ℝ} (hφ : Integrable φ ν) {θ : ℝ}
    (h : Tendsto (fun n ↦ ∫ x in P n, φ x ∂ν) atTop (𝓝 (θ * ∫ x, φ x ∂ν))) (a b : F) :
    Tendsto (fun n ↦ ∫ x, φ x • (P n).indicator (fun _ ↦ a - b) x + φ x • b ∂ν) atTop
      (𝓝 ((∫ x, φ x ∂ν) • (θ • a + (1 - θ) • b))) := by
  have e (n : ℕ) : ∫ x, φ x • (P n).indicator (fun _ ↦ a - b) x + φ x • b ∂ν =
      (∫ x in P n, φ x ∂ν) • (a - b) + (∫ x, φ x ∂ν) • b := by
    have e1 : (fun x ↦ φ x • (P n).indicator (fun _ ↦ a - b) x) =
        (P n).indicator fun x ↦ φ x • (a - b) := by
      ext x
      by_cases hx : x ∈ P n <;> simp [hx]
    rw [integral_add (e1 ▸ (hφ.smul_const _).indicator (hP n)) (hφ.smul_const _), e1,
      integral_indicator (hP n), integral_smul_const, integral_smul_const]
  simp only [e]
  have := (h.smul_const (a - b)).add_const ((∫ x, φ x ∂ν) • b)
  convert this using 2
  module

end PDEResLib
