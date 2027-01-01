import Mathlib.MeasureTheory.Function.Floor
import PDEResLib.Toolkit.PDE.WeakLimits.Oscillation.Periodic

/-!
# Oscillation between two values

For every `θ ∈ (0, 1)` there are measurable sets `Pₙ` in a finite dimensional space such that the
indicator functions of `Pₙ` converge weakly-* to the constant `θ`. Functions which take the value
`a` on `Pₙ` and `b` elsewhere converge weakly to `θ a + (1 - θ) b`.

## Main results

* `PDEResLib.exists_periodic_set_measureReal_inter_eq`: a periodic set of density `θ`.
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
  fun_prop

/-- For `0 < θ < 1` there is a measurable set, periodic with respect to the lattice of the basis
`b`, which fills the fraction `θ` of the cell of `b`: the periodic extension of a scaled cell. -/
theorem exists_periodic_set_measureReal_inter_eq [Nontrivial E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ P : Set E, MeasurableSet P ∧ (∀ i x, b i + x ∈ P ↔ x ∈ P) ∧
      μ.real (P ∩ ZSpan.fundamentalDomain b) = θ * μ.real (ZSpan.fundamentalDomain b) := by
  set Y := ZSpan.fundamentalDomain b
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  set c : ℝ := θ ^ (1 / (Module.finrank ℝ E : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h0 _
  have hc1 : c < 1 := Real.rpow_lt_one h0.le h1 (by positivity)
  have hcn : c ^ Module.finrank ℝ E = θ := by
    rw [hc, one_div, Real.rpow_inv_natCast_pow h0.le hd]
  have hAY : c • Y ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩
    rw [ZSpan.mem_fundamentalDomain] at hy ⊢
    intro i
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc0.le (hy i).1, by nlinarith [(hy i).1, (hy i).2]⟩
  refine ⟨ZSpan.fract b ⁻¹' (c • Y), measurable_zspan_fract b
    ((ZSpan.fundamentalDomain_measurableSet b).const_smul₀ c), fun i x ↦ ?_, ?_⟩
  · rw [mem_preimage, ZSpan.fract_zSpan_add b x (Submodule.subset_span ⟨i, rfl⟩), mem_preimage]
  · have hPY : ZSpan.fract b ⁻¹' (c • Y) ∩ Y = c • Y := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨?_, hAY hx⟩⟩
      · have h := hx.1
        rwa [mem_preimage, ZSpan.fract_eq_self.2 hx.2] at h
      · rwa [mem_preimage, ZSpan.fract_eq_self.2 (hAY hx)]
    rw [hPY, Measure.real, Measure.addHaar_smul, hcn, abs_of_pos h0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h0.le, Measure.real]

variable (μ) in
/-- **Sets with a prescribed weak density**: for `0 < θ < 1` there are measurable sets `Pₙ` such
that `∫_{Pₙ} φ → θ ∫ φ` for every integrable `φ`. -/
theorem exists_seq_tendsto_setIntegral [Nontrivial E] {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ P : ℕ → Set E, (∀ n, MeasurableSet (P n)) ∧ ∀ φ : E → ℝ, Integrable φ μ →
      Tendsto (fun n ↦ ∫ x in P n, φ x ∂μ) atTop (𝓝 (θ * ∫ x, φ x ∂μ)) := by
  set b := Module.finBasis ℝ E
  obtain ⟨P, hP, hPb, hPθ⟩ := exists_periodic_set_measureReal_inter_eq (μ := μ) b h0 h1
  have hY : μ.real (ZSpan.fundamentalDomain b) ≠ 0 :=
    (ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne).ne'
  have hav : ⨍ y in ZSpan.fundamentalDomain b, P.indicator (1 : E → ℝ) y ∂μ = θ := by
    rw [setAverage_eq, integral_indicator_one hP, measureReal_restrict_apply hP, hPθ, smul_eq_mul]
    field_simp
  refine ⟨fun n ↦ (fun x ↦ (n : ℝ) • x) ⁻¹' P, fun n ↦ (measurable_const_smul _) hP,
    fun φ hφ ↦ ?_⟩
  have := (tendsto_integral_smul_comp_smul_of_periodic (g := P.indicator 1) b
    (stronglyMeasurable_one.indicator hP)
    (fun x ↦ (norm_indicator_le_norm_self _ _).trans (by simp : ‖(1 : E → ℝ) x‖ ≤ 1))
    (fun i x ↦ by classical simp only [indicator_apply, hPb, Pi.one_apply]) hφ).comp
      tendsto_natCast_atTop_atTop
  rw [hav, smul_eq_mul, mul_comm] at this
  refine this.congr fun n ↦ ?_
  rw [Function.comp_apply, ← integral_indicator ((measurable_const_smul _) hP)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : (n : ℝ) • x ∈ P <;> simp [hx]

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
