import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResLib.Toolkit.HarmonicAnalysis.Contrib.B46.Ref.Background.HarmonicAnalysis.FourierMultiplierL2
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

namespace GraduateBatchB46
open _root_.Library

/-! Ported from `PDE.Background.HarmonicAnalysis.BernsteinL2` (reference snapshot `PDE/Background/HarmonicAnalysis/BernsteinL2.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library
open _root_.Library

open MeasureTheory
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierL2
open _root_.Library.FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An `L²` function vanishing a.e. outside a set of finite measure is integrable. -/
theorem integrable_of_ae_zero_off (h : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞) (hsupp : ∀ᵐ x, x ∉ A → h x = 0) :
    Integrable (h : V → ℂ) := by
  have hres : MemLp (h : V → ℂ) 2 (volume.restrict A) := (Lp.memLp h).restrict A
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : IntegrableOn (h : V → ℂ) A volume := hres.integrable one_le_two
  have h2 : Integrable (A.indicator (h : V → ℂ)) volume := h1.integrable_indicator hA
  refine h2.congr ?_
  filter_upwards [hsupp] with x hx
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA]
  · rw [Set.indicator_of_notMem hxA, hx hxA]

/-- **Cauchy–Schwarz**: `∫ ‖h‖ ≤ |A|^{1/2} ‖h‖_{L²}` for `h ∈ L²` vanishing a.e. outside `A`. -/
theorem integral_norm_le_sqrt_measure_mul_norm (h : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞) (hsupp : ∀ᵐ x, x ∉ A → h x = 0) :
    ∫ x, ‖h x‖ ≤ Real.sqrt (volume A).toReal * ‖h‖ := by
  have hf : MemLp (A.indicator fun _ : V => (1 : ℝ)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr hAfin.ne)
  have hg : MemLp (fun x => ‖h x‖) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp h).norm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (Filter.Eventually.of_forall fun x => norm_nonneg (h x)) hf hg
  -- the left-hand side is `∫ ‖h‖`
  have hL : ∫ x, (A.indicator fun _ : V => (1 : ℝ)) x * ‖h x‖ = ∫ x, ‖h x‖ := by
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with x hx
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, one_mul]
    · rw [Set.indicator_of_notMem hxA, zero_mul, hx hxA, norm_zero]
  -- the first factor is `|A|^{1/2}`
  have hF : ∫ x, (A.indicator fun _ : V => (1 : ℝ)) x ^ (2 : ℝ) = (volume A).toReal := by
    rw [← measureReal_def, ← integral_indicator_one hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hxA : x ∈ A
    · simp [Set.indicator_of_mem hxA]
    · simp [Set.indicator_of_notMem hxA]
  -- the second factor is `‖h‖`
  have hG : ∫ x, ‖h x‖ ^ (2 : ℝ) = ‖h‖ ^ 2 := by
    rw [FourierMultiplierL2.norm_sq_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_two]
  rw [hL, hF, hG] at hH
  rw [Real.sqrt_eq_rpow]
  calc ∫ x, ‖h x‖ ≤ (volume A).toReal ^ (1 / (2 : ℝ)) * (‖h‖ ^ 2) ^ (1 / (2 : ℝ)) := hH
    _ = (volume A).toReal ^ (1 / (2 : ℝ)) * ‖h‖ := by
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- **Pointwise bound for the inverse transform of a frequency-localised `L²` function**:
`|𝓕⁻h(x)| ≤ |A|^{1/2} ‖h‖_{L²}` for a.e. `x`, if `h = 0` a.e. outside `A`. -/
theorem ae_norm_fourierInv_le (h : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞) (hsupp : ∀ᵐ x, x ∉ A → h x = 0) :
    ∀ᵐ x, ‖(𝓕⁻ h : Lp ℂ 2 (volume : Measure V)) x‖ ≤ Real.sqrt (volume A).toReal * ‖h‖ := by
  have hInt := integrable_of_ae_zero_off h hA hAfin hsupp
  filter_upwards [coeFn_fourierInv_ae_eq h hInt] with x hx
  rw [hx]
  exact (norm_fourierInv_le _ x).trans (integral_norm_le_sqrt_measure_mul_norm h hA hAfin hsupp)

end FourierL2

end

end Library

end GraduateBatchB46
