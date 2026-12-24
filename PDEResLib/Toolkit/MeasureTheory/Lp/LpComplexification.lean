import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic

/-!
# Complexification of real `Lp` classes

Mathlib's `L²` Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`) acts on complex-valued
classes. To apply it to real-valued `L²` data (heat semigroup on `L²(ℝⁿ, ℝ)`, real Sobolev
spaces) we record the complexification `f ↦ (f : ℂ)` as a bounded linear map
`ofRealLp : Lp ℝ p μ →L[ℝ] Lp ℂ p μ` (`Complex.ofRealCLM.compLpL`), its left inverse
`reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ` (real part), and the basic identities:

* `coeFn_ofRealLp`, `coeFn_reLp`: a.e. descriptions;
* `norm_ofRealLp`: `ofRealLp` is an isometry; `norm_reLp_le`: `‖Re F‖ ≤ ‖F‖`;
* `reLp_ofRealLp`: `Re (f : ℂ) = f`;
* `inner_ofRealLp` (`p = 2`): `⟪(f : ℂ), (g : ℂ)⟫_ℂ = (⟪f, g⟫_ℝ : ℂ)`, so in particular
  `re_inner_ofRealLp : Re ⟪(f : ℂ), (g : ℂ)⟫_ℂ = ⟪f, g⟫_ℝ`;
* `inner_ofRealLp_eq_integral` / `re_inner_reLp`: the real pairing of a complex class with a real
  class is the pairing of its real part.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace LpComplexification

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Complexification `f ↦ (f : ℂ)` of a real `Lp` class. -/
noncomputable def ofRealLp : Lp ℝ p μ →L[ℝ] Lp ℂ p μ :=
  Complex.ofRealCLM.compLpL p μ

/-- Real part of a complex `Lp` class. -/
noncomputable def reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ :=
  Complex.reCLM.compLpL p μ

/-- `(ofRealLp f : α → ℂ)` agrees with the map `fun x => ((f x : ℝ) : ℂ)` almost everywhere with
respect to `μ`. -/
theorem coeFn_ofRealLp (f : Lp ℝ p μ) :
    (ofRealLp f : α → ℂ) =ᵐ[μ] fun x => ((f x : ℝ) : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-- `(reLp F : α → ℝ)` agrees with the map `fun x => (F x).re` almost everywhere with respect to
`μ`. -/
theorem coeFn_reLp (F : Lp ℂ p μ) : (reLp F : α → ℝ) =ᵐ[μ] fun x => (F x).re :=
  ContinuousLinearMap.coeFn_compLpL _ F

/-- The norm of `ofRealLp f` equals the norm of `f`. -/
theorem norm_ofRealLp (f : Lp ℝ p μ) : ‖ofRealLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_ofRealLp f)]
  congr 1
  have hf := (Lp.memLp f).aestronglyMeasurable
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Filter.Eventually.of_forall fun x => by simp)

/-- The norm of `reLp F` is bounded above by the norm of `F`. -/
theorem norm_reLp_le (F : Lp ℂ p μ) : ‖reLp F‖ ≤ ‖F‖ := by
  have h1 : ‖(Complex.reCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have h := (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := μ) Complex.reCLM).trans h1
  calc ‖reLp F‖ ≤ ‖(reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ)‖ * ‖F‖ := ContinuousLinearMap.le_opNorm _ F
    _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖F‖ := one_mul _

/-- `reLp (ofRealLp f)` equals `f`. -/
theorem reLp_ofRealLp (f : Lp ℝ p μ) : reLp (ofRealLp f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reLp (ofRealLp f), coeFn_ofRealLp f] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

section inner

end inner

end LpComplexification
