import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm
import PDEResearchLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate

/-!
# Interpolation through translations on the whole space

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `n = dim E`.
By the translation form of the Gagliardo seminorm
(`PDEResLib.fracDiffENorm_rpow_eq_lintegral_translation`),
`[g]_{W^{s,p}(E)}ᵖ = ∫ ‖g(· + h) - g‖_{Lᵖ}ᵖ / ‖h‖^{n+sp} dμ(h)`, so bounds on the translation
differences `‖g(· + h) - g‖_{Lᵖ}` give bounds on the seminorm.

## Main results

* `PDEResLib.fracDiffENorm_rpow_le_of_translation`: `‖g(· + h) - g‖_{Lᵖ} ≤ φ(h)` for all `h`
  gives `[g]_{W^{s,p}(E)}ᵖ ≤ ∫ φ(h)ᵖ / ‖h‖^{n+sp} dμ(h)`.
* **Translation interpolation** `PDEResLib.fracDiffENorm_le_of_translation`: if
  `‖g(· + h) - g‖_{Lᵖ} ≤ A ‖h‖` for all `h`, then for `0 < s < 1` and `1 ≤ p < ∞`
  `[g]_{W^{s,p}(E)} ≤ C (2 ‖g‖_{Lᵖ})^{1-s} A^s` with the explicit constant
  `C = (n / (p s (1-s)) · μ(B(0,1)))^{1/p}`.
* **`W^{1,p}(E) ⊆ W^{s,p}(E)`**: `MemWkp.fracDiffENorm_le`
  (`[f]_{W^{s,p}(E)} ≤ C (2 ‖f‖_{Lᵖ})^{1-s} ‖Df‖_{Lᵖ}^s`), `MemWkp.fracDiffENorm_lt_top`, and
  `MemWkp.memWsp_of_le`: `W^{m,p}(E) ⊆ W^{s,p}(E)` for all real `0 ≤ s ≤ m`.

## Implementation notes

The translation estimate `‖f(· + h) - f‖_{Lᵖ} ≤ ‖h‖ ‖Df‖_{Lᵖ}` for `f ∈ W^{1,p}` is
`MemWkp.eLpNorm_sub_comp_add_le` (`Sobolev/Calculus/TranslationEstimate.lean`). The radial integral
`∫ min(a‖h‖, b)ᵖ / ‖h‖^{n+sp} dμ` is evaluated through the `Lᵖ` norm of the kernel
`PDEResLib.fracLipKernel` (`Toolkit/MeasureTheory/Integrals/RadialIntegrals.lean`).
-/

open MeasureTheory Filter Set Metric TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ} {g : E → G}

/-- The real dimension of `E`, as a real number. -/
local notation "n" => (Module.finrank ℝ E : ℝ)

/-! ### Translation differences -/

/-! ### `W^{1,p}(E) ⊆ W^{s,p}(E)` -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

end PDEResLib
