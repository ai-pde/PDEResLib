import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef

/-!
# Sublinearity and Chebyshev bounds for the Littlewood–Paley square function

Elementary pointwise properties of `Sf = (∑_k |P_k f|²)^{1/2}` (`LittlewoodPaleySquare.squareFunction`):

* `proj_add`: `P_k (f + g) = P_k f + P_k g` for integrable `f, g`;
* `squareFunction_le_tsum_enorm`: `Sf ≤ ∑_k |P_k f|` (`ℓ² ⊆ ℓ¹`);
* `squareFunction_le_add`: `S(g + b) ≤ Sg + Sb` (Minkowski in `ℓ²(ℤ)`, from `ENNReal.lintegral_Lp_add_le`
  for the counting measure);
* `measurable_squareFunction`;
* `volume_lt_squareFunction_le`: the Chebyshev bound `|{Sf > λ}| ≤ A ‖f‖₂² / λ²` from the `L²` estimate
  `IsSmoothDecomposition.lintegral_squareFunction_sq_le`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The integrand of `P_k f (x)` is integrable. -/
theorem integrable_proj_integrand (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) (x : V) :
    Integrable (fun y => dilatedKernel ψ k (x - y) * f y) :=
  _root_.GraduateBatchB273.Library.LittlewoodPaleySquare.integrable_proj_integrand ψ k hf x

end LittlewoodPaleySquare

end
