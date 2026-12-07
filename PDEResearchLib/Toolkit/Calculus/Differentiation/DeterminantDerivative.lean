import PDEResearchLib.Toolkit.DeclarationCompatibility
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import PDEResearchLib.Toolkit.Calculus.Library.Divergence

/-!
# Differentiating the determinant: Jacobi's formula

For a finite-dimensional real normed space `E`, the determinant
`M ↦ det M` on the space `E →L[ℝ] E` of continuous linear endomorphisms is a polynomial in the
matrix entries, hence `C^∞`.  We compute its Fréchet derivative:

* at the identity it is the trace, `D det(1) H = tr H` (`hasFDerivAt_det_one`), obtained from
  the Taylor expansion `det (1 + r • A) = 1 + tr A · r + O(r²)` (`Matrix.det_one_add_smul`);
* at an invertible `M₀` it is `H ↦ det M₀ · tr (M₀⁻¹ H)` (`hasFDerivAt_det`), by multiplicativity
  `det M = det M₀ · det (M₀⁻¹ M)`;
* **Jacobi's formula** for a differentiable curve of invertible operators:
  `(det ∘ M)'(t) = det M(t) · tr (M(t)⁻¹ M'(t))` (`hasDerivAt_det_comp`).

These are the linear-algebraic inputs of Liouville's formula for the Jacobian of a flow.
-/

open Polynomial

namespace DeterminantCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace as a continuous linear functional on `E →L[ℝ] E`. -/
noncomputable def traceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

/-- `traceCLM M` equals `LinearMap.trace ℝ E (M : E →ₗ[ℝ] E)`. -/
@[simp] theorem traceCLM_apply (M : E →L[ℝ] E) :
    traceCLM M = LinearMap.trace ℝ E (M : E →ₗ[ℝ] E) := rfl

/-- **Jacobi's formula.** For a curve `M` of operators differentiable at `t` with `M t`
invertible, `(det ∘ M)'(t) = det M(t) · tr (M(t)⁻¹ M'(t))`. -/
theorem hasDerivAt_det_comp {M : ℝ → E →L[ℝ] E} {M' : E →L[ℝ] E} {t : ℝ}
    (hM : HasDerivAt M M' t) (hu : IsUnit (M t)) :
    HasDerivAt (fun s => LinearMap.det (M s : E →ₗ[ℝ] E))
      (LinearMap.det (M t : E →ₗ[ℝ] E) *
        LinearMap.trace ℝ E ((Ring.inverse (M t) * M' : E →L[ℝ] E) : E →ₗ[ℝ] E)) t :=
  _root_.Library.hasDerivAt_det hM hu

end DeterminantCalculus

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  DeterminantCalculus.traceCLM.congr_simp
