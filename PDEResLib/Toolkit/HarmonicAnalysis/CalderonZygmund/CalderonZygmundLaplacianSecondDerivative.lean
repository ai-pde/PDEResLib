import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Calderón–Zygmund inequality for the Laplacian: second derivatives in `L^p`

This module records the **statement** of the classical Calderón–Zygmund inequality for the
Laplacian on `ℝⁿ = EuclideanSpace ℝ (Fin n)`,

  `‖∂ᵢ∂ⱼ v‖_{L^p(ℝⁿ)} ≤ C_CZ(n, p) ‖Δv‖_{L^p(ℝⁿ)}`   for every `v ∈ C²_c(ℝⁿ)`, `1 < p < ∞`,

as the proposition `CZLaplacian.SecondDerivativeLp n p`, together with the coordinate Hessian
`CZLaplacian.coordHessian v i j x = ∂ᵢ∂ⱼ v (x) = fderiv ℝ (fun y => fderiv ℝ v y eⱼ) x eᵢ` used to
state it. The proposition is the exact form quoted by MIT 18.156 Spring 2016, Pset 5, Problem 1
("for every `1 < p < ∞` there is `C_CZ(n,p)` such that every `v ∈ C²_c(ℝⁿ)` satisfies
`‖D²v‖_{L^p} ≤ C_CZ ‖Δv‖_{L^p}`").

The library proves the Calderón–Zygmund theorem for *integrable* convolution symbols with
Calderón–Zygmund kernel bounds acting on Schwartz functions
(`CZKernel.exists_eLpNorm_fourierInv_mul_fourier_le` in
`Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundLpBound.lean`); `SecondDerivativeLp n p`
is derived from it for every `n` and every `1 < p < ∞` (`CZLaplacian.secondDerivativeLp` in
`Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundLaplacianMollification.lean`),
via the kernel bounds for the truncated symbols `Ψ_ε ξᵢξⱼ/|ξ|²`, the approximate-identity limit
`ε → 0` (`Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundLaplacianSchwartz.lean`), and
the extension from Schwartz functions to `C²_c` by mollification. Consumers (e.g. interior
`C^{1,α}` estimates for equations close to the Laplacian) may take `SecondDerivativeLp n p` as an
explicit hypothesis, so that this statement module stays lightweight.

`L^p` norms are `MeasureTheory.eLpNorm · (ENNReal.ofReal p) volume` (values in `ℝ≥0∞`).
-/

open MeasureTheory
open scoped ENNReal

namespace CZLaplacian

variable {n : ℕ}

/-- The coordinate Hessian entry `∂ᵢ∂ⱼ v (x) = fderiv ℝ (fun y => fderiv ℝ v y eⱼ) x eᵢ`
(`eᵢ = EuclideanSpace.single i 1`). -/
noncomputable def coordHessian (v : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- The Laplacian as the trace of the coordinate Hessian: `Δv x = Σₖ ∂ₖ∂ₖ v (x)`. -/
noncomputable def laplacianCoord (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k, coordHessian v k k x

/-- **The Calderón–Zygmund inequality for the Laplacian** in dimension `n` and exponent `p`:
there is `C_CZ = C_CZ(n, p) ≥ 0` such that every `v ∈ C²_c(ℝⁿ)` satisfies
`‖∂ᵢ∂ⱼ v‖_{L^p} ≤ C_CZ ‖Δv‖_{L^p}` for all `i, j`. -/
def SecondDerivativeLp (n : ℕ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 v → HasCompactSupport v →
    ∀ i j : Fin n,
      eLpNorm (coordHessian v i j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (laplacianCoord v) (ENNReal.ofReal p) volume

end CZLaplacian
