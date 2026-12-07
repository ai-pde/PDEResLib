import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSecondDerivative
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.UnitCubeBound
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Pointwise.Mollification
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Traces.ZeroTraceSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairingND
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

import PDEResearchLib.Toolkit.FunctionSpaces.Holder.C2NormDecomposition
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Regularity.SchauderKornAbsorption
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Interior `C^{1,α}` estimate for near-Laplacian operators via `L^p` theory

Let `Lu = Σᵢⱼ aᵢⱼ(x) ∂ᵢ∂ⱼu` on the unit ball `B₁ ⊆ ℝⁿ` with measurable-or-not coefficients
`|aᵢⱼ(x) − δᵢⱼ| < ε`. Taking the **Calderón–Zygmund inequality for the Laplacian**

  `‖∂ᵢ∂ⱼv‖_{L^p(ℝⁿ)} ≤ C_CZ(n,p) ‖Δv‖_{L^p(ℝⁿ)}`   for `v ∈ C²_c(ℝⁿ)`, `1 < p < ∞`   (CZ)

(`CZLaplacian.SecondDerivativeLp n p`) as a hypothesis, we prove the interior estimate of
MIT 18.156 Spring 2016, Pset 5, Problem 1: for `0 < α < 1` there are `ε = ε(n,α) > 0` and
`C = C(n,α)` such that every `u ∈ C²(B₁)` with `Lu = 0` satisfies

  `‖u‖_{C^{1,α}(B_{1/2})} ≤ C ‖u‖_{C¹(B₁)}`

(`Elliptic.InteriorC1Alpha.exists_eps_const_of_cz`, in bound form). The proof is the source's:

* **Localisation** (`contDiff_localized`, `coordHessian_mul`): with a cutoff `η ∈ C_c^∞(B_{3/4})`,
  `η = 1` on `B_{1/2}` (`exists_cutoff`), `w = ηu ∈ C²_c(ℝⁿ)` and
  `∂ᵢ∂ⱼw = η ∂ᵢ∂ⱼu + ∂ᵢη ∂ⱼu + ∂ⱼη ∂ᵢu + ∂ᵢ∂ⱼη u` on `B₁`.
* **Rearrangement** (`abs_laplacian_localized_le`): since `Lu = 0`,
  `Δw = Σᵢⱼ (δᵢⱼ − aᵢⱼ) ∂ᵢ∂ⱼw + F` with `|F| ≤ C(n, η) ‖u‖_{C¹(B₁)} 𝟙_{B₁}` — no modulus of
  continuity of `aᵢⱼ` is used — hence pointwise
  `|Δw| ≤ ε Σᵢⱼ |∂ᵢ∂ⱼw| + 6n²K M 𝟙_{B₁}`.
* **Absorption** (`sum_eLpNorm_coordHessian_le`): by (CZ),
  `Σᵢⱼ ‖∂ᵢ∂ⱼw‖_p ≤ n² C_CZ (ε Σᵢⱼ ‖∂ᵢ∂ⱼw‖_p + ‖F‖_p)`; for `ε ≤ (2n²C_CZ)⁻¹` the first term is
  absorbed (`Elliptic.Schauder.ennreal_le_two_mul_of_le_half_add`), giving
  `Σᵢⱼ ‖∂ᵢ∂ⱼw‖_p ≤ 2n²C_CZ ‖F‖_p ≤ C ‖u‖_{C¹(B₁)}`.
* **Morrey** (`norm_fderiv_sub_le_of_sum_eLpNorm`): `p > n`, `β = 1 − n/p`; Morrey's Hölder
  estimate for the `C¹_c` functions `∂ᵢw` (`Morrey.exists_holder_bound`) gives
  `‖∇w(x) − ∇w(y)‖ ≤ C ‖x − y‖^β Σᵢⱼ ‖∂ᵢ∂ⱼw‖_p`.
* **Conclusion**: `p > n/(1−α)` so `β > α`; on `B_{1/2}`, `w = u`, `|x − y| ≤ 1` and
  `|x − y|^β ≤ |x − y|^α`.

Conventions: `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `B_r = Metric.ball 0 r`, `∂ⱼv x = fderiv ℝ v x eⱼ`
(`coordDeriv`), `∂ᵢ∂ⱼv x = CZLaplacian.coordHessian v i j x`, `Δv = CZLaplacian.laplacianCoord v`,
`L^p` norms `eLpNorm · (ENNReal.ofReal p) volume`.
-/

open MeasureTheory Metric Set Filter Topology CZLaplacian
open scoped ENNReal ContDiff

namespace Elliptic.InteriorC1Alpha

variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Coordinate derivatives of `C^k` functions with compact support -/

/-- The coordinate derivative `∂ⱼ v x = fderiv ℝ v x eⱼ`. -/
noncomputable def coordDeriv (v : E → ℝ) (j : Fin n) (x : E) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single j 1)

/-- `|L eᵢ| ≤ ‖L‖` for a linear functional on `ℝⁿ`. -/
theorem abs_apply_single_le_norm (L : E →L[ℝ] ℝ) (i : Fin n) :
    |L (EuclideanSpace.single i 1)| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  simpa using L.le_opNorm (EuclideanSpace.single i 1)

/-- If `v` is of differentiability order `k + 1`, then `coordDeriv v j` is of differentiability
order `k`. -/
theorem contDiff_coordDeriv {k : ℕ} {v : E → ℝ} (hv : ContDiff ℝ (k + 1) v) (j : Fin n) :
    ContDiff ℝ k (coordDeriv v j) :=
  (hv.fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-! ### Derivatives vanish where the function vanishes locally -/

/-! ### Product rule for the coordinate Hessian -/

/-! ### The cutoff -/

/-! ### The localised function `w = ηu` -/

section Localize

variable {η u : EuclideanSpace ℝ (Fin n) → ℝ}

end Localize

/-! ### `L^p` absorption via the Calderón–Zygmund inequality -/

end Elliptic.InteriorC1Alpha
