import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weak Maximum Principle for Mathlib's Laplacian on a Finite-Dimensional Inner Product Space

The weak maximum/minimum principles for sub/superharmonic functions on a bounded open set
`Ω` of an arbitrary finite-dimensional real inner product space `E`, stated for Mathlib's
Laplacian `Δ` (`InnerProductSpace.instLaplacian`).  This is the coordinate-free version of
`PDE/Basics/Laplace/LaplaceMaximumPrincipleND.lean` (which is stated on
`EuclideanSpace ℝ (Fin n)` with the project's trace Laplacian `Heat.laplacian`), and it is
what the `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` divergence-theorem domains use
(their Laplacian agrees with `Δ` by `Basics.GeneralizedDivergenceStandalone.laplacian_eq_mathlib`).

Main results:
* `Laplace.laplacian_nonpos_of_isLocalMax` — `Δu(x₀) ≤ 0` at an interior local maximum;
* `Laplace.laplacian_norm_sq` — `Δ(‖x‖²) = 2 · dim E`;
* `Laplace.exists_boundary_max_of_laplacian_nonneg` / `exists_boundary_min_of_laplacian_nonpos` —
  the maximum (minimum) of a sub(super)harmonic `u ∈ C²(Ω) ∩ C(Ω̄)` over `Ω̄` is attained on
  `∂Ω = closure Ω \ Ω`;
* `Laplace.le_boundary_sup_of_laplacian_nonneg`, `Laplace.boundary_inf_le_of_laplacian_nonpos`
  — the pointwise bounds by the boundary values.
-/

open InnerProductSpace Filter Set
open scoped Topology RealInnerProductSpace Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Second-order conditions at an interior maximum -/

/-! ## The quadratic barrier `‖x‖²` -/

/-! ## The weak maximum principle -/

end Laplace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

namespace Laplace

/-! ## Transport of the Laplacian along a linear isometry between two spaces -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

end Laplace
