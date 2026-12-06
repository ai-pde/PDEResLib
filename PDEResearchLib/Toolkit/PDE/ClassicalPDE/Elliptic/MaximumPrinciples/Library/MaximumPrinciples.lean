import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators
import PDEResearchLib.Toolkit.Calculus.Library.BoundaryGeometry
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.Calculus.Library.C1BoundaryNormals

/-!
# Maximum principles for second-order elliptic operators in non-divergence form

For `Lu = −Σ aᵢⱼ ∂ᵢ∂ⱼu + Σ bᵢ ∂ᵢu + c u` (`Elliptic.ellipticOp`, L39) on `ℝⁿ = EuclideanSpace ℝ (Fin n)`:

* `Elliptic.ellipticOp_nonneg_of_isLocalMax`: the second-order condition at an interior maximum;
* `Elliptic.weak_max_principle_c_zero`, `Elliptic.weak_max_principle_c_nonneg_of_locallyBounded`,
  `Elliptic.le_zero_of_ellipticOp_le_zero`: weak maximum principles (`c = 0`, resp. `c ≥ 0` with
  drift bounded on compact subsets and a not necessarily symmetric principal part), and
  `Elliptic.weak_max_principle_c_nonneg_of_continuousOn` for a drift continuous on `U`;
* `Elliptic.le_zero_of_positive_supersolution`: the weak maximum principle for `c` of any sign
  in the presence of a positive supersolution;
* `Elliptic.hopf_boundary_point`, `Elliptic.strong_max_principle`: Hopf's lemma and the strong
  maximum principle;
* `Elliptic.const_of_subsolution_neumann_zero`: subsolutions with zero Neumann data on a domain
  with interior touching balls are constant.
* `Elliptic.nonpos_of_laplacian_drift_nonneg_of_neg`,
  `Elliptic.abs_le_boundary_add_div_of_laplacian_drift_eq`: for `Δu + Σᵢ bᵢ ∂ᵢu + c u` with an
  arbitrary (unbounded) drift and `c < 0`, the weak maximum principle and the a priori bound
  `sup_Ω |u| ≤ sup_∂Ω |u| + sup_Ω |f/c|`.
  `Elliptic.eq_zero_of_laplacian_drift_eq_zero_of_neg`: the induced uniqueness for zero data.
* `Elliptic.abs_le_mul_of_ellipticOp_barrier`, `Elliptic.abs_fderiv_le_mul_fderiv_of_ellipticOp_barrier`:
  barrier comparison `|u| ≤ M v` and the induced bound `|∂_w u(x₀)| ≤ M ∂_w v(x₀)` in inward
  directions at a boundary zero of the barrier;
* `Elliptic.eq_of_hopf_property`: the operator-free core of the strong maximum principle (the Hopf
  inequality on touching balls forces constancy), on any finite-dimensional real normed space;
* `OutwardNormal.IsOutwardNormalAt.fderiv_apply_nonpos_of_isMinOn`,
  `Elliptic.fderiv_eq_zero_of_boundary_max`, `Elliptic.laplacian_nonpos_of_boundary_max`:
  first- and second-order tests at a boundary extremum;
* `Elliptic.not_exists_pos_interior_max_of_laplacian_drift_eq`,
  `Elliptic.not_exists_pos_boundary_max_of_neumann_of_lt`: for `Δu + Du·b + c u = λu` with
  `c < λ`, no positive maximum over `Ω̄` in `Ω`, nor on `∂Ω` under zero Neumann data on a `C¹`
  boundary.

Encoding: "`u ∈ C²(U) ∩ C(Ū)`" is `ContinuousOn u (closure U)` plus `C²` near each point of `U`.
-/

namespace Library

/-! ## L40: Maximum principles for second-order elliptic operators; the Neumann problem with drift -/

section
open Set Filter Topology Bornology MeasureTheory
open scoped ContDiff

namespace Elliptic

variable {n : ℕ}

end Elliptic
end

section
open Set Metric Bornology HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

/-! ### The weak maximum principle for the Laplacian with drift (textbook sign) -/

section
open Set Filter Topology Bornology
open scoped ContDiff Laplacian

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library


/-!
### The weak minimum principle with drift; the Laplacian at a local maximum

`nonneg_of_laplacian_drift_nonpos` (`Δu + b·∇u + cu ≤ 0`, `c ≤ 0`, `u ≥ 0` on `∂Ω` ⇒ `u ≥ 0`)
and `Laplace.laplacian_nonpos_of_isLocalMax` (`Δu(x₀) ≤ 0` at a local maximum, any
finite-dimensional real inner product space).
-/

namespace Library

open Set Filter Topology Bornology Metric
open scoped ContDiff Laplacian

namespace Elliptic

variable {n : ℕ}

end Elliptic

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end Library


/-!
### Extremum tests and semilinear maximum principles

A maximum over `closure Ω` at a point of the open `Ω` is local (`isLocalMax_of_isMaxOn_closure`);
`Laplace.laplacian_nonneg_of_isLocalMin` and `Laplace.fderiv_fderiv_apply_self_nonpos_of_isLocalMax`
(`D²u(x₀)(ξ, ξ) ≤ 0` at a local maximum, uncontracted `fderiv ℝ (fderiv ℝ u) x₀ ξ ξ`, any real
normed space); for `Δu = F(u)` with `F > 0` on `(a, ∞)`: no interior maximum above `a`
(`Laplace.not_exists_interior_max_of_laplacian_eq_of_pos_above`) and the maximum principles
`Laplace.le_of_laplacian_eq_of_pos_above`, `Laplace.abs_le_of_laplacian_eq` (boundary data on
`frontier Ω`); the sign of the one-sided normal derivative `-d` of `t ↦ u(x₀ − t v)` at a boundary
maximum (`Elliptic.nonneg_of_hasDerivWithinAt_inwardRay_of_max`).
-/

namespace Library

section
open Set Filter Topology
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

namespace Elliptic

end Elliptic

end

section
open Set Filter Topology Bornology
open scoped Laplacian ContDiff

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology

namespace OutwardNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end OutwardNormal

end

section
open Set Filter Topology Metric Bornology
open scoped ContDiff Laplacian RealInnerProductSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

namespace Elliptic

open GeneralizedDivergenceStandalone

variable {m : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology Bornology HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology Metric Bornology
open scoped ContDiff RealInnerProductSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology Bornology
open scoped ContDiff

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology Bornology

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end Laplace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology Bornology
open scoped Laplacian

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

/-! ### Pointwise entrances: interior maxima, the exponential barrier, closing `ε`-perturbations -/

section
open Set Filter Topology Bornology

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

namespace Laplace

section LaplacianEqMul

open MeasureTheory Metric Set Filter Topology Module
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end LaplacianEqMul

end Laplace

end Library

namespace Library

open Set Filter Topology
open scoped ContDiff Laplacian

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Elliptic

end Library
