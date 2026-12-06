import Mathlib
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatSemigroupLp

/-! ## L281: Internal apparatus of the heat evolution of `L²` data on ℝⁿ: the reflection in a hyperplane and even extensions, the `L²` contraction of kernel convolutions, spatial decay, and the semigroup reduction to bounded data -/

/-!
# The heat evolution of `L²` data on ℝⁿ: internal apparatus

Adapted from `PDE/Basics/Heat/HeatHalfSpaceNeumannND.lean`, `HeatKernelGradientBoundND.lean`,
`HeatKernelL2Contraction.lean`, `HeatKernelL2DataDecayND.lean`,
`HeatKernelLebesguePointND.lean` and `HeatKernelL2DataND.lean`:

* the reflection `hyperReflection e` in `e^⊥`, the half-spaces `halfSpace e`/`closedHalfSpace e`,
  the fold and the even extension `evenExtND e f`, and the reflection symmetry of the heat
  kernel and of the heat evolution;
* the `L²` contraction of convolution with a probability kernel (`convK`);
* spatial decay of the evolution of `L²` data, square integrability of the kernel;
* the heat evolution of `L²` data: absolute convergence, the semigroup reduction
  `u(·,τ) = Φ(·, τ − s) ∗ u(·, s)` to bounded data, the heat equation, differentiability, the
  Neumann condition, the initial trace, and the reflected-kernel formula on half-spaces.

Internal twins: for a unit vector `e`, `hyperReflection e` is Mathlib's `(ℝ ∙ e)ᗮ.reflection`, `halfSpace e` is
`{y | 0 < ⟪y, e⟫}` and `evenExtND e f` is the L246 reflection extension
`HyperplaneReflection.reflExt (innerSL ℝ e) e (fun _ : Fin 1 => -1) (fun _ => 1) f`; the `_ref`
declarations are the reference forms of the L278 statements, which callers should use.

Some full names coincide with unpromoted copies in `Contrib/B12`; no module may import this file
together with them.
-/

/-! ### From `PDE/Basics/Heat/HeatHalfSpaceNeumannND.lean` -/

namespace Library

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped RealInnerProductSpace

namespace Heat

variable {n : ℕ}

/-! ### Reflection across the hyperplane `⟪·, e⟫ = 0` -/

variable {e : E n}

/-! ### The half-space and the even extension -/

variable {f : E n → ℝ} {B : ℝ}

/-! ### Symmetry of the heat evolution of `R`-invariant data -/

variable {α t : ℝ} {g : E n → ℝ}

end Heat

namespace Heat

variable {n : ℕ} {e : E n} {f : E n → ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatKernelGradientBoundND.lean` -/

namespace Library

open MeasureTheory Filter Topology Set InnerProductSpace

namespace Heat

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

/-! ### Differentiation under the integral in `x` -/

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatKernelL2Contraction.lean` -/

namespace Library

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Heat

variable {n : ℕ}

/-! ### Jensen's inequality for a probability weight (`ℝ≥0∞`, exponent 2) -/

/-! ### Convolution with a nonnegative unit-mass kernel -/

/-- The convolution `(k ∗ f)(x) = ∫ k(x − y) f(y) dy`. -/
noncomputable def convK (k f : E n → ℝ) (x : E n) : ℝ := ∫ y, k (x - y) * f y

variable {k : E n → ℝ}

/-! ### The heat semigroup on `L²(ℝⁿ)` -/

variable {α : ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatKernelL2DataDecayND.lean` -/

namespace Library

open MeasureTheory Filter Topology Set

namespace Heat

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatKernelLebesguePointND.lean` -/

namespace Library

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace Heat

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

/-! ### The heat equation for `L^∞` data -/

/-! ### Initial trace at Lebesgue points -/

end Heat

end Library

/-! ### From `PDE/Basics/Heat/HeatKernelL2DataND.lean` -/

namespace Library

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace Heat

variable {n : ℕ} {α t s : ℝ} {g : E n → ℝ}

/-! ### Integrability, boundedness and measurability of `K ∗ g` for `g ∈ L²` -/

/-! ### The semigroup identity for `L²` data -/

/-! ### Pointwise regularity for `t > 0` -/

/-! ### The initial trace at continuity points -/

end Heat

/-! ### The even extension of a function on the open half-space -/

namespace Heat

variable {n : ℕ} {e : E n} {f : E n → ℝ} {α t : ℝ}

end Heat

end Library
