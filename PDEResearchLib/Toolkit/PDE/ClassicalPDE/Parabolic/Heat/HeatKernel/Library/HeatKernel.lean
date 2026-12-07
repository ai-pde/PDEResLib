import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# The heat kernel on `ℝ` and on `ℝⁿ`

Vocabulary of the heat equation `u_t = α Δu + f` (all in `Library.Heat`):

* `heatKernel α x t = (4παt)^{-1/2} e^{-x²/(4αt)}` on `ℝ`, and
  `heatKernelND α x t = (4παt)^{-n/2} e^{-|x|²/(4αt)}` on `Heat.E n = EuclideanSpace ℝ (Fin n)`;
* `heatConvolutionHK`, `heatConvolutionHKND` — the heat evolution `S(t)g(x) = ∫ Φ_α(x − y, t) g(y) dy`;
  `integral_heatKernel_sub` — unit mass `∫ Φ_α(x − y, t) dy = 1` of the 1D kernel;
* `duhamel`, `duhamelHKND` — the Duhamel integral of a source, `∫₀ᵗ S(t − s) f(·, s) ds`;
* `IsSolutionHeatSource1D` — classical solutions of `u_t = α u_xx + f` on `ℝ × (0,∞)` with zero
  initial data.

Encodings. On `ℝ` space and time are separate real arguments (`u x t`) and partial derivatives
are Mathlib `deriv` of slices. The 1D kernel is kept separate from the `ℝⁿ` kernel: 1D problems are
posed on `ℝ`, not on `EuclideanSpace ℝ (Fin 1)`. On `ℝⁿ` the Laplacian is `Library.Heat.laplacian`.
Adapted from the reference snapshot `PDE/Basics/Heat/`.
-/

namespace Library

/-! ## L62: The heat kernel on ℝ: heat evolution, Duhamel integral, classical solutions -/

namespace Heat

open MeasureTheory Filter Topology Set

/-- The **one-dimensional heat kernel** `Φ_α(x,t) = (4παt)^{-1/2} exp(−x²/(4αt))`
(diffusivity `α`). Meaningful for `α, t > 0`; for `αt ≤ 0` the formula takes Lean's junk values
(`√` of a nonpositive number is `0`, so the kernel is `0`). Reference: `Heat.heatKernel`
(`PDE/Basics/Heat/HeatKernel.lean`). -/
noncomputable def heatKernel (α x t : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * α * t)) * Real.exp (-(x ^ 2) / (4 * α * t))

/-- **Classical solution** of the forced heat equation `u_t = α u_xx + f` on `ℝ × (0,∞)` with zero
initial data: continuous on `ℝ × [0,∞)`, `u(·,0) = 0`, `C²` in `x` for `t > 0`, and
`∂ₜu = α u_xx + f` for `t > 0`. A `Prop` structure of ambient Mathlib facts, built field by field.
Reference: `Heat.IsSolutionHeatSource1D` (`PDE/Basics/Heat/HeatDuhamel1D.lean`). -/
structure IsSolutionHeatSource1D (α : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `(fun p : ℝ × ℝ => u p.1 p.2)` is continuous on `univ ×ˢ Ici 0`. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)
  /-- For every `x`, `u x 0` vanishes. -/
  initial : ∀ x, u x 0 = 0
  /-- For every `x t`, if `t` is positive, then the map `fun y => u y t` is twice continuously
  differentiable at `x`. -/
  space : ∀ x t, 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  /-- For every `x t`, if `t` is positive, then the derivative of `u x` at `t` is `α * deriv (fun
  y => deriv (fun y' => u y' t) y) x + f x t`. -/
  time : ∀ x t, 0 < t →
    HasDerivAt (u x) (α * deriv (fun y => deriv (fun y' => u y' t) y) x + f x t) t

section OneDim

variable {α t : ℝ}

end OneDim

section HolderEstimates

variable {α t : ℝ}

end HolderEstimates

end Heat

/-! ## L63: The heat kernel on ℝⁿ: heat evolution and Duhamel integral -/

namespace Heat

open MeasureTheory Filter Topology Set

variable {n : ℕ}

/-- The **heat kernel on `ℝⁿ`** `Φ_α(x,t) = (4παt)^{-n/2} exp(−|x|²/(4αt))` (diffusivity `α`),
written `(1/√(4παt))^n e^{−|x|²/(4αt)}`. Meaningful for `α, t > 0`. Reference: `Heat.heatKernelND`
(`PDE/Basics/Heat/HeatKernelND.lean`). -/
noncomputable def heatKernelND (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  (1 / (Real.sqrt (4 * Real.pi * α * t)) ^ n) * Real.exp (-‖x‖ ^ 2 / (4 * α * t))

/-- The **heat evolution on `ℝⁿ`** `S(t)g(x) = ∫ Φ_α(x − y, t) g(y) dy`.
Reference: `Heat.heatConvolutionHKND` (`PDE/Basics/Heat/HeatSolutionND.lean`). -/
noncomputable def heatConvolutionHKND (α : ℝ) (g : E n → ℝ) (x : E n) (t : ℝ) : ℝ :=
  ∫ y, heatKernelND α (x - y) t * g y

section TextbookForm

variable {α t : ℝ}

end TextbookForm

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory

variable {n : ℕ}

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set

variable {α t : ℝ}

section NDBasic

variable {n : ℕ}

/-! ### Positivity of the heat flow; heat evolutions of set indicators -/

end NDBasic

end Heat

end Library
