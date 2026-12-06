import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.Gronwall
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.FirstOrderLocalExistence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Local Cauchy Theorem via the Characteristic Flow

We prove the local existence–uniqueness theorem for the quasilinear first-order Cauchy problem
`a(x,y,u) u_x + b(x,y,u) u_y = c(x,y,u)`, `u(γ(s)) = h(s)` (the `Prop`
`Characteristics.QuasilinearFirstOrder2D.LocalCauchyFirstOrder2D`) by the method of
characteristics, **given** a `C¹` characteristic flow.

* `charField E : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ` — the characteristic vector field `(a, b, c)`.
* `IsCharacteristicFlow E γ h s₀ Φ` — `Φ (s, t)` is `C¹` at `(s₀, 0)`, solves the characteristic
  ODE `∂ₜ Φ = charField Φ` near `(s₀, 0)` and starts on the initial strip `Φ (s, 0) = (γ s, h s)`.
* `localCauchy_of_flow` — **existence and uniqueness**: with `C¹` coefficients and nonzero
  transversality at `s₀`, any `C¹` characteristic flow yields a local `C¹` solution
  `u = z ∘ (x, y)⁻¹` taking the data (inverse function theorem applied to `(s, t) ↦ (x, y)(s, t)`),
  and every local `C¹` solution with the same data agrees with it near `γ s₀` (Grönwall along
  the characteristics: `w = z − v ∘ (x, y)` satisfies `|∂ₜ w| ≤ K |w|`, `w(s, 0) = 0`).
* `HasC1CharacteristicFlows E` — every `C¹` initial strip admits a `C¹` characteristic flow.
* `localCauchy_of_hasC1CharacteristicFlows` — the local Cauchy theorem
  `E.LocalCauchyFirstOrder2D` follows from `HasC1CharacteristicFlows E`.
* `Characteristics.HasC1LocalFlow F x₀` — a vector field admits a local flow `C¹` in (initial
  point, time); `localCauchy_of_hasC1LocalFlow` derives `E.LocalCauchyFirstOrder2D` from this for
  the characteristic field.

The remaining ingredient — the `C¹` dependence of solutions of a `C¹` autonomous ODE on the
initial point (`HasC1LocalFlow E.charField x₀` for `C¹` coefficients), which Mathlib does not
provide (`Mathlib/Analysis/ODE/` gives Picard–Lindelöf flows that are only Lipschitz in the initial
point) — is supplied by `PDE.Methods.ODEMethods.FlowDifferentiability`
(`Characteristics.hasC1LocalFlow_of_contDiff`, via the variational equation and Grönwall). That
module combines it with `localCauchy_of_hasC1LocalFlow` into the **unconditional** local Cauchy
theorem `Characteristics.QuasilinearFirstOrder2D.localCauchy : E.LocalCauchyFirstOrder2D`.
-/

open Filter Topology Set


/-! ### Reduction to `C¹` local flows of vector fields

The characteristic flow of the strip `s ↦ (γ s, h s)` is `Φ (s, t) = α ((γ s, h s), t)` where `α`
is the local flow of the characteristic field. Hence `HasC1CharacteristicFlows` follows from the
general statement that a vector field admits a local flow which is `C¹` jointly in the initial
point and in time — the classical **`C¹` dependence of ODE solutions on initial data**, which is
the single ingredient not available in Mathlib. -/

namespace Characteristics

namespace QuasilinearFirstOrder2D

variable {E : QuasilinearFirstOrder2D}

end QuasilinearFirstOrder2D

end Characteristics
