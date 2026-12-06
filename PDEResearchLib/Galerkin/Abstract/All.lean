/-
Root import file for the abstract Galerkin theory (`Galerkin/Abstract/`, namespace
`AbstractGalerkin`). Purely abstract: no function spaces or domains.

* `Setting`, `BasisExistence` — Galerkin bases for a Gelfand triple `V ⊂ H` (the Toolkit's
  `PDEResLib.GelfandTriple`, `V` Hilbert; existence for separable infinite-dimensional `V` by
  Gram–Schmidt), time test functions
* `ODE`, `Compactness`, `Tools` — the Galerkin ODE, weak compactness in `L²(0,T; X)`, integral
  functionals, shared helpers
* `Elliptic/` — bounded coercive forms on a Hilbert space: existence and uniqueness by the Galerkin
  method (not Lax–Milgram)
* `WeakDerivative` — scalar weak derivatives in time (du Bois-Reymond, integration by parts) and
  their characterisation by `C¹` tests (the classical formulations)
* `Parabolic/` — forms with a Gårding inequality: existence of weak solutions, initial trace,
  uniqueness (time continuity from the Lions–Magenes theorem of `Toolkit/FunctionSpaces/
  TimeDependent`); the pointwise formulation (`u' ∈ L²(0,T; V')`, the equation
  for a.e. `t`) and its existence-uniqueness theorem
* `Hyperbolic/FirstOrder/` — transport-type forms `u' + B(t)u = f` (no coercivity): existence of
  weak solutions in `L²(0,T; H)` with the energy bound in `L^∞(0,T; H)`; the pointwise formulation
  (`u' ∈ L²(0,T; V')`, the primitive identity in `V'`)
* `Hyperbolic/SecondOrder/` — wave-type problems `u'' + A(t)u = f` (`A = A₀ + A₁`, `A₀` symmetric
  with Gårding): existence of weak solutions `u ∈ L²(0,T; V)`, `u' ∈ L²(0,T; H)`; the pointwise
  formulation with `u'' ∈ L²(0,T; V')` and initial traces; uniqueness (Evans' trick for the
  principal part, Grönwall for the lower-order part)
-/
import PDEResearchLib.Galerkin.Abstract.BasisExistence
import PDEResearchLib.Galerkin.Abstract.Elliptic.GalerkinElliptic
import PDEResearchLib.Galerkin.Abstract.Parabolic.Pointwise
import PDEResearchLib.Galerkin.Abstract.Hyperbolic.FirstOrder.Pointwise
import PDEResearchLib.Galerkin.Abstract.Hyperbolic.SecondOrder.Uniqueness
