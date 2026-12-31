import PDEResLib.KineticTheory.Landau.Operator.Equation
import PDEResLib.FluidEquations.Euler.Compressible.Implosion.Profile

/-!
# The local Maxwellian of the imploding profile

`profileMaxwellian P X V = M̄(X, V)` (BCGJVY (2.4)), the limit in the hydrodynamic conclusion (1.6)
of Theorem 1.1. Split from `Statement.lean` so that the construction (`Construction/All.lean`) can
use it without importing the statement, which is proved from the construction (`Bridge/All.lean`).
-/

noncomputable section

namespace KineticTheory.Landau.Implosion

open FluidEquations.CompressibleEuler.Implosion

/-- The local Maxwellian of the profile `M̄(X, V)` (BCGJVY (2.4)). -/
def profileMaxwellian (P : ImplodingProfile) (X V : Vel 3) : ℝ :=
  maxwellian (P.rho X) (P.vel X) (P.theta X) V

end KineticTheory.Landau.Implosion

end
