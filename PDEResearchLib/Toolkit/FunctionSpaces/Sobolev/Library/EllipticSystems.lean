import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.InteriorH2Estimates
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.WeakDirichletProblems
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Library.DirichletLaplacian
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import Mathlib.Algebra.Order.Chebyshev

/-! ## L120: Divergence-form elliptic systems: weak solutions and the Caccioppoli inequality -/

/-!
For open `U ⊆ ℝᵈ` (`Fin d → ℝ`) and `N` unknowns, the system
`(L𝐮)_α = Σ_{i,j,β} ∂ᵢ(a_{ijαβ} ∂ⱼu_β) = 0` with coefficients `a i j α β x = a_{ijαβ}(x)`:
weak solutions `Elliptic.IsWeakSolutionSystem a u` (components `u : Fin N → WkpU d 1 2 U hU`)
and the Caccioppoli (energy) inequality `Elliptic.IsWeakSolutionSystem.caccioppoli`.
-/

namespace Library

section
open MeasureTheory Set

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {N : ℕ}

end Elliptic
end

end Library

namespace Library

namespace Sobolev

open Finset

end Sobolev

section

open MeasureTheory Set
open scoped ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library

namespace Library

section
open MeasureTheory Set
open scoped ContDiff

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

section
open MeasureTheory Set

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library
