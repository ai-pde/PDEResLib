import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.InteriorCutoffs
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.MaximumPrinciples
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.Calculus.Library.Divergence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplaceRepresentationApparatus

/-! ## L76: The Green function and the Poisson kernel of the ball; explicit Harnack bounds -/

/-!
# The Green function and the Poisson kernel of the ball

* **`n = m + 1 ≥ 3`**, on the divergence-theorem model `EN m` of `ℝⁿ` (Evans §2.2.4): the Kelvin
  reflection `x* = R² x/‖x‖²` (`kelvin`), the harmonic corrector `φˣ` (`corrector`), the Dirichlet
  Green function `G(x,y) = Φ(y − x) − φˣ(y)` of `B(0,R)` (`green`, vanishing on `∂B(0,R)`), the
  Poisson kernel `K(x,y) = (R² − ‖x‖²)/(σₙ R ‖x − y‖ⁿ)` (`poissonKernel`, `= −∂_ν G`),
  **Green's representation formula** `u(x) = ∫_{∂B} K u dσ − ∫_B G Δu` (`representation`),
  **Poisson's formula** for harmonic `u` (`poisson_representation`), the kernel comparison with
  `K(0,·)` (via the sphere distance bounds `Library.norm_sub_bounds_sphere`, any seminormed group)
  and the explicit Harnack bounds (`harnack_of_nonneg`, `harnack_of_nonneg_ball`);
* **`n = 2`**, on `ℂ`, from Mathlib's Poisson formula `HarmonicOnNhd.circleAverage_poissonKernel_smul`:
  the bounds `(r − |w|)/(r + |w|) u(0) ≤ u(w) ≤ (r + |w|)/(r − |w|) u(0)`
  (`DiskHarnack.harnack_of_nonneg_ball`).

The fundamental solution `Φ`, Green's representation formula on `C¹` domains, the ball's outward
normal and sphere integrals are the Library's (`Library.Laplace.RepresentationND`,
`Library.GeneralizedDivergenceStandalone.MeanValueND`). The transport to
`EuclideanSpace ℝ (Fin n)` with Mathlib's `Δ` is `Library.Laplace.harnack_of_nonneg_ball` (L49).
Ported from `PDE/Basics/Laplace/GreensFunctionBallND.lean` and
`PDE/Basics/Laplace/PoissonKernelDiskHarnack.lean`.
-/

namespace Library

namespace Laplace.GreensFunctionBallND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
  GeneralizedDivergenceStandalone.SubharmonicND Laplace.RepresentationND
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### Kelvin reflection, corrector, Green function and Poisson kernel -/

/-! ### Regularity and harmonicity of the corrector -/

/-! ### The normal derivative of the Green function is the Poisson kernel -/

/-! ### The representation formula -/

/-! ### The Poisson formula and the kernel comparison -/

end Laplace.GreensFunctionBallND

namespace Laplace.DiskHarnack

open Complex InnerProductSpace Metric Real Set Filter Topology
open scoped Laplacian

/-! ### The disk `B(0,ρ) ⊆ ℂ`: Poisson kernel bounds and the explicit Harnack inequality -/

end Laplace.DiskHarnack

end Library
