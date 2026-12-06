import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus

/-! ## L65: The Neumann problem on bounded `C¹` domains: Dirichlet principle and the energy identity -/

/-!
# The Neumann problem on bounded `C¹` domains: Dirichlet principle and the energy identity

On the Library's model `EN m` of `ℝⁿ`, `n = m + 1 ≥ 2` (`hm : 0 < m`), let `Ω` be open and
bounded with `C¹` boundary (`HasC1Boundary`, L4) and outward unit normal field `ν`
(`OutwardNormal.IsOutwardNormal`, L41); the surface measure is `μHE[m]` on `frontier Ω`.

**Encoding.** The classical admissible class `C²(Ω̄)` is modelled, as in the divergence theorem
(L48) and Green's identities (L51), by `ContDiffOn ℝ 2 v O` for an open `O ⊇ closure Ω`; the
data `f ∈ C(Ω̄)` is `ContinuousOn f (closure Ω)`.  The Laplacian is Mathlib's `Δ`, the gradient
Mathlib's `gradient`, and the normal derivative is written out, `∂_ν u = ⟪gradient u x, ν x⟫`.
The energy is named (`NeumannVariational.energy`) because minimality hypotheses quantify over
it; the first variation is written out as an integral, so every conclusion is in ambient
vocabulary.  The Robin problem (`Library/Elliptic/RobinProblem.lean`, L69) uses the same encoding.

**Green's first identity** (shared claim S1, `ref:c06b1cca4759ece3f772c867`) is
`GeneralizedDivergenceStandalone.green_first_identity_of_isOutwardNormal`
(`Library/Calculus/DivergenceTheorem.lean`, L48), the public-vocabulary (`Δ`,
`OutwardNormal.IsOutwardNormal`) form of the Library apparatus identity
`Library.GeneralizedDivergenceStandalone.green_first_identity` (L51).  Other apparatus:
`GeneralizedDivergenceStandalone.integrableOn_of_continuousOn`
(continuous on an open `O ⊇ Ω̄` ⟹ integrable on the bounded `Ω`),
`GeneralizedDivergenceStandalone.contDiffOn_gradient`, and
`GeneralizedDivergenceStandalone.MeanValueND.continuousOn_laplacian`
(`Library/Elliptic/MeanValueApparatus.lean`).

Contents (L65):
* the Neumann energy `I[v] = ∫_Ω (½|Dv|² − f v)`: first variation, Green's identity against a
  test function, interior equation `−Δu = f`, weak and pointwise natural boundary condition
  `∂_νu = 0` (Dirichlet principle for the Neumann problem);
* the energy identity `∫_Ω |∇u|² = ∫_{∂Ω} u ∂_νu − ∫_Ω u Δu`.
-/
namespace Library

section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ContDiff Laplacian
open GeneralizedDivergenceStandalone

namespace Elliptic

namespace NeumannVariational

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end NeumannVariational

namespace NeumannND

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end NeumannND

end Elliptic

end

section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace Laplacian

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end GeneralizedDivergenceStandalone

end

end Library

namespace Library


section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ContDiff Laplacian
open GeneralizedDivergenceStandalone

namespace Elliptic

namespace NeumannND

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end NeumannND

end Elliptic

end

section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ContDiff Laplacian
open GeneralizedDivergenceStandalone

namespace Elliptic

namespace NeumannND

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end NeumannND

end Elliptic

end

end Library

namespace Library

/-! ### Classical Neumann problems: compatibility, shifts, normalisation of the constant, drift form -/

section
open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ContDiff Laplacian
open GeneralizedDivergenceStandalone

namespace Elliptic

namespace NeumannND

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

end NeumannND

section NormalDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {ν : E → E}

namespace NeumannND

end NeumannND

end NormalDerivative

end Elliptic

end

end Library

namespace Library

namespace Elliptic

section NeumannBall

open MeasureTheory Metric
open scoped Laplacian RealInnerProductSpace

end NeumannBall

end Elliptic

end Library
