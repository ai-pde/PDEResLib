import Mathlib
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-! ## L146: Surface measure on spheres of `ℝⁿ = EuclideanSpace ℝ (Fin n)`: finiteness, vanishing small-sphere integrals, shell differentiation, Archimedes' projection formula -/

/-!
# Surface measure on spheres of `ℝⁿ = EuclideanSpace ℝ (Fin n)`

Sphere facts on the canonical carrier `EuclideanSpace ℝ (Fin n)` with Mathlib's surface measure
`μHE[n - 1]` (the carrier of `Library.Wave.IsSolutionWaveIVP`, L94); the Library's surface
integration apparatus (L52, L54) lives on the divergence-theorem model `EN m`, and the proofs
transport it along `Library.GeneralizedDivergenceStandalone.EuclideanModel.enEquiv`.

* `EuclideanSphere.euclideanHausdorffMeasure_sphere_lt_top` — spheres have finite surface measure
  (every centre, radius and dimension); the unnormalised form
  `EuclideanSphere.hausdorffMeasure_sphere_lt_top`, and integrability of continuous functions on
  spheres of finite mass `integrableOn_sphere_of_continuousOn_of_ne_top`;
* `EuclideanSphere.tendsto_setIntegral_sphere_zero_of_bound` — integrals over small spheres vanish
  under a bound `c(δ)` with `c(δ)|∂B(ξ,δ)| → 0`;
* `EuclideanSphere.hasDerivAt_setIntegral_ball_radius` — shell differentiation
  `d/dρ ∫_{B(x₀,ρ)} f = ∫_{∂B(x₀,ρ)} f dS`;
* `EuclideanSphere.integral_sphere_inner_eq` — Archimedes' projection formula on `S²`,
  `∫_{S²} g(⟪ω,v⟫) dσ = 2π ∫_{−1}^{1} g(s|v|) ds`;
* `EuclideanSphere.measureReal_sphere_three` — the area `4π` of `S²`.

Adapted from `PDE/Background/CalculusMeasureTheory/SphereHausdorffFinite.lean`,
`PDE/Background/CalculusMeasureTheory/SphereProjectionIntegral.lean`,
`PDE/Basics/Wave/WaveSphericalMeans3D.lean` and `PDE/Basics/Laplace/BiharmonicFundamentalSolution2D.lean`.
-/


namespace Library

section
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace

namespace EuclideanSphere

end EuclideanSphere

end

end Library

/-! ### Spheres of `ℝ² × ℝ` over the horizontal disk

`RefRoot.lintegral_sphere_fst_eq_two_mul`, `RefRoot.integral_sphere_fst_eq_two_mul`: integrals over
`∂B(0, r) ⊂ EN 2` of functions of the horizontal coordinate are twice the disk integrals with the
surface element `r/√(r² − |z|²)`. -/

namespace Library

section
open MeasureTheory Metric Set Filter
open GeneralizedGraphFull

namespace RefRoot

end RefRoot

end

end Library

namespace Library

section
open MeasureTheory Metric Set Filter Topology

namespace EuclideanSphere

end EuclideanSphere

end

end Library

/-!
### Hausdorff finiteness and integrability on spheres

* `EuclideanSphere.hausdorffMeasure_sphere_lt_top` — the unnormalised `μH[m]` of every sphere of
  `ℝᵐ⁺¹` is finite;
* `integrableOn_sphere_of_continuousOn_of_ne_top` — a function continuous on a sphere of a proper
  space is integrable there for any measure giving the sphere finite mass.
-/

namespace Library

open MeasureTheory Metric

namespace EuclideanSphere

end EuclideanSphere

end Library

/-!
### Surface area of spheres in `ℝ³` and Cauchy–Schwarz on spheres

* `EuclideanSphere.measureReal_sphere_three_eq` — `|∂B(x,r)| = 4πr²` in `ℝ³`;
* `EuclideanSphere.integral_sphere_le_sqrt_mul_sqrt` — `∫_S f ≤ √|S| (∫_S f²)^{1/2}` on spheres
  of `ℝⁿ`.
-/

namespace Library

section
open MeasureTheory Metric

namespace EuclideanSphere

end EuclideanSphere

end

namespace EuclideanSphere

section SphericalCaps

open MeasureTheory Metric
open scoped RealInnerProductSpace

end SphericalCaps

end EuclideanSphere

end Library

namespace Library

section
open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace EuclideanSphere

end EuclideanSphere

end

end Library

namespace Library

/-! ### First moments of the surface measure of a sphere -/

section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace EuclideanSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

end EuclideanSphere

end

end Library

namespace Library

section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace EuclideanSphere

end EuclideanSphere

end

end Library

namespace Library

open MeasureTheory Metric Set Filter Topology

namespace EuclideanSphere

end EuclideanSphere

end Library
