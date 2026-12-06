import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Library.SphereSurfaceMeasure
import PDEResearchLib.Toolkit.Calculus.CompactParametricIntegral.Library.CompactParametricIntegral
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus

/-! ## L187: Spherical means in finite-dimensional inner product spaces and the Euler–Poisson–Darboux equation -/

/-!
Space is any finite-dimensional real inner product space `E` (`ℝᵈ` is `EuclideanSpace ℝ (Fin d)`;
the descent model `ℝ^{m+1} = ℝᵐ × ℝ` is `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`, the Library's
`EN m`), `d = finrank ℝ E`, the surface measure is Mathlib's `μHE[d − 1]`, and `Δ` is Mathlib's
Laplacian.

* `Wave.sphericalMeanND f x t = |S^{d−1}|⁻¹ ∫_{S^{d−1}} f(x + tω) dσ(ω)`, the normalized spherical
  mean, for every real radius `t`;
* bridges: `sphericalMeanND_eq_sphericalMean` (the unnormalized L54 mean on `EN m`),
  `sphericalMeanND_comp_linearIsometryEquiv` (transport along linear isometries); the `ℝ³` mean
  `Library.Wave.sphericalMean3D` is the case `E = ℝ³` (`sphericalMeanND_eq_sphericalMean3D`, L149);
* sphere measures of an abstract `E`: `euclideanHausdorffMeasure_sphere_lt_top_of_finiteDimensional`,
  `measureReal_sphere_unit_pos`; on `ℝⁿ`, every sphere of positive radius has positive measure
  (`Library.EuclideanSphere.measureReal_sphere_pos`);
* `sphericalMeanND_zero`, `deriv_sphericalMeanND_zero`, `sphericalMeanND_add_of_forall_add_eq`,
  `sphericalMeanND_comp_norm_zero`, `contDiff_sphericalMeanND`,
  `integral_sphere_eq_mul_sphericalMeanND`, `laplacian_sphericalMeanND`;
* the Euler–Poisson–Darboux equation `deriv_deriv_add_div_mul_deriv_sphericalMeanND`
  (`∂ₜ²M + (d−1)/t ∂ₜM = M_{Δf}`) and Hadamard's descent identity
  `sphericalMeanND_fst_eq_integral_ball`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped Laplacian

namespace Library

namespace Wave

section SphericalMeanND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **spherical mean** in a finite-dimensional real inner product space `E` of dimension `d`:
`M_f(x,t) = |S^{d−1}|⁻¹ ∫_{S^{d−1}} f(x + tω) dσ(ω)`, `σ = μHE[d − 1]` restricted to the unit
sphere, for every centre `x` and every real radius `t`.

Encoding: the unit-sphere form keeps the radius a plain real parameter (smooth through `t = 0`,
even in `t`), which is what the Euler–Poisson–Darboux and initial-value arguments differentiate;
the normalization is the surface measure of the unit sphere (`Measure.real`), so `M_f(x,0) = f(x)`.
Coordinate-free, so one definition serves `ℝᵈ = EuclideanSpace ℝ (Fin d)` and the descent model
`ℝᵐ × ℝ` alike; for `E = ℝ³` it is `Library.Wave.sphericalMean3D`.
Reference: `Wave.sphericalMeanND` (`PDE/Basics/Wave/WaveGreenProfileRepresentationND.lean`,
line 346; centre `0`, `volume.toSphere` normalization). -/
noncomputable def sphericalMeanND (f : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  ((μHE[finrank ℝ E - 1] : Measure E).real (Metric.sphere (0 : E) 1))⁻¹ *
    ∫ ω in Metric.sphere (0 : E) 1, f (x + t • ω) ∂(μHE[finrank ℝ E - 1] : Measure E)

end SphericalMeanND

section Descent

end Descent

end Wave

end Library

namespace Library

namespace Wave

section SphericalMeanAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Spherical means as averages over spheres -/

end SphericalMeanAverage

end Wave

end Library

namespace Library

namespace Wave

section LocalSphericalMeans

open MeasureTheory Metric Set Filter Topology Module
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end LocalSphericalMeans

end Wave

end Library

namespace Library

namespace EuclideanSphere

open MeasureTheory Metric

end EuclideanSphere

end Library

namespace Library

namespace Wave

section PolarSubMeanValue

open MeasureTheory Metric Set Filter Topology Module
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end PolarSubMeanValue

end Wave

end Library

namespace Library

namespace Wave

open MeasureTheory Metric Set Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Wave

end Library


namespace Library

open MeasureTheory Metric Module

section UnitBallsSpheres

/-- [tbnode: ref:69382ab20c3dcaa429b170c9] **Volume of the unit ball of `ℝᵈ`**: for `d ≥ 1`,
`|B_d| = π^{d/2}/Γ(d/2 + 1)`.
Tag carrier of the untagged `Library.UnitSphereArea.volume_unitBall_toReal` (same statement,
reference name; also `Library.Laplace.unitBallVolume_eq_pi_rpow_div_Gamma`, tagged with another
node).
Reference: `UnitSphereArea.volume_unitBall_toReal`
(`PDE/Background/CalculusMeasureTheory/UnitBallVolumeSphereArea.lean`, lines 44–51).
[uses: Library.Laplace.unitBallVolume_eq_pi_rpow_div_Gamma] -/
theorem toReal_volume_unitBall_euclidean (d : ℕ) (hd : 1 ≤ d) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
  Laplace.unitBallVolume_eq_pi_rpow_div_Gamma hd

end UnitBallsSpheres

end Library

namespace Library

namespace Wave

section SphereIntegrals

open MeasureTheory Metric Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end SphereIntegrals

section SphericalMeanEven

open MeasureTheory Metric Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end SphericalMeanEven

end Wave

end Library

namespace Library

namespace Wave

section TextbookSphereIntegrals

open MeasureTheory Metric Set Filter Topology Module
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end TextbookSphereIntegrals

end Wave

end Library
