import Mathlib
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HardyLittlewoodSobolev
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.LpDuality
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.Calculus.Library.BoundaryGeometry
import PDEResearchLib.Toolkit.Calculus.Library.Divergence
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.SubharmonicFunctions
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplaceRepresentationApparatus
import PDEResearchLib.Toolkit.Calculus.Library.RadialPowers
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResearchLib.Toolkit.MeasureTheory.Library.LebesgueDifferentiation
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.WeylLemma
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceApparatus

/-! ## L50: The fundamental solution of Laplace's equation and Green's representation formula -/

/-!
# The fundamental solution of Laplace's equation and Green's representation formula

`Library.Laplace.fundamentalSolution` is the fundamental solution `Φ` of the Laplacian with the
sign convention `ΔΦ = δ₀`:
`Φ(z) = |z|/2` (`n = 1`), `(1/2π) log|z|` (`n = 2`), `−1/(n(n−2)ωₙ|z|ⁿ⁻²)` (`n ≥ 3`),
`ωₙ = |B(0,1)|`. The fundamental solution of `−Δ` (Evans' `Φ`) is `−fundamentalSolution`.

Main statements: `Φ` is harmonic off the origin; `∫ Φ(x − x₀) Δφ(x) dx = φ(x₀)` for
`φ ∈ C²_c(ℝⁿ)`, every `n ≥ 1`; Green's representation formula
`u(x) = ∫_Ω Φ(y−x)Δu dy + ∫_{∂Ω} [u ∂_νΦ(y−x) − Φ(y−x) ∂_νu] dS` on bounded `C¹` domains of
`ℝⁿ`, `n ≥ 2`, and the flux identity `∫_{∂Ω} ∂_νΦ(y−x) dS = 1`.

The distributional identities live on `EuclideanSpace ℝ (Fin n)`; the boundary statements live on
the Library's smooth-domain model `EN m = ℝᵐ × ℝ` (L4) with surface measure `μHE[m]` and the
outward normal of L41, the only carrier on which the Library has domains with `C¹` boundary.
-/

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian RealInnerProductSpace ContDiff

namespace Laplace

/-- [tbnode: ref:3715b76632ad17d7ef8997d7] **The fundamental solution of the Laplacian**
(convention `ΔΦ = δ₀`) on a real inner product space `E` of dimension `n = finrank ℝ E`:
`Φ(x) = ‖x‖/2` for `n = 1`, `Φ(x) = (1/2π) log ‖x‖` for `n = 2`, and
`Φ(x) = −1/(n (n−2) ωₙ ‖x‖ⁿ⁻²)` for `n ≥ 3`, where `ωₙ = |B(0,1)|` is the Lebesgue volume of the
unit ball of `EuclideanSpace ℝ (Fin n)`. The value at `x = 0` is a junk value (`log 0 = 0`,
`1/0 = 0`), irrelevant to every statement; for `n = 0` the value is `0`.

Encoding. The dimension is read off `E` (`Module.finrank ℝ E`) rather than passed as an index,
so the same `Φ` is evaluated on `EuclideanSpace ℝ (Fin n)` and on the Library's domain model
`EN m` (where `n = m + 1`) without transport: `Φ` depends only on `‖x‖` and `n`, so it is
invariant under every linear isometry, and `Φ ∘ A = Φ` for `A : E ≃ₗᵢ[ℝ] F` is immediate from
`A.toLinearEquiv.finrank_eq` (`LinearEquiv.finrank_eq`) and `LinearIsometryEquiv.norm_map`. `ωₙ` is taken on the
model `EuclideanSpace ℝ (Fin n)`, so no measure on `E` is needed to define `Φ`. The fundamental
solution of `−Δ` is `−fundamentalSolution`.
Reference: `Laplace.fundamentalSolution`
(`PDE/Basics/Laplace/FundamentalSolutionND.lean`, lines 36–38), which agrees with this
definition for `n ≥ 2` (its `n = 1` value is a junk value; here the genuine one-dimensional
fundamental solution `|x|/2` is used). -/
noncomputable def fundamentalSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ℝ :=
  if Module.finrank ℝ E = 1 then ‖x‖ / 2
  else if Module.finrank ℝ E = 2 then Real.log ‖x‖ / (2 * Real.pi)
  else -1 / ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) *
    (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)).toReal *
    ‖x‖ ^ (Module.finrank ℝ E - 2))

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Harmonic

end Laplace

end

end Library

namespace Library

/-! ### Smoothness, radiality and the unit-sphere value of the fundamental solution -/

section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Laplace

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

end Laplace

end

end Library

namespace Library

/-! The gradient representation formula `u(x) = (1/(n αₙ)) ∫ ⟪∇u(y), x − y⟫ / |x − y|ⁿ dy` for
`u ∈ C¹_c(ℝⁿ)`, with the kernel `K_x(y) = (x − y)/|x − y|ⁿ` written out: divergence-free off `x`,
integrable against `∇u`, inner flux `−ψ(ε)`; the `EN m` form and the Euclidean transport.
Reference: `PDE/Basics/Laplace/GradientRepresentationND.lean`. -/

section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Laplace

namespace GradientRepresentationND

open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND

variable {m : ℕ}

end GradientRepresentationND

variable {n : ℕ}

end Laplace

end

end Library

namespace Library

/-! ### The fundamental solution in three dimensions; translated poles -/

section
open MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

end Laplace

end

end Library

namespace Library

section

open Set Filter Topology Metric MeasureTheory Module
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Laplace

end

end Library

/-!
### The Newtonian potential of bounded densities on `ℝⁿ`

For `G : ℝⁿ → ℝ` bounded, measurable and vanishing outside a ball, the Newtonian potential
`N G (x) = ∫ Φ(x − y) G(y) dy` (`Φ = Library.Laplace.fundamentalSolution`, `ΔΦ = δ₀`) satisfies,
in every dimension `n ≥ 1`:

* `NewtonPot.hasFDerivAt_newton`, `NewtonPot.continuous_newtonD`: `N G ∈ C¹(ℝⁿ)` with
  `D(N G)(x) = ∫ G(y) DΦ(x − y) dy` (Gilbarg–Trudinger, Lemma 4.1);
* `NewtonPot.integral_newton_mul_laplacian`: `∫ (N G) Δψ = ∫ G ψ` for `ψ ∈ C²_c` (`Δ N G = G` in
  `𝒟'`);
* `NewtonPot.contDiff_two_newton_of_lipschitz`: for `G` Lipschitz with compact support, `N G ∈ C²`
  and `Δ N G = G` pointwise;
* `NewtonPot.contDiffAt_newton_indicator`: for `g` bounded and locally Lipschitz on an open set
  `U`, `N (1_U g) ∈ C²` near every point of `U` with `Δ N(1_U g) = g` there.
-/

namespace Library

section
open MeasureTheory Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace.NewtonPot

variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The volume `ωₙ` of the unit ball of `ℝⁿ`; definitionally `Library.Laplace.unitBallVolume n`. -/
noncomputable def omega (n : ℕ) : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- `ωₙ > 0` for `n ≥ 1`. -/
theorem omega_pos (hn : 1 ≤ n) : 0 < omega n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold omega
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-! ### Potentials of bounded densities against locally integrable kernels
-/

/-- A **bounded density**: `G` is a.e.-strongly measurable, `|G| ≤ A` and `G = 0` outside the
closed ball `B̄(0,ρ)`. -/
structure IsBddDensity (G : (𝔼 n) → ℝ) (A ρ : ℝ) : Prop where
  /-- `G` is almost everywhere strongly measurable with respect to `volume`. -/
  meas : AEStronglyMeasurable G volume
  /-- For every `y`, the absolute value of `G y` is bounded above by `A`. -/
  bound : ∀ y, |G y| ≤ A
  /-- For every `y`, if `ρ` is strictly less than the norm of `y`, then `G y` vanishes. -/
  supp : ∀ y, ρ < ‖y‖ → G y = 0

/-- The potential `x ↦ ∫ G(y) k(x − y) dy` of a density `G` against a kernel `k`. -/
noncomputable def kpot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : (𝔼 n) → F)
    (G : (𝔼 n) → ℝ) (x : 𝔼 n) : F :=
  ∫ y, G y • k (x - y)

section kpot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (𝔼 n) → ℝ} {A ρ : ℝ}

end kpot


/-! ### The Newtonian potential is `C¹`
-/

/-- The **Newtonian potential** `N G (x) = ∫ G(y) Φ(x − y) dy`. -/
noncomputable def newton (G : (𝔼 n) → ℝ) : (𝔼 n) → ℝ := kpot fundamentalSolution G

section newton

variable {G : (𝔼 n) → ℝ} {A ρ : ℝ}

end newton

/-! ### The distributional Poisson equation `Δ(N G) = G`
-/

/-! ### Lipschitz densities: `N h ∈ C²` and `Δ N h = h`
-/

section lipschitz

variable {h : (𝔼 n) → ℝ} {K : NNReal} {ρ : ℝ}

end lipschitz

/-! ### Locally Lipschitz densities on open sets
-/

end Laplace.NewtonPot

end

end Library

/-! ### The Newtonian potential in `ℝ³`: Poisson's equation, decay, energy, uniqueness, `L^{6/5} → L^6`

On `ℝⁿ = EuclideanSpace ℝ (Fin n)` the Library's Newtonian potential is
`NewtonPot.newton f x = ∫ f(y) Φ(x − y) dy` with the fundamental solution `Φ` of the convention
`ΔΦ = δ₀` (`Library.Laplace.fundamentalSolution`); in `ℝ³`, `Φ(z) = −1/(4π|z|)`, so
`newton f = −(Γ ∗ f)` with the textbook kernel `Γ(z) = 1/(4π|z|)` of `−Δ`
(`newton_eq_neg_integral_div`). All statements below are in the Library's sign convention:
`Δ(newton f) = f`.

* `integral_inv_norm_sub_mul_laplacian` — `Δ(1/|x − y|) = −4π δ_y` in distributions;
* `laplacian_newton_of_contDiff` — Poisson's equation for `C²_c` densities (every `n ≥ 1`);
* `tendsto_newton_cocompact` — decay at infinity (`n ≥ 3`);
* `integral_norm_gradient_newton_sq_eq`, `integral_norm_gradient_newton_sq_eq_coulomb` — the
  energy identity and its Coulomb form in `ℝ³`;
* `eq_newton_add_const_of_bounded`, `eq_newton_of_tendsto_zero` — uniqueness (Liouville);
* under HLS (`Inequalities.HLSInequality`, `λ = 1`, `p = 6/5`): `eLpNorm_newton_le_of_hls`,
  `exists_continuousLinearMap_newton`, `eLpNorm_gradient_newton_sq_le_of_hls`.

Reference: `PDE/Basics/Laplace/NewtonianEnergyND.lean`, `PDE/Basics/Laplace/NewtonianPotentialLp3D.lean`,
`PDE/Basics/Laplace/LaplaceDistributionalLaplacian.lean` (there on `EN 2` with the positive kernel
`Phi 2`).
-/

namespace Library

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Laplacian ContDiff ENNReal

namespace Laplace

namespace NewtonPot

open Inequalities

end NewtonPot

end Laplace

/-! ### The surface-area normalisation of `Φ`, Green's representation with one boundary integral,
integrability of `Φ(· − x)` on bounded sets -/

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian RealInnerProductSpace ContDiff

namespace Laplace

end Laplace

end

/-! ### The planar fundamental solution in coordinates; `∫ Φ v = v(0)` fails; `ω₃ = 4π/3` -/

section
open MeasureTheory Set Metric
open scoped ContDiff

namespace Laplace

end Laplace

end

/-! ### Newtonian potentials of bounded densities: normalisation, convolution form, far-field
bounds, uniqueness of decaying solutions -/

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff Convolution

namespace Laplace

namespace NewtonPot

variable {n : ℕ}

/-- The real Euclidean space of dimension `n`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

end NewtonPot

end Laplace

end

end Library

/-! ### The Hessian kernel `K = ∂ᵢ∂ⱼΓ` of the fundamental solution on `ℝᴺ`

`Laplace.hessianKernel N i j = ∂ᵢ∂ⱼΓ` for `Γ = Library.Laplace.fundamentalSolution` on
`ℝᴺ = EuclideanSpace ℝ (Fin N)`, the Calderón–Zygmund kernel of `f ↦ ∂ᵢ∂ⱼ(Γ ⋆ f)`: explicit formula,
size and gradient bounds, the mean-value (Hörmander-type) estimate, odd symmetry under coordinate
reflections and the resulting cancellation over half-space annuli.
Reference: `PDE/Basics/Laplace/FundamentalSolutionHessianKernelND.lean`. -/

namespace Library

open MeasureTheory Set
open scoped RealInnerProductSpace Topology
open InnerProductSpace

namespace Laplace

end Laplace

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian RealInnerProductSpace ContDiff NNReal

namespace Laplace

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Derivatives

section KernelCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end KernelCutoff

section LocalHolder

end LocalHolder

section HolderDensities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end HolderDensities

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Laplace

end

end Library
