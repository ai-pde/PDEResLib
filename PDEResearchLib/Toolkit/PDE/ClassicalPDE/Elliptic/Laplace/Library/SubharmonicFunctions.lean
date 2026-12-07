import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.InteriorCutoffs
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.MaximumPrinciples
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.Calculus.Library.Divergence
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplaceRepresentationApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.PoissonKernelBall
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Library.ParabolicEnergy
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.Calculus.Library.IntervalIntegrals
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Library.SphericalMeans
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.RotationGroup

/-! ## L49: Subharmonic and harmonic functions on `ℝⁿ`: mean-value inequalities, maximum principles, regularity, Liouville -/

/-!
# Subharmonic and harmonic functions on `ℝⁿ`

Encoding. `ℝⁿ = EuclideanSpace ℝ (Fin n)` (the carrier of the Library's maximum principles, L40),
Mathlib's Laplacian `Δ` and `gradient`, Lebesgue measure `volume`, and Mathlib's Euclidean
Hausdorff measure `μHE[m]` as the surface measure on spheres of `ℝᵐ⁺¹`. No predicate is
introduced: *subharmonic on `U`* is spelled `∀ x ∈ U, -Δ v x ≤ 0` and *harmonic on `U`* is
`∀ x ∈ U, Δ u x = 0`, always together with `ContDiffOn ℝ 2 _ U`. Every theorem concluding
subharmonicity concludes exactly that spelling, so its conclusion plugs into the hypotheses of
the mean-value inequalities and maximum principles without adaptation. The purely pointwise
facts (chain rule, convex composition) are stated on an arbitrary finite-dimensional real inner
product space.

On an arbitrary finite-dimensional real inner product space `E` of dimension `d`:
`Laplace.laplacian_norm_sub_sq` (`Δ‖y − x₀‖² = 2d`, the quadratic barrier) and the comparison
principle `Laplace.le_of_laplacian_ge_of_frontier_le` (`Δv ≤ Δu` in a bounded open `Ω`, `u ≤ v`
on `∂Ω` ⟹ `u ≤ v` on `Ω̄`), and its bound form `Laplace.harmonic_abs_le_frontier` (`|u| ≤ M` on
`∂Ω` ⟹ `|u| ≤ M` on `Ω̄` for harmonic `u`).

Pointwise identities: `Laplace.laplacian_sq` (`Δ(f²) = 2fΔf + 2‖∇f‖²`) and
`Laplace.laplacian_clm_eq_zero` (continuous linear maps, e.g. `y ↦ ⟪ξ, y⟫`, are harmonic).

Also: `gradient_sub_apply` (`∇(u − v) = ∇u − ∇v` in a real Hilbert space), `Laplace.harmonic_sub`
(differences of harmonic functions are harmonic), `Laplace.harmonic_finset_sum` and
`Laplace.harmonic_sum_range` (finite sums and partial sums of harmonic functions are harmonic),
and `Laplace.harnack_compact_basePoint`
(Harnack's inequality on a compact `K` of a connected open `Ω` relative to a base point `x₀ ∈ Ω`).
-/

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

/-! ### Pointwise calculus: chain rule, coordinates, convex composition -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Pointwise

variable {n m : ℕ}

/-! ### Mean-value inequalities -/

/-! ### Maximum principles -/

/-! ### Regularity and Liouville-type results for harmonic functions -/

end Laplace

end

end Library

namespace Library

/-! ### The mean-value property, Harnack inequalities, oscillation decay and Liouville

Encoding: ball averages are written `(1 / (volume (ball x r)).toReal) * ∫ y in ball x r, u y`; the
oscillation `osc_S u = sup_{x,y∈S} |u x − u y|` is Mathlib's `Metric.ediam (u '' S) : ℝ≥0∞`
(`+∞` exactly when `u` is unbounded on `S`). -/

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff ENNReal

namespace Laplace

/-! ### The solid mean-value property -/

section MeanValueProperty

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **The (solid) mean-value property on `U`** with respect to a measure `μ`: for every closed ball
`B̄(x,r) ⊆ U` with `r > 0`, `u` is integrable on `B(x,r)` and `u(x) = (1/μ(B(x,r))) ∫_{B(x,r)} u dμ`.
Integrability on the balls is part of the property; on `ℝⁿ` take `μ = volume`. Harmonic functions
on an open set have it (`hasMeanValueProperty_of_harmonic`).
Reference: `Laplace.MeanValueSpace.HasMeanValueProperty`
(`PDE/Basics/Laplace/MeanValuePropertySpace.lean`, lines 39–43), there without integrability. -/
def HasMeanValueProperty (μ : Measure E) (U : Set E) (u : E → ℝ) : Prop :=
  ∀ x ∈ U, ∀ r : ℝ, 0 < r → closedBall x r ⊆ U →
    IntegrableOn u (ball x r) μ ∧
      u x = (1 / (μ (ball x r)).toReal) * ∫ y in ball x r, u y ∂μ

variable [ProperSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- [tbnode: ref:e0dbaa406b54fea3f6fb593d] **Reflected constant shifts preserve the mean-value
property**: on a proper normed group with a measure finite on compacts and positive on open sets,
if `u` has the mean-value property on `U` then so has `c − u`, for every constant `c`.
Reference: `Laplace.MeanValueSpace.HasMeanValueProperty.const_sub`
(`PDE/Basics/Laplace/OscillationDecayND.lean`, lines 66–75).
[uses: Library.SubMean.toReal_measure_ball_pos] -/
theorem HasMeanValueProperty.const_sub {U : Set E} {u : E → ℝ}
    (hmv : HasMeanValueProperty μ U u) (c : ℝ) : HasMeanValueProperty μ U (fun z => c - u z) := by
  intro x hx r hr hB
  obtain ⟨hint, hid⟩ := hmv x hx r hr hB
  have hvol : 0 < (μ (ball x r)).toReal := SubMean.toReal_measure_ball_pos μ x hr
  have hc : IntegrableOn (fun _ : E => c) (ball x r) μ := integrableOn_const measure_ball_lt_top.ne
  refine ⟨hc.sub hint, ?_⟩
  rw [integral_sub hc hint, setIntegral_const, measureReal_def, smul_eq_mul, mul_sub,
    ← mul_assoc, one_div_mul_cancel hvol.ne', one_mul, ← hid]

end MeanValueProperty

variable {n : ℕ}

/-! ### Harnack from the mean-value property -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end Haar

/-! ### Decay of oscillations and Liouville -/

/-! ### Harmonic functions: mean value, minimum principle, Harnack -/

end Laplace

end

end Library

namespace Library

/-! ### Pointwise calculus in Mathlib's `Δ`: product rule, second-order chain rule, radial powers,
dilations, weak harmonicity -/

section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Pointwise

section ChainRule

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

end ChainRule

section LaplacianChainRule

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end LaplacianChainRule

section RadialPowers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end RadialPowers

section WeaklyHarmonic

variable {n : ℕ}

end WeaklyHarmonic

end Laplace

end

end Library

/-! ### Sign comparison for subharmonic functions on an arbitrary finite-dimensional space -/

namespace Library

open Set Bornology
open scoped Laplacian

namespace Laplace

end Laplace

end Library

/-! ### The Newtonian kernel `1/|x|`: gradient and Laplacian on any finite-dimensional space -/

namespace Library

open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end Library

/-! ### Second derivatives under a linear change of variables -/

namespace Library

section
open Set Filter Topology

namespace Laplace

section ChainRule

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

end ChainRule

end Laplace

end

section
open HolderSpace Matrix

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

section
open HolderSpace Matrix
open scoped Laplacian MatrixOrder

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

section
open Filter Topology
open scoped Laplacian

namespace Laplace

end Laplace

end

end Library

/-! ### The second-order product rule -/

namespace Library

namespace Laplace

end Laplace

end Library

/-! ### The strong maximum principle with a nonnegative zeroth-order term -/

namespace Library

section
open Set Filter Topology Bornology
open scoped ContDiff Laplacian

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

/-! ### Schwarz symmetry and diagonal constant-coefficient operators -/

namespace Library

section
open Set Filter Topology Matrix HolderSpace
open scoped Laplacian

namespace Elliptic

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The logarithmic transformation `v = log u` -/

end Laplace

end

end Library

namespace Library

open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

variable {n : ℕ}

end Laplace

end Library

namespace Library

section
open Set Metric MeasureTheory
open scoped Laplacian

namespace Laplace

variable {n : ℕ}

end Laplace

end

section
open Matrix
open scoped MatrixOrder

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

variable {n : ℕ}

/-! ### Minimum principles -/

/-! ### Liouville for harmonic functions vanishing at infinity -/

end Laplace

/-! ### Translations of the Laplacian -/

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end

end Library


/-!
### Strict superharmonicity at a minimum, the exponential transform, comparison

`Laplace.not_isLocalMin_of_laplacian_neg` (mirror of `Laplace.not_isLocalMax_of_laplacian_pos`),
`Laplace.laplacian_exp_neg_eq_zero` (`−Δw + |∇w|² = 0` ⇒ `Δ(e^{−w}) = 0`),
`Laplace.nonpos_of_subharmonic_of_frontier_nonpos` (subharmonic, `≤ 0` on `frontier Ω` ⇒ `≤ 0` on
`closure Ω`, `Ω` possibly empty) and the harmonic comparison principle
`Laplace.harmonic_le_of_le_frontier`.
-/

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Pointwise

variable {n : ℕ}

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

variable {n : ℕ}

/-! ### Derivatives of harmonic functions; harmonic functions on the line -/

end Laplace

end

end Library

namespace Library

/-! ### Uniqueness and symmetry for the Dirichlet problem -/

section
open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

variable {n : ℕ}

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff RealInnerProductSpace

/-! ### Truncations of open sets and decay at infinity -/

namespace Laplace

variable {n : ℕ}

/-! ### Maximum principle for `|u|` -/

/-! ### The Newtonian kernel `1/|x|`: regularity, second derivatives, singularity at `0` -/

end Laplace

end

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace


namespace Laplace

section BallMeanValueConverse

open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

variable {n : ℕ}

end BallMeanValueConverse

end Laplace

end

end Library

namespace Library

open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

variable {n : ℕ}

end Laplace

end Library

namespace Library

section

open Set Filter Topology Metric MeasureTheory Module
open scoped Laplacian

namespace Laplace

section CircleMeans

end CircleMeans

section RadialWeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end RadialWeights

end Laplace

end

end Library

/-!
### Linearity of the drift operator `−Δ + b·∇`

`Elliptic.neg_laplacian_add_inner_sub`: for any vector field `b` and `u₁, u₂` `C²` at `x`,
`L(u₁ − u₂)(x) = Lu₁(x) − Lu₂(x)` for `Lu = −Δu + ⟪b, ∇u⟫`, on any finite-dimensional real inner
product space (Mathlib's `Δ` and `gradient`). This is the step reducing uniqueness for
`−Δu + b·∇u = f` to the weak maximum principle with drift
(`Library.Elliptic.weak_max_principle_laplacian_drift`, coordinate drift
`Σᵢ aᵢ ∂ᵢu = ⟪a, ∇u⟫` on `ℝⁿ`).
-/

namespace Library

section
open scoped Laplacian RealInnerProductSpace

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Elliptic

end

end Library

/-!
### Harnack bounds from boundary values; the `sup/inf` form

* `Laplace.harnack_of_nonneg_sphere` — the explicit two-sided Harnack bound of
  `Laplace.harnack_of_nonneg_ball` for `u ∈ C²(B) ∩ C(B̄)` harmonic with only nonnegative
  boundary values;
* `csSup_le_mul_csInf_of_forall` — from a two-point bound `a ≤ C b` to `sup ≤ C inf`;
* `Laplace.liouville_bounded_euclidean` — Liouville: a bounded `C²` harmonic function on `ℝⁿ` is
  constant (every `n`);
* `Laplace.harmonic_hopf_min_limsup_ereal_neg` — Hopf's boundary-point lemma for harmonic
  functions at a boundary minimum, on any finite-dimensional real inner product space.
-/

namespace Library

open Set Filter Topology Metric
open scoped Laplacian

namespace Laplace

variable {n : ℕ}

end Laplace

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

end Laplace

end

end Library

namespace Library

section
open InnerProductSpace Filter Topology
open scoped Laplacian RealInnerProductSpace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end

end Library

namespace Library

namespace Laplace

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]



end Laplace

end Library

namespace Library

open Set Filter Topology
open scoped Laplacian

namespace Laplace

/-! ### The chain rule with local derivative data -/

section PointwiseLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end PointwiseLocal

end Laplace

end Library

namespace Library


section
open Set Filter Topology Metric Bornology
open scoped ContDiff RealInnerProductSpace Laplacian
open GeneralizedDivergenceStandalone

namespace Elliptic

variable {m : ℕ}

end Elliptic

end

end Library

namespace Library

open Set
open scoped Laplacian ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end Library

/-! ### Point-charge potentials `y ↦ ‖y − p‖⁻¹`; the mean value property in `ℝ³`

* `Laplace.contDiffAt_inv_norm_sub`, `Laplace.contDiffOn_inv_norm_sub_exterior`: smoothness
  off the pole, and on the exterior `{R < ‖x‖}` of a ball containing it;
* `Laplace.laplacian_const_div_norm_sub`, `Laplace.laplacian_inv_norm_sub`: harmonicity off
  the pole when `finrank ℝ E = 3`;
* `Laplace.mean_value_sphere_three`: `u(x₀) = (4πR²)⁻¹ ∫_{∂B(x₀,R)} u dS` for harmonic
  `u ∈ C²(Ω)` on `ℝ³ = EN 2`.
-/

namespace Library

open MeasureTheory Set Metric InnerProductSpace
open scoped Laplacian RealInnerProductSpace

namespace Laplace

section PointCharge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

end PointCharge

section MeanValue

open GeneralizedDivergenceStandalone

end MeanValue

end Laplace

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian

namespace Laplace

variable {n : ℕ}

end Laplace

end

end Library

/-! ### Circle means with polar boundary data

The boundary point with angle `θ` of the circle `∂B(x₀, r) ⊆ EuclideanSpace ℝ (Fin 2)` is
`x₀ + r • !₂[cos θ, sin θ]` (the spelling of `harmonic_eq_circle_average_of_continuousOn`); the
boundary data are an angle function `g` given on `[0, 2π)`. -/

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian

namespace Laplace

section CircleMeansPolarData

end CircleMeansPolarData

end Laplace

end

end Library

namespace Library

open Set Filter Topology Metric
open scoped Laplacian ContDiff RealInnerProductSpace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Strict superharmonicity and odd-power semilinear uniqueness with boundary data -/

end Laplace

end Library

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Weak maximum principles with a constant bound on bounded domains -/

/-! ### The maximum principle on unbounded domains -/

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Symmetry principle for Poisson's equation -/

/-! ### Bounded harmonic functions continuous up to part of the boundary; cyclic symmetry -/

/-- **Bounded harmonic functions on `D`, continuous up to `B` away from `V`**: `u` is `C²` and
harmonic in `D`, bounded in `D`, and continuous on `D ∪ (B \ V)`. Here `B` is (part of) the
boundary of `D` and `V ⊆ B` an exceptional set (corners) where the data may be discontinuous.
Encoding: a `Prop` structure of the four ambient properties, because the class is used as a unit —
it is closed under finite sums (`IsBoundedHarmonic.sum`) and under symmetries of `(D, B, V)`
(`IsBoundedHarmonic.comp`), and Dirichlet uniqueness statements quantify over it (the
uniqueness hypothesis of `eq_inv_card_of_cyclic_symmetry`). For `B = frontier D`, `D` open and
`V ∩ D = ∅`, the continuity field is `ContinuousOn u (closure D \ V)` (the spelling of
`eq_of_bounded_harmonic_frontier_except_finite`).
Reference: `Laplace.IsBoundedHarmonic` (`PDE/Basics/Laplace/DirichletSymmetry.lean`, lines 39–44). -/
structure IsBoundedHarmonic (D B V : Set E) (u : E → ℝ) : Prop where
  /-- `u` is twice continuously differentiable on `D`. -/
  contDiffOn : ContDiffOn ℝ 2 u D
  /-- For every `p ∈ D`, `Δ u p` vanishes. -/
  harmonic : ∀ p ∈ D, Δ u p = 0
  /-- There exists `M : ℝ` such that for every `p ∈ D`, the absolute value of `u p` is bounded
  above by `M`. -/
  bounded : ∃ M : ℝ, ∀ p ∈ D, |u p| ≤ M
  /-- `u` is continuous on `D ∪ (B \ V)`. -/
  continuousOn : ContinuousOn u (D ∪ (B \ V))

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Uniqueness and symmetry for the Dirichlet problem on unbounded open sets -/

/-! ### Explicit solutions of exterior Dirichlet problems outside a ball -/

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric
open scoped Laplacian

namespace Laplace

end Laplace

end

end Library

namespace Library

/-! ### Radial powers, the touching comparison, spherically symmetric harmonic functions -/

section
open Set Filter Topology Metric MeasureTheory Module
open scoped Laplacian

namespace Laplace

section RadialPowers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end RadialPowers

section Comparison

variable {n : ℕ}

end Comparison

section SphericalSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end SphericalSymmetry

end Laplace

end

end Library

namespace Library

section
open scoped Laplacian

namespace Laplace

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

variable {n m : ℕ}

end Laplace

end

end Library

namespace Library

section
open Set Filter Topology Metric MeasureTheory
open scoped Laplacian ContDiff

namespace Laplace

/-! ### The vector space of functions with the mean-value property -/

section MeanValueSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

variable {n : ℕ}

end MeanValueSpace

/-! ### Functions of a subset of the coordinates -/

end Laplace

end

end Library

namespace Library

namespace Laplace

/-! ### The radial source `Δu = |x|^k` and subharmonic functions in the plane

Stated on any finite-dimensional real inner product space `E` of dimension `d = finrank ℝ E`,
with Mathlib's `Δ` and the normalized spherical mean `Library.Wave.sphericalMeanND` (L187). -/

section SphericalMeanSubharmonic

open MeasureTheory Metric Set Filter Topology Module
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end SphericalMeanSubharmonic

end Laplace

end Library

namespace Library

section
open Set
open scoped Laplacian

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end

section
open Set Filter Topology
open scoped Laplacian RealInnerProductSpace

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end

end Library

namespace Library

section
open Set Metric
open scoped Laplacian ContDiff

namespace Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplace

end

end Library
