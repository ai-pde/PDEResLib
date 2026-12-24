import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PDEResLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResLib.Toolkit.Calculus.Library.UniformLimits
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-! ## L52: Internal apparatus of surface integration on `EN m`: graph Hausdorff measure, polar coordinates on balls, isometry transport of Lebesgue and Hausdorff measure -/

/-!
# Internal apparatus of surface integration

Ported from the reference modules `PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/*`,
`PolarIntegration`, `LinearIsometryTransport`, `HausdorffIsometryTransport`,
`EuclideanModelIsometry`, `EuclideanModelTransport`, `EuclideanLineIsometry` and
`EuclideanLineMeasure`: the area formula `μHE[m] (graph f U) = ∫⁻ z in U, √(1+‖∇f‖²)` for `C¹`
graphs, polar integration `∫_{B(c,R)} f = ∫₀ᴿ ∫_{∂B(c,r)} f dσ dr` on `EN m`, the linear isometry
`EuclideanModel.enEquiv : EN m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))` with its transport lemmas,
the line isometry `EuclideanLine.lineIsometry`, and the transport of Lebesgue and Euclidean
Hausdorff measure along isometries.
-/

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/EuclideanLineIsometry.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# The line `ℝ¹ = EuclideanSpace ℝ (Fin 1)` is isometric to `ℝ`

`EuclideanLine.lineIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` is the coordinate map `x ↦ x 0`
(inverse `t ↦ (t)`), realised as the inverse of the orthonormal-basis representation of the
singleton basis of `ℝ`. It lets statements about open subsets of `ℝⁿ` be instantiated at `n = 1`
with examples constructed on the real line.
-/

namespace EuclideanLine

end EuclideanLine


end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/EuclideanLineMeasure.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Measure theory on the line `ℝ¹ = EuclideanSpace ℝ (Fin 1)` versus `ℝ`

The coordinate isometry `EuclideanLine.lineIsometry : ℝ¹ ≃ₗᵢ[ℝ] ℝ`, `x ↦ x 0`, is
**measure preserving** for the Lebesgue measures (`volume` on `EuclideanSpace ℝ (Fin 1)` and on
`ℝ`), a measurable embedding, and maps the cocompact filter of `ℝ¹` to that of `ℝ`. Consequently
integrals and integrability transfer along it:

* `EuclideanLine.integral_comp_lineIsometry`: `∫ x, g (x 0) = ∫ y, g y`;
* `EuclideanLine.integral_comp_lineIsometry_symm`: `∫ y, h (lineIsometry.symm y) = ∫ x, h x`;
* `EuclideanLine.integrable_comp_lineIsometry_iff`.

These bridges let results proved on `L²(ℝⁿ)` (with `ℝⁿ = EuclideanSpace ℝ (Fin n)`) be
instantiated on `L²(ℝ)`.
-/

open MeasureTheory Filter Topology

namespace EuclideanLine

end EuclideanLine


end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/EuclideanModelIsometry.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# The isometry between the divergence-theorem model `EN m` and `EuclideanSpace ℝ (Fin (m+1))`

The divergence-theorem developments use the product model `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`
of `ℝ^{m+1}`; most statements about Laplace's equation are naturally phrased on
`EuclideanSpace ℝ (Fin n)`. This module records the dimension count `finrank (EN m) = m + 1` and a
linear isometry equivalence `EN m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))` (coordinates in an
orthonormal basis of `EN m` indexed by `Fin (m + 1)`), used to transport results between the two
models.

* `GeneralizedDivergenceStandalone.EuclideanModel.finrank_EN`, `finrank_EN_pos`,
  `nontrivial_EN`;
* `GeneralizedDivergenceStandalone.EuclideanModel.enEquiv`.
-/

namespace GeneralizedDivergenceStandalone.EuclideanModel

/-- `EN m` has dimension `m + 1`.
Reference: `GeneralizedDivergenceStandalone.EuclideanModel.finrank_EN` (`PDE/Background/CalculusMeasureTheory/EuclideanModelIsometry.lean`). -/
theorem finrank_EN (m : ℕ) : Module.finrank ℝ (EN m) = m + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EM m × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

/-- A linear isometry between the product model `EN m` of `ℝ^{m+1}` and
`EuclideanSpace ℝ (Fin (m + 1))`.
Reference: `GeneralizedDivergenceStandalone.EuclideanModel.enEquiv` (`PDE/Background/CalculusMeasureTheory/EuclideanModelIsometry.lean`). -/
noncomputable def enEquiv (m : ℕ) : EN m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ((stdOrthonormalBasis ℝ (EN m)).reindex (finCongr (finrank_EN m))).repr

end GeneralizedDivergenceStandalone.EuclideanModel


end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/LinearIsometryTransport.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Transport of calculus and integrals along a linear isometry equivalence

Many library results live on a specific model of `ℝⁿ` (for instance the divergence-theorem
layer's `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`), while problem statements are
naturally phrased on `EuclideanSpace ℝ (Fin n)`.  This module records how the objects appearing
in such statements move along a linear isometry equivalence `A : E ≃ₗᵢ[ℝ] F` between
finite-dimensional real inner product spaces:

* `laplacian_comp_linearIsometryEquiv_refFromLibrary`: `Δ (u ∘ A) x = Δ u (A x)` for *vector-valued* `u`
  (e.g. complex-valued; the real-valued version is
  `Laplace.laplacian_comp_linearIsometryEquiv'` in `LaplaceMaximumPrincipleGeneral`);
* `fderiv_comp_linearIsometryEquiv`: `D(u ∘ A)(x)[v] = Du(A x)[A v]` (directional derivatives,
  e.g. normal derivatives, transport with the direction);
* `contDiffOn_comp_linearIsometryEquiv`: `u ∈ Cⁿ(O)` gives `u ∘ A ∈ Cⁿ(A⁻¹ O)`;
* `setIntegral_image_linearIsometryEquiv`: `∫_{A '' s} g = ∫_s g ∘ A` (Lebesgue measure is
  preserved by linear isometries);
* `image_ball`, `image_closedBall`, `image_sphere`: images of balls and spheres;
* `gradient_comp_linearIsometryEquiv_ref`, `norm_gradient_comp_linearIsometryEquiv`:
  `∇(u ∘ A)(x) = A⁻¹ (∇u (A x))`, hence `‖∇(u ∘ A)(x)‖ = ‖∇u (A x)‖` (unconditionally).
-/

open InnerProductSpace MeasureTheory
open scoped Laplacian

namespace IsometryTransport

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `Cⁿ` regularity transports along a linear isometry equivalence: `u ∈ Cⁿ(O)` gives
`u ∘ A ∈ Cⁿ(A⁻¹ O)`.
Reference: `IsometryTransport.contDiffOn_comp_linearIsometryEquiv` (`PDE/Background/CalculusMeasureTheory/LinearIsometryTransport.lean`). -/
theorem contDiffOn_comp_linearIsometryEquiv {n : WithTop ℕ∞} {u : F → G} {O : Set F}
    (hu : ContDiffOn ℝ n u O) (A : E ≃ₗᵢ[ℝ] F) : ContDiffOn ℝ n (u ∘ A) (A ⁻¹' O) :=
  hu.comp A.contDiff.contDiffOn (Set.mapsTo_preimage _ _)

end Calculus

end IsometryTransport


end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/EuclideanModelTransport.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Transport of balls, spheres, integrals and regularity along `enEquiv`

The divergence-theorem layer works in `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`, while
problem statements are phrased on `EuclideanSpace ℝ (Fin (m + 1))`.  This module specialises the
generic transport lemmas of `LinearIsometryTransport` to the model isometry
`enEquiv m : EN m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))` of `EuclideanModelIsometry`, for the
objects appearing in boundary-value problems on balls centred at the origin:

* `norm_enEquiv`, `norm_enEquiv_symm`: norms are preserved;
* `preimage_ball_enEquiv`, `preimage_closedBall_enEquiv`, `preimage_sphere_enEquiv` (and the
  `_symm` versions): balls, closed balls and spheres centred at `0` correspond;
* `setIntegral_ball_enEquiv`, `setIntegral_ball_enEquiv_symm`: change of variables for integrals
  over `B_r(0)`;
* `contDiffOn_comp_enEquiv`: `Cⁿ` regularity on a neighbourhood transports;
* `integral_comp_enEquiv`: change of variables for whole-space integrals;
* `tsupport_comp_enEquiv`, `tsupport_comp_enEquiv_subset_ball`: the closed support of `g ∘ enEquiv`
  is the preimage of the closed support of `g` (so support in `B_R(0)` transports).
-/

open MeasureTheory Set Metric

namespace GeneralizedDivergenceStandalone.EuclideanModel

variable {m : ℕ}

/-- `Cⁿ` regularity transports along `enEquiv`: `u ∈ Cⁿ(O)` gives `u ∘ enEquiv ∈ Cⁿ(enEquiv⁻¹ O)`.
Reference: `GeneralizedDivergenceStandalone.EuclideanModel.contDiffOn_comp_enEquiv` (`PDE/Background/CalculusMeasureTheory/EuclideanModelTransport.lean`). -/
theorem contDiffOn_comp_enEquiv {n : WithTop ℕ∞} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : EuclideanSpace ℝ (Fin (m + 1)) → G}
    {O : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hu : ContDiffOn ℝ n u O) :
    ContDiffOn ℝ n (u ∘ enEquiv m) (enEquiv m ⁻¹' O) :=
  IsometryTransport.contDiffOn_comp_linearIsometryEquiv hu _

end GeneralizedDivergenceStandalone.EuclideanModel


end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
/-
# GeneralizedGraph — the complete formalization in a single file

The area formula for a C¹ graph of `f : ℝᵐ → ℝ` in `ℝᵐ⁺¹`
(an `(n−1)`-dimensional graph in `n` dimensions, `m = n − 1`):

    μHE[m] (Γ_f) = ∫_U √(1 + ‖∇f‖²),

together with surface integration of an arbitrary field:

    ∫_{Γ_f} g dμHE[m] = ∫_U g(z, f z) · √(1 + ‖∇f‖²) dz.

This file is the concatenation of the seven `Build/` modules, in one
namespace `GeneralizedGraphFull`, with zero `placeholder`s.  See `Build/` for
the same content split into modules, and `Outline/` for the
placeholder-filled skeleton.

Flagship results (search for them below):
* `affine_area`                 — exact area of a tilted hyperplane patch;
* `local_area_estimate`         — the `(1±ε)ᵐ` local sandwich;
* `dyadic_decomposition`        — open set = disjoint dyadic cubes;
* `cube_area`                   — area formula over one cube;
* `area_formula`                — THE main theorem (m ≥ 1);
* `area_formula_of_isometry`    — transported to any isometric copy;
* `area_flat_graph`, `area_affine_graph` — ready-to-use computations;
* `area_formula_measurable`     — area formula for any measurable base set;
* `euclideanHausdorff_graph_eq_map` — the pushforward (surface-measure) identity;
* `surface_lintegral`           — SURFACE INTEGRATION of an arbitrary field.
-/

noncomputable section

open MeasureTheory Measure Module Matrix Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace GeneralizedGraphFull

/- ======================= from Build/Setup.lean ======================= -/

/-
# The area formula for a C¹ graph in arbitrary dimension — setup

**What this file provides.**  The ambient spaces, the graph map, the
Jacobian factor, and the elementary "inequality (1)": the graph map
never decreases distances.

**The generalization.**  Where `GraphArea` worked with graphs of
`f : ℝ² → ℝ` inside ℝ³, everything here is parameterized by the base
dimension `m : ℕ`:

* the base space is `EM m := EuclideanSpace ℝ (Fin m)` (Euclidean ℝᵐ);
* the ambient space is `EN m := WithLp 2 (EM m × ℝ)`, the ℓ²-product
  of the base with a vertical line — Euclidean ℝᵐ⁺¹ with the
  horizontal/vertical splitting kept visible in the type;
* the graph of `f : EM m → ℝ` over `U ⊆ ℝᵐ` is an `m`-dimensional
  (that is, (n−1)-dimensional, `n = m + 1`) hypersurface in `EN m`.

Every proof in this file is dimension-generic: the ℓ²-Pythagoras
identity `‖(a, b)‖² = ‖a‖² + b²` for the product norm does all the
work, exactly as in the planar case.
-/

variable (m : ℕ)

/-- Euclidean ℝᵐ — the base space over which graphs are taken.
Reference: `GeneralizedGraphFull.EM` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`). -/
abbrev EM : Type := EuclideanSpace ℝ (Fin m)

/-- Euclidean ℝᵐ⁺¹, realized as the ℓ²-product of the base ℝᵐ and a
vertical line ℝ.  Isometric to `EuclideanSpace ℝ (Fin (m+1))`, but the
product form keeps the horizontal/vertical split visible: a point is
`(z, t)` with `z : ℝᵐ` horizontal and `t : ℝ` vertical.
Reference: `GeneralizedGraphFull.EN` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`). -/
abbrev EN : Type := WithLp 2 (EM m × ℝ)

variable {m}

/-! ### ℓ²-product norm helpers

Everything in the local analysis reduces to the Pythagoras identity for
the ℓ²-product norm on `EN m`; we record the four forms that get used.
These are all dimension-independent. -/

variable (f : EM m → ℝ) (U : Set (EM m))

/-- The graph map `Φ(z) = (z, f z)` sending a base point to the point of
the hypersurface above it.
Reference: `GeneralizedGraphFull.graphMap` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`). -/
def graphMap (z : EM m) : EN m := WithLp.toLp 2 (z, f z)

/-- The graph `Γ_f` of `f` over a set `s ⊆ ℝᵐ` — the hypersurface whose
`m`-dimensional measure the main theorem computes.
Reference: `GeneralizedGraphFull.graph` (`PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/RnGraphHausdorffMeasure.lean`). -/
def graph (s : Set (EM m)) : Set (EN m) := graphMap f '' s

variable {f U}

/- ======================= from Build/Affine.lean ======================= -/

/-
# Affine graphs: the exact area of a tilted hyperplane

**Goal of this file.**  `μHE[m](Φ_aff(A)) = √(1 + ‖p‖²) · vol(A)` for
the affine graph map `Φ_aff(z) = (z, ⟪p, z⟫ + c)` — the exact
`m`-dimensional measure of a tilted hyperplane patch in ℝᵐ⁺¹.

**Proof structure** (same as the planar case, with one genuinely
`n`-dimensional upgrade):

1. kill the constant `c` by a vertical translation (an isometry of
   `EN m`, so `μHE` does not change);
2. flatten the image hyperplane `P = range L` by orthonormal
   coordinates (`stdOrthonormalBasis` gives a linear isometry
   `P ≃ ℝᵐ`), reducing to a linear self-map `T : ℝᵐ → ℝᵐ`;
3. `μHE[m] = volume` on ℝᵐ (Haar uniqueness, built into Mathlib's
   `μHE`) and linear maps scale `volume` by `|det|`;
4. **the Gram determinant**: `(det T)² = det(MᵀM) = det(I + p pᵀ)`,
   and the *matrix determinant lemma* — this is the step that in the
   planar case was a 2×2 computation — evaluates
   `det(I + p pᵀ) = 1 + ‖p‖²` in every dimension at once.
-/

variable {m : ℕ} (p : EM m) (c : ℝ)

variable {m : ℕ} (f : EM m → ℝ)

variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}

/- ======================= from Build/Cube.lean ======================= -/

/-
# Dyadic cubes and the graph over a closed cube

This file carries the two heaviest pieces of the argument up to
dimension `m`:

* the **dyadic decomposition** of an open set `U ⊆ ℝᵐ` into countably
  many non-overlapping closed cubes (greedy maximal-cube selection,
  indexed by `ℕ × (Fin m → ℤ)` — a generation and an integer lattice
  point per coordinate);
* the **area formula over a single closed cube** `cube_area`, proven by
  the `Nᵐ`-cell Riemann-grid argument: grid the cube at a scale
  realizing gradient oscillation `ε`, apply the local `(1±ε)ᵐ`
  estimate per cell, and let `ε ↓ 0`.

**The one non-mechanical generalization.** In the planar development,
the final `ε ↓ 0` squeeze forcing `μ = I` was closed by `nlinarith`,
which could expand `(1±ε)²` into a polynomial. That is impossible for a
symbolic exponent `(1±ε)ᵐ`. Here the squeeze
(`eq_of_grid_estimates`) is instead closed by a genuine limit: both
`(1+ε)ᵐ(I+εV)` and `(1−ε)ᵐ I` tend to `I` as `ε → 0⁺`, so the two-sided
bound passes to `μ = I` by `le_of_tendsto_of_tendsto`.
-/

variable {m : ℕ}

/-! ## Open cubes and null frontiers -/

/-! ## The greedy dyadic decomposition

Dyadic cubes of generation `k` (side `σ/2ᵏ`) are indexed by a lattice
point `idx : Fin m → ℤ`, one integer per coordinate.  The greedy family
keeps a cube iff it lies in `U` but its parent does not; the nesting
dichotomy is per-coordinate integer arithmetic (`omega`). -/

section Dyadic

variable {U : Set (EM m)} {σ : ℝ}

end Dyadic

/-! ## Graphs over volume-null bases are area-null -/

/-! ## Grid machinery for the Riemann-sum argument -/

/- ======================= from Build/Main.lean ======================= -/

/-
# The main theorem: the area formula for a C¹ graph in `ℝᵐ⁺¹`

    μHE[m] (Γ_f) = ∫_U √(1 + ‖∇f‖²)

with `μHE[m]` Mathlib's Euclidean-normalized `m`-dimensional Hausdorff
measure — the honest `m`-dimensional area of the hypersurface `Γ_f` in
`ℝᵐ⁺¹`.

Both sides live in `[0,∞]` and are finite or infinite together — `ℝ≥0∞`
arithmetic handles this automatically, a genuine advantage over a
pen-and-paper case analysis.

The proof assembles the single-cube result `cube_area` over the dyadic
decomposition of the open base `U`.  The measurability/overlap
bookkeeping is entirely handled by `graph_null_of_volume_null`: the
cubes meet only along their (volume-null) frontiers, whose graphs carry
no area.
-/

variable {m : ℕ}

/- ======================= from Build/Applications.lean ======================= -/

/-
# Applying the area formula — the user-facing API

This file is the part you actually reach for when you want to *compute*
the `m`-dimensional measure of a concrete `(n−1 = m)`-dimensional
surface sitting in `ℝⁿ` (`n = m + 1`).

Contents:
* `area_formula_of_isometry` — the area formula transported along any
  isometry, so it applies to a graph patch that has been rotated,
  translated, or re-embedded into another Euclidean/metric space.  This
  is the workhorse for a surface presented as an isometric image of a
  graph.
* `measure_split_two` — glue two graph patches across a null seam
  (e.g. two coordinate charts of a closed hypersurface meeting along a
  lower-dimensional set).
* Ready-to-use computations: `jac_const` / `area_flat_graph` (a flat
  graph has area equal to the base volume), and `area_affine_graph`
  (a tilted hyperplane patch has area `√(1+‖p‖²)·vol`).

See the `HOW TO USE` note at the bottom for the standard recipe.
-/

variable {m : ℕ}

/-! ## Transport and gluing -/

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

variable {m : ℕ} {U : Set (EM m)} {f : EM m → ℝ}

/-! ### The graph embedding of the base subtype -/

end GeneralizedGraphFull

end

end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/GraphHausdorffMeasure/SurfaceIntegration.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
/-
# Surface integration over a C¹ graph

**This is a genuinely separate result from the area formula.** The area
formula (`Main.area_formula`) computes the *measure of the graph* — i.e.
the surface integral of the constant function `1`. This file upgrades it
to the **surface integral of an arbitrary (measurable) field** `g`:

    ∫_{Γ_f} g dμHE[m]  =  ∫_U g(z, f z) · √(1 + ‖∇f‖²) dz.

The upgrade is a change-of-variables / pushforward statement. The route
(a standard measure-uniqueness argument) is:

1. `graphMap f` restricted to the base subtype `↥U` is a **measurable
   embedding** (a continuous injection on a Polish space).
2. The pullback (`comap`) of `μHE[m]` and the weighted base measure
   `√(1+‖∇f‖²)·volume` agree on the **open** sets — which is exactly
   `area_formula` — hence agree everywhere, by π-system uniqueness
   (`ext_of_generateFrom_of_iUnion`). This gives the **area formula for
   every measurable base set**.
3. Transporting the resulting measure identity through the embedding
   turns it into the surface-integral formula for every measurable `g`.

Everything inherits the hypothesis `0 < m` from `area_formula`.
-/

noncomputable section

open MeasureTheory Measure Set GeneralizedGraphFull
open scoped ENNReal NNReal

namespace GeneralizedGraph

variable {m : ℕ} {U : Set (EM m)} {f : EM m → ℝ}

/-! ### The graph embedding of the base subtype -/

/-! ### The base measures on `↥U` -/

/-! ### The area formula for measurable base sets (the pushforward core) -/

end GeneralizedGraph

end

end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/HausdorffIsometryTransport.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library

/-!
# Transport of Hausdorff (surface) measures along linear isometries

A linear isometry equivalence `A : E ≃ₗᵢ[ℝ] F` preserves the `d`-dimensional Hausdorff measure
`μH[d]` and Mathlib's Euclidean Hausdorff measure `μHE[d]` (the surface measure used on spheres
and hypersurfaces). Consequently surface integrals over spheres centred at the origin can be moved
between isometric models of `ℝⁿ`:

* `IsometryTransport.measurePreserving_hausdorffMeasure`,
  `IsometryTransport.measurePreserving_euclideanHausdorffMeasure`;
* `IsometryTransport.setIntegral_image_hausdorffMeasure`,
  `IsometryTransport.setIntegral_image_euclideanHausdorffMeasure` — change of variables
  `∫_{A '' s} g dμ = ∫_s g ∘ A dμ`;
* `IsometryTransport.setIntegral_sphere_euclideanHausdorffMeasure` — the same for the spheres
  `∂B(0, r)` of `F` and `E`;
* `GeneralizedDivergenceStandalone.EuclideanModel.setIntegral_sphere_enEquiv` — the
  specialisation to the model isometry `enEquiv m : EN m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))`:
  `∫_{∂B(0,r) ⊂ ℝ^{m+1}} g dμHE[m] = ∫_{∂B(0,r) ⊂ EN m} g ∘ enEquiv dμHE[m]`.
-/

open MeasureTheory Metric Set

namespace IsometryTransport

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A linear isometry equivalence preserves the `d`-dimensional Hausdorff measure.
Reference: `IsometryTransport.measurePreserving_hausdorffMeasure` (`PDE/Background/CalculusMeasureTheory/HausdorffIsometryTransport.lean`). -/
theorem measurePreserving_hausdorffMeasure (A : E ≃ₗᵢ[ℝ] F) (d : ℝ) :
    MeasurePreserving A μH[d] μH[d] :=
  ⟨A.continuous.measurable, by
    have h := A.toIsometryEquiv.map_hausdorffMeasure d
    simpa using h⟩

/-- A linear isometry equivalence preserves the Euclidean Hausdorff measure `μHE[d]`.
Reference: `IsometryTransport.measurePreserving_euclideanHausdorffMeasure` (`PDE/Background/CalculusMeasureTheory/HausdorffIsometryTransport.lean`). -/
theorem measurePreserving_euclideanHausdorffMeasure (A : E ≃ₗᵢ[ℝ] F) (d : ℕ) :
    MeasurePreserving A μHE[d] μHE[d] := by
  refine ⟨A.continuous.measurable, ?_⟩
  simp only [Measure.euclideanHausdorffMeasure_def]
  rw [Measure.map_smul _ A.continuous.measurable.aemeasurable,
    (measurePreserving_hausdorffMeasure A d).map_eq]

/-- Change of variables for `μHE[d]`-integrals along a linear isometry equivalence.
Reference: `IsometryTransport.setIntegral_image_euclideanHausdorffMeasure` (`PDE/Background/CalculusMeasureTheory/HausdorffIsometryTransport.lean`). -/
theorem setIntegral_image_euclideanHausdorffMeasure (A : E ≃ₗᵢ[ℝ] F) (d : ℕ) (g : F → G)
    (s : Set E) :
    ∫ y in A '' s, g y ∂μHE[d] = ∫ x in s, g (A x) ∂μHE[d] :=
  (measurePreserving_euclideanHausdorffMeasure A d).setIntegral_image_emb
    A.toHomeomorph.measurableEmbedding g s

end IsometryTransport



end Library

end

section

/-! Ported from reference `PDE/Background/CalculusMeasureTheory/PolarIntegration.lean` (only the declarations
needed by the Laplace-equation results; reference proofs, namespaces moved under `Library`). -/

namespace Library
namespace RefRoot
end RefRoot
open RefRoot

open Real Set MeasureTheory Metric Filter Function Pointwise InnerProductSpace RealInnerProductSpace
open GeneralizedGraphFull
open GeneralizedDivergenceStandalone
open scoped BigOperators Topology

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot

namespace RefRoot
end RefRoot



end Library

end
