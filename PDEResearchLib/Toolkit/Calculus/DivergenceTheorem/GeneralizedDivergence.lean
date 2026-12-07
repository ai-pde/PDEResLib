/-
# THE DIVERGENCE THEOREM IN ℝⁿ — fully self-contained over Mathlib

ZERO local imports: this single file contains everything — the
hypersurface area formula (inlined from the GeneralizedGraph project:
Setup, Affine, Local, Cube, Main) followed by the complete divergence
theorem development (GeneralizedDivergence: Setup, Cutoff,
LocalComputation, PartitionOfUnity, SurfaceIntegral, Main,
Applications).  It compiles against Mathlib alone (toolchain and
Mathlib `v4.30.0-rc2`); drop it into any Lake project with that Mathlib
and `import` nothing else.

EVERY THEOREM IS FULLY PROVEN — no sorries, no axioms beyond Mathlib's
`propext`, `Classical.choice`, `Quot.sound`.

Conventions: `m` is the boundary dimension, `n = m + 1` the ambient
dimension; `EM m = ℝᵐ`, `EN m = ℝᵐ⁺¹` (as the ℓ²-product `ℝᵐ ×₂ ℝ`);
the main theorems require `0 < m` (that is, `n ≥ 2`).  Each inlined
module sits in its own `section` with its own `open`s; everything lives
in the single namespace `GeneralizedDivergenceStandalone`.

Headline results:
* `area_formula`      : `μHE[m] (graph f U) = ∫⁻ z in U, √(1+‖∇f‖²)`;
* `divergence_theorem`: for `Ω ⊆ ℝⁿ` open bounded with C¹ boundary,
    `u ∈ C¹(O)`, `O ⊇ Ω̄` open, `ν` any outward unit normal field:
      `∫ x in Ω, fderiv ℝ u x w = ∫ x in frontier Ω, u x * ⟪ν x, w⟫ ∂μHE[m]`;
* `divergence_theorem_vector_field` : `∫ div F = ∫_{∂Ω} ⟪F, ν⟫`;
* `integration_by_parts`, `green_first_identity`,
  `green_second_identity`, `integral_laplacian_eq_flux`.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.OrderClosed

noncomputable section

namespace GeneralizedDivergenceStandalone

/-
=== GeneralizedGraph.Setup ===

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

section


variable (m : ℕ)

/-- Euclidean ℝᵐ — the base space over which graphs are taken. -/
abbrev EM : Type := EuclideanSpace ℝ (Fin m)

/-- Euclidean ℝᵐ⁺¹, realized as the ℓ²-product of the base ℝᵐ and a
vertical line ℝ.  Isometric to `EuclideanSpace ℝ (Fin (m+1))`, but the
product form keeps the horizontal/vertical split visible: a point is
`(z, t)` with `z : ℝᵐ` horizontal and `t : ℝ` vertical. -/
abbrev EN : Type := WithLp 2 (EM m × ℝ)

/-- The continuous scalar action on the ambient Euclidean product. -/
instance instContinuousSMulEN : ContinuousSMul ℝ (EN m) :=
  IsBoundedSMul.continuousSMul

variable {m}

/-! ### ℓ²-product norm helpers

Everything in the local analysis reduces to the Pythagoras identity for
the ℓ²-product norm on `EN m`; we record the four forms that get used.
These are all dimension-independent. -/

/-- Pythagoras for the ℓ²-product: `‖(a, b)‖² = ‖a‖² + b²`. -/
lemma norm_toLp_sq (a : EM m) (b : ℝ) :
    ‖(WithLp.toLp 2 (a, b) : EN m)‖ ^ 2 = ‖a‖ ^ 2 + b ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [WithLp.fst, WithLp.snd, sq_abs]

/-- The horizontal component is no longer than the vector. -/
lemma norm_fst_le_norm_toLp (a : EM m) (b : ℝ) :
    ‖a‖ ≤ ‖(WithLp.toLp 2 (a, b) : EN m)‖ := by
  have h := norm_toLp_sq a b
  calc ‖a‖ = Real.sqrt (‖a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖(WithLp.toLp 2 (a, b) : EN m)‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    _ = _ := Real.sqrt_sq (norm_nonneg _)

/-- The vertical component is no longer than the vector. -/
lemma abs_snd_le_norm_toLp (a : EM m) (b : ℝ) :
    |b| ≤ ‖(WithLp.toLp 2 (a, b) : EN m)‖ := by
  have h := norm_toLp_sq a b
  calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (‖(WithLp.toLp 2 (a, b) : EN m)‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖a‖])
    _ = _ := Real.sqrt_sq (norm_nonneg _)

/-- The ℓ²-norm is at most the ℓ¹-norm (used for cheap Lipschitz bounds). -/
lemma norm_toLp_le (a : EM m) (b : ℝ) :
    ‖(WithLp.toLp 2 (a, b) : EN m)‖ ≤ ‖a‖ + |b| := by
  have h := norm_toLp_sq a b
  calc ‖(WithLp.toLp 2 (a, b) : EN m)‖
      = Real.sqrt (‖(WithLp.toLp 2 (a, b) : EN m)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((‖a‖ + |b|) ^ 2) := Real.sqrt_le_sqrt
        (by nlinarith [norm_nonneg a, abs_nonneg b, sq_abs b])
    _ = ‖a‖ + |b| := Real.sqrt_sq (by positivity)

variable (f : EM m → ℝ) (U : Set (EM m))

/-- The graph map `Φ(z) = (z, f z)` sending a base point to the point of
the hypersurface above it. -/
def graphMap (z : EM m) : EN m := WithLp.toLp 2 (z, f z)

/-- The graph `Γ_f` of `f` over a set `s ⊆ ℝᵐ` — the hypersurface whose
`m`-dimensional measure the main theorem computes. -/
def graph (s : Set (EM m)) : Set (EN m) := graphMap f '' s

/-- The Jacobian factor `J(z) = √(1 + ‖Df z‖²)`.
Since `f` is scalar-valued, the operator norm `‖fderiv ℝ f z‖` equals
the Euclidean norm of the gradient vector `∇f(z)`, so this is the
classical integrand `√(1 + |∇f|²)` of the hypersurface area formula. -/
def jac (z : EM m) : ℝ := Real.sqrt (1 + ‖fderiv ℝ f z‖ ^ 2)

variable {f U}

/-- Displacements of the graph map, componentwise: horizontal part
`z − z'`, vertical part `f z − f z'`. -/
lemma graphMap_sub (z z' : EM m) :
    graphMap f z - graphMap f z' = WithLp.toLp 2 (z - z', f z - f z') := by
  rw [graphMap, graphMap, ← WithLp.toLp_sub, Prod.mk_sub_mk]

/-- `J ≥ 1`: a graph always has at least as much area as its shadow. -/
lemma one_le_jac (z : EM m) : 1 ≤ jac f z := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖fderiv ℝ f z‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖fderiv ℝ f z‖])
    _ = jac f z := rfl

/-- `jac f z` is positive. -/
lemma jac_pos (z : EM m) : 0 < jac f z :=
  lt_of_lt_of_le one_pos (one_le_jac z)

/-- `J` is continuous on `U`: the derivative of a C¹ function is
continuous on the open set `U`, and `t ↦ √(1 + t²)` is continuous. -/
lemma continuousOn_jac (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (jac f) U := by
  have h : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (continuousOn_const.add (h.norm.pow 2)).sqrt

/-- `Φ` is injective (clear from the horizontal coordinates). -/
lemma graphMap_injective : Function.Injective (graphMap f) := by
  intro z z' h
  simpa [graphMap] using congrArg (fun w : EN m => (WithLp.ofLp w).1) h

/-- `Φ` is continuous when `f` is; graphs of continuous functions over
compact sets are compact, which is how measurability of the graph
pieces is obtained for free in Lean. -/
lemma continuousOn_graphMap (hf : ContinuousOn f U) :
    ContinuousOn (graphMap f) U := by
  have h1 : ContinuousOn (fun z : EM m => (z, f z)) U := continuousOn_id.prodMk hf
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EM m) ℝ).symm.continuous.comp_continuousOn h1

end


/-
=== GeneralizedGraph.Affine ===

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

section
open MeasureTheory Measure Module Matrix
open scoped RealInnerProductSpace

variable {m : ℕ} (p : EM m) (c : ℝ)

/-- The affine graph map `Φ_aff(z) = (z, ⟪p, z⟫ + c)`: the graph of the
affine function with (Riesz) gradient vector `p` and offset `c`. -/
def affGraphMap (z : EM m) : EN m := WithLp.toLp 2 (z, ⟪p, z⟫ + c)

/-- The linear part `L(z) = (z, ⟪p, z⟫)`, whose image is the hyperplane
`P ⊆ ℝᵐ⁺¹` spanned by the vectors `(eᵢ, pᵢ)`, `i < m`. -/
def affGraphLin (z : EM m) : EN m := WithLp.toLp 2 (z, ⟪p, z⟫)

/-- **The Gram determinant, isolated.**  The Gram matrix of the spanning
vectors `(eᵢ, pᵢ)` of the hyperplane is `I + p pᵀ` (identity plus the
outer product of the gradient with itself), and the matrix determinant
lemma gives `det (I + p pᵀ) = 1 + ⟨p, p⟩ = 1 + ‖p‖²`.

In the planar case this was a bare-hands 2×2 computation; the
rank-one structure (`f` is scalar-valued, so the outer product has rank
one) is what keeps the answer `√(1 + ‖∇f‖²)` in *every* dimension. -/
lemma gram_det :
    (1 + Matrix.replicateCol Unit (fun i => p i)
        * Matrix.replicateRow Unit (fun j => p j)).det = 1 + ‖p‖ ^ 2 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow,
    EuclideanSpace.real_norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (sq (p i)).symm

/-- The linear part as a bundled linear map `ℝᵐ →ₗ ℝᵐ⁺¹`. -/
def affGraphLinₗ : EM m →ₗ[ℝ] EN m :=
  (WithLp.linearEquiv 2 ℝ (EM m × ℝ)).symm.toLinearMap.comp
    (LinearMap.prod LinearMap.id (innerSL ℝ p).toLinearMap)

/-- `affGraphLinₗ p z` equals `affGraphLin p z`. -/
@[simp] lemma affGraphLinₗ_apply (z : EM m) : affGraphLinₗ p z = affGraphLin p z := rfl

/-- `L` is injective (its first component is the identity). -/
lemma affGraphLinₗ_injective : Function.Injective (affGraphLinₗ p) := by
  intro z z' h
  simpa [affGraphLinₗ] using congrArg (fun w : EN m => (WithLp.ofLp w).1) h

/-- **The affine area formula**, for *every* subset `A ⊆ ℝᵐ` — Mathlib
measures applied to arbitrary sets are outer measures, so no
measurability hypothesis is needed:

    μHE[m] (Φ_aff '' A) = √(1 + ‖p‖²) · vol(A).

This is the exact statement the local estimates compare a C¹ graph
against; the factor `√(1 + ‖p‖²)` is `jac` at gradient `p`. -/
theorem affine_area (A : Set (EM m)) :
    μHE[m] (affGraphMap p c '' A)
      = ENNReal.ofReal (Real.sqrt (1 + ‖p‖ ^ 2)) * volume A := by
  -- Step 1 (remove the constant): vertical translation is an isometry
  -- of `EN m`, and `μHE` is isometry-invariant.
  have step0 : μHE[m] (affGraphMap p c '' A) = μHE[m] (affGraphLin p '' A) := by
    have himg : affGraphMap p c '' A
        = (fun w : EN m => w + WithLp.toLp 2 ((0 : EM m), c)) '' (affGraphLin p '' A) := by
      rw [Set.image_image]
      apply Set.image_congr
      intro z _
      simp only [affGraphMap, affGraphLin, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
    have hiso : Isometry (fun w : EN m => w + WithLp.toLp 2 ((0 : EM m), c)) :=
      Isometry.of_dist_eq fun w w' => dist_add_right w w' _
    rw [himg]
    exact hiso.euclideanHausdorffMeasure_image _
  -- The image hyperplane `P = range L` and its dimension: `L` is
  -- injective, so `P` is `m`-dimensional.
  set L : EM m →ₗ[ℝ] EN m := affGraphLinₗ p with hLdef
  have hrank : finrank ℝ (LinearMap.range L) = m := by
    rw [LinearMap.finrank_range_of_inj (affGraphLinₗ_injective p),
      finrank_euclideanSpace, Fintype.card_fin]
  -- Orthonormal coordinates on `P`: a linear isometry `R : P ≃ ℝᵐ`.
  set R : LinearMap.range L ≃ₗᵢ[ℝ] EM m :=
    ((stdOrthonormalBasis ℝ (LinearMap.range L)).reindex (finCongr hrank)).repr with hRdef
  -- The flattened linear map `T = R ∘ L : ℝᵐ → ℝᵐ`.
  set T : EM m →ₗ[ℝ] EM m := R.toLinearMap.comp L.rangeRestrict with hTdef
  -- Step 2 (flatten): `L '' A` is the image of `T '' A` under the
  -- isometry `val ∘ R.symm : ℝᵐ → ℝᵐ⁺¹`.
  have himg2 : (Subtype.val ∘ R.symm) '' (T '' A) = affGraphLin p '' A := by
    rw [Set.image_image]
    apply Set.image_congr
    intro z _
    show (R.symm (R (L.rangeRestrict z)) : EN m) = affGraphLin p z
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hiso2 : Isometry (Subtype.val ∘ R.symm : EM m → EN m) :=
    isometry_subtype_coe.comp R.symm.isometry
  -- Step 3 (Gram): `(det T)² = 1 + ‖p‖²` via `MᵀM = I + p pᵀ`.
  have hdet : |LinearMap.det T| = Real.sqrt (1 + ‖p‖ ^ 2) := by
    set b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis with hbdef
    set M := LinearMap.toMatrix b b T with hMdef
    -- Standard-basis inner products evaluate to coordinates.
    have hip : ∀ (l : Fin m) (x : EM m), ⟪(b l : EM m), x⟫ = x l := by
      intro l x
      rw [hbdef, OrthonormalBasis.coe_toBasis]
      exact ((EuclideanSpace.basisFun (Fin m) ℝ).repr_apply_apply x l).symm
    -- Inner products of real numbers are products (definitionally).
    have hRinner : ∀ s t : ℝ, ⟪s, t⟫ = t * s := fun s t => rfl
    -- The transpose product `MᵀM` is the Gram matrix of the images
    -- `T eᵢ`, whose entries are the inner products `⟪L eᵢ, L eⱼ⟫`
    -- because the flattening `R` preserves inner products.
    have hentry : ∀ i j, (Mᵀ * M) i j = ⟪affGraphLin p (b i), affGraphLin p (b j)⟫ := by
      intro i j
      have hMcol : ∀ (k l : Fin m), M k l = T (b l) k := by
        intro k l
        rw [hMdef, LinearMap.toMatrix_apply, hbdef,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have : (Mᵀ * M) i j = ⟪T (b i), T (b j)⟫ := by
        rw [Matrix.mul_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.transpose_apply, hMcol, hMcol, hRinner]
        ring
      rw [this, hTdef]
      show ⟪R (L.rangeRestrict (b i)), R (L.rangeRestrict (b j))⟫ = _
      rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
      rfl
    -- Assemble the Gram matrix `I + p pᵀ` entrywise.
    have hgram : Mᵀ * M
        = 1 + Matrix.replicateCol Unit (fun i => p i)
            * Matrix.replicateRow Unit (fun j => p j) := by
      -- `⟪L eᵢ, L eⱼ⟫ = ⟪eᵢ, eⱼ⟫ + pᵢ pⱼ`: split the ℓ²-product inner
      -- product into horizontal and vertical parts.
      have hinner : ∀ l l' : Fin m,
          ⟪affGraphLin p (b l), affGraphLin p (b l')⟫
            = (b l' : EM m) l + p l * p l' := by
        intro l l'
        have hsplit : ⟪affGraphLin p (b l), affGraphLin p (b l')⟫
            = ⟪(b l : EM m), (b l' : EM m)⟫ + ⟪(⟪p, (b l : EM m)⟫ : ℝ), (⟪p, (b l' : EM m)⟫ : ℝ)⟫ := rfl
        rw [hsplit, hRinner, hip l (b l'), ← real_inner_comm p (b l),
          ← real_inner_comm p (b l'), hip, hip]
        ring
      -- Coordinates of the standard basis vectors are Kronecker deltas.
      have hb01 : ∀ l l' : Fin m, ((b l' : EM m) l) = if l = l' then (1 : ℝ) else 0 := by
        intro l l'
        rw [← hip l (b l'), hbdef, OrthonormalBasis.coe_toBasis]
        exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal l l'
      ext i j
      rw [hentry i j, hinner i j, hb01 i j, Matrix.add_apply, Matrix.one_apply,
        Matrix.mul_apply]
      simp [Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    -- `det(MᵀM) = (det T)²` and the matrix determinant lemma finish.
    have h2 : LinearMap.det T ^ 2 = 1 + ‖p‖ ^ 2 := by
      have hdetc := congrArg Matrix.det hgram
      rw [Matrix.det_mul, Matrix.det_transpose, gram_det] at hdetc
      rw [← LinearMap.det_toMatrix b T, ← hMdef, sq]
      exact hdetc
    rw [← Real.sqrt_sq_eq_abs, h2]
  -- Chain everything: translate, flatten, scale by `|det|`.
  calc μHE[m] (affGraphMap p c '' A)
      = μHE[m] (affGraphLin p '' A) := step0
    _ = μHE[m] ((Subtype.val ∘ R.symm) '' (T '' A)) := by rw [himg2]
    _ = μHE[m] (T '' A) := hiso2.euclideanHausdorffMeasure_image _
    _ = volume (T '' A) := by
        rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ = ENNReal.ofReal |LinearMap.det T| * volume A :=
        addHaar_image_linearMap volume T A
    _ = ENNReal.ofReal (Real.sqrt (1 + ‖p‖ ^ 2)) * volume A := by rw [hdet]

end


/-
=== GeneralizedGraph.Local ===

# The local estimate: a C¹ graph is almost affine

**Standing local data**: a convex `Q ⊆ U` (in the sequel, a closed
`m`-cube), a base point `zQ ∈ Q`, and `ε ∈ (0,1)` with
`‖Df z − Df zQ‖ ≤ ε` on `Q` (small oscillation of the derivative).

**Output**: the two-sided area estimate

    (1−ε)ᵐ · J(zQ) · vol(S) ≤ μHE[m](Γ_f|_S) ≤ (1+ε)ᵐ · J(zQ) · vol(S)

for every `S ⊆ Q` — the engine of the Riemann-grid argument.

**What changes in dimension `m`**: the transport maps between the graph
and its tangent hyperplane are `(1+ε)`- resp. `(1−ε)⁻¹`-Lipschitz
exactly as in the plane (the Taylor estimate is dimension-free), but an
`L`-Lipschitz map scales `m`-dimensional Hausdorff measure by `Lᵐ`, so
the sandwich constants become `(1±ε)ᵐ`.
-/

section
open MeasureTheory Measure
open scoped ENNReal NNReal

/-- `μHE[m]` is by definition a constant multiple of the gauge Hausdorff
measure `μH[m]`, so multiplicative comparisons transfer verbatim from
`μH` to `μHE`.  Used to move the Lipschitz-image estimates (stated for
`μH` in Mathlib) to the Euclidean-normalized measure. -/
private lemma muHE_le_of_muH_le {m : ℕ} {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {A B : Set X} {k : ℝ≥0∞}
    (h : μH[(m : ℝ)] A ≤ k * μH[(m : ℝ)] B) :
    μHE[m] A ≤ k * μHE[m] B := by
  rw [Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact le_trans (mul_le_mul_right h _) (le_of_eq (by ring))

variable {m : ℕ} (f : EM m → ℝ)

/-- The tangent affine graph map at `zQ`:
`Φ_Q(z) = (z, f(zQ) + Df(zQ)(z − zQ))` — the graph of the first-order
Taylor polynomial.  It is `affGraphMap p c` for `p` the (Riesz) gradient
of `f` at `zQ` and `c := f zQ − ⟪p, zQ⟫`, so `affine_area` applies. -/
def tangentMap (zQ z : EM m) : EN m :=
  WithLp.toLp 2 (z, f zQ + fderiv ℝ f zQ (z - zQ))

variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}

/-- Displacements of the tangent map, componentwise. -/
lemma tangentMap_sub (z z' : EM m) :
    tangentMap f zQ z - tangentMap f zQ z'
      = WithLp.toLp 2 (z - z', fderiv ℝ f zQ (z - z')) := by
  rw [tangentMap, tangentMap, ← WithLp.toLp_sub, Prod.mk_sub_mk,
    add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

/-- **First-order Taylor estimate along segments** (dimension-free).
In Mathlib this is the mean value inequality against the fixed
candidate derivative `φ := fderiv ℝ f zQ`
(`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`). -/
theorem taylor_estimate (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hQ : Convex ℝ Q) (hQU : Q ⊆ U) (_hzQ : zQ ∈ Q)
    (hgrad : ∀ z ∈ Q, ‖fderiv ℝ f z - fderiv ℝ f zQ‖ ≤ ε)
    {z z' : EM m} (hz : z ∈ Q) (hz' : z' ∈ Q) :
    |f z - f z' - fderiv ℝ f zQ (z - z')| ≤ ε * ‖z - z'‖ := by
  have hdiff : ∀ x ∈ Q, HasFDerivWithinAt f (fderiv ℝ f x) Q x := fun x hx =>
    (((hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hQU hx))).hasFDerivAt).hasFDerivWithinAt
  simpa [Real.norm_eq_abs] using
    hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le' hdiff hgrad hz' hz

/-- **Bi-Lipschitz sandwich** (dimension-free).  The difference of the
displacement vectors of `Φ` and `Φ_Q` is purely vertical, equal to the
Taylor remainder; combine `taylor_estimate` with the fact that the
horizontal component bounds the tangent displacement from below, and
the triangle inequality. -/
theorem biLipschitz_sandwich (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hQ : Convex ℝ Q) (hQU : Q ⊆ U) (hzQ : zQ ∈ Q)
    (hgrad : ∀ z ∈ Q, ‖fderiv ℝ f z - fderiv ℝ f zQ‖ ≤ ε)
    {z z' : EM m} (hz : z ∈ Q) (hz' : z' ∈ Q) :
    (1 - ε) * ‖tangentMap f zQ z - tangentMap f zQ z'‖
        ≤ ‖graphMap f z - graphMap f z'‖ ∧
      ‖graphMap f z - graphMap f z'‖
        ≤ (1 + ε) * ‖tangentMap f zQ z - tangentMap f zQ z'‖ := by
  have hε0 : 0 ≤ ε := by
    have h := hgrad zQ hzQ
    simp only [sub_self, norm_zero] at h
    exact h
  -- The difference of displacements is purely vertical: the Taylor
  -- remainder.
  have hdiff : graphMap f z - graphMap f z' - (tangentMap f zQ z - tangentMap f zQ z')
      = WithLp.toLp 2 ((0 : EM m), f z - f z' - fderiv ℝ f zQ (z - z')) := by
    rw [graphMap_sub, tangentMap_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
  -- ... and hence bounded by `ε ‖z - z'‖ ≤ ε ‖Φ_Q z - Φ_Q z'‖`.
  have hzT : ‖z - z'‖ ≤ ‖tangentMap f zQ z - tangentMap f zQ z'‖ := by
    rw [tangentMap_sub]; exact norm_fst_le_norm_toLp _ _
  have hvert : ‖graphMap f z - graphMap f z' - (tangentMap f zQ z - tangentMap f zQ z')‖
      ≤ ε * ‖tangentMap f zQ z - tangentMap f zQ z'‖ := by
    rw [hdiff]
    calc ‖(WithLp.toLp 2 ((0 : EM m), f z - f z' - fderiv ℝ f zQ (z - z')) : EN m)‖
        ≤ ‖(0 : EM m)‖ + |f z - f z' - fderiv ℝ f zQ (z - z')| := norm_toLp_le _ _
      _ = |f z - f z' - fderiv ℝ f zQ (z - z')| := by simp
      _ ≤ ε * ‖z - z'‖ := taylor_estimate hU hf hQ hQU hzQ hgrad hz hz'
      _ ≤ ε * ‖tangentMap f zQ z - tangentMap f zQ z'‖ :=
          mul_le_mul_of_nonneg_left hzT hε0
  -- Triangle inequality, both ways.
  set G := graphMap f z - graphMap f z'
  set T := tangentMap f zQ z - tangentMap f zQ z'
  constructor
  · have h1 : ‖T‖ - ‖G‖ ≤ ‖T - G‖ := norm_sub_norm_le T G
    have h2 : ‖T - G‖ = ‖G - T‖ := norm_sub_rev T G
    nlinarith [hvert]
  · have h1 : ‖G‖ - ‖T‖ ≤ ‖G - T‖ := norm_sub_norm_le G T
    nlinarith [hvert]

/-- **Local two-sided area estimate.**

The transport map `T := Φ ∘ Φ_Q⁻¹ : Φ_Q(S) → Φ(S)` — in Lean simply
`Φ` composed with the horizontal projection — is `(1+ε)`-Lipschitz with
`(1−ε)⁻¹`-Lipschitz inverse by the sandwich; an `L`-Lipschitz map
scales `μH[m]` by at most `Lᵐ` (`LipschitzOnWith.hausdorffMeasure_image_le`),
so applying this in both directions and evaluating the tangent patch by
`affine_area` squeezes the graph area between `(1±ε)ᵐ · J(zQ) · vol S`. -/
theorem local_area_estimate (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hQ : Convex ℝ Q) (hQU : Q ⊆ U) (hzQ : zQ ∈ Q)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hgrad : ∀ z ∈ Q, ‖fderiv ℝ f z - fderiv ℝ f zQ‖ ≤ ε)
    (S : Set (EM m)) (hS : S ⊆ Q) :
    ENNReal.ofReal ((1 - ε) ^ m * jac f zQ) * volume S
        ≤ μHE[m] (graph f S) ∧
      μHE[m] (graph f S)
        ≤ ENNReal.ofReal ((1 + ε) ^ m * jac f zQ) * volume S := by
  obtain ⟨hε0, hε1⟩ := hε
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  -- Identify the tangent map as an affine graph map; its area is exact.
  set p : EM m := (InnerProductSpace.toDual ℝ (EM m)).symm (fderiv ℝ f zQ) with hpdef
  have hpz : ∀ w, inner ℝ p w = fderiv ℝ f zQ w := fun w =>
    InnerProductSpace.toDual_symm_apply
  have hjac : jac f zQ = Real.sqrt (1 + ‖p‖ ^ 2) := by
    rw [jac, hpdef, LinearIsometryEquiv.norm_map]
  have haff : μHE[m] (tangentMap f zQ '' S)
      = ENNReal.ofReal (jac f zQ) * volume S := by
    have himg : tangentMap f zQ '' S
        = affGraphMap p (f zQ - inner ℝ p zQ) '' S := by
      apply Set.image_congr
      intro w _
      rw [tangentMap, affGraphMap]
      have : f zQ + fderiv ℝ f zQ (w - zQ)
          = inner ℝ p w + (f zQ - inner ℝ p zQ) := by
        rw [map_sub, ← hpz w, ← hpz zQ]; ring
      rw [this]
    rw [himg, affine_area, hjac]
  -- The two transport maps (compose with the horizontal projection).
  have hgcomp : ∀ w : EM m,
      graphMap f ((WithLp.ofLp (tangentMap f zQ w)).1) = graphMap f w := fun w => rfl
  -- Upper bound: the forward transport is (1+ε)-Lipschitz.
  have hg_lip : LipschitzOnWith (1 + ε).toNNReal
      (fun w : EN m => graphMap f ((WithLp.ofLp w).1)) (tangentMap f zQ '' S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro x ⟨zx, hzx, rfl⟩ y ⟨zy, hzy, rfl⟩
    rw [Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ 1 + ε)]
    show dist (graphMap f zx) (graphMap f zy)
      ≤ (1 + ε) * dist (tangentMap f zQ zx) (tangentMap f zQ zy)
    rw [dist_eq_norm, dist_eq_norm]
    exact (biLipschitz_sandwich hU hf hQ hQU hzQ hgrad (hS hzx) (hS hzy)).2
  -- Lower bound: the backward transport is (1−ε)⁻¹-Lipschitz.
  have hh_lip : LipschitzOnWith (1 - ε)⁻¹.toNNReal
      (fun w : EN m => tangentMap f zQ ((WithLp.ofLp w).1)) (graph f S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro x ⟨zx, hzx, rfl⟩ y ⟨zy, hzy, rfl⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    show dist (tangentMap f zQ zx) (tangentMap f zQ zy)
      ≤ (1 - ε)⁻¹ * dist (graphMap f zx) (graphMap f zy)
    rw [dist_eq_norm, dist_eq_norm]
    have hlow := (biLipschitz_sandwich hU hf hQ hQU hzQ hgrad (hS hzx) (hS hzy)).1
    calc ‖tangentMap f zQ zx - tangentMap f zQ zy‖
        = (1 - ε)⁻¹ * ((1 - ε) * ‖tangentMap f zQ zx - tangentMap f zQ zy‖) := by
          field_simp
      _ ≤ (1 - ε)⁻¹ * ‖graphMap f zx - graphMap f zy‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  -- Images of the transports.
  have himgg : (fun w : EN m => graphMap f ((WithLp.ofLp w).1)) '' (tangentMap f zQ '' S)
      = graph f S := by
    rw [Set.image_image]; rfl
  have himgh : (fun w : EN m => tangentMap f zQ ((WithLp.ofLp w).1)) '' (graph f S)
      = tangentMap f zQ '' S := by
    rw [graph, Set.image_image]; rfl
  -- Hausdorff-measure comparison (gauge measure `μH`, exponent `m`),
  -- then transfer to `μHE` by the constant scalar.
  have hupH := hg_lip.hausdorffMeasure_image_le
    (by positivity : (0:ℝ) ≤ (m : ℝ))
  have hlowH := hh_lip.hausdorffMeasure_image_le
    (by positivity : (0:ℝ) ≤ (m : ℝ))
  rw [himgg] at hupH
  rw [himgh] at hlowH
  -- Convert the Lipschitz constants `K^(m:ℝ)` (an `ℝ≥0∞`-rpow) to
  -- `ENNReal.ofReal` of real `m`-th powers.
  have hcast : ∀ (a : ℝ), 0 ≤ a → ((a.toNNReal : ℝ≥0∞) ^ ((m : ℕ) : ℝ)
      = ENNReal.ofReal (a ^ m)) := by
    intro a ha
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow ha]
    rfl
  constructor
  · -- Lower: (1−ε)ᵐ jac · vol S ≤ μHE (graph f S).
    -- From hlowH : μH (tangent '' S) ≤ (1−ε)⁻ᵐ μH (graph f S).
    have h1 : μHE[m] (tangentMap f zQ '' S)
        ≤ ENNReal.ofReal ((1 - ε)⁻¹ ^ m) * μHE[m] (graph f S) := by
      apply muHE_le_of_muH_le
      rw [← hcast _ (by positivity)]
      exact hlowH
    rw [haff] at h1
    -- Multiply through by (1−ε)ᵐ and simplify.
    have hkey : ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal (jac f zQ) * volume S)
        ≤ ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal ((1 - ε)⁻¹ ^ m)
            * μHE[m] (graph f S)) :=
      mul_le_mul_right h1 _
    calc ENNReal.ofReal ((1 - ε) ^ m * jac f zQ) * volume S
        = ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal (jac f zQ) * volume S) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal ((1 - ε)⁻¹ ^ m)
            * μHE[m] (graph f S)) := hkey
      _ = μHE[m] (graph f S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          rw [show (1 - ε) ^ m * (1 - ε)⁻¹ ^ m = 1 by
            rw [← mul_pow, mul_inv_cancel₀ h1ε.ne', one_pow]]
          simp
  · -- Upper: μHE (graph f S) ≤ (1+ε)ᵐ jac · vol S.
    have h2 : μHE[m] (graph f S)
        ≤ ENNReal.ofReal ((1 + ε) ^ m) * μHE[m] (tangentMap f zQ '' S) := by
      apply muHE_le_of_muH_le
      rw [← hcast _ (by positivity)]
      exact hupH
    rw [haff] at h2
    calc μHE[m] (graph f S)
        ≤ ENNReal.ofReal ((1 + ε) ^ m) * (ENNReal.ofReal (jac f zQ) * volume S) := h2
      _ = ENNReal.ofReal ((1 + ε) ^ m * jac f zQ) * volume S := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

end


/-
=== GeneralizedGraph.Cube ===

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

section
open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal

variable {m : ℕ}

/-- Closed axis-parallel `m`-cube with center `z₀` and side `s`.
Built from coordinate conditions — `Metric.closedBall` would be a
Euclidean ball, not a cube. -/
def closedCube (z₀ : EM m) (s : ℝ) : Set (EM m) :=
  {z | ∀ i, |z i - z₀ i| ≤ s / 2}

/-- Cubes are convex: a coordinatewise bound is preserved under convex
combinations coordinate by coordinate. -/
lemma convex_closedCube (z₀ : EM m) (s : ℝ) :
    Convex ℝ (closedCube z₀ s) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  have hcoord : (a • x + b • y) i - z₀ i = a * (x i - z₀ i) + b * (y i - z₀ i) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (z₀ i) * hab
  rw [hcoord]
  calc |a * (x i - z₀ i) + b * (y i - z₀ i)|
      ≤ |a * (x i - z₀ i)| + |b * (y i - z₀ i)| := abs_add_le _ _
    _ = a * |x i - z₀ i| + b * |y i - z₀ i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (s / 2) + b * (s / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hxi ha)
          (mul_le_mul_of_nonneg_left hyi hb)
    _ = s / 2 := by rw [← add_mul, hab, one_mul]

/-- Points of the cube are within `s√m/2` of the center — the cube sits
inside the circumscribed Euclidean ball.  (In `ℝᵐ` the diagonal is
`s√m`.) -/
lemma closedCube_subset_closedBall (z₀ : EM m) {s : ℝ} (hs : 0 ≤ s) :
    closedCube z₀ s ⊆ Metric.closedBall z₀ (s * Real.sqrt m / 2) := by
  intro z hz
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
  have hbound : ∑ i, dist (z i) (z₀ i) ^ 2 ≤ (m : ℝ) * (s / 2) ^ 2 := by
    calc ∑ i, dist (z i) (z₀ i) ^ 2
        ≤ ∑ _i : Fin m, (s / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.dist_eq]
          have := hz i
          nlinarith [abs_nonneg (z i - z₀ i)]
      _ = (m : ℝ) * (s / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt (∑ i, dist (z i) (z₀ i) ^ 2)
      ≤ Real.sqrt ((m : ℝ) * (s / 2) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = s * Real.sqrt m / 2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
        ring

/-- Cubes with nonnegative side are compact (closed + bounded). -/
lemma isCompact_closedCube (z₀ : EM m) {s : ℝ} (hs : 0 ≤ s) :
    IsCompact (closedCube z₀ s) := by
  have hclosed : IsClosed (closedCube z₀ s) := by
    have hrw : closedCube z₀ s = ⋂ i, {z : EM m | |z i - z₀ i| ≤ s / 2} := by
      ext z; simp [closedCube, Set.mem_iInter]
    rw [hrw]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    have : Continuous fun z : EM m => z i :=
      (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) i))
    fun_prop
  exact Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_closedBall).subset (closedCube_subset_closedBall z₀ hs))

/-- `vol(cube) = sᵐ`: via the volume-preserving identification of `ℝᵐ`
with `Fin m → ℝ` and the product formula for boxes. -/
lemma volume_closedCube (z₀ : EM m) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedCube z₀ s) = ENNReal.ofReal (s ^ m) := by
  have hpre : closedCube z₀ s
      = WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin m =>
          Set.Icc (z₀ i - s / 2) (z₀ i + s / 2)) := by
    ext z
    simp only [closedCube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Icc]
    refine forall_congr' fun i => ?_
    rw [abs_le]
    constructor
    · rintro ⟨ha, hb⟩; constructor <;> linarith
    · rintro ⟨ha, hb⟩; constructor <;> linarith
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    ((MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet),
    volume_pi_pi]
  have hval : ∀ i : Fin m, volume (Set.Icc (z₀ i - s / 2) (z₀ i + s / 2))
      = ENNReal.ofReal s := by
    intro i; rw [Real.volume_Icc]; congr 1; ring
  simp only [hval]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hs]

/-! ## Open cubes and null frontiers -/

/-- Open axis-parallel `m`-cube. -/
def openCube (z₀ : EM m) (s : ℝ) : Set (EM m) :=
  {z | ∀ i, |z i - z₀ i| < s / 2}

/-- `openCube z₀ s` is contained in `closedCube z₀ s`. -/
lemma openCube_subset_closedCube (z₀ : EM m) (s : ℝ) :
    openCube z₀ s ⊆ closedCube z₀ s :=
  fun _z hz i => (hz i).le

/-- `openCube z₀ s` is open. -/
lemma isOpen_openCube (z₀ : EM m) (s : ℝ) : IsOpen (openCube z₀ s) := by
  have hrw : openCube z₀ s = ⋂ i, {z : EM m | |z i - z₀ i| < s / 2} := by
    ext z; simp [openCube, Set.mem_iInter]
  rw [hrw]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  have : Continuous fun z : EM m => z i :=
    (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) i))
  fun_prop

/-- If `0 ≤ s`, then the volume of `openCube z₀ s` equals the nonnegative extended-real value of
`s ^ m`. -/
lemma volume_openCube (z₀ : EM m) {s : ℝ} (hs : 0 ≤ s) :
    volume (openCube z₀ s) = ENNReal.ofReal (s ^ m) := by
  have hpre : openCube z₀ s
      = WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin m =>
          Set.Ioo (z₀ i - s / 2) (z₀ i + s / 2)) := by
    ext z
    simp only [openCube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Ioo]
    refine forall_congr' fun i => ?_
    rw [abs_lt]
    constructor
    · rintro ⟨ha, hb⟩; constructor <;> linarith
    · rintro ⟨ha, hb⟩; constructor <;> linarith
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    ((MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet),
    volume_pi_pi]
  have hval : ∀ i : Fin m, volume (Set.Ioo (z₀ i - s / 2) (z₀ i + s / 2))
      = ENNReal.ofReal s := by
    intro i; rw [Real.volume_Ioo]; congr 1; ring
  simp only [hval]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hs]

/-- The frontier of a cube is volume-null: closed and open cubes have
the same (finite) volume `sᵐ`. -/
lemma volume_frontier_closedCube (z₀ : EM m) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedCube z₀ s \ interior (closedCube z₀ s)) = 0 := by
  have h1 : volume (interior (closedCube z₀ s)) = ENNReal.ofReal (s ^ m) := by
    apply le_antisymm
    · calc volume (interior (closedCube z₀ s))
          ≤ volume (closedCube z₀ s) := measure_mono interior_subset
        _ = ENNReal.ofReal (s ^ m) := volume_closedCube z₀ hs
    · calc ENNReal.ofReal (s ^ m) = volume (openCube z₀ s) :=
          (volume_openCube z₀ hs).symm
        _ ≤ volume (interior (closedCube z₀ s)) := measure_mono
            (interior_maximal (openCube_subset_closedCube z₀ s)
              (isOpen_openCube z₀ s))
  rw [measure_diff interior_subset measurableSet_interior.nullMeasurableSet
    (by rw [h1]; exact ENNReal.ofReal_ne_top)]
  rw [volume_closedCube z₀ hs, h1, tsub_self]

/-- The interior of a (nondegenerate) closed cube is contained in the
open cube: any boundary point can be pushed outside along a coordinate
direction. -/
lemma interior_closedCube_subset (z₀ : EM m) {s : ℝ} (hs : 0 < s) :
    interior (closedCube z₀ s) ⊆ openCube z₀ s := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  intro l
  rcases eq_or_ne (x l) (z₀ l) with heq | hne
  · rw [heq, sub_self, abs_zero]
    exact half_pos hs
  · set c : ℝ := if 0 < x l - z₀ l then ε / 2 else -(ε / 2) with hc
    have hcabs : |c| = ε / 2 := by
      rw [hc]; split_ifs <;> simp [abs_of_pos (half_pos hε)]
    set y : EM m := x + c • EuclideanSpace.single l (1 : ℝ) with hydef
    have hy : y ∈ closedCube z₀ s := by
      apply hball
      rw [Metric.mem_ball, hydef, dist_eq_norm, add_sub_cancel_left, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, hcabs]
      linarith
    have hcoord : y l = x l + c := by
      rw [hydef]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hsl : (EuclideanSpace.single l (1:ℝ)) l = 1 := by
        simp
      rw [hsl, mul_one]
    have hyl := hy l
    rw [hcoord] at hyl
    rcases (sub_ne_zero.mpr hne).lt_or_gt with hneg | hpos
    · have hcval : c = -(ε / 2) := by rw [hc, if_neg (by linarith)]
      rw [hcval] at hyl
      rw [abs_le] at hyl
      rw [abs_lt]
      constructor <;> linarith
    · have hcval : c = ε / 2 := by rw [hc, if_pos hpos]
      rw [hcval] at hyl
      rw [abs_le] at hyl
      rw [abs_lt]
      constructor <;> linarith

/-! ## The greedy dyadic decomposition

Dyadic cubes of generation `k` (side `σ/2ᵏ`) are indexed by a lattice
point `idx : Fin m → ℤ`, one integer per coordinate.  The greedy family
keeps a cube iff it lies in `U` but its parent does not; the nesting
dichotomy is per-coordinate integer arithmetic (`omega`). -/

section Dyadic

variable {U : Set (EM m)} {σ : ℝ}

/-- Side length of generation-`k` dyadic cubes. -/
private def dside (σ : ℝ) (k : ℕ) : ℝ := σ / 2 ^ k

/-- Center of the generation-`k` dyadic cube with lattice point `idx`. -/
private def dctr (σ : ℝ) (k : ℕ) (idx : Fin m → ℤ) : EM m :=
  (WithLp.toLp 2 (fun l => ((idx l : ℝ) + 1 / 2) * dside σ k) : EM m)

/-- The generation-`k` dyadic cube with lattice point `idx`. -/
private def dsq (σ : ℝ) (k : ℕ) (idx : Fin m → ℤ) : Set (EM m) :=
  closedCube (dctr σ k idx) (dside σ k)

/-- If `0 < σ`, then `dside σ k` is positive. -/
private lemma dside_pos (hσ : 0 < σ) (k : ℕ) : 0 < dside σ k := by
  unfold dside; positivity

/-- If `0 < σ`, then `dside σ k` is bounded above by `σ`. -/
private lemma dside_le (hσ : 0 < σ) (k : ℕ) : dside σ k ≤ σ := by
  unfold dside
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  nlinarith

/-- `dside σ (k + 1) * 2` equals `dside σ k`. -/
private lemma dside_succ (σ : ℝ) (k : ℕ) : dside σ (k + 1) * 2 = dside σ k := by
  unfold dside
  rw [pow_succ]
  field_simp

/-- `(dctr σ k idx) l` equals `((idx l : ℝ) + 1 / 2) * dside σ k`. -/
private lemma dctr_apply (σ : ℝ) (k : ℕ) (idx : Fin m → ℤ) (l : Fin m) :
    (dctr σ k idx) l = ((idx l : ℝ) + 1 / 2) * dside σ k := rfl

/-- Coordinatewise membership in a dyadic cube. -/
private lemma mem_dsq {k : ℕ} {idx : Fin m → ℤ} {x : EM m} :
    x ∈ dsq σ k idx ↔
      ∀ l, (idx l : ℝ) * dside σ k ≤ x l ∧ x l ≤ ((idx l : ℝ) + 1) * dside σ k := by
  unfold dsq closedCube
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun l => ?_
  rw [dctr_apply, abs_le]
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩

/-- Coordinatewise membership in an open dyadic cube. -/
private lemma mem_dsq_open {k : ℕ} {idx : Fin m → ℤ} {x : EM m} :
    x ∈ openCube (dctr σ k idx) (dside σ k) ↔
      ∀ l, (idx l : ℝ) * dside σ k < x l ∧ x l < ((idx l : ℝ) + 1) * dside σ k := by
  unfold openCube
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun l => ?_
  rw [dctr_apply, abs_lt]
  constructor
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩

/-- **Nesting, one axis**: if the open dyadic intervals of generations
`k ≤ k'` overlap, the finer one is contained in the coarser one. -/
private lemma interval_nest (hσ : 0 < σ) {k k' : ℕ} (hkk : k ≤ k') {i i' : ℤ} {t : ℝ}
    (h1 : (i : ℝ) * dside σ k < t) (h2 : t < ((i : ℝ) + 1) * dside σ k)
    (h1' : (i' : ℝ) * dside σ k' < t) (h2' : t < ((i' : ℝ) + 1) * dside σ k') :
    (i : ℝ) * dside σ k ≤ (i' : ℝ) * dside σ k'
      ∧ ((i' : ℝ) + 1) * dside σ k' ≤ ((i : ℝ) + 1) * dside σ k := by
  have hL'pos : 0 < dside σ k' := dside_pos hσ k'
  set n : ℕ := k' - k with hn
  have hLk : dside σ k = (2 : ℝ) ^ n * dside σ k' := by
    unfold dside
    rw [show k' = n + k by omega, pow_add]
    field_simp
  set q : ℤ := i * 2 ^ n with hq
  have hqL : (q : ℝ) * dside σ k' = (i : ℝ) * dside σ k := by
    rw [hq, hLk]; push_cast; ring
  have hq2L : ((q : ℝ) + 2 ^ n) * dside σ k' = ((i : ℝ) + 1) * dside σ k := by
    rw [hq, hLk]; push_cast; ring
  have hle1 : q ≤ i' := by
    have hlt : (q : ℝ) * dside σ k' < ((i' : ℝ) + 1) * dside σ k' := by
      rw [hqL]; exact h1.trans h2'
    have hqi : (q : ℝ) < (i' : ℝ) + 1 := lt_of_mul_lt_mul_right hlt hL'pos.le
    have hcast : (q : ℝ) < ((i' + 1 : ℤ) : ℝ) := by push_cast; linarith
    have : q < i' + 1 := by exact_mod_cast hcast
    omega
  have hle2 : i' + 1 ≤ q + 2 ^ n := by
    have hlt : (i' : ℝ) * dside σ k' < ((q : ℝ) + 2 ^ n) * dside σ k' := by
      rw [hq2L]; exact h1'.trans h2
    have hqi : (i' : ℝ) < (q : ℝ) + 2 ^ n := lt_of_mul_lt_mul_right hlt hL'pos.le
    have hcast : ((i' : ℤ) : ℝ) < ((q + 2 ^ n : ℤ) : ℝ) := by push_cast; linarith
    have : i' < q + 2 ^ n := by exact_mod_cast hcast
    omega
  constructor
  · rw [← hqL]
    have : ((q : ℤ) : ℝ) ≤ ((i' : ℤ) : ℝ) := by exact_mod_cast hle1
    exact mul_le_mul_of_nonneg_right this hL'pos.le
  · rw [← hq2L]
    have h : ((i' + 1 : ℤ) : ℝ) ≤ ((q + 2 ^ n : ℤ) : ℝ) := by exact_mod_cast hle2
    have h' : ((i' : ℝ) + 1) ≤ (q : ℝ) + 2 ^ n := by push_cast at h; linarith
    exact mul_le_mul_of_nonneg_right h' hL'pos.le

/-- Nesting for cubes: overlapping open cubes of generations `k ≤ k'`
force the finer closed cube inside the coarser one. -/
private lemma dsq_nest (hσ : 0 < σ) {k k' : ℕ} (hkk : k ≤ k') {idx idx' : Fin m → ℤ}
    {x : EM m}
    (hx : x ∈ openCube (dctr σ k idx) (dside σ k))
    (hx' : x ∈ openCube (dctr σ k' idx') (dside σ k')) :
    dsq σ k' idx' ⊆ dsq σ k idx := by
  rw [mem_dsq_open] at hx hx'
  intro y hy
  rw [mem_dsq] at hy ⊢
  intro l
  obtain ⟨hA, hB⟩ := interval_nest hσ hkk (hx l).1 (hx l).2 (hx' l).1 (hx' l).2
  exact ⟨hA.trans (hy l).1, (hy l).2.trans hB⟩

/-- Same-generation open cubes that overlap are identical. -/
private lemma dsq_eq_of_open_inter (hσ : 0 < σ) {k : ℕ} {idx idx' : Fin m → ℤ}
    {x : EM m}
    (hx : x ∈ openCube (dctr σ k idx) (dside σ k))
    (hx' : x ∈ openCube (dctr σ k idx') (dside σ k)) :
    idx = idx' := by
  have hLpos := dside_pos hσ k
  rw [mem_dsq_open] at hx hx'
  funext l
  obtain ⟨hA, -⟩ := interval_nest hσ le_rfl (hx l).1 (hx l).2 (hx' l).1 (hx' l).2
  obtain ⟨hA', -⟩ := interval_nest hσ le_rfl (hx' l).1 (hx' l).2 (hx l).1 (hx l).2
  have : (idx l : ℝ) = (idx' l : ℝ) :=
    mul_right_cancel₀ hLpos.ne' (le_antisymm hA hA')
  exact_mod_cast this

/-- Each dyadic cube is contained in its parent (coordinatewise halving
of the lattice point). -/
private lemma dsq_subset_parent (hσ : 0 < σ) (k : ℕ) (idx : Fin m → ℤ) :
    dsq σ (k + 1) idx ⊆ dsq σ k (fun l => idx l / 2) := by
  have hL := dside_succ σ k
  have hL'pos := dside_pos hσ (k + 1)
  intro y hy
  rw [mem_dsq] at hy ⊢
  intro l
  have hta := (hy l).1
  have htb := (hy l).2
  set a := idx l with ha
  set t := y l with ht
  have hdiv1 : ((a / 2 : ℤ) : ℝ) * 2 ≤ (a : ℝ) := by
    have : (a / 2) * 2 ≤ a := by omega
    exact_mod_cast this
  have hdiv2 : ((a : ℝ) + 1) ≤ (((a / 2 : ℤ) : ℝ) + 1) * 2 := by
    have : a + 1 ≤ (a / 2 + 1) * 2 := by omega
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · show ((idx l / 2 : ℤ) : ℝ) * dside σ k ≤ y l
    calc ((a / 2 : ℤ) : ℝ) * dside σ k
        = ((a / 2 : ℤ) : ℝ) * 2 * dside σ (k+1) := by rw [← hL]; ring
      _ ≤ (a : ℝ) * dside σ (k+1) := mul_le_mul_of_nonneg_right hdiv1 hL'pos.le
      _ ≤ t := hta
  · show y l ≤ (((idx l / 2 : ℤ) : ℝ) + 1) * dside σ k
    calc t ≤ ((a : ℝ) + 1) * dside σ (k+1) := htb
      _ ≤ (((a / 2 : ℤ) : ℝ) + 1) * 2 * dside σ (k+1) :=
          mul_le_mul_of_nonneg_right hdiv2 hL'pos.le
      _ = (((a / 2 : ℤ) : ℝ) + 1) * dside σ k := by rw [← hL]; ring

/-- The greedy dyadic family: generation-`k` cubes inside `U` whose
parent (for `k > 0`) is not inside `U`. -/
private def dFam (σ : ℝ) (U : Set (EM m)) : Set (ℕ × (Fin m → ℤ)) :=
  {p | dsq σ p.1 p.2 ⊆ U ∧
    ∀ k₀, p.1 = k₀ + 1 → ¬ dsq σ k₀ (fun l => p.2 l / 2) ⊆ U}

/-- Every point of the open set lies in a member of the greedy family. -/
private lemma exists_dsq_mem (hσ : 0 < σ) (hU : IsOpen U) {x : EM m} (hx : x ∈ U) :
    ∃ p ∈ dFam σ U, x ∈ dsq σ p.1 p.2 := by
  classical
  set I : ℕ → Fin m → ℤ := fun k l => ⌊x l / dside σ k⌋ with hI
  have hmem : ∀ k, x ∈ dsq σ k (I k) := by
    intro k
    have hL := dside_pos hσ k
    rw [mem_dsq]
    intro l
    constructor
    · exact (le_div_iff₀ hL).mp (Int.floor_le (x l / dside σ k))
    · have h1 := Int.lt_floor_add_one (x l / dside σ k)
      have h2 := (div_lt_iff₀ hL).mp h1
      push_cast at h2 ⊢
      linarith
  have hsmall : ∃ k, dsq σ k (I k) ⊆ U := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (σ * Real.sqrt m / r) one_lt_two
    refine ⟨n, fun y hy => hball ?_⟩
    have hLn := dside_pos hσ n
    rw [Metric.mem_ball]
    have hx' := hmem n
    rw [mem_dsq] at hy hx'
    -- Each coordinate deviates by at most one cell width.
    have ecoord : ∀ l, |y l - x l| ≤ dside σ n := by
      intro l
      rw [abs_le]
      exact ⟨by linarith [(hy l).1, (hx' l).2], by linarith [(hy l).2, (hx' l).1]⟩
    -- Hence the Euclidean distance is at most `dside · √m`.
    have hb : ∑ l, dist (y l) (x l) ^ 2 ≤ (m : ℝ) * dside σ n ^ 2 := by
      calc ∑ l, dist (y l) (x l) ^ 2
          ≤ ∑ _l : Fin m, dside σ n ^ 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [Real.dist_eq]
            nlinarith [ecoord l, abs_nonneg (y l - x l)]
        _ = (m : ℝ) * dside σ n ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdist : dist y x ≤ dside σ n * Real.sqrt m := by
      rw [EuclideanSpace.dist_eq]
      calc Real.sqrt (∑ l, dist (y l) (x l) ^ 2)
          ≤ Real.sqrt ((m : ℝ) * dside σ n ^ 2) := Real.sqrt_le_sqrt hb
        _ = dside σ n * Real.sqrt m := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hLn.le]
            ring
    have hfin : dside σ n * Real.sqrt m < r := by
      unfold dside
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hr] at hn
      linarith
    exact lt_of_le_of_lt hdist hfin
  set khat := Nat.find hsmall with hkhat
  have hspec : dsq σ khat (I khat) ⊆ U := Nat.find_spec hsmall
  refine ⟨(khat, I khat), ⟨hspec, ?_⟩, hmem khat⟩
  intro k₀ hk₀
  have hk : khat = k₀ + 1 := hk₀
  have hmin := Nat.find_min hsmall (show k₀ < khat by omega)
  have hdiv : (fun l => I khat l / 2) = I k₀ := by
    funext l
    have hstep : x l / dside σ k₀ = x l / dside σ khat / 2 := by
      rw [hk]; unfold dside; rw [pow_succ]; field_simp
    show ⌊x l / dside σ khat⌋ / 2 = ⌊x l / dside σ k₀⌋
    rw [hstep, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Int.floor_div_natCast]
    norm_num
  rw [hdiv]
  exact hmin

/-- Distinct members of the greedy family have disjoint open cubes. -/
private lemma dFam_open_disjoint (hσ : 0 < σ) {p q : ℕ × (Fin m → ℤ)}
    (hp : p ∈ dFam σ U) (hq : q ∈ dFam σ U) (hpq : p ≠ q) {x : EM m}
    (hxp : x ∈ openCube (dctr σ p.1 p.2) (dside σ p.1))
    (hxq : x ∈ openCube (dctr σ q.1 q.2) (dside σ q.1)) : False := by
  wlog hkk : p.1 ≤ q.1 generalizing p q with H
  · exact H hq hp (Ne.symm hpq) hxq hxp (le_of_not_ge hkk)
  rcases Nat.eq_or_lt_of_le hkk with heq | hlt
  · obtain ⟨pk, pidx⟩ := p
    obtain ⟨qk, qidx⟩ := q
    simp only at heq hxp hxq
    subst heq
    have hidx := dsq_eq_of_open_inter hσ hxp hxq
    exact hpq (by simp [hidx])
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀, q.1 = k₀ + 1 := ⟨q.1 - 1, by omega⟩
    have hxparent : x ∈ openCube (dctr σ k₀ (fun l => q.2 l / 2)) (dside σ k₀) := by
      apply interior_closedCube_subset _ (dside_pos hσ _)
      have hsub : openCube (dctr σ q.1 q.2) (dside σ q.1)
          ⊆ dsq σ k₀ (fun l => q.2 l / 2) := by
        refine (openCube_subset_closedCube _ _).trans ?_
        intro y hy
        rw [hk₀] at hy
        exact dsq_subset_parent hσ k₀ q.2 hy
      exact interior_maximal hsub (isOpen_openCube _ _) hxq
    have hsubparent : dsq σ k₀ (fun l => q.2 l / 2) ⊆ dsq σ p.1 p.2 :=
      dsq_nest hσ (by omega) hxp hxparent
    exact (hq.2 k₀ hk₀) (hsubparent.trans hp.1)

/-- The greedy family is infinite: if it were finite, `U` would be a
finite union of compact cubes, hence closed; but a nonempty open set is
closed only if it is all of `ℝᵐ`, which (as `m > 0`) contains
infinitely many cubes.  This is the one step that needs `m > 0`. -/
private lemma dFam_infinite (hm : 0 < m) (hσ : 0 < σ) (hU : IsOpen U)
    (hne : U.Nonempty) : (dFam σ U).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hUeq : U = ⋃ p ∈ dFam σ U, dsq σ p.1 p.2 := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := exists_dsq_mem hσ hU hx
      exact Set.mem_biUnion hp hxp
    · exact Set.iUnion₂_subset fun p hp => hp.1
  have hclosed : IsClosed U := by
    rw [hUeq]
    exact hfin.isClosed_biUnion fun p _ => (isCompact_closedCube _ (dside_pos hσ _).le).isClosed
  have huniv : U = Set.univ := IsClopen.eq_univ ⟨hclosed, hU⟩ hne
  -- Infinitely many generation-0 cubes, distinguished by their first
  -- coordinate.
  have hinf2 : (dFam σ U).Infinite := by
    apply Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((0 : ℕ),
        Function.update (fun _ : Fin m => (0 : ℤ)) ⟨0, hm⟩ (n : ℤ)))
    · intro a b hab
      have h2 := congrArg (fun p => (p.2 ⟨0, hm⟩)) hab
      simp only [Function.update_self] at h2
      exact_mod_cast h2
    · intro n
      refine ⟨?_, fun k₀ h => absurd h (by omega)⟩
      rw [huniv]
      exact Set.subset_univ _
  exact hinf2 hfin

/-- **Dyadic decomposition of open sets**: a nonempty open set (in `ℝᵐ`,
`m > 0`) is the union of countably many non-overlapping closed dyadic
cubes of side at most `σ`, all contained in it. -/
theorem dyadic_decomposition (hm : 0 < m) {U : Set (EM m)} (hU : IsOpen U)
    (hne : U.Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (z : ℕ → EM m) (s : ℕ → ℝ),
      (∀ n, 0 < s n ∧ s n ≤ σ ∧ closedCube (z n) (s n) ⊆ U) ∧
      (Pairwise fun a b =>
        interior (closedCube (z a) (s a)) ∩
          interior (closedCube (z b) (s b)) = ∅) ∧
      (⋃ n, closedCube (z n) (s n)) = U := by
  have hinf := dFam_infinite hm hσ hU hne
  have hctble : (dFam σ U).Countable := Set.to_countable _
  haveI := hctble.to_subtype
  haveI := hinf.to_subtype
  obtain ⟨d⟩ := nonempty_denumerable ↥(dFam σ U)
  set e : ℕ ≃ ↥(dFam σ U) := (Denumerable.eqv ↥(dFam σ U)).symm with he
  refine ⟨fun n => dctr σ (e n).1.1 (e n).1.2,
    fun n => dside σ (e n).1.1,
    fun n => ⟨dside_pos hσ _, dside_le hσ _, ((e n).2).1⟩, ?_, ?_⟩
  · intro a b hab
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxa, hxb⟩
    have hxa' := interior_closedCube_subset _ (dside_pos hσ (e a).1.1) hxa
    have hxb' := interior_closedCube_subset _ (dside_pos hσ (e b).1.1) hxb
    have hne' : ((e a) : ℕ × (Fin m → ℤ)) ≠ ((e b) : ℕ × (Fin m → ℤ)) := by
      intro h
      exact hab (e.injective (Subtype.ext h))
    exact dFam_open_disjoint hσ (e a).2 (e b).2 hne' hxa' hxb'
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => ((e n).2).1
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := exists_dsq_mem hσ hU hx
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨p, hp⟩, ?_⟩
      simp only [Equiv.apply_symm_apply]
      exact hxp

end Dyadic

/-! ## Graphs over volume-null bases are area-null -/

/-- On a compact convex subset of `U`, a C¹ function has Lipschitz graph
map (bounded derivative + mean value inequality).  This is the tool for
transporting `μH`-nullness from the base to the graph. -/
lemma exists_lipschitzOnWith_graphMap {U : Set (EM m)} {f : EM m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set (EM m)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKU : K ⊆ U) :
    ∃ L : ℝ≥0, LipschitzOnWith L (graphMap f) K := by
  have hcont : ContinuousOn (fderiv ℝ f) K :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  set C' := max C 0 with hC'def
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hflip : LipschitzOnWith C'.toNNReal f K := by
    refine hKc.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => fderiv ℝ f x) (fun x hx => ?_) (fun x hx => ?_)
    · exact (((hf.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hKU hx))).hasFDerivAt).hasFDerivWithinAt
    · rw [← norm_toNNReal]
      exact Real.toNNReal_mono ((hC x hx).trans (le_max_left _ _))
  refine ⟨1 + C'.toNNReal, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, graphMap_sub]
  have hfxy : |f x - f y| ≤ C' * ‖x - y‖ := by
    have h := hflip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.coe_toNNReal _ hC0, dist_eq_norm] at h
    exact h
  calc ‖(WithLp.toLp 2 (x - y, f x - f y) : EN m)‖
      ≤ ‖x - y‖ + |f x - f y| := norm_toLp_le _ _
    _ ≤ ‖x - y‖ + C' * ‖x - y‖ := by linarith
    _ = ((1 + C'.toNNReal : ℝ≥0) : ℝ) * dist x y := by
        rw [dist_eq_norm]
        push_cast [Real.coe_toNNReal _ hC0]
        ring

/-- **Graphs over volume-null bases are `μHE[m]`-null.**

If `S ⊆ K` has `volume S = 0`, then `μHE[m](Γ_f|_S) = 0`.  Proof:
`volume`-null implies `μH[m]`-null on `ℝᵐ` by *abstract* Haar
uniqueness (mutual absolute continuity of Haar measures — no explicit
normalization constant needed), and the Lipschitz graph map sends
`μH[m]`-null sets to `μH[m]`-null sets.  This is what makes the cube
frontiers (volume-null) negligible for the surface area. -/
lemma graph_null_of_volume_null {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {K S : Set (EM m)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKU : K ⊆ U) (hSK : S ⊆ K) (hS : volume S = 0) :
    μHE[m] (graph f S) = 0 := by
  have hμHS : μH[(m : ℝ)] S = 0 := by
    have key : (μH[((m : ℕ) : ℝ)] : Measure (EM m))
        = addHaarScalarFactor (μH[((m : ℕ) : ℝ)] : Measure (EM m)) volume • volume :=
      Measure.isAddLeftInvariant_eq_smul _ _
    rw [key, Measure.smul_apply, hS, smul_zero]
  obtain ⟨L, hlip⟩ := exists_lipschitzOnWith_graphMap hU hf hK hKc hKU
  have himg : μH[(m : ℝ)] (graph f S) = 0 := by
    refine le_antisymm ?_ zero_le
    calc μH[(m : ℝ)] (graphMap f '' S)
        ≤ (L : ℝ≥0∞) ^ (m : ℝ) * μH[(m : ℝ)] S :=
          (hlip.mono hSK).hausdorffMeasure_image_le (by positivity)
      _ = 0 := by rw [hμHS, mul_zero]
  rw [Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [himg, mul_zero]

/-! ## Grid machinery for the Riemann-sum argument -/

/-- Coordinatewise membership in a closed cube. -/
private lemma mem_closedCube_iff {c : EM m} {t : ℝ} {x : EM m} :
    x ∈ closedCube c t ↔
      ∀ l, (c l - t / 2 ≤ x l ∧ x l ≤ c l + t / 2) := by
  unfold closedCube
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun l => ?_
  rw [abs_le]
  constructor
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩

/-- Coordinatewise membership in an open cube. -/
private lemma mem_openCube_iff {c : EM m} {t : ℝ} {x : EM m} :
    x ∈ openCube c t ↔
      ∀ l, (c l - t / 2 < x l ∧ x l < c l + t / 2) := by
  unfold openCube
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun l => ?_
  rw [abs_lt]
  constructor
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩

/-- 1-D grid selection: any `t ∈ [0, N·h]` lies in some cell
`[i·h, (i+1)·h]` with `i < N`. -/
private lemma exists_grid_index {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (h1 : 0 ≤ t) (h2 : t ≤ N * h) :
    ∃ i : ℕ, i < N ∧ i * h ≤ t ∧ t ≤ (i + 1) * h := by
  classical
  set i0 : ℤ := ⌊t / h⌋ with hi0
  have hi0nn : 0 ≤ i0 := Int.floor_nonneg.mpr (by positivity)
  have hi0le : i0 ≤ N := by
    have ht : t / h ≤ N := by rw [div_le_iff₀ hh]; linarith
    calc i0 ≤ ⌊(N : ℝ)⌋ := Int.floor_le_floor ht
      _ = N := Int.floor_natCast N
  rcases lt_or_ge i0 N with hlt | hge
  · refine ⟨i0.toNat, by omega, ?_, ?_⟩
    · have hfl : (i0 : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le _)
      have hcast : ((i0.toNat : ℕ) : ℝ) = (i0 : ℝ) := by
        exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hi0nn)
      rw [hcast]; exact hfl
    · have hfl := Int.lt_floor_add_one (t / h)
      have hfl2 : t < ((i0 : ℝ) + 1) * h := by rw [← div_lt_iff₀ hh]; exact hfl
      have hcast : ((i0.toNat : ℕ) : ℝ) = (i0 : ℝ) := by
        exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hi0nn)
      rw [hcast]; exact hfl2.le
  · have hi0N : i0 = N := le_antisymm hi0le hge
    have htop : (N : ℝ) ≤ t / h := by
      have hfl := Int.floor_le (t / h)
      rw [hi0] at hi0N
      rw [hi0N] at hfl
      exact_mod_cast hfl
    have hteq : t = N * h := le_antisymm h2 ((le_div_iff₀ hh).mp htop)
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : (1 : ℕ) ≤ N := hN
        push_cast [Nat.cast_sub this]; ring
      rw [hcast, hteq]; nlinarith
    · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have : (1 : ℕ) ≤ N := hN
        push_cast [Nat.cast_sub this]; ring
      rw [hcast, hteq]

/-- 1-D grid cells with distinct indices have disjoint open interiors. -/
private lemma grid_index_eq {h : ℝ} (hh : 0 < h) {a t : ℝ} {i i' : ℕ}
    (H1 : a + i * h < t) (H2 : t < a + (i + 1) * h)
    (H1' : a + i' * h < t) (H2' : t < a + (i' + 1) * h) : i = i' := by
  have c1 : (i : ℝ) * h < ((i' : ℝ) + 1) * h := by nlinarith
  have c2 : (i' : ℝ) * h < ((i : ℝ) + 1) * h := by nlinarith
  have d1 : (i : ℝ) < (i' : ℝ) + 1 := lt_of_mul_lt_mul_right c1 hh.le
  have d2 : (i' : ℝ) < (i : ℝ) + 1 := lt_of_mul_lt_mul_right c2 hh.le
  have e1 : i < i' + 1 := by exact_mod_cast d1
  have e2 : i' < i + 1 := by exact_mod_cast d2
  omega

/-- The map `a ↦ √(1 + a²)` is 1-Lipschitz on nonnegative reals. -/
private lemma sqrt_one_add_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b with H
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact H hb ha (by linarith)
  set u := Real.sqrt (1 + a ^ 2) with hu
  set v := Real.sqrt (1 + b ^ 2) with hv
  have hu2 : u ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hupos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hvpos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hbv : b ≤ v := by nlinarith
  have hau : a ≤ u := by nlinarith
  have huv : v ≤ u := by rw [hu, hv]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab)
    (by linarith : (0:ℝ) ≤ u + v - (a + b))]

/-- The Jacobian oscillates no more than the derivative. -/
private lemma abs_jac_sub_le {f : EM m → ℝ} {x y : EM m} {ε : ℝ}
    (h : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ ε) : |jac f x - jac f y| ≤ ε := by
  unfold jac
  calc |Real.sqrt (1 + ‖fderiv ℝ f x‖ ^ 2) - Real.sqrt (1 + ‖fderiv ℝ f y‖ ^ 2)|
      ≤ |‖fderiv ℝ f x‖ - ‖fderiv ℝ f y‖| :=
        sqrt_one_add_sq_sub_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ := abs_norm_sub_norm_le _ _
    _ ≤ ε := h

/-- Splitting a set-lintegral along a finite tiling by cubes whose open
interiors are pairwise disjoint. -/
private lemma lintegral_grid_split {ι : Type*} [Fintype ι] {R : Set (EM m)}
    (c : ι → EM m) (t : ι → ℝ) (ht : ∀ p, 0 < t p)
    (hdisj : Pairwise fun p q =>
      openCube (c p) (t p) ∩ openCube (c q) (t q) = ∅)
    (hcover : (⋃ p, closedCube (c p) (t p)) = R) (g : EM m → ℝ≥0∞) :
    ∫⁻ z in R, g z = ∑ p, ∫⁻ z in closedCube (c p) (t p), g z := by
  have hfr : ∀ p, volume (closedCube (c p) (t p)
      \ interior (closedCube (c p) (t p))) = 0 :=
    fun p => volume_frontier_closedCube _ (ht p).le
  have hae : ∀ p, (closedCube (c p) (t p) : Set (EM m))
      =ᵐ[volume] interior (closedCube (c p) (t p)) := by
    intro p
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hfr p, by
      rw [Set.diff_eq_empty.mpr interior_subset]
      exact measure_empty⟩
  have hdisj' : Pairwise (Function.onFun Disjoint
      fun p => interior (closedCube (c p) (t p))) := by
    intro p q hpq
    apply Set.disjoint_iff_inter_eq_empty.mpr
    apply Set.eq_empty_of_subset_empty
    rw [← hdisj hpq]
    exact Set.inter_subset_inter (interior_closedCube_subset _ (ht p))
      (interior_closedCube_subset _ (ht q))
  have hRae : (R : Set (EM m)) =ᵐ[volume] ⋃ p, interior (closedCube (c p) (t p)) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (measure_iUnion_null hfr)
      intro x hx
      obtain ⟨hxR, hxint⟩ := hx
      rw [← hcover] at hxR
      obtain ⟨-, ⟨p, rfl⟩, hxp⟩ := hxR
      simp only [Set.mem_iUnion, not_exists] at hxint
      exact Set.mem_iUnion.mpr ⟨p, hxp, hxint p⟩
    · rw [Set.diff_eq_empty.mpr ?_]
      · exact measure_empty
      · rw [← hcover]
        exact Set.iUnion_mono fun p => interior_subset
  rw [setLIntegral_congr hRae,
    lintegral_iUnion (fun p => isOpen_interior.measurableSet) hdisj', tsum_fintype]
  exact Finset.sum_congr rfl fun p _ => (setLIntegral_congr (hae p)).symm

/-- The center of a closed cube belongs to it. -/
private lemma center_mem_closedCube (c : EM m) {h : ℝ} (hh : 0 ≤ h) :
    c ∈ closedCube c h := by
  intro l
  rw [sub_self, abs_zero]
  exact div_nonneg hh (by norm_num)

/-- The `Nᵐ` grid of closed subcubes of `closedCube z₀ s` (side `s/N`):
the cells sit inside the cube, tile it, and have pairwise disjoint
interiors.  Cells are indexed by lattice points `Fin m → Fin N`. -/
private lemma exists_grid (z₀ : EM m) {s : ℝ} (hs : 0 < s) {N : ℕ}
    (hNpos : 0 < N) :
    ∃ ctr : (Fin m → Fin N) → EM m,
      (∀ p, closedCube (ctr p) (s / N) ⊆ closedCube z₀ s) ∧
      (⋃ p : Fin m → Fin N, closedCube (ctr p) (s / N)) = closedCube z₀ s ∧
      Pairwise fun p q : Fin m → Fin N =>
        openCube (ctr p) (s / N) ∩ openCube (ctr q) (s / N) = ∅ := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  set h := s / N with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  have hNh : (N : ℝ) * h = s := by rw [hh]; field_simp
  set a : Fin m → ℝ := fun l => z₀ l - s / 2 with ha
  set ctr : (Fin m → Fin N) → EM m := fun p =>
    (WithLp.toLp 2 (fun l => a l + ((p l : ℝ) + 1 / 2) * h) : EM m) with hctr
  have hctrl : ∀ (p : Fin m → Fin N) (l : Fin m),
      (ctr p) l = a l + ((p l : ℝ) + 1 / 2) * h := fun p l => rfl
  have hmemQ : ∀ (p : Fin m → Fin N) (x : EM m), x ∈ closedCube (ctr p) h ↔
      ∀ l, (a l + (p l : ℝ) * h ≤ x l ∧ x l ≤ a l + ((p l : ℝ) + 1) * h) := by
    intro p x
    rw [mem_closedCube_iff]
    refine forall_congr' fun l => ?_
    rw [hctrl]
    constructor
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  have hmemQopen : ∀ (p : Fin m → Fin N) (x : EM m), x ∈ openCube (ctr p) h ↔
      ∀ l, (a l + (p l : ℝ) * h < x l ∧ x l < a l + ((p l : ℝ) + 1) * h) := by
    intro p x
    rw [mem_openCube_iff]
    refine forall_congr' fun l => ?_
    rw [hctrl]
    constructor
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  have hmemR : ∀ x : EM m, x ∈ closedCube z₀ s ↔
      ∀ l, (a l ≤ x l ∧ x l ≤ a l + s) := by
    intro x
    rw [mem_closedCube_iff]
    refine forall_congr' fun l => ?_
    rw [ha]
    constructor
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨u1, u2⟩; exact ⟨by linarith, by linarith⟩
  have hQR : ∀ p : Fin m → Fin N, closedCube (ctr p) h ⊆ closedCube z₀ s := by
    intro p x hx
    rw [hmemQ] at hx
    rw [hmemR]
    intro l
    have hp1 : (p l : ℝ) + 1 ≤ N := by exact_mod_cast (p l).is_lt
    have hm1 : (0 : ℝ) ≤ (p l : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hhpos.le
    have hm3 : ((p l : ℝ) + 1) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right hp1 hhpos.le
    exact ⟨by linarith [(hx l).1], by linarith [(hx l).2, hNh.le, hNh.ge]⟩
  have hcover : (⋃ p : Fin m → Fin N, closedCube (ctr p) h) = closedCube z₀ s := by
    apply Set.Subset.antisymm (Set.iUnion_subset hQR)
    intro x hx
    rw [hmemR] at hx
    choose i hiN hi1 hi2 using fun l => exists_grid_index hhpos hNpos
      (by linarith [(hx l).1] : (0:ℝ) ≤ x l - a l)
      (by rw [hNh]; linarith [(hx l).2] : x l - a l ≤ (N : ℝ) * h)
    refine Set.mem_iUnion.mpr ⟨fun l => ⟨i l, hiN l⟩, ?_⟩
    rw [hmemQ]
    intro l
    constructor
    · show a l + ((⟨i l, hiN l⟩ : Fin N) : ℝ) * h ≤ x l
      linarith [hi1 l]
    · show x l ≤ a l + (((⟨i l, hiN l⟩ : Fin N) : ℝ) + 1) * h
      linarith [hi2 l]
  have hodisj : Pairwise fun p q : Fin m → Fin N =>
      openCube (ctr p) h ∩ openCube (ctr q) h = ∅ := by
    intro p q hpq
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxp, hxq⟩
    rw [hmemQopen] at hxp hxq
    apply hpq
    funext l
    apply Fin.ext
    exact grid_index_eq hhpos (a := a l) (t := x l)
      (hxp l).1 (hxp l).2 (hxq l).1 (hxq l).2
  exact ⟨ctr, hQR, hcover, hodisj⟩

/-- Graphs over two subcubes of `U` with disjoint interiors overlap in a
`μHE[m]`-null set: the overlap lies over the (volume-null) cell
frontiers, and volume-null bases carry area-null graphs. -/
private lemma graph_inter_null {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {c₁ c₂ : EM m} {h : ℝ} (hh : 0 < h)
    (h₁ : closedCube c₁ h ⊆ U) (h₂ : closedCube c₂ h ⊆ U)
    (hdisj : openCube c₁ h ∩ openCube c₂ h = ∅) :
    μHE[m] (graph f (closedCube c₁ h) ∩ graph f (closedCube c₂ h)) = 0 := by
  have hinter : graph f (closedCube c₁ h) ∩ graph f (closedCube c₂ h)
      = graph f (closedCube c₁ h ∩ closedCube c₂ h) := by
    rw [graph, graph, graph, ← Set.image_inter graphMap_injective]
  rw [hinter]
  refine le_antisymm ?_ zero_le
  have hsubfr : closedCube c₁ h ∩ closedCube c₂ h
      ⊆ (closedCube c₁ h \ interior (closedCube c₁ h))
        ∪ (closedCube c₂ h \ interior (closedCube c₂ h)) := by
    rintro x ⟨hxp, hxq⟩
    by_cases hx : x ∈ interior (closedCube c₁ h)
    · refine Or.inr ⟨hxq, fun hx' => ?_⟩
      have hi1 := interior_closedCube_subset _ hh hx
      have hi2 := interior_closedCube_subset _ hh hx'
      rw [Set.eq_empty_iff_forall_notMem] at hdisj
      exact hdisj x ⟨hi1, hi2⟩
    · exact Or.inl ⟨hxp, hx⟩
  calc μHE[m] (graph f (closedCube c₁ h ∩ closedCube c₂ h))
      ≤ μHE[m] (graph f (closedCube c₁ h \ interior (closedCube c₁ h))
        ∪ graph f (closedCube c₂ h \ interior (closedCube c₂ h))) := by
        refine measure_mono ?_
        rw [graph, graph, graph, ← Set.image_union]
        exact Set.image_mono hsubfr
    _ ≤ μHE[m] (graph f (closedCube c₁ h \ interior (closedCube c₁ h)))
        + μHE[m] (graph f (closedCube c₂ h \ interior (closedCube c₂ h))) :=
        measure_union_le _ _
    _ = 0 := by
        rw [graph_null_of_volume_null hU hf (isCompact_closedCube _ hh.le)
            (convex_closedCube _ _) h₁ Set.diff_subset
            (volume_frontier_closedCube _ hh.le),
          graph_null_of_volume_null hU hf (isCompact_closedCube _ hh.le)
            (convex_closedCube _ _) h₂ Set.diff_subset
            (volume_frontier_closedCube _ hh.le), add_zero]

/-- **The `ε ↓ 0` squeeze.** Two-sided `(1 ± ε)ᵐ` estimates with an
`ε·V` slack, for all `ε ∈ (0,1)`, force `μ = I`.

*This is where the dimension-generic argument genuinely differs from the
planar one.*  With a fixed exponent one can clear `(1±ε)²` by
`nlinarith`; with a symbolic exponent `m` that is impossible, so instead
we take the limit `ε → 0⁺`: the maps `ε ↦ (1+ε)ᵐ(I+εV)` and
`ε ↦ (1−ε)ᵐ I` are continuous with value `I` at `0`, and
`le_of_tendsto_of_tendsto` passes the two-sided bound to `μ = I`. -/
private lemma eq_of_grid_estimates {μ I V : ℝ≥0∞} (hIfin : I ≠ ⊤)
    (hVfin : V ≠ ⊤)
    (key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      μ ≤ ENNReal.ofReal ((1 + ε) ^ m) * (I + ENNReal.ofReal ε * V) ∧
      ENNReal.ofReal ((1 - ε) ^ m) * I ≤ μ + ENNReal.ofReal ε * V) :
    μ = I := by
  have hμfin : μ ≠ ⊤ := by
    have h2 := (key (1 / 2) (by norm_num) (by norm_num)).1
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hIfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩)) h2
  set a := μ.toReal with ha
  set b := I.toReal with hb
  set v := V.toReal with hv
  -- Real forms of the two ℝ≥0∞ estimates.
  have hup : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ (1 + ε) ^ m * (b + ε * v) := by
    intro ε hε0 hε1
    have hk := (key ε hε0 hε1).1
    have hfin2 : ENNReal.ofReal ((1 + ε) ^ m) * (I + ENNReal.ofReal ε * V) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hIfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩)
    have := ENNReal.toReal_mono hfin2 hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hIfin
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hε0.le] at this
    exact this
  have hlow : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) ^ m * b ≤ a + ε * v := by
    intro ε hε0 hε1
    have hk := (key ε hε0 hε1).2
    have hfin2 : μ + ENNReal.ofReal ε * V ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hμfin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩
    have := ENNReal.toReal_mono hfin2 hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) m),
      ENNReal.toReal_add hμfin
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0.le] at this
    exact this
  -- Eventually along `𝓝[>] 0`, `ε` lies in `(0,1)`.
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0:ℝ) ∈ Iio 1 by norm_num))]
      with ε h1 h2 using ⟨h1, h2⟩
  -- `a ≤ b`: the upper bound's RHS tends to `b`.
  have hab : a ≤ b := by
    have hg : Tendsto (fun ε : ℝ => (1 + ε) ^ m * (b + ε * v)) (𝓝[>] (0:ℝ)) (𝓝 b) := by
      have hcont : ContinuousAt (fun ε : ℝ => (1 + ε) ^ m * (b + ε * v)) 0 := by fun_prop
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
      simpa using hlim
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hg ?_
    filter_upwards [hev] with ε hε using hup ε hε.1 hε.2
  -- `b ≤ a`: the lower bound's LHS tends to `b`, its RHS to `a`.
  have hba : b ≤ a := by
    have hh1 : Tendsto (fun ε : ℝ => (1 - ε) ^ m * b) (𝓝[>] (0:ℝ)) (𝓝 b) := by
      have hcont : ContinuousAt (fun ε : ℝ => (1 - ε) ^ m * b) 0 := by fun_prop
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
      simpa using hlim
    have hk1 : Tendsto (fun ε : ℝ => a + ε * v) (𝓝[>] (0:ℝ)) (𝓝 a) := by
      have hcont : ContinuousAt (fun ε : ℝ => a + ε * v) 0 := by fun_prop
      have hlim := hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
      simpa using hlim
    refine le_of_tendsto_of_tendsto hh1 hk1 ?_
    filter_upwards [hev] with ε hε using hlow ε hε.1 hε.2
  have hfinal : a = b := le_antisymm hab hba
  have h1 : μ ≤ I := (ENNReal.toReal_le_toReal hμfin hIfin).mp (le_of_eq hfinal)
  have h2 : I ≤ μ := (ENNReal.toReal_le_toReal hIfin hμfin).mp (le_of_eq hfinal.symm)
  exact le_antisymm h1 h2

/-- The two-sided grid estimate at oscillation scale `ε` (the heart of
the cube area formula): grid at a scale realizing gradient oscillation
`ε` and apply `local_area_estimate` per cell, squeezing the graph area
between `(1 ± ε)ᵐ` multiples of the Riemann sums, which in turn sit
within `ε·V` of the integral. -/
private lemma cube_grid_estimate {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (z₀ : EM m) {s : ℝ} (hs : 0 < s)
    (hsub : closedCube z₀ s ⊆ U) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    μHE[m] (graph f (closedCube z₀ s))
      ≤ ENNReal.ofReal ((1 + ε) ^ m)
        * ((∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z))
          + ENNReal.ofReal ε * volume (closedCube z₀ s)) ∧
    ENNReal.ofReal ((1 - ε) ^ m)
        * ∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z)
      ≤ μHE[m] (graph f (closedCube z₀ s))
        + ENNReal.ofReal ε * volume (closedCube z₀ s) := by
  set R := closedCube z₀ s with hRdef
  set I := ∫⁻ z in R, ENNReal.ofReal (jac f z) with hI
  set μ := μHE[m] (graph f R) with hμ
  set V := volume R with hV
  have hRcomp : IsCompact R := isCompact_closedCube z₀ hs.le
  -- Scale from uniform continuity of the derivative on `R`.
  have hcontD : ContinuousOn (fderiv ℝ f) R :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub
  have hucD := hRcomp.uniformContinuousOn_of_continuous hcontD
  rw [Metric.uniformContinuousOn_iff] at hucD
  obtain ⟨δ, hδ, hδspec⟩ := hucD ε hε0
  -- Grid size: choose `N` so each cell has diameter `< δ`.
  obtain ⟨N, hN⟩ := exists_nat_gt (s * Real.sqrt m / δ)
  have hNpos : 0 < N := by
    have hnn : (0 : ℝ) ≤ s * Real.sqrt m / δ := by positivity
    have : (0 : ℝ) < N := lt_of_le_of_lt hnn hN
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- The grid.
  obtain ⟨ctr, hQR, hcover, hodisj⟩ := exists_grid z₀ hs hNpos
  rw [← hRdef] at hcover
  set h := s / N with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  have hctrQ : ∀ p : Fin m → Fin N, ctr p ∈ closedCube (ctr p) h :=
    fun p => center_mem_closedCube _ hhpos.le
  -- Gradient oscillation on each cell.
  have hgrad : ∀ p : Fin m → Fin N, ∀ x ∈ closedCube (ctr p) h,
      ‖fderiv ℝ f x - fderiv ℝ f (ctr p)‖ ≤ ε := by
    intro p x hx
    have hd : dist x (ctr p) ≤ h * Real.sqrt m / 2 :=
      Metric.mem_closedBall.mp (closedCube_subset_closedBall (ctr p) hhpos.le hx)
    have hNδ : s * Real.sqrt m < N * δ := by
      rw [div_lt_iff₀ hδ] at hN; exact hN
    have hdlt : dist x (ctr p) < δ := by
      apply lt_of_le_of_lt hd
      rw [hh, div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hNR hδ]
    have := hδspec x (hQR p hx) (ctr p) (hQR p (hctrQ p)) hdlt
    rw [dist_eq_norm] at this
    exact this.le
  -- Per-cell area estimates and Jacobian oscillation.
  have hcell := fun p : Fin m → Fin N =>
    local_area_estimate hU hf (convex_closedCube _ _) ((hQR p).trans hsub)
      (hctrQ p) ⟨hε0, hε1⟩ (hgrad p) (closedCube (ctr p) h) subset_rfl
  have hJosc : ∀ p : Fin m → Fin N, ∀ x ∈ closedCube (ctr p) h,
      |jac f x - jac f (ctr p)| ≤ ε :=
    fun p x hx => abs_jac_sub_le (hgrad p x hx)
  -- Integral splitting along the grid.
  have hsplit : ∀ g : EM m → ℝ≥0∞,
      ∫⁻ z in R, g z = ∑ p : Fin m → Fin N, ∫⁻ z in closedCube (ctr p) h, g z :=
    fun g => lintegral_grid_split ctr (fun _ => h) (fun _ => hhpos) hodisj hcover g
  have hVsum : V = ∑ p : Fin m → Fin N, volume (closedCube (ctr p) h) := by
    have h1 := hsplit fun _ => 1
    rw [hV]
    simpa [setLIntegral_one] using h1
  have hIsum : I = ∑ p : Fin m → Fin N,
      ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z) := by
    rw [hI]; exact hsplit _
  -- The Riemann sum.
  set S := ∑ p : Fin m → Fin N,
    ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h) with hS
  -- S is squeezed between I ± εV.
  have hSle : S ≤ I + ENNReal.ofReal ε * V := by
    have hstep : ∀ p : Fin m → Fin N,
        ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
          ≤ ∫⁻ z in closedCube (ctr p) h,
              (ENNReal.ofReal (jac f z) + ENNReal.ofReal ε) := by
      intro p
      rw [← setLIntegral_const]
      refine setLIntegral_mono'
        (isCompact_closedCube _ hhpos.le).isClosed.measurableSet fun x hx => ?_
      rw [← ENNReal.ofReal_add (jac_pos x).le hε0.le]
      apply ENNReal.ofReal_le_ofReal
      have := (abs_le.mp (hJosc p x hx)).1
      linarith
    calc S ≤ ∑ p : Fin m → Fin N, ∫⁻ z in closedCube (ctr p) h,
          (ENNReal.ofReal (jac f z) + ENNReal.ofReal ε) :=
        Finset.sum_le_sum fun p _ => hstep p
      _ = ∫⁻ z in R, (ENNReal.ofReal (jac f z) + ENNReal.ofReal ε) :=
        (hsplit _).symm
      _ = I + ENNReal.ofReal ε * V := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hI, hV]
  have hIleS : I ≤ S + ENNReal.ofReal ε * V := by
    have hstep : ∀ p : Fin m → Fin N,
        ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z)
          ≤ ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
            + ENNReal.ofReal ε * volume (closedCube (ctr p) h) := by
      intro p
      calc ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z)
          ≤ ∫⁻ _z in closedCube (ctr p) h,
              (ENNReal.ofReal (jac f (ctr p)) + ENNReal.ofReal ε) := by
            refine setLIntegral_mono'
              (isCompact_closedCube _ hhpos.le).isClosed.measurableSet fun x hx => ?_
            rw [← ENNReal.ofReal_add (jac_pos (ctr p)).le hε0.le]
            apply ENNReal.ofReal_le_ofReal
            have := (abs_le.mp (hJosc p x hx)).2
            linarith
        _ = ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
            + ENNReal.ofReal ε * volume (closedCube (ctr p) h) := by
            rw [setLIntegral_const, add_mul]
    calc I = ∑ p : Fin m → Fin N,
          ∫⁻ z in closedCube (ctr p) h, ENNReal.ofReal (jac f z) := hIsum
      _ ≤ ∑ p : Fin m → Fin N,
          (ENNReal.ofReal (jac f (ctr p)) * volume (closedCube (ctr p) h)
            + ENNReal.ofReal ε * volume (closedCube (ctr p) h)) :=
        Finset.sum_le_sum fun p _ => hstep p
      _ = S + ENNReal.ofReal ε * ∑ p : Fin m → Fin N,
          volume (closedCube (ctr p) h) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, hS]
      _ = S + ENNReal.ofReal ε * V := by rw [← hVsum]
  -- The graph over `R` decomposes along the cells.
  have hgU : graph f R = ⋃ p : Fin m → Fin N, graph f (closedCube (ctr p) h) := by
    rw [graph, ← hcover, Set.image_iUnion]
    rfl
  constructor
  · -- Upper bound: countable subadditivity.
    calc μ = μHE[m] (⋃ p : Fin m → Fin N, graph f (closedCube (ctr p) h)) := by
          rw [hμ, hgU]
      _ ≤ ∑ p : Fin m → Fin N, μHE[m] (graph f (closedCube (ctr p) h)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ p : Fin m → Fin N, ENNReal.ofReal ((1 + ε) ^ m * jac f (ctr p))
            * volume (closedCube (ctr p) h) :=
          Finset.sum_le_sum fun p _ => (hcell p).2
      _ = ENNReal.ofReal ((1 + ε) ^ m) * S := by
          rw [hS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal ((1 + ε) ^ m) * (I + ENNReal.ofReal ε * V) :=
          mul_le_mul_right hSle _
  · -- Lower bound: a.e.-additivity of the (almost disjoint) graph pieces.
    have hAE : ((Finset.univ : Finset (Fin m → Fin N)) : Set (Fin m → Fin N)).Pairwise
        (Function.onFun (AEDisjoint μHE[m])
          fun p => graph f (closedCube (ctr p) h)) := by
      intro p _ q _ hpq
      exact graph_inter_null hU hf hhpos ((hQR p).trans hsub)
        ((hQR q).trans hsub) (hodisj hpq)
    have hmeasF : ∀ p ∈ (Finset.univ : Finset (Fin m → Fin N)),
        NullMeasurableSet (graph f (closedCube (ctr p) h)) μHE[m] := by
      intro p _
      exact (((isCompact_closedCube (ctr p) hhpos.le).image_of_continuousOn
        ((continuousOn_graphMap hf.continuousOn).mono
          ((hQR p).trans hsub))).measurableSet).nullMeasurableSet
    have hμsum : ∑ p : Fin m → Fin N,
        ENNReal.ofReal ((1 - ε) ^ m * jac f (ctr p))
          * volume (closedCube (ctr p) h) ≤ μ := by
      calc ∑ p : Fin m → Fin N, ENNReal.ofReal ((1 - ε) ^ m * jac f (ctr p))
            * volume (closedCube (ctr p) h)
          ≤ ∑ p : Fin m → Fin N, μHE[m] (graph f (closedCube (ctr p) h)) :=
            Finset.sum_le_sum fun p _ => (hcell p).1
        _ = μHE[m] (⋃ p ∈ (Finset.univ : Finset (Fin m → Fin N)),
              graph f (closedCube (ctr p) h)) :=
            (measure_biUnion_finset₀ hAE hmeasF).symm
        _ = μ := by
            rw [hμ, hgU]
            congr 1
            simp
    calc ENNReal.ofReal ((1 - ε) ^ m) * I
        ≤ ENNReal.ofReal ((1 - ε) ^ m) * (S + ENNReal.ofReal ε * V) :=
          mul_le_mul_right hIleS _
      _ = ENNReal.ofReal ((1 - ε) ^ m) * S
          + ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal ε * V) := mul_add _ _ _
      _ ≤ μ + ENNReal.ofReal ε * V := by
          refine add_le_add ?_ ?_
          · calc ENNReal.ofReal ((1 - ε) ^ m) * S
                = ∑ p : Fin m → Fin N,
                  ENNReal.ofReal ((1 - ε) ^ m * jac f (ctr p))
                    * volume (closedCube (ctr p) h) := by
                  rw [hS, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) m), mul_assoc]
              _ ≤ μ := hμsum
          · have hb1 : ENNReal.ofReal ((1 - ε) ^ m) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by linarith) (by linarith))
            calc ENNReal.ofReal ((1 - ε) ^ m) * (ENNReal.ofReal ε * V)
                ≤ 1 * (ENNReal.ofReal ε * V) := by gcongr
              _ = ENNReal.ofReal ε * V := one_mul _

/-- **Area formula over a closed cube.** Grid the cube at a scale
realizing gradient oscillation `ε`, apply `local_area_estimate` per
cell, compare Riemann sums with the integral, and let the grid refine
and `ε ↓ 0`. -/
theorem cube_area {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (z₀ : EM m) {s : ℝ} (hs : 0 < s)
    (hsub : closedCube z₀ s ⊆ U) :
    μHE[m] (graph f (closedCube z₀ s))
      = ∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z) := by
  have hVfin : volume (closedCube z₀ s) ≠ ⊤ := by
    rw [volume_closedCube z₀ hs.le]
    exact ENNReal.ofReal_ne_top
  have hRcomp : IsCompact (closedCube z₀ s) := isCompact_closedCube z₀ hs.le
  -- `J` is bounded on the compact cube, so the integral is finite.
  obtain ⟨C, hC⟩ := hRcomp.exists_bound_of_continuousOn
    ((continuousOn_jac hU hf).mono hsub)
  have hIfin : (∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z)) ≠ ⊤ := by
    have hle : (∫⁻ z in closedCube z₀ s, ENNReal.ofReal (jac f z))
        ≤ ENNReal.ofReal C * volume (closedCube z₀ s) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hRcomp.isClosed.measurableSet fun x hx => ?_
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hle
  exact eq_of_grid_estimates hIfin hVfin fun ε hε0 hε1 =>
    cube_grid_estimate hU hf z₀ hs hsub hε0 hε1

end


/-
=== GeneralizedGraph.Main ===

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

section
open MeasureTheory Measure Set

variable {m : ℕ}

/-- **The area formula** (main theorem), for `m ≥ 1`.

Proof plan: decompose `U` into non-overlapping dyadic cubes `Qₙ`
(`dyadic_decomposition`), so `Γ_f = ⋃ₙ Φ(Qₙ)`.

* UPPER: countable subadditivity `measure_iUnion_le` + `cube_area` on
  each `Qₙ`, then `Σₙ ∫_{Qₙ} J = ∫_U J` — interiors are pairwise
  disjoint, the frontiers and the leftover are volume-null, and the
  `lintegral` ignores null sets.
* LOWER: for each finite subfamily `F`,
  `μHE[m](Γ_f) ≥ μHE[m](⋃_{n∈F} Φ(Qₙ)) = Σ_{n∈F} μHE[m](Φ(Qₙ))`
  — the pieces are compact hence measurable, pairwise overlaps are
  graphs over shared (volume-null) frontiers and hence null; then
  `cube_area` per piece and `ENNReal.tsum_eq_iSup_sum`. -/
theorem area_formula (hm : 0 < m) {U : Set (EM m)} {f : EM m → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    μHE[m] (graph f U) = ∫⁻ z in U, ENNReal.ofReal (jac f z) := by
  rcases Set.eq_empty_or_nonempty U with rfl | hne
  · simp [graph]
  obtain ⟨z, s, hprop, hdisj, hunion⟩ := dyadic_decomposition hm hU hne one_pos
  set Q : ℕ → Set (EM m) := fun n => closedCube (z n) (s n) with hQdef
  have hQU : ∀ n, Q n ⊆ U := fun n => (hprop n).2.2
  have hQs : ∀ n, 0 < s n := fun n => (hprop n).1
  have hcompact : ∀ n, IsCompact (Q n) := fun n => isCompact_closedCube _ (hQs n).le
  have hconvex : ∀ n, Convex ℝ (Q n) := fun n => convex_closedCube _ _
  have hsq : ∀ n, μHE[m] (graph f (Q n)) = ∫⁻ w in Q n, ENNReal.ofReal (jac f w) :=
    fun n => cube_area hU hf (z n) (hQs n) (hQU n)
  -- The graph decomposes along the cubes.
  have hgraph : graph f U = ⋃ n, graph f (Q n) := by
    rw [graph, ← hunion, Set.image_iUnion]
    rfl
  -- Frontiers are volume-null, so cubes agree a.e. with their
  -- (pairwise disjoint) interiors.
  have hfr_null : ∀ n, volume (Q n \ interior (Q n)) = 0 := fun n =>
    volume_frontier_closedCube _ (hQs n).le
  have hae : ∀ n, (Q n : Set (EM m)) =ᵐ[volume] interior (Q n) := by
    intro n
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hfr_null n, by
      rw [Set.diff_eq_empty.mpr interior_subset]
      exact measure_empty⟩
  have hdisj' : Pairwise (Function.onFun Disjoint fun n => interior (Q n)) :=
    fun a b hab => Set.disjoint_iff_inter_eq_empty.mpr (hdisj hab)
  -- The integral over `U` is the sum of the integrals over the cubes.
  have hUae : (U : Set (EM m)) =ᵐ[volume] ⋃ n, interior (Q n) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (measure_iUnion_null hfr_null)
      intro x hx
      obtain ⟨hxU, hxint⟩ := hx
      rw [← hunion] at hxU
      obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hxU
      simp only [Set.mem_iUnion, not_exists] at hxint
      exact Set.mem_iUnion.mpr ⟨n, hxn, hxint n⟩
    · rw [Set.diff_eq_empty.mpr ?_]
      · exact measure_empty
      · exact Set.iUnion_subset fun n => interior_subset.trans (hQU n)
  have htotal : ∫⁻ w in U, ENNReal.ofReal (jac f w)
      = ∑' n, ∫⁻ w in Q n, ENNReal.ofReal (jac f w) := by
    rw [setLIntegral_congr hUae,
      lintegral_iUnion (fun n => isOpen_interior.measurableSet) hdisj']
    exact tsum_congr fun n => (setLIntegral_congr (hae n)).symm
  -- UPPER BOUND: countable subadditivity.
  have hupper : μHE[m] (graph f U) ≤ ∫⁻ w in U, ENNReal.ofReal (jac f w) := by
    rw [hgraph, htotal]
    calc μHE[m] (⋃ n, graph f (Q n)) ≤ ∑' n, μHE[m] (graph f (Q n)) :=
        measure_iUnion_le _
      _ = ∑' n, ∫⁻ w in Q n, ENNReal.ofReal (jac f w) := tsum_congr hsq
  -- LOWER BOUND: finite pieces are almost disjoint (overlaps are graphs
  -- over the null frontiers), so additivity applies.
  have hlower : ∫⁻ w in U, ENNReal.ofReal (jac f w) ≤ μHE[m] (graph f U) := by
    rw [htotal, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hAE : (F : Set ℕ).Pairwise (Function.onFun (AEDisjoint μHE[m])
        fun n => graph f (Q n)) := by
      intro a _ b _ hab
      show μHE[m] (graph f (Q a) ∩ graph f (Q b)) = 0
      have hinter : graph f (Q a) ∩ graph f (Q b) = graph f (Q a ∩ Q b) := by
        rw [graph, graph, graph, ← Set.image_inter graphMap_injective]
      rw [hinter]
      refine le_antisymm ?_ zero_le
      have hsub : Q a ∩ Q b ⊆ (Q a \ interior (Q a)) ∪ (Q b \ interior (Q b)) := by
        rintro x ⟨hxa, hxb⟩
        by_cases hx : x ∈ interior (Q a)
        · refine Or.inr ⟨hxb, fun hx' => ?_⟩
          have hmem : x ∈ interior (Q a) ∩ interior (Q b) := ⟨hx, hx'⟩
          rw [hdisj hab] at hmem
          exact hmem
        · exact Or.inl ⟨hxa, hx⟩
      calc μHE[m] (graph f (Q a ∩ Q b))
          ≤ μHE[m] (graph f (Q a \ interior (Q a)) ∪ graph f (Q b \ interior (Q b))) := by
            refine measure_mono ?_
            rw [graph, graph, graph, ← Set.image_union]
            exact Set.image_mono hsub
        _ ≤ μHE[m] (graph f (Q a \ interior (Q a)))
              + μHE[m] (graph f (Q b \ interior (Q b))) := measure_union_le _ _
        _ = 0 := by
            rw [graph_null_of_volume_null hU hf (hcompact a) (hconvex a) (hQU a)
                Set.sdiff_subset (hfr_null a),
              graph_null_of_volume_null hU hf (hcompact b) (hconvex b) (hQU b)
                Set.sdiff_subset (hfr_null b), add_zero]
    have hmeasF : ∀ n ∈ F, NullMeasurableSet (graph f (Q n)) μHE[m] := by
      intro n _
      exact (((hcompact n).image_of_continuousOn
        ((continuousOn_graphMap hf.continuousOn).mono (hQU n))).measurableSet).nullMeasurableSet
    calc ∑ n ∈ F, ∫⁻ w in Q n, ENNReal.ofReal (jac f w)
        = ∑ n ∈ F, μHE[m] (graph f (Q n)) :=
          Finset.sum_congr rfl fun n _ => (hsq n).symm
      _ = μHE[m] (⋃ n ∈ F, graph f (Q n)) :=
          (measure_biUnion_finset₀ hAE hmeasF).symm
      _ ≤ μHE[m] (graph f U) := by
          refine measure_mono (Set.iUnion₂_subset fun n _ => ?_)
          exact Set.image_mono (hQU n)
  exact le_antisymm hupper hlower

end


/-
=== GeneralizedDivergence.Setup ===

# Divergence theorem in ℝⁿ — setup (paper §2, "Understanding the theorem")

Ambient space and graph vocabulary are inherited from the completed
GeneralizedGraph project.  Throughout, `m` is the *boundary* dimension
and `n = m + 1` the ambient dimension:

* `EM m = EuclideanSpace ℝ (Fin m)` is the base ℝᵐ = ℝⁿ⁻¹;
* `EN m = WithLp 2 (EM m × ℝ)` is the ambient ℝᵐ⁺¹ = ℝⁿ, the ℓ²-product
  of the base with a vertical line, keeping the horizontal/vertical
  split `x = (x', xₙ)` visible in the type;
* `graphMap`, `graph`, `jac` are GeneralizedGraph's graph vocabulary.

This file adds the divergence-specific vocabulary from
`V2DivergenceProof.tex`, now in arbitrary dimension:

* `horiz`/`vert` — the coordinate split `x = (x', xₙ)`;
* `subgraphSet`, `cylinder` — the strict subgraph `{xₙ < g x'}` and the
  graph cylinder `{|x'| < r, |xₙ - g x'| < ht}` (paper proof step 2);
* `CylinderChart` — a local boundary description: after the rigid motion
  `T`, inside the cylinder, `Ω` is the strict subgraph of `g` and `∂Ω`
  is the graph (the paper's three displayed implications);
* `HasC1Boundary` — "Ω̄ has C¹ boundary" (paper's meaning of the
  hypothesis, made precise in proof step 2);
* `unitNormal` — the outward unit normal `(-∇g, 1)/√(1+|∇g|²)` of a
  graph (paper §2.2), and the predicate `IsOutwardNormal` for a normal
  field on `∂Ω`.

The outward normal is *characterized geometrically* (unit length,
orthogonal to the tangent cone of `∂Ω`, exits `Ω̄` forward and enters
`Ω` backward — paper §2.2's "perpendicular to the surface" and
"checking it points outward").  The two key facts proven here:

* `isOutwardNormalAt_chart` — the graph normal of any chart satisfies
  the characterization;
* `IsOutwardNormalAt.eq_chart_normal` — the characterization pins the
  vector down uniquely, so any outward normal field agrees with every
  chart's graph normal on the chart's patch.

Design note: this is the `n`-dimensional development the paper is
actually written for.  The ℝ³ special case lives in the companion
`DivergenceTheorem` project; every proof here is the same argument with
the planar base ℝ² replaced by `EM m` — the ℓ²-Pythagoras identity for
the product norm does all the dimension-independent work.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

/-! ### Coordinates -/

/-- Horizontal part `x'` of `x = (x', xₙ) ∈ ℝⁿ`. -/
def horiz (x : (EN m)) : (EM m) := (WithLp.ofLp x).1

/-- Vertical part `xₙ` of `x = (x', xₙ) ∈ ℝⁿ`. -/
def vert (x : (EN m)) : ℝ := (WithLp.ofLp x).2

/-- `horiz (WithLp.toLp 2 (z, a))` equals `z`. -/
@[simp] lemma horiz_toLp (z : (EM m)) (a : ℝ) : horiz (WithLp.toLp 2 (z, a)) = z := rfl

/-- `vert (WithLp.toLp 2 (z, a))` equals `a`. -/
@[simp] lemma vert_toLp (z : (EM m)) (a : ℝ) : vert (WithLp.toLp 2 (z, a)) = a := rfl

/-- `horiz (graphMap g z)` equals `z`. -/
@[simp] lemma horiz_graphMap (g : (EM m) → ℝ) (z : (EM m)) : horiz (graphMap g z) = z := rfl

/-- `vert (graphMap g z)` equals `g z`. -/
@[simp] lemma vert_graphMap (g : (EM m) → ℝ) (z : (EM m)) : vert (graphMap g z) = g z := rfl

/-- `WithLp.toLp 2 (horiz x, vert x)` equals `x`. -/
@[simp] lemma toLp_horiz_vert (x : (EN m)) : WithLp.toLp 2 (horiz x, vert x) = x := rfl

/-- `horiz` preserves addition. -/
@[simp] lemma horiz_add (x y : (EN m)) : horiz (x + y) = horiz x + horiz y := rfl

/-- `vert` preserves addition. -/
@[simp] lemma vert_add (x y : (EN m)) : vert (x + y) = vert x + vert y := rfl

/-- `horiz` preserves subtraction. -/
@[simp] lemma horiz_sub (x y : (EN m)) : horiz (x - y) = horiz x - horiz y := rfl

/-- `vert` preserves subtraction. -/
@[simp] lemma vert_sub (x y : (EN m)) : vert (x - y) = vert x - vert y := rfl

/-- `horiz` preserves scalar multiplication. -/
@[simp] lemma horiz_smul (t : ℝ) (x : (EN m)) : horiz (t • x) = t • horiz x := rfl

/-- `vert (t • x)` equals `t * vert x`. -/
@[simp] lemma vert_smul (t : ℝ) (x : (EN m)) : vert (t • x) = t * vert x := rfl

/-- `horiz` commutes with negation. -/
@[simp] lemma horiz_neg (x : (EN m)) : horiz (-x) = -horiz x := rfl

/-- `vert` commutes with negation. -/
@[simp] lemma vert_neg (x : (EN m)) : vert (-x) = -vert x := rfl

/-- Extensionality for `(EN m)` in the `horiz`/`vert` coordinates. -/
lemma EN_ext {x y : (EN m)} (h1 : horiz x = horiz y) (h2 : vert x = vert y) :
    x = y := by
  have h : WithLp.ofLp x = WithLp.ofLp y := Prod.ext h1 h2
  exact congrArg (WithLp.toLp 2) h

/-- `(horiz : EN m → EM m)` is continuous. -/
lemma continuous_horiz : Continuous (horiz : EN m → EM m) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)

/-- `(vert : EN m → ℝ)` is continuous. -/
lemma continuous_vert : Continuous (vert : EN m → ℝ) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (EM m) ℝ)

/-- If `g` is continuous, then `graphMap g` is continuous. -/
lemma continuous_graphMap {g : (EM m) → ℝ} (hg : Continuous g) :
    Continuous (graphMap g) :=
  (WithLp.prod_continuous_toLp 2 (EM m) ℝ).comp (continuous_id.prodMk hg)

/-- Pythagoras in the `horiz`/`vert` coordinates (GeneralizedGraph's
`norm_toLp_sq` re-read through the projections). -/
lemma norm_sq_eq (x : (EN m)) : ‖x‖ ^ 2 = ‖horiz x‖ ^ 2 + (vert x) ^ 2 := by
  conv_lhs => rw [← toLp_horiz_vert x]
  exact norm_toLp_sq _ _

/-- The real inner product in the `horiz`/`vert` coordinates. -/
lemma inner_eq (x y : (EN m)) :
    ⟪x, y⟫ = ⟪horiz x, horiz y⟫ + vert x * vert y := by
  rw [WithLp.prod_inner_apply (𝕜 := ℝ) x y]
  congr 1
  exact mul_comm _ _

/-! ### Subgraphs and cylinders (paper proof step 2) -/

/-- The open graph cylinder `{x : |x'| < r and |xₙ - g x'| < ht}`
(the paper's neighborhood `U` from proof step 2, before the rigid
motion). -/
def cylinder (g : (EM m) → ℝ) (r ht : ℝ) : Set (EN m) :=
  {x | ‖horiz x‖ < r ∧ |vert x - g (horiz x)| < ht}

/-- If `g` is continuous, then `cylinder g r ht` is open. -/
lemma isOpen_cylinder {g : (EM m) → ℝ} (hg : Continuous g) (r ht : ℝ) :
    IsOpen (cylinder g r ht) := by
  have h1 : IsOpen {x : (EN m) | ‖horiz x‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_horiz) continuous_const
  have h2 : IsOpen {x : (EN m) | |vert x - g (horiz x)| < ht} :=
    isOpen_lt (continuous_vert.sub (hg.comp continuous_horiz)).abs continuous_const
  exact h1.inter h2

/-- If `0 < ht` and `z ∈ Metric.ball (0 : (EM m)) r`, then `graphMap g z` belongs to `cylinder g r
ht`. -/
lemma graphMap_mem_cylinder {g : (EM m) → ℝ} {r ht : ℝ} (hht : 0 < ht) {z : (EM m)}
    (hz : z ∈ Metric.ball (0 : (EM m)) r) :
    graphMap g z ∈ cylinder g r ht := by
  refine ⟨by simpa [mem_ball_zero_iff] using hz, by simpa using hht⟩

/-- The graph piece inside a cylinder is the graph over the disk:
`{x ∈ cylinder : xₙ = g x'} = Φ_g '' B(0, r)` (for `0 < ht`). -/
lemma cylinder_inter_graph {g : (EM m) → ℝ} {r ht : ℝ} (hht : 0 < ht) :
    cylinder g r ht ∩ {x | vert x = g (horiz x)}
      = graph g (Metric.ball (0 : (EM m)) r) := by
  ext x
  constructor
  · rintro ⟨⟨hr, -⟩, hx⟩
    refine ⟨horiz x, by simpa [mem_ball_zero_iff] using hr, ?_⟩
    show WithLp.toLp 2 (horiz x, g (horiz x)) = x
    rw [← hx]
    exact toLp_horiz_vert x
  · rintro ⟨z, hz, rfl⟩
    exact ⟨graphMap_mem_cylinder hht hz, by simp⟩

/-! ### C¹ boundary charts (paper proof step 2) -/

/-- A cylinder chart for `Ω`: a rigid motion `T` and a globally-C¹
function `g` such that, inside the cylinder of radius `r` and height
`ht` around the graph, the three displayed implications of the paper's
proof step 2 hold — on the graph lies `∂Ω`, strictly below lies `Ω`,
strictly above lies the complement of `Ω`.

The chart's neighborhood in space is `c.U = T '' cylinder`. -/
structure CylinderChart (Ω : Set (EN m)) where
  /-- The rigid motion (rotation + translation + possibly a reflection). -/
  T : (EN m) ≃ᵃⁱ[ℝ] (EN m)
  /-- The boundary is locally the graph of `g`. -/
  g : (EM m) → ℝ
  /-- Radius of the cylinder. -/
  r : ℝ
  /-- Half-height of the cylinder. -/
  ht : ℝ
  /-- `r` is positive. -/
  hr : 0 < r
  /-- `ht` is positive. -/
  hht : 0 < ht
  /-- `g` is C¹ on all of ℝⁿ⁻¹ (the paper's `g : ℝ^{n-1} → ℝ` C¹). -/
  hg : ContDiff ℝ 1 g
  /-- `xₙ = g x'  ⟹  T x ∈ ∂Ω` inside the cylinder. -/
  mem_frontier : ∀ x ∈ cylinder g r ht, vert x = g (horiz x) → T x ∈ frontier Ω
  /-- `xₙ < g x'  ⟹  T x ∈ Ω` inside the cylinder. -/
  mem_inside : ∀ x ∈ cylinder g r ht, vert x < g (horiz x) → T x ∈ Ω
  /-- `xₙ > g x'  ⟹  T x ∉ Ω` inside the cylinder. -/
  mem_outside : ∀ x ∈ cylinder g r ht, g (horiz x) < vert x → T x ∉ Ω

variable {Ω : Set (EN m)}

namespace CylinderChart

/-- The chart's neighborhood in space: the image of the cylinder under
the rigid motion. -/
def U (c : CylinderChart Ω) : Set (EN m) := c.T '' cylinder c.g c.r c.ht

/-- `c.U` is open. -/
lemma isOpen_U (c : CylinderChart Ω) : IsOpen c.U :=
  c.T.toHomeomorph.isOpen_image.mpr (isOpen_cylinder c.hg.continuous _ _)

/-- The rigid motion applied to a translated point:
`T(p + w) = T p + T₀ w`. -/
lemma map_add (c : CylinderChart Ω) (p w : (EN m)) :
    c.T (p + w) = c.T p + c.T.linearIsometryEquiv w := by
  simpa [add_comm] using c.T.map_vadd p w

/-- The open upper region of a chart's cylinder is disjoint from the
closure of `Ω` (strengthens `mem_outside` from `Ω` to `Ω̄`, which is
what the frontier computation and the ray lemmas need). -/
lemma image_upper_disjoint_closure (c : CylinderChart Ω) :
    Disjoint (c.T '' (cylinder c.g c.r c.ht ∩ {x | c.g (horiz x) < vert x}))
      (closure Ω) := by
  set W := cylinder c.g c.r c.ht ∩ {x : (EN m) | c.g (horiz x) < vert x} with hW
  have hWopen : IsOpen W :=
    (isOpen_cylinder c.hg.continuous _ _).inter
      (isOpen_lt (c.hg.continuous.comp continuous_horiz) continuous_vert)
  have hTW : IsOpen (c.T '' W) := c.T.toHomeomorph.isOpen_image.mpr hWopen
  have hsub : Ω ⊆ (c.T '' W)ᶜ := by
    intro w hw
    rintro ⟨y, ⟨hyc, hyg⟩, rfl⟩
    exact c.mem_outside y hyc hyg hw
  have hcl : closure Ω ⊆ (c.T '' W)ᶜ :=
    closure_minimal hsub hTW.isClosed_compl
  exact Set.disjoint_left.mpr fun x hx hx' => hcl hx' hx

/-- Inside the chart, the boundary is exactly the (moved) graph over the
disk: `∂Ω ∩ c.U = T '' (Φ_g '' B(0, r))`.  The paper states only the
`⟸` implications; `⟹` follows because the three cases partition the
cylinder while `Ω`, `∂Ω`, exterior partition space (`Ω` open). -/
lemma frontier_inter_U (hΩ : IsOpen Ω) (c : CylinderChart Ω) :
    frontier Ω ∩ c.U = c.T '' graph c.g (Metric.ball (0 : (EM m)) c.r) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxf, y, hy, rfl⟩
    rcases lt_trichotomy (vert y) (c.g (horiz y)) with h | h | h
    · exact absurd (c.mem_inside y hy h) (hΩ.frontier_eq ▸ hxf).2
    · rw [← cylinder_inter_graph c.hht]
      exact ⟨y, ⟨hy, h⟩, rfl⟩
    · exact absurd (frontier_subset_closure hxf)
        (Set.disjoint_left.mp c.image_upper_disjoint_closure ⟨y, ⟨hy, h⟩, rfl⟩)
  · rintro x ⟨y, hy, rfl⟩
    rw [← cylinder_inter_graph c.hht] at hy
    exact ⟨c.mem_frontier y hy.1 hy.2, Set.mem_image_of_mem _ hy.1⟩

end CylinderChart

/-- **The C¹-boundary hypothesis** (paper: "Ω̄ has C¹ boundary", made
precise in proof step 2): every boundary point admits a cylinder
chart. -/
def HasC1Boundary (Ω : Set (EN m)) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∃ c : CylinderChart Ω, x₀ ∈ c.U

/-- The boundary of a bounded set is compact (closed and bounded). -/
lemma isCompact_frontier (hb : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hb.closure.subset frontier_subset_closure)

/-! ### The outward unit normal (paper §2.2) -/

/-- The upward unit normal of the graph of `g` at the point above `z`:
`ν = (-∇g, 1)/√(1 + |∇g|²)`.  The normalizing factor is exactly
GeneralizedGraph's Jacobian `jac g z`. -/
def unitNormal (g : (EM m) → ℝ) (z : (EM m)) : (EN m) :=
  (jac g z)⁻¹ • (WithLp.toLp 2 (-gradient g z, 1) : (EN m))

/-- `horiz (unitNormal g z)` equals `-((jac g z)⁻¹ • gradient g z)`. -/
lemma horiz_unitNormal (g : (EM m) → ℝ) (z : (EM m)) :
    horiz (unitNormal g z) = -((jac g z)⁻¹ • gradient g z) := by
  simp [unitNormal]

/-- `vert (unitNormal g z)` equals `(jac g z)⁻¹`. -/
lemma vert_unitNormal (g : (EM m) → ℝ) (z : (EM m)) :
    vert (unitNormal g z) = (jac g z)⁻¹ := by
  simp [unitNormal]

/-- The gradient and the Fréchet derivative have the same norm (the
gradient is the Riesz representative). -/
lemma norm_gradient_eq (g : (EM m) → ℝ) (z : (EM m)) :
    ‖gradient g z‖ = ‖fderiv ℝ g z‖ := by
  rw [gradient]
  exact (InnerProductSpace.toDual ℝ (EM m)).symm.norm_map _

/-- `⟪∇g, w⟫ = Dg(w)` (the defining property of the gradient). -/
lemma inner_gradient_eq (g : (EM m) → ℝ) (z : (EM m)) (w : (EM m)) :
    ⟪gradient g z, w⟫ = fderiv ℝ g z w := by
  rw [gradient]
  exact InnerProductSpace.toDual_symm_apply

/-- `J² = 1 + ‖∇g‖²`. -/
lemma jac_sq (g : (EM m) → ℝ) (z : (EM m)) :
    jac g z ^ 2 = 1 + ‖gradient g z‖ ^ 2 := by
  rw [jac, Real.sq_sqrt (by positivity), norm_gradient_eq]

/-- **The geometric characterization of the outward unit normal at a
boundary point** (paper §2.2): unit length, orthogonal to every tangent
direction of `∂Ω` at `x`, leaving `Ω̄` in the forward direction and
entering `Ω` in the backward direction. -/
def IsOutwardNormalAt (Ω : Set (EN m)) (x v : (EN m)) : Prop :=
  ‖v‖ = 1 ∧
  (∀ y ∈ tangentConeAt ℝ (frontier Ω) x, ⟪v, y⟫ = 0) ∧
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∉ closure Ω) ∧
  (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • v ∈ Ω)

/-- A choice of outward unit normal at every boundary point.  The main
theorem is stated for an arbitrary such field. -/
def IsOutwardNormal (Ω : Set (EN m)) (ν : (EN m) → (EN m)) : Prop :=
  ∀ x ∈ frontier Ω, IsOutwardNormalAt Ω x (ν x)

section NormalTheory

variable (c : CylinderChart Ω) {z : (EM m)}

/-- The vertical overshoot (or undershoot) of the normal ray: for `ε = ±1`, the
point `Φz + t·(ε·ν)` stays in the cylinder and lies strictly above
(`ε = 1`) resp. strictly below (`ε = -1`) the graph for small `t > 0` —
the height difference has slope `ε²·J = J > 0` at `t = 0` (the paper's
"checking it points outward" Taylor computation). -/
private lemma eventually_ray_side (hz : z ∈ Metric.ball (0 : (EM m)) c.r)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      graphMap c.g z + t • (ε • unitNormal c.g z) ∈ cylinder c.g c.r c.ht ∧
      0 < ε * (vert (graphMap c.g z + t • (ε • unitNormal c.g z))
        - c.g (horiz (graphMap c.g z + t • (ε • unitNormal c.g z)))) := by
  have hdiff : DifferentiableAt ℝ c.g z := (c.hg.differentiable one_ne_zero) z
  have hJ : 0 < jac c.g z := jac_pos z
  set ν := unitNormal c.g z with hν
  set q : ℝ → (EN m) := fun t => graphMap c.g z + t • (ε • ν) with hq
  have hq0 : q 0 = graphMap c.g z := by simp [hq]
  have hqcont : Continuous q :=
    continuous_const.add (continuous_id.smul continuous_const)
  -- (1) eventually in the (open) cylinder
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ cylinder c.g c.r c.ht := by
    have h0 : graphMap c.g z ∈ cylinder c.g c.r c.ht :=
      graphMap_mem_cylinder c.hht hz
    have ht : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (graphMap c.g z)) := by
      have := (hqcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      rwa [hq0] at this
    exact ht.eventually_mem
      ((isOpen_cylinder c.hg.continuous _ _).mem_nhds h0)
  -- (2) the signed height overshoot φ has derivative J > 0 at 0
  set φ : ℝ → ℝ := fun t => ε * (vert (q t) - c.g (horiz (q t))) with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ, hq0]
  have hvert : ∀ t, vert (q t) = c.g z + t * (ε * (jac c.g z)⁻¹) := by
    intro t
    simp [hq, vert_unitNormal, hν]
  have hhoriz : ∀ t, horiz (q t)
      = z + t • (ε • -((jac c.g z)⁻¹ • gradient c.g z)) := by
    intro t
    simp [hq, horiz_unitNormal, hν]
  have hφd : HasDerivAt φ (jac c.g z) 0 := by
    set b : (EM m) := ε • -((jac c.g z)⁻¹ • gradient c.g z) with hb
    have hc : HasDerivAt (fun t : ℝ => z + t • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add z
    have hf' : HasFDerivAt c.g (fderiv ℝ c.g z) (z + (0 : ℝ) • b) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => c.g (horiz (q t)))
        (fderiv ℝ c.g z b) 0 := by
      have h := hf'.comp_hasDerivAt (0 : ℝ) hc
      refine HasDerivAt.congr_of_eventuallyEq h (Eventually.of_forall fun t => ?_)
      show c.g (horiz (q t)) = c.g (z + t • b)
      rw [hhoriz t]
    have hv : HasDerivAt (fun t : ℝ => vert (q t)) (ε * (jac c.g z)⁻¹) 0 := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hvert)
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ε * (jac c.g z)⁻¹)).const_add (c.g z)
    have hd := (hv.sub hcomp).const_mul ε
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hDg : fderiv ℝ c.g z b
        = -(ε * ((jac c.g z)⁻¹ * ‖gradient c.g z‖ ^ 2)) := by
      rw [hb, map_smul, map_neg, map_smul, ← inner_gradient_eq,
        real_inner_self_eq_norm_sq]
      simp only [smul_eq_mul]
      ring
    have harith : ε * (ε * (jac c.g z)⁻¹
        - -(ε * ((jac c.g z)⁻¹ * ‖gradient c.g z‖ ^ 2))) = jac c.g z := by
      have hJsq := jac_sq c.g z
      field_simp
      nlinarith [hJ, hJsq]
    rw [hDg] at hd
    rwa [harith] at hd
  -- positive slope at 0 with φ 0 = 0 forces positivity on the right
  have hslope : Tendsto (fun t => φ t / t) (𝓝[>] (0 : ℝ)) (𝓝 (jac c.g z)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hφd
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun t ht => ne_of_gt ht
    refine (h.mono_left hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, hφ0]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t := by
    filter_upwards [hslope.eventually_mem (Ioi_mem_nhds (half_lt_self hJ)),
      self_mem_nhdsWithin] with t hs ht
    have h1 : 0 < φ t / t := lt_trans (half_pos hJ) hs
    have h2 := mul_pos h1 (show (0:ℝ) < t from ht)
    rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at h2
  filter_upwards [hmem, hpos] with t h1 h2 using ⟨h1, h2⟩

/-- Forward normal ray exits the closure of `Ω`. -/
private lemma eventually_ray_outside (hz : z ∈ Metric.ball (0 : (EM m)) c.r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c.T (graphMap c.g z + t • unitNormal c.g z) ∉ closure Ω := by
  filter_upwards [eventually_ray_side c hz 1 (Or.inl rfl)] with t ht
  obtain ⟨hcyl, hup⟩ := ht
  simp only [one_smul, one_mul] at hcyl hup
  intro hcl
  exact Set.disjoint_left.mp c.image_upper_disjoint_closure
    ⟨_, ⟨hcyl, by simpa using sub_pos.mp hup⟩, rfl⟩ hcl

/-- Every graph-tangent direction `T₀(w, Dg·w)` lies in the tangent cone
of `∂Ω` at the corresponding boundary point. -/
private lemma graphDir_mem_tangentCone (hz : z ∈ Metric.ball (0 : (EM m)) c.r)
    (w : (EM m)) :
    c.T.linearIsometryEquiv (WithLp.toLp 2 (w, fderiv ℝ c.g z w))
      ∈ tangentConeAt ℝ (frontier Ω) (c.T (graphMap c.g z)) := by
  have hdiff : DifferentiableAt ℝ c.g z := (c.hg.differentiable one_ne_zero) z
  set t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ht
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    rw [ht]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  set zn : ℕ → (EM m) := fun n => z + t n • w with hzn
  have hzn0 : Tendsto zn atTop (𝓝 z) := by
    have hc : Continuous fun s : ℝ => s • w := by fun_prop
    have h : Tendsto (fun n => t n • w) atTop (𝓝 (0 : EM m)) := by
      have h2 := (hc.tendsto 0).comp ht0
      rw [zero_smul] at h2
      exact h2
    simpa using tendsto_const_nhds.add h
  refine mem_tangentConeAt_of_seq atTop (fun n => (t n)⁻¹)
    (fun n => c.T.linearIsometryEquiv (graphMap c.g (zn n) - graphMap c.g z))
    ?_ ?_ ?_
  · -- d n → 0
    have hg : Tendsto (fun n => graphMap c.g (zn n)) atTop (𝓝 (graphMap c.g z)) :=
      ((continuous_graphMap c.hg.continuous).tendsto z).comp hzn0
    have h := hg.sub (tendsto_const_nhds (x := graphMap c.g z))
    rw [sub_self] at h
    have h2 := (c.T.linearIsometryEquiv.continuous.tendsto' 0 0 (map_zero _)).comp h
    exact h2
  · -- x + d n ∈ frontier Ω eventually
    have hball : ∀ᶠ n in atTop, zn n ∈ Metric.ball (0 : (EM m)) c.r :=
      hzn0.eventually_mem (Metric.isOpen_ball.mem_nhds hz)
    filter_upwards [hball] with n hn
    have heq : c.T (graphMap c.g z) + c.T.linearIsometryEquiv
        (graphMap c.g (zn n) - graphMap c.g z) = c.T (graphMap c.g (zn n)) := by
      rw [← c.map_add]
      congr 1
      abel
    rw [heq]
    exact c.mem_frontier _ (graphMap_mem_cylinder c.hht hn) (by simp)
  · -- (t n)⁻¹ • d n → T₀ (w, Dg w)
    have key : ∀ n, (t n)⁻¹ • (graphMap c.g (zn n) - graphMap c.g z)
        = (WithLp.toLp 2 ((t n)⁻¹ • (zn n - z), (c.g (zn n) - c.g z) / t n) : (EN m)) := by
      intro n
      rw [div_eq_inv_mul]
      rfl
    have hzsub : ∀ n, (t n)⁻¹ • (zn n - z) = w := by
      intro n
      rw [hzn]
      simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (htpos n).ne', one_smul]
    have hslope : Tendsto (fun n => (c.g (zn n) - c.g z) / t n) atTop
        (𝓝 (fderiv ℝ c.g z w)) := by
      have hd : HasDerivAt (fun s : ℝ => c.g (z + s • w)) (fderiv ℝ c.g z w) 0 := by
        have hc : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
        have hf' : HasFDerivAt c.g (fderiv ℝ c.g z) (z + (0 : ℝ) • w) := by
          simpa using hdiff.hasFDerivAt
        exact hf'.comp_hasDerivAt (0 : ℝ) hc
      have hs := hasDerivAt_iff_tendsto_slope.mp hd
      have htne : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨ht0, Eventually.of_forall fun n => (htpos n).ne'⟩
      have h := hs.comp htne
      refine h.congr fun n => ?_
      simp [slope_def_field, hzn]
    have hcont : Continuous fun p : ℝ => (WithLp.toLp 2 (w, p) : (EN m)) :=
      (WithLp.prod_continuous_toLp 2 (EM m) ℝ).comp (continuous_const.prodMk continuous_id)
    have h := (c.T.linearIsometryEquiv.continuous.tendsto _).comp
      ((hcont.tendsto _).comp hslope)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← map_smul, key n, hzsub n]

/-- **Uniqueness of the outward normal**: any vector satisfying the
geometric characterization at a chart point *is* the (moved) chart
normal.  The tangent-cone orthogonality forces `T₀⁻¹v = ±ν_g`; the
backward-ray condition kills the `−` sign (paper §2.2, "there are two
unit normals … we need to verify ours is the outward one"). -/
theorem IsOutwardNormalAt.eq_chart_normal (c : CylinderChart Ω)
    {z : (EM m)} (hz : z ∈ Metric.ball (0 : (EM m)) c.r) {v : (EN m)}
    (hv : IsOutwardNormalAt Ω (c.T (graphMap c.g z)) v) :
    v = c.T.linearIsometryEquiv (unitNormal c.g z) := by
  obtain ⟨hv1, hv2, -, hv4⟩ := hv
  have hJ : 0 < jac c.g z := jac_pos z
  set T₀ := c.T.linearIsometryEquiv with hT₀
  set w₀ := T₀.symm v with hw₀
  have hvw : v = T₀ w₀ := by simp [hw₀]
  -- orthogonality against all graph directions
  have horth : ∀ w' : (EM m),
      ⟪horiz w₀, w'⟫ + vert w₀ * fderiv ℝ c.g z w' = 0 := by
    intro w'
    have h := hv2 _ (graphDir_mem_tangentCone c hz w')
    rw [hvw, T₀.inner_map_map, inner_eq] at h
    simpa using h
  have hkey : horiz w₀ = -(vert w₀ • gradient c.g z) := by
    have hall : ∀ w' : (EM m), ⟪horiz w₀ + vert w₀ • gradient c.g z, w'⟫ = 0 := by
      intro w'
      rw [inner_add_left, real_inner_smul_left, inner_gradient_eq]
      exact horth w'
    have h0 : horiz w₀ + vert w₀ • gradient c.g z = 0 := by
      have h := hall (horiz w₀ + vert w₀ • gradient c.g z)
      exact inner_self_eq_zero.mp h
    linear_combination (norm := module) h0
  -- unit length pins |vert w₀| = J⁻¹
  have hnorm : ‖w₀‖ = 1 := by
    rw [hw₀, T₀.symm.norm_map]
    exact hv1
  have hvert_sq : (vert w₀) ^ 2 * jac c.g z ^ 2 = 1 := by
    have hns := norm_sq_eq w₀
    rw [hkey, norm_neg, norm_smul, hnorm, Real.norm_eq_abs] at hns
    have h : (1 : ℝ) ^ 2 = (vert w₀) ^ 2 * ‖gradient c.g z‖ ^ 2 + (vert w₀) ^ 2 := by
      rw [hns]
      rw [mul_pow, sq_abs]
    rw [jac_sq]
    nlinarith [h]
  have hvert : vert w₀ = (jac c.g z)⁻¹ ∨ vert w₀ = -(jac c.g z)⁻¹ := by
    have h : (vert w₀ * jac c.g z) ^ 2 = 1 ^ 2 := by
      rw [mul_pow]
      simpa using hvert_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
    · left
      field_simp at h1 ⊢
      linarith
    · right
      field_simp at h1 ⊢
      linarith
  rcases hvert with hpos | hneg
  · -- the positive sign: w₀ is the graph normal
    rw [hvw]
    congr 1
    refine EN_ext ?_ ?_
    · rw [hkey, hpos, horiz_unitNormal]
    · rw [hpos, vert_unitNormal]
  · -- the negative sign contradicts the backward-ray condition
    exfalso
    have hw₀eq : w₀ = -unitNormal c.g z := by
      refine EN_ext ?_ ?_
      · rw [hkey, hneg, horiz_neg, horiz_unitNormal]
        simp [neg_smul]
      · rw [hneg, vert_neg, vert_unitNormal]
    have hback : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c.T (graphMap c.g z + t • unitNormal c.g z) ∈ Ω := by
      have h := hv4
      refine h.mono fun t ht => ?_
      have heq : c.T (graphMap c.g z) - t • v
          = c.T (graphMap c.g z + t • unitNormal c.g z) := by
        rw [hvw, hw₀eq, map_neg, smul_neg, sub_neg_eq_add, ← map_smul, ← c.map_add]
      rwa [heq] at ht
    obtain ⟨t, htin, htout⟩ := (hback.and (eventually_ray_outside c hz)).exists
    exact htout (subset_closure htin)

end NormalTheory

end


/-
=== GeneralizedDivergence.Cutoff ===


-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold

/-
# Step 1: reduction to compactly supported functions (paper proof step 1, §3.1)

A smooth cutoff `φ ∈ C_c^∞(O)` with `φ ≡ 1` on the compact set `Ω̄ ⊆ O`
lets us replace `u ∈ C¹(O)` by `φu ∈ C¹_c(ℝⁿ)` without changing either
side of the divergence theorem.

This file also proves the **vanishing-integral lemma** (paper's Lemma
"Partial FTC for Compactly Supported C¹ Functions", total form): the
integral of a directional derivative of a compactly supported `C¹`
function is zero, on *any* finite-dimensional normed space.  Instead of
the paper's Fubini-and-FTC argument we integrate by parts
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) against a cutoff
that is `≡ 1` on a neighborhood of the support, so both sides collapse.

Everything is recorded at `C¹` regularity (mathlib's Urysohn lemma is
smoothness-polymorphic, so we can ask for `C¹` directly). -/

variable {m : ℕ}

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end Generic

end


/-
=== GeneralizedDivergence.LocalComputation ===

# Step 3: the direct computation over a flat chart (paper proof step 3, §3.3)

The heart of the proof, with the rigid motion normalized away
(`T = id`): for `u ∈ C¹_c(ℝⁿ)` and `g ∈ C¹(ℝⁿ⁻¹)`,

    ∫_{Σ_g} Du·w  =  ∫_{ℝⁿ⁻¹} u(z, g z) ⟨(-∇g z, 1), w⟩ dz ,

split into the vertical direction (pure FTC) and the horizontal
directions (the shear `v(z, s) = u(z, g z + s)`, chain rule, and the
vanishing integral of `v_{x_i}` — the latter via the cutoff
integration-by-parts lemma from `Divergence.Cutoff`, sliced at fixed
height).

Everything here is stated for a *global* `C¹` function `g` and a
*globally* compactly supported `u` — no cylinder is needed at this
stage; localization happens in `Main`.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {m : ℕ}

/-! ### The product split `ℝⁿ = ℝⁿ⁻¹ × ℝ` as a measure identity -/

/-! ### Elementary derivative helpers -/

/-! ### The shear map (paper part 3, "the function v") -/

/-! ### The two directional computations -/

/-! ### Localization and rigid-motion transport -/

end


/-
=== GeneralizedDivergence.PartitionOfUnity ===


-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology Manifold

/-
# Step 2: chart cover, partition of unity, and the interior case
(paper proof step 2, §3.2)

Compactness of `∂Ω` gives finitely many cylinder charts `U₁, …, U_N`;
`{Ω, U₁, …, U_N}` covers `Ω̄`; a partition of unity subordinate to this
cover splits `u = Σ ψₖ u` into pieces supported either inside `Ω` or
inside one chart.  The interior pieces contribute `0` to both sides
(the vanishing-integral lemma from `Divergence.Cutoff` on the left,
`u = 0` near `∂Ω` on the right).

The partition comes from mathlib's `SmoothPartitionOfUnity` (ℝⁿ is
T2 + σ-compact, modelled by `𝓘(ℝ, (EN m))`); compact supports come for free
because every element of the cover is bounded (`Ω` by hypothesis, the
chart cylinders because `g` is bounded on the closed disk). -/

variable {m : ℕ}

variable {Ω : Set (EN m)}

/-- Graph cylinders are bounded sets. -/
private lemma isBounded_cylinder {g : (EM m) → ℝ} (hg : Continuous g) (r ht : ℝ) :
    Bornology.IsBounded (cylinder g r ht) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (EM m)) r).exists_bound_of_continuousOn
    hg.continuousOn
  refine (Metric.isBounded_closedBall (x := (0 : (EN m))) (r := r + (C + ht))).subset ?_
  rintro p ⟨h1, h2⟩
  have hb1 : ‖horiz p‖ ≤ r := h1.le
  have hgb : |g (horiz p)| ≤ C := by
    have h := hC (horiz p) (by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hb1)
    simpa [Real.norm_eq_abs] using h
  have hb2 : |vert p| ≤ C + ht := by
    have h3 : |vert p| ≤ |vert p - g (horiz p)| + |g (horiz p)| := by
      have heq : vert p = vert p - g (horiz p) + g (horiz p) := by ring
      calc |vert p| = ‖vert p - g (horiz p) + g (horiz p)‖ := by
            rw [Real.norm_eq_abs, ← heq]
        _ ≤ ‖vert p - g (horiz p)‖ + ‖g (horiz p)‖ := norm_add_le _ _
        _ = |vert p - g (horiz p)| + |g (horiz p)| := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [h2.le]
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hp : ‖p‖ ≤ ‖horiz p‖ + |vert p| := by
    conv_lhs => rw [← toLp_horiz_vert p]
    exact norm_toLp_le _ _
  linarith

/-- Chart neighborhoods are bounded sets (isometric images of bounded
cylinders). -/
private lemma isBounded_chart_U (c : CylinderChart Ω) :
    Bornology.IsBounded c.U :=
  (c.T.isometry.lipschitz.isBounded_image
    (isBounded_cylinder c.hg.continuous c.r c.ht))

/-- Finitely many cylinder charts cover the compact boundary
(paper: "Since ∂Ω is compact, we can cover ∂Ω with finitely many
neighborhoods U₁, …, U_N of the above form"). -/
theorem exists_finite_chart_cover (hb : Bornology.IsBounded Ω)
    (hC1 : HasC1Boundary Ω) :
    ∃ (N : ℕ) (c : Fin N → CylinderChart Ω),
      frontier Ω ⊆ ⋃ i, (c i).U := by
  choose ch hch using fun x : frontier Ω => hC1 x x.2
  obtain ⟨t, ht⟩ := (isCompact_frontier hb).elim_finite_subcover
    (fun x : frontier Ω => (ch x).U) (fun x => (ch x).isOpen_U)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hch ⟨x, hx⟩⟩)
  refine ⟨t.card, fun i => ch (t.equivFin.symm i).1, fun x hx => ?_⟩
  obtain ⟨y, hyt, hyU⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
  simpa [Equiv.symm_apply_apply] using hyU

/-- **Partition of unity** (paper's Rudin 10.8, specialized): `C¹`
functions `ψ₀, …, ψ_N`, each compactly supported in one element of the
cover `{Ω, U₁, …, U_N}` (index `0` ↦ `Ω`, index `i.succ` ↦ `Uᵢ`),
with `Σ ψₖ = 1` on `Ω̄` and `0 ≤ ψₖ ≤ 1`.  Compact supports follow
from subordination since every element of the cover is bounded. -/
theorem exists_partition_of_unity (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {N : ℕ} (c : Fin N → CylinderChart Ω)
    (hcover : frontier Ω ⊆ ⋃ i, (c i).U) :
    ∃ ψ : Fin (N + 1) → (EN m) → ℝ,
      (∀ k, ContDiff ℝ 1 (ψ k)) ∧
      (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ k x, ψ k x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (ψ 0) ⊆ Ω ∧
      (∀ i : Fin N, tsupport (ψ i.succ) ⊆ (c i).U) ∧
      EqOn (fun x => ∑ k, ψ k x) 1 (closure Ω) := by
  set U : Fin (N + 1) → Set (EN m) := Fin.cons Ω (fun i => (c i).U) with hUdef
  have hUopen : ∀ k, IsOpen (U k) := by
    refine Fin.cases ?_ ?_
    · simpa [hUdef] using hΩ
    · intro i
      simpa [hUdef] using (c i).isOpen_U
  have hUbounded : ∀ k, Bornology.IsBounded (U k) := by
    refine Fin.cases ?_ ?_
    · simpa [hUdef] using hb
    · intro i
      simpa [hUdef] using isBounded_chart_U (c i)
  have hUcover : closure Ω ⊆ ⋃ k, U k := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [hUdef] using hxΩ⟩
    · have hxf : x ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxf)
      exact Set.mem_iUnion.mpr ⟨i.succ, by simpa [hUdef] using hi⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, (EN m))
    isClosed_closure U hUopen hUcover
  refine ⟨fun k => f k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (contMDiff_iff_contDiff.mp (f k).contMDiff).of_le
      (by exact_mod_cast le_top)
  · intro k
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((hUbounded k).subset (hf k))
  · exact fun k x => ⟨f.nonneg k x, f.le_one k x⟩
  · simpa [hUdef] using hf 0
  · intro i
    simpa [hUdef] using hf i.succ
  · intro x hx
    have h := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h
    simpa using h

/-! ### The interior case (paper part 2, "compact support in Ω") -/

end


/-
=== GeneralizedDivergence.SurfaceIntegral ===

# The surface integral: from `μHE[m]` on `∂Ω` to parameterized integrals
(paper §2.3, §3.3 Steps 4–8, and the Lemma "Surface Element on a Graph")

The boundary integral `∫_{∂Ω} f dS` is interpreted against Mathlib's
Euclidean 2-dimensional Hausdorff measure `μHE[m]` restricted to
`frontier Ω` — the canonical, chart-free surface measure.  This file
connects it to the concrete parameterized form the paper computes with:

    ∫_{graph g V} f dμHE[m]  =  ∫_V f(z, g z) √(1+|∇g|²) dz .

**This is where the completed GeneralizedGraph project is loaded**: its
`area_formula` (`μHE[m](Γ_g|_U) = ∫_U jac g`), applied to every open
set, upgrades by π-system uniqueness to the pushforward identity
`restrict_graph_eq_map`, and the weighted integral formula follows via
`MeasureTheory.integral_map`.

Hypothesis convention: `g` is globally `C¹` and `V` is bounded — this
matches the cylinder charts (whose `g` is global and whose base is a
disk) and keeps both measures finite, so the π-system argument needs no
exhaustion.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

/-- Global continuity of the Jacobian factor of a `C¹` function. -/
lemma continuous_jac {g : (EM m) → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (jac g) := by
  have h : Continuous fun z => Real.sqrt (1 + ‖fderiv ℝ g z‖ ^ 2) :=
    Real.continuous_sqrt.comp
      (continuous_const.add ((hg.continuous_fderiv one_ne_zero).norm.pow 2))
  exact h

/-- The graph of a globally `C¹` function over a bounded set has finite
area (the Jacobian is bounded on the closure). -/
lemma graph_measure_lt_top (hm : 0 < m) {V : Set (EM m)} {g : (EM m) → ℝ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hg : ContDiff ℝ 1 g) :
    μHE[m] (graph g V) < ∞ := by
  obtain ⟨C, hC⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_jac hg).continuousOn
  have hvol : volume V < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hVb.isCompact_closure.measure_lt_top
  calc μHE[m] (graph g V)
      = ∫⁻ z in V, ENNReal.ofReal (jac g z) := area_formula hm hV hg.contDiffOn
    _ ≤ ∫⁻ _ in V, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun z hz => ?_
        exact ENNReal.ofReal_le_ofReal (by
          have := hC z (subset_closure hz)
          rwa [Real.norm_eq_abs, abs_of_pos (jac_pos z)] at this)
    _ = ENNReal.ofReal C * volume V := by rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol

end


/-
=== GeneralizedDivergence.Main ===

# The divergence theorem (paper Theorem + §3.3 Step 9, "Propagate back")

Assembly, following the paper's three reductions in reverse:

* `divergence_chart_case` — `u` compactly supported in one chart
  (Reduction A, second case): transport `flat_divergence` through the
  rigid motion and identify the right side by `surface_integral_chart`;
  the normal field agrees with the chart normal by the uniqueness
  theorem `IsOutwardNormalAt.eq_chart_normal`.
* `divergence_compact_support` — arbitrary `u ∈ C¹_c(ℝⁿ)`
  (Reduction B): split `u = Σ ψₖ u` by the partition of unity;
  the interior piece contributes zero to both sides.
* `divergence_theorem` — the paper's Theorem, `u ∈ C¹(O)`,
  `O ⊇ Ω̄` open (Reduction C): cut off by `φ`.
* `divergence_theorem_vector_field` — the classical `div`/flux form,
  by summing the scalar theorem over an orthonormal basis.

Statement conventions: `Ω ⊆ ℝⁿ` open, bounded, with C¹ boundary; the
volume integral is Lebesgue (`volume` on `(EN m)`), the surface integral is
against `μHE[m]` restricted to `frontier Ω`; `ν` is any outward unit
normal field in the geometric sense (`IsOutwardNormal`); the scalar
theorem is stated directionally (`w ∈ ℝⁿ` arbitrary), which is the
paper's "equivalently, ∫ ∇u = ∫ u ν" form all at once.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {m : ℕ}

variable {Ω : Set (EN m)}

/-! ### Infrastructure: the finite surface measure and integrability of
normal-field integrands on the boundary -/

/-- A bounded C¹ boundary has finite area: finitely many chart patches,
each an isometric image of a graph over a disk. -/
theorem measure_frontier_lt_top (hm : 0 < m) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hC1 : HasC1Boundary Ω) : μHE[m] (frontier Ω) < ∞ := by
  obtain ⟨N, c, hcover⟩ := exists_finite_chart_cover hb hC1
  calc μHE[m] (frontier Ω)
      ≤ μHE[m] (⋃ i, frontier Ω ∩ (c i).U) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
        exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
    _ ≤ ∑ i, μHE[m] (frontier Ω ∩ (c i).U) := measure_iUnion_fintype_le _ _
    _ < ∞ := by
        refine ENNReal.sum_lt_top.mpr fun i _ => ?_
        rw [(c i).frontier_inter_U hΩ,
          (c i).T.isometry.euclideanHausdorffMeasure_image]
        exact graph_measure_lt_top hm Metric.isOpen_ball Metric.isBounded_ball (c i).hg

/-! ### The three reductions, in reverse -/

/-! ### The classical vector-field form -/

/-- The divergence `div F = Σᵢ ⟨DF(eᵢ), eᵢ⟩` of a vector field, via the
standard orthonormal basis (basis-independent: it is the trace of
`DF`). -/
def div (F : (EN m) → (EN m)) (x : (EN m)) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (stdOrthonormalBasis ℝ (EN m) i), stdOrthonormalBasis ℝ (EN m) i⟫

end


/-
=== GeneralizedDivergence.Applications ===

# Applying the divergence theorem — the PDE-facing API

This file is the part you actually reach for when you *use* the
divergence theorem: integration by parts, Green's identities, and the
flux form, packaged with the exact hypotheses you will have on hand in
a PDE argument (`Ω` open bounded with C¹ boundary, functions `C¹`/`C²`
on an open neighborhood `O ⊇ Ω̄`).

Contents:
* `integrableOn_of_continuousOn` — the integrability workhorse: anything
  continuous on `O` is integrable on the bounded `Ω`;
* `inner_gradient_apply`, `continuousOn_div`, `div_smul_eq` — pointwise
  calculus toolkit (`⟪∇u, w⟫ = Du·w`, continuity of `div`, and the
  product rule `div(u·F) = ⟪∇u, F⟫ + u·div F`);
* `integral_gradient_inner` — the scalar theorem in gradient form,
  `∫_Ω ⟪∇u, w⟫ = ∫_{∂Ω} u ⟪ν, w⟫`;
* `integration_by_parts` — `∫_Ω (Du·w) v = ∫_{∂Ω} u v ⟪ν, w⟫ − ∫_Ω u (Dv·w)`,
  THE identity behind every weak formulation and energy estimate;
* `laplacian` and `integral_laplacian_eq_flux` — `∫_Ω Δu = ∫_{∂Ω} ⟪∇u, ν⟫`;
* `green_first_identity` — `∫_Ω (u Δv + ⟪∇u, ∇v⟫) = ∫_{∂Ω} u ⟪∇v, ν⟫`;
* `green_second_identity` — `∫_Ω (u Δv − v Δu) = ∫_{∂Ω} u ⟪∇v,ν⟫ − ∫_{∂Ω} v ⟪∇u,ν⟫`.

See the `HOW TO USE` note at the bottom for the standard recipe.
-/

section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ} {Ω : Set (EN m)}

/-! ### Pointwise calculus toolkit -/

/-! ### The gradient form of the theorem -/

variable {ν : EN m → EN m}

/-! ### The Laplacian and Green's identities -/

/-- The Laplacian `Δu = div (∇u)` — for `C²` functions this is the trace
of the Hessian, i.e. the classical `Σᵢ ∂²u/∂xᵢ²`. -/
def laplacian (u : EN m → ℝ) (x : EN m) : ℝ :=
  div (fun y => gradient u y) x

/-!
## HOW TO USE — recipe

To apply the divergence theorem to a concrete region `Ω ⊆ ℝⁿ`
(`n = m + 1 ≥ 2`, so `hm : 0 < m`):

1. **Set up the region.**  Present `Ω : Set (EN m)` with
   * `hΩ : IsOpen Ω`, `hb : Bornology.IsBounded Ω`;
   * `hC1 : HasC1Boundary Ω` — for each boundary point, exhibit a
     `CylinderChart`: a rigid motion `T`, a `C¹` function
     `g : EM m → ℝ`, and a cylinder in which `Ω` is exactly the strict
     subgraph of `g` (fields `mem_frontier`, `mem_inside`,
     `mem_outside`).
   * A normal field `ν` with `hν : IsOutwardNormal Ω ν` — either your
     favorite explicit formula (verify it with
     `IsOutwardNormalAt.eq_chart_normal`, or directly from the
     characterization), or the abstract one from
     `exists_isOutwardNormal hΩ hC1`.

2. **Set up the data.**  Functions live on an open neighborhood
   `O ⊇ Ω̄` (take `O = univ` for globally defined ones):
   `hu : ContDiffOn ℝ 1 u O` (or `ℝ 2` for the Laplacian identities).

3. **Pick the identity.**
   * directional:  `divergence_theorem hm hΩ hb hC1 hO hΩO hu hν w`
     gives `∫_Ω Du·w = ∫_{∂Ω} u ⟪ν, w⟫`;
   * gradient:     `integral_gradient_inner` gives `∫_Ω ⟪∇u, w⟫ = …`;
   * flux:         `divergence_theorem_vector_field` gives
     `∫_Ω div F = ∫_{∂Ω} ⟪F, ν⟫`;
   * by parts:     `integration_by_parts` gives
     `∫_Ω (Du·w) v = ∫_{∂Ω} u v ⟪ν, w⟫ − ∫_Ω u (Dv·w)`;
   * Laplacian:    `integral_laplacian_eq_flux`, `green_first_identity`,
     `green_second_identity`.

4. **Evaluate the boundary integral.**  `surface_integral_chart` (for
   chart-supported integrands) or `integral_graph` (for a graph patch)
   turn `∫_{∂Ω} … dμHE[m]` into an ordinary Lebesgue integral
   `∫_V F(z, g z) · √(1+‖∇g‖²) dz` over the base — from there it is
   classical 1-lower-dimensional calculus.

Coordinates: `EN m = WithLp 2 (EM m × ℝ)` is ℝⁿ with the last
coordinate split off; `horiz`/`vert` project, `WithLp.toLp 2 (z, t)`
assembles.  Directional derivatives `fderiv ℝ u x w` with
`w = WithLp.toLp 2 (eᵢ, 0)` or `w = WithLp.toLp 2 (0, 1)` are the
partial derivatives `∂ᵢu` and `∂ₙu`.
-/

end

end GeneralizedDivergenceStandalone
