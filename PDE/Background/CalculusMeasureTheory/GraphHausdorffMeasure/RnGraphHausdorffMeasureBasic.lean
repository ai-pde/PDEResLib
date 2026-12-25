import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.OrderClosed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# The area formula for C¹ graphs in ℝᵐ⁺¹ — basic layer

First half of `RnGraphHausdorffMeasure` (split only to respect the file-size limit; nothing
was changed): the ambient spaces `EM m`, `EN m`, the graph map and Jacobian factor, the area of
affine graphs, the local bi-Lipschitz area estimate, closed/open cubes and the dyadic
decomposition of open sets. The area formula itself is in `RnGraphHausdorffMeasure`.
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

/-- Euclidean ℝᵐ — the base space over which graphs are taken. -/
abbrev EM : Type := EuclideanSpace ℝ (Fin m)

/-- Euclidean ℝᵐ⁺¹, realized as the ℓ²-product of the base ℝᵐ and a
vertical line ℝ.  Isometric to `EuclideanSpace ℝ (Fin (m+1))`, but the
product form keeps the horizontal/vertical split visible: a point is
`(z, t)` with `z : ℝᵐ` horizontal and `t : ℝ` vertical. -/
abbrev EN : Type := WithLp 2 (EM m × ℝ)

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

lemma jac_pos (z : EM m) : 0 < jac f z :=
  lt_of_lt_of_le one_pos (one_le_jac z)

/-- `J` is continuous on `U`: the derivative of a C¹ function is
continuous on the open set `U`, and `t ↦ √(1 + t²)` is continuous. -/
lemma continuousOn_jac (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (jac f) U := by
  have h : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (continuousOn_const.add (h.norm.pow 2)).sqrt

/-- The Pythagoras identity behind all the local estimates: with the
ℓ²-product norm on `EN m`, `‖Φ z − Φ z'‖² = ‖z − z'‖² + |f z − f z'|²`. -/
lemma norm_graphMap_sub_sq (z z' : EM m) :
    ‖graphMap f z - graphMap f z'‖ ^ 2 = ‖z - z'‖ ^ 2 + (f z - f z') ^ 2 := by
  rw [graphMap_sub, norm_toLp_sq]

/-- **Inequality (1)**: the graph map never decreases distances — the
hypersurface is at least as "spread out" as its shadow in the base. -/
lemma norm_le_norm_graphMap_sub (z z' : EM m) :
    ‖z - z'‖ ≤ ‖graphMap f z - graphMap f z'‖ := by
  rw [graphMap_sub]
  exact norm_fst_le_norm_toLp _ _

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

/- ======================= from Build/Local.lean ======================= -/

/-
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

lemma openCube_subset_closedCube (z₀ : EM m) (s : ℝ) :
    openCube z₀ s ⊆ closedCube z₀ s :=
  fun _z hz i => (hz i).le

lemma isOpen_openCube (z₀ : EM m) (s : ℝ) : IsOpen (openCube z₀ s) := by
  have hrw : openCube z₀ s = ⋂ i, {z : EM m | |z i - z₀ i| < s / 2} := by
    ext z; simp [openCube, Set.mem_iInter]
  rw [hrw]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  have : Continuous fun z : EM m => z i :=
    (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) i))
  fun_prop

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
  rw [measure_sdiff interior_subset measurableSet_interior.nullMeasurableSet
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

private lemma dside_pos (hσ : 0 < σ) (k : ℕ) : 0 < dside σ k := by
  unfold dside; positivity

private lemma dside_le (hσ : 0 < σ) (k : ℕ) : dside σ k ≤ σ := by
  unfold dside
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  nlinarith

private lemma dside_succ (σ : ℝ) (k : ℕ) : dside σ (k + 1) * 2 = dside σ k := by
  unfold dside
  rw [pow_succ]
  field_simp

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

end GeneralizedGraphFull
