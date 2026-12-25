import PDE.Background.CalculusMeasureTheory.GraphHausdorffMeasure.RnGraphHausdorffMeasure

/-!
# The area formula for a C¹ graph over ℝ² — setup and main theorem

The planar instance of the ℝᵐ area formula (`GeneralizedGraphFull`, namespace of
`RnGraphHausdorffMeasure`): the types and definitions below coincide definitionally with the
`m = 2` case (`E2 = EM 2`, `E3 = EN 2`, same `graphMap`, `graph`, `jac`, `closedSquare =
closedCube`), so every result here is a one-line specialization of its ℝᵐ counterpart.

Headline result:
* `area_formula` : the paper's Theorem 1.1,
    mu_HE[2] (Graph f U) = integral over U of sqrt(1 + |Df|^2).

Continued in `R3HausdorffNormalization` (isodiametric inequality, `μH[2] = (4/π)·vol`) and
`R3GraphMeasure` (the area of the sphere).
-/

noncomputable section

open MeasureTheory Measure Module Matrix Set
open scoped RealInnerProductSpace ENNReal NNReal Real

namespace GraphAreaFull

/-
# The area formula for a C¹ graph — setup (paper §1, §7 preamble)

Ambient spaces, the graph map, the Jacobian factor, and the elementary
inequality (1) of the paper: the graph map never decreases distances.

See the skeleton version (`../GraphArea`) for the full design notes.
-/

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean ℝ³, realized as the ℓ²-product of the plane and the line.
Isometric to `EuclideanSpace ℝ (Fin 3)` (see `GraphArea.Sphere.toE3'`),
but the product form keeps the horizontal/vertical split visible. -/
abbrev E3 : Type := WithLp 2 (E2 × ℝ)

/-! ### ℓ²-product norm helpers

Everything in §7 reduces to the Pythagoras identity for the ℓ²-product
norm on `E3`; we record the four forms that get used. -/

/-- Pythagoras for the ℓ²-product: `‖(a, b)‖² = ‖a‖² + b²`. -/
lemma norm_toLp_sq (a : E2) (b : ℝ) :
    ‖(WithLp.toLp 2 (a, b) : E3)‖ ^ 2 = ‖a‖ ^ 2 + b ^ 2 :=
  GeneralizedGraphFull.norm_toLp_sq (m := 2) a b

/-- The horizontal component is no longer than the vector. -/
lemma norm_fst_le_norm_toLp (a : E2) (b : ℝ) :
    ‖a‖ ≤ ‖(WithLp.toLp 2 (a, b) : E3)‖ :=
  GeneralizedGraphFull.norm_fst_le_norm_toLp (m := 2) a b

/-- The vertical component is no longer than the vector. -/
lemma abs_snd_le_norm_toLp (a : E2) (b : ℝ) :
    |b| ≤ ‖(WithLp.toLp 2 (a, b) : E3)‖ :=
  GeneralizedGraphFull.abs_snd_le_norm_toLp (m := 2) a b

/-- The ℓ²-norm is at most the ℓ¹-norm (used for cheap Lipschitz bounds). -/
lemma norm_toLp_le (a : E2) (b : ℝ) :
    ‖(WithLp.toLp 2 (a, b) : E3)‖ ≤ ‖a‖ + |b| :=
  GeneralizedGraphFull.norm_toLp_le (m := 2) a b

variable (f : E2 → ℝ) (U : Set E2)

/-- The graph map `Φ(z) = (z, f z)` (paper §1.1 / §7). -/
def graphMap (z : E2) : E3 := WithLp.toLp 2 (z, f z)

/-- The graph `Γ_f` of `f` over a set `s ⊆ ℝ²` (paper §1.1). -/
def graph (s : Set E2) : Set E3 := graphMap f '' s

/-- The Jacobian factor `J(z) = √(1 + ‖Df z‖²)` (paper §7).
Since `f` is scalar, the operator norm `‖fderiv ℝ f z‖` equals the
Euclidean norm of the gradient, so this is the paper's `√(1 + |∇f|²)`. -/
def jac (z : E2) : ℝ := Real.sqrt (1 + ‖fderiv ℝ f z‖ ^ 2)

variable {f U}

lemma jac_pos (z : E2) : 0 < jac f z :=
  GeneralizedGraphFull.jac_pos (m := 2) z

/-
# Dyadic squares (paper §3.1)

`closedSquare` (the `m = 2` case of `GeneralizedGraphFull.closedCube`), its volume and null
frontier, the dyadic decomposition of open sets (paper Lem 3.3), and the fact that 1-dimensional
Lipschitz images (later: the equator of the sphere) are `μHE[2]`-null.
-/

/-- Closed axis-parallel square with center `z₀` and side `s`
(paper's "square"; sides parallel to the axes).  Built from coordinate
conditions — `Metric.closedBall` in `E2` would be a *disk*. -/
def closedSquare (z₀ : E2) (s : ℝ) : Set E2 :=
  {z | ∀ i, |z i - z₀ i| ≤ s / 2}

/-- Points of the square are within `s√2/2` of the center (paper §3.1);
in fact `diam = s√2`, but only this inclusion is ever used. -/
lemma closedSquare_subset_closedBall (z₀ : E2) {s : ℝ} (hs : 0 ≤ s) :
    closedSquare z₀ s ⊆ Metric.closedBall z₀ (s * Real.sqrt 2 / 2) := by
  have h := GeneralizedGraphFull.closedCube_subset_closedBall (m := 2) z₀ hs
  rwa [Nat.cast_ofNat] at h

/-- `m(Q) = s²` (paper (P1)); via the volume-preserving identification
of `E2` with `Fin 2 → ℝ` and Tonelli for boxes. -/
lemma volume_closedSquare (z₀ : E2) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedSquare z₀ s) = ENNReal.ofReal (s ^ 2) :=
  GeneralizedGraphFull.volume_closedCube (m := 2) z₀ hs

/-- The frontier of a square is volume-null: closed and open squares
have the same (finite) volume `s²`. -/
lemma volume_frontier_closedSquare (z₀ : E2) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedSquare z₀ s \ interior (closedSquare z₀ s)) = 0 :=
  GeneralizedGraphFull.volume_frontier_closedCube (m := 2) z₀ hs

/-- **Paper Lemma 3.3** (dyadic decomposition of open sets): a nonempty
open set is the union of countably many non-overlapping closed dyadic
squares of side at most `σ`, all contained in it. -/
theorem dyadic_decomposition {U : Set E2} (hU : IsOpen U) (hne : U.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ (z : ℕ → E2) (s : ℕ → ℝ),
      (∀ n, 0 < s n ∧ s n ≤ σ ∧ closedSquare (z n) (s n) ⊆ U) ∧
      (Pairwise fun m n =>
        interior (closedSquare (z m) (s m)) ∩
          interior (closedSquare (z n) (s n)) = ∅) ∧
      (⋃ n, closedSquare (z n) (s n)) = U :=
  GeneralizedGraphFull.dyadic_decomposition (m := 2) two_pos hU hne hσ

/-! ## One-dimensional pieces are area-null -/

/-- Lipschitz curves over finite-length parameter sets carry no
`μHE[2]`-measure: `μH[1]` of the image is finite by the Lipschitz
bound and `μH[1] = volume` on ℝ, so
`euclideanHausdorffMeasure_zero_or_top` (1 < 2) kills the area.  This
is the engine behind both `graph_segment_null` (grid edges) and the
sphere's `equator_null`. -/
lemma euclideanHausdorff_two_image_null {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {γ : ℝ → X} {s : Set ℝ} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ s) (hfin : volume s ≠ ⊤) :
    μHE[2] (γ '' s) = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top
    (by norm_num : (1:ℕ) < 2) (γ '' s) with h | h
  · exact h
  · exfalso
    have h1 : μH[(1:ℝ)] (γ '' s) ≤ (K : ℝ≥0∞) ^ (1:ℝ) * μH[(1:ℝ)] s :=
      hγ.hausdorffMeasure_image_le (by norm_num)
    have hs1 : μH[(1:ℝ)] s = volume s := by
      rw [hausdorffMeasure_real]
    have h2 : μHE[1] (γ '' s) < ⊤ := by
      rw [Measure.euclideanHausdorffMeasure_def]
      simp only [Nat.cast_one, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_of_le_of_lt h1 ?_)
      rw [hs1, ENNReal.rpow_one]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr hfin)
    exact absurd h h2.ne

/-- **Paper Theorem 1.1** (the main theorem).

Proof plan (paper §9): decompose `U` by `dyadic_decomposition`
(σ = 1), so `Γ_f = ⋃ₙ Φ(Qₙ)`.

* UPPER: `measure_iUnion_le` + `square_area` on each `Qₙ`, then
  `Σₙ ∫_{Qₙ} J = ∫_U J`: interiors are pairwise disjoint, boundaries
  and the leftover `U \ ⋃ₙ Qₙ°` are volume-null (finitely many
  segments per square), and `lintegral` over null sets vanishes.  All
  in ℝ≥0∞: no finiteness hypotheses, `tsum` handles divergence.
* LOWER: for each `N`,
  `μHE[2](Γ_f) ≥ μHE[2](⋃_{n<N} Φ(Qₙ)) = Σ_{n<N} μHE[2](Φ(Qₙ))`
  — the pieces are compact hence measurable, pairwise overlaps are
  graphs over shared boundary segments, null by `graph_segment_null`;
  no shrinking, no `θ`, none of the paper's §9 truncation bookkeeping.
  Then `square_area` on each piece and monotone convergence of the
  partial sums (`ENNReal.tendsto_nat_tsum`). -/
theorem area_formula {U : Set E2} {f : E2 → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    μHE[2] (graph f U) = ∫⁻ z in U, ENNReal.ofReal (jac f z) :=
  GeneralizedGraphFull.area_formula (m := 2) two_pos hU hf

/-! ## Apply functionality

Hausdorff measure is intrinsic to the metric (paper Prop 2.2(iii) +
Cor 2.4), so the area formula computes the measure of *any* isometric
copy of a graph, sitting in *any* metric space.  These wrappers are
what one actually uses on a concrete surface. -/

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The area formula for an isometric copy of a graph: if `ι` is an
isometry (e.g. the inclusion of a rotated/translated plane patch, or
the identification `E3 ≃ᵢ EuclideanSpace ℝ (Fin 3)`), then the surface
`ι '' Γ_f` has the same area integral.  This is the workhorse for
concrete surfaces. -/
theorem area_formula_of_isometry {U : Set E2} {f : E2 → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {ι : E3 → X} (hι : Isometry ι) :
    μHE[2] (ι '' graph f U) = ∫⁻ z in U, ENNReal.ofReal (jac f z) :=
  GeneralizedGraphFull.area_formula_of_isometry (m := 2) two_pos hU hf hι

omit [EMetricSpace X] [BorelSpace X] in
/-- Splitting a surface into two graph patches and a null seam:
`μ(A ∪ B ∪ N) = μ A + μ B` when `A`, `B` are disjoint, `B` is
measurable and `N` is null.  (For the sphere: two open hemispheres and
the equator.) -/
theorem measure_split_two {μ : Measure X} {A B N : Set X}
    (hAB : Disjoint A B) (hB : MeasurableSet B) (hN : μ N = 0) :
    μ (A ∪ B ∪ N) = μ A + μ B :=
  GeneralizedGraphFull.measure_split_two hAB hB hN

end GraphAreaFull
