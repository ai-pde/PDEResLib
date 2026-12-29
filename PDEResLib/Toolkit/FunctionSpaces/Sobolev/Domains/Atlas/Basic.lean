import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.Chart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Finite atlases with uniform constants

A *graph atlas* of class `R` for `Ω` is a finite family of cylinder charts (`GraphChart`) with a
common radius `r` and height `h`, whose half-size cylinders (radius `r / 2`, height `h / 2`) cover
`frontier Ω`, together with a compact piece of `interior Ω` covering the rest of `closure Ω`.
Lipschitz atlases add a common Lipschitz constant `L`, and `C^k` atlases a common bound `M` on
the derivatives of order `≤ k` of the graph functions (on the whole hyperplane).

## Main definitions

* `PDEResLib.GraphAtlas R Ω`: a finite atlas of class `R` with uniform radius and height.
* `PDEResLib.LipschitzAtlas Ω`: a graph atlas with a uniform Lipschitz constant.
* `PDEResLib.CkAtlas k Ω`: a graph atlas of class `C^k` (`k : ℕ`) with uniform bounds
  `‖D^j g‖ ≤ M`, `j ≤ k`.

## Main results

* `HasGraphBoundary.exists_finite_chart_cover`: if `frontier Ω` is compact, finitely many charts
  cover it (by the cylinders of half radius).
* `GraphAtlas.nonempty_of_finite_cover`: a finite chart cover of the frontier of a set with
  compact closure can be made uniform (recentre the charts at frontier points).
* `HasGraphBoundary.nonempty_graphAtlas`, `HasLipschitzBoundary.nonempty_atlas_of_isCompact`,
  `HasLipschitzBoundary.nonempty_atlas` (bounded `Ω`, proper `E`),
  `HasCkBoundary.nonempty_ckAtlas` (bounded `Ω`, finite-dimensional `E`): existence of atlases.
* `CkAtlas.toLipschitzAtlas`: a `C^k` atlas with `1 ≤ k` is a Lipschitz atlas.
* `GraphChart.isBounded_cylinder`, `GraphAtlas.isBounded`: in finite dimension cylinders are
  bounded, so a set with an atlas is bounded.

## Implementation notes

* Atlases are data, not predicates (design note `Core/Domains/DESIGN.md` §2.2). The index type is
  a field `ι : Type` with a `Fintype` instance.
* The compact piece lies in `interior Ω`; no openness of `Ω` is assumed anywhere in this file.
* The uniformisation recentres a chart at each frontier point with the common radius and
  height, keeping its graph; this keeps the class `R` and the Lipschitz and derivative bounds.
* For `C^k` atlases the graph functions are cut off outside the footprint of the cylinder (a
  smooth bump on the hyperplane), so that the bounds hold on the whole hyperplane.
-/

open Set Filter Topology Metric Bornology
open scoped NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Atlases -/

/-- A **finite atlas of class `R`** for `Ω` with uniform radius `r` and height `h`: finitely many
cylinder charts whose half-size cylinders cover `frontier Ω`, and a compact subset of
`interior Ω` which together with them covers `closure Ω`. -/
structure GraphAtlas (R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop) (Ω : Set E) where
  /-- The index type of the charts. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The charts. -/
  chart : ι → GraphChart R Ω
  /-- The common radius of the charts. -/
  r : ℝ
  /-- The common height of the charts. -/
  h : ℝ
  /-- The common radius is positive. -/
  r_pos : 0 < r
  /-- The common height is positive. -/
  h_pos : 0 < h
  /-- Every chart has radius `r`. -/
  chart_r : ∀ i, (chart i).r = r
  /-- Every chart has height `h`. -/
  chart_h : ∀ i, (chart i).h = h
  /-- The half-size cylinders cover the boundary. -/
  frontier_subset : frontier Ω ⊆ ⋃ i, (chart i).cylinder (r / 2) (h / 2)
  /-- A compact piece of the interior, covering `closure Ω` away from the half-size cylinders. -/
  interiorPiece : Set E
  /-- The interior piece is compact. -/
  isCompact_interiorPiece : IsCompact interiorPiece
  /-- The interior piece lies in the interior of `Ω`. -/
  interiorPiece_subset : interiorPiece ⊆ interior Ω
  /-- The interior piece and the half-size cylinders cover the closure of `Ω`. -/
  closure_subset : closure Ω ⊆ interiorPiece ∪ ⋃ i, (chart i).cylinder (r / 2) (h / 2)

attribute [instance] GraphAtlas.fintype

/-- A **Lipschitz atlas** for `Ω`: a finite atlas whose graph functions are all `L`-Lipschitz. -/
structure LipschitzAtlas (Ω : Set E) extends GraphAtlas (fun _ _ ↦ True) Ω where
  /-- The common Lipschitz constant of the graphs. -/
  L : ℝ≥0
  /-- The graph functions are `L`-Lipschitz. -/
  lipschitzWith : ∀ i, LipschitzWith L (chart i).g

/-- A **`C^k` atlas** for `Ω` (`k : ℕ`): a finite atlas of class `C^k` whose graph functions have
all derivatives of order `≤ k` bounded by a common constant `M` on the whole hyperplane. -/
structure CkAtlas (k : ℕ) (Ω : Set E) extends GraphAtlas (fun _ g ↦ ContDiff ℝ k g) Ω where
  /-- The common bound of the derivatives of order `≤ k` of the graphs. -/
  M : ℝ
  /-- The derivatives of order `≤ k` of the graph functions are bounded by `M`. -/
  norm_iteratedFDeriv_le : ∀ i, ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j (chart i).g y‖ ≤ M

namespace GraphAtlas

variable {R R' : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} (A : GraphAtlas R Ω)

/-- The same atlas, regarded in a larger class `R'`. -/
@[simps]
def mono (hRR' : ∀ (H : Submodule ℝ E) (g : H → ℝ), Continuous g → R H g → R' H g) :
    GraphAtlas R' Ω where
  ι := A.ι
  chart i := (A.chart i).mono hRR'
  r := A.r
  h := A.h
  r_pos := A.r_pos
  h_pos := A.h_pos
  chart_r := A.chart_r
  chart_h := A.chart_h
  frontier_subset := A.frontier_subset
  interiorPiece := A.interiorPiece
  isCompact_interiorPiece := A.isCompact_interiorPiece
  interiorPiece_subset := A.interiorPiece_subset
  closure_subset := A.closure_subset

/-- The compact piece lies in `Ω`. -/
theorem interiorPiece_subset_self : A.interiorPiece ⊆ Ω :=
  A.interiorPiece_subset.trans interior_subset

/-- `closure Ω` is covered by `interior Ω` and the half-size cylinders. -/
theorem closure_subset_interior_union :
    closure Ω ⊆ interior Ω ∪ ⋃ i, (A.chart i).cylinder (A.r / 2) (A.h / 2) :=
  A.closure_subset.trans (union_subset_union_left _ A.interiorPiece_subset)

end GraphAtlas

/-- The chart `i` of a Lipschitz atlas, as a Lipschitz chart. -/
def LipschitzAtlas.lipschitzChart {Ω : Set E} (A : LipschitzAtlas Ω) (i : A.ι) :
    LipschitzChart Ω where
  toGraphChart := A.chart i
  L := A.L
  lipschitzWith_g := A.lipschitzWith i

initialize_simps_projections LipschitzAtlas (-L)

/-- A `C^k` atlas with `1 ≤ k` is a Lipschitz atlas: a bound `M` on the first derivatives is a
Lipschitz constant. -/
@[simps!]
noncomputable def CkAtlas.toLipschitzAtlas {k : ℕ} {Ω : Set E} (A : CkAtlas k Ω) (hk : 1 ≤ k) :
    LipschitzAtlas Ω where
  toGraphAtlas := A.toGraphAtlas.mono fun _ _ _ _ ↦ trivial
  L := A.M.toNNReal
  lipschitzWith i := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((A.chart i).mem_class.differentiable (by exact_mod_cast (zero_lt_one.trans_le hk).ne'))
      fun y ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal', ← norm_iteratedFDeriv_one]
    exact le_max_of_le_left (A.norm_iteratedFDeriv_le i 1 hk y)

/-- The Lipschitz constant of the Lipschitz atlas obtained from a `C^k` atlas. -/
@[simp]
theorem CkAtlas.toLipschitzAtlas_L_coe {k : ℕ} {Ω : Set E} (A : CkAtlas k Ω) (hk : 1 ≤ k) :
    ((A.toLipschitzAtlas hk).L : ℝ) = max A.M 0 := rfl

/-! ### Boundedness in finite dimension -/

section Bounded

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} [FiniteDimensional ℝ E]

/-- In finite dimension, the cylinders of a chart are bounded. -/
theorem GraphChart.isBounded_cylinder (c : GraphChart R Ω) (ρ η : ℝ) :
    IsBounded (c.cylinder ρ η) := by
  set π := kerProjAlong c.ℓ c.hv
  obtain ⟨B, hB⟩ := (isCompact_closedBall (π c.center) ρ).exists_bound_of_continuousOn
    c.continuous_g.continuousOn
  refine (isBounded_closedBall (x := c.center)
    (r := ρ + (η + B + |c.ℓ c.center|) * ‖c.v‖)).subset fun x hx ↦ ?_
  have hxB : |c.g (π x)| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine hB _ ?_
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    exact hx.1.le
  have h1 : |c.ℓ x - c.ℓ c.center| ≤ η + B + |c.ℓ c.center| := by
    have := hx.2
    have h2 : c.ℓ x - c.ℓ c.center = (c.ℓ x - c.g (π x)) + c.g (π x) - c.ℓ c.center := by ring
    rw [h2]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (c.ℓ x - c.g (π x)) (c.g (π x))]
  rw [mem_closedBall, dist_eq_norm]
  refine (norm_sub_le_kerProjAlong_add_abs (hv := c.hv) c.center x).trans ?_
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg c.v)
  linarith [hx.1]

/-- In finite dimension, a set with an atlas has bounded closure. -/
theorem GraphAtlas.isBounded_closure (A : GraphAtlas R Ω) : IsBounded (closure Ω) :=
  (A.isCompact_interiorPiece.isBounded.union
    (isBounded_iUnion.2 fun i ↦ (A.chart i).isBounded_cylinder _ _)).subset A.closure_subset

/-- In finite dimension, a set with an atlas is bounded. -/
theorem GraphAtlas.isBounded (A : GraphAtlas R Ω) : IsBounded Ω :=
  A.isBounded_closure.subset subset_closure

end Bounded

/-! ### Existence of atlases -/

section Existence

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E}

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ρ, 0 < ρ ∧ ∀ i, ρ ≤ f i := by
  have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < f i :=
    Filter.eventually_all.2 fun i ↦ nhdsWithin_le_nhds (eventually_lt_nhds (hf i))
  obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ρ, h2, fun i ↦ (h1 i).le⟩

/-- Reindex a finite union over a `Finset` of a type by `Fin`. -/
private theorem biUnion_eq_iUnion_fin {α β : Type*} (t : Finset α) (s : α → Set β) :
    ⋃ y ∈ t, s y = ⋃ j : Fin t.card, s (t.equivFin.symm j) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hx⟩
  · rintro ⟨j, hx⟩
    exact ⟨_, (t.equivFin.symm j).property, hx⟩

/-- **Finite chart cover.** If `frontier Ω` is compact, finitely many charts of class `R` cover it,
already by the cylinders of half radius. -/
theorem HasGraphBoundary.exists_finite_chart_cover (h : HasGraphBoundary R Ω)
    (hfc : IsCompact (frontier Ω)) :
    ∃ (n : ℕ) (c : Fin n → GraphChart R Ω),
      frontier Ω ⊆ ⋃ i, (c i).cylinder ((c i).r / 2) (c i).h := by
  choose c hc _ using fun y : frontier Ω ↦ h.exists_chart y.property univ_mem
  have hmem : ∀ y : frontier Ω, (y : E) ∈ (c y).cylinder ((c y).r / 2) (c y).h := fun y ↦ by
    simpa [hc y] using (c y).center_mem_cylinder (half_pos (c y).r_pos) (c y).h_pos
  obtain ⟨t, ht⟩ := hfc.elim_finite_subcover (fun y ↦ (c y).cylinder ((c y).r / 2) (c y).h)
    (fun y ↦ (c y).isOpen_cylinder _ _) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  refine ⟨t.card, fun j ↦ c (t.equivFin.symm j), ?_⟩
  rw [← biUnion_eq_iUnion_fin t (fun y ↦ (c y).cylinder ((c y).r / 2) (c y).h)]
  exact ht

/-- **Uniformisation.** If `closure Ω` is compact and the half-radius cylinders of finitely many
charts of class `R` cover `frontier Ω`, then `Ω` has an atlas of class `R`. Each chart of the atlas
is a recentring of one of the given charts (same graph), with radius and height at most the
minimum of half the given radii and of the given heights. -/
theorem GraphAtlas.nonempty_of_finite_cover {ι : Type*} [Finite ι] (c : ι → GraphChart R Ω)
    (hc : IsCompact (closure Ω))
    (hcov : frontier Ω ⊆ ⋃ i, (c i).cylinder ((c i).r / 2) (c i).h) :
    Nonempty (GraphAtlas R Ω) := by
  obtain ⟨ρ, hρ, hρle⟩ :=
    exists_pos_forall_le (fun i ↦ (c i).r / 2) fun i ↦ half_pos (c i).r_pos
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le (fun i ↦ (c i).h) fun i ↦ (c i).h_pos
  have hfc : IsCompact (frontier Ω) :=
    hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- a chart of the given family at every frontier point
  choose i hi using fun y : frontier Ω ↦ mem_iUnion.1 (hcov y.property)
  have hgraph : ∀ y : frontier Ω,
      (c (i y)).g (kerProjAlong (c (i y)).ℓ (c (i y)).hv y) = (c (i y)).ℓ y := fun y ↦
    (c (i y)).apply_eq_of_mem_frontier y.property
      ((c (i y)).cylinder_mono (half_le_self (c (i y)).r_pos.le) le_rfl (hi y))
  have hρr : ∀ y : frontier Ω,
      ρ + ‖kerProjAlong (c (i y)).ℓ (c (i y)).hv (y - (c (i y)).center)‖ ≤ (c (i y)).r :=
    fun y ↦ by linarith [hρle (i y), (hi y).1]
  -- recentre it at the frontier point, with the common radius and height
  let d : frontier Ω → GraphChart R Ω := fun y ↦
    (c (i y)).recenter y (hgraph y) ρ η hρ hη (hρr y) (hηle (i y))
  have hmem : ∀ y : frontier Ω, (y : E) ∈ (d y).cylinder (ρ / 2) (η / 2) := fun y ↦
    (d y).center_mem_cylinder (half_pos hρ) (half_pos hη)
  obtain ⟨t, ht⟩ := hfc.elim_finite_subcover (fun y ↦ (d y).cylinder (ρ / 2) (η / 2))
    (fun y ↦ (d y).isOpen_cylinder _ _) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  rw [biUnion_eq_iUnion_fin] at ht
  set S := ⋃ j : Fin t.card, (d (t.equivFin.symm j)).cylinder (ρ / 2) (η / 2)
  have hSo : IsOpen S := isOpen_iUnion fun j ↦ (d _).isOpen_cylinder _ _
  exact ⟨{
    ι := Fin t.card
    chart := fun j ↦ d (t.equivFin.symm j)
    r := ρ
    h := η
    r_pos := hρ
    h_pos := hη
    chart_r := fun _ ↦ rfl
    chart_h := fun _ ↦ rfl
    frontier_subset := ht
    interiorPiece := closure Ω \ S
    isCompact_interiorPiece := hc.diff hSo
    interiorPiece_subset := fun x hx ↦ by
      rw [← closure_sdiff_frontier]
      exact ⟨hx.1, fun hxf ↦ hx.2 (ht hxf)⟩
    closure_subset := fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · exact Or.inl ⟨hx, hxS⟩ }⟩

/-- **Existence of an atlas.** A set with compact closure and a graph boundary of class `R` has an
atlas of class `R`. -/
theorem HasGraphBoundary.nonempty_graphAtlas (h : HasGraphBoundary R Ω)
    (hc : IsCompact (_root_.closure Ω)) : Nonempty (GraphAtlas R Ω) := by
  obtain ⟨n, c, hcov⟩ := h.exists_finite_chart_cover
    (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  exact GraphAtlas.nonempty_of_finite_cover c hc hcov

/-- **Existence of a Lipschitz atlas.** A set with compact closure and Lipschitz boundary has a
Lipschitz atlas. -/
theorem HasLipschitzBoundary.nonempty_atlas_of_isCompact (h : HasLipschitzBoundary Ω)
    (hc : IsCompact (closure Ω)) : Nonempty (LipschitzAtlas Ω) := by
  obtain ⟨n, c, hcov⟩ := HasGraphBoundary.exists_finite_chart_cover h
    (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i ↦ (c i).mem_class.choose
  let c' : Fin n → GraphChart (fun _ g ↦ LipschitzWith L g) Ω := fun i ↦
    (c i).replaceGraph (c i).g (c i).continuous_g ((c i).mem_class.choose_spec.weaken (hL i))
      fun _ _ ↦ rfl
  obtain ⟨A⟩ := GraphAtlas.nonempty_of_finite_cover c' hc hcov
  exact ⟨{ toGraphAtlas := A.mono fun _ _ _ _ ↦ trivial
           L := L
           lipschitzWith := fun i ↦ (A.chart i).mem_class }⟩

/-- **Existence of a Lipschitz atlas.** A bounded set with Lipschitz boundary in a proper space
(e.g. a finite-dimensional one) has a Lipschitz atlas. -/
theorem HasLipschitzBoundary.nonempty_atlas [ProperSpace E] (h : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) : Nonempty (LipschitzAtlas Ω) :=
  h.nonempty_atlas_of_isCompact hb.isCompact_closure

/-- Cut off the graph function of a `C^k` chart outside the footprint of its cylinder, so that its
derivatives of order `≤ k` are bounded on the whole hyperplane. -/
private theorem exists_cutoff_chart [FiniteDimensional ℝ E] {k : ℕ}
    (c : GraphChart (fun _ g ↦ ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞) g) Ω) :
    ∃ M : ℝ, ∃ c' : GraphChart
      (fun _ g ↦ ContDiff ℝ k g ∧ ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ M) Ω,
      c'.cylinder (c'.r / 2) c'.h = c.cylinder (c.r / 2) c.h := by
  set π := kerProjAlong c.ℓ c.hv
  let φ : ContDiffBump (π c.center) := ⟨c.r, 2 * c.r, c.r_pos, by linarith [c.r_pos]⟩
  let g' := fun y ↦ φ y * c.g y
  have hgk : ContDiff ℝ k c.g := by exact_mod_cast c.mem_class
  have hg' : ContDiff ℝ k g' := φ.contDiff.mul hgk
  have hsupp : HasCompactSupport g' := φ.hasCompactSupport.mul_right
  have hbd : ∀ j : Fin (k + 1), ∃ C, ∀ y, ‖iteratedFDeriv ℝ j g' y‖ ≤ C := fun j ↦
    (hg'.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.1 j.isLt)
      ).bounded_above_of_compact_support (hsupp.iteratedFDeriv j)
  choose C hC using hbd
  obtain ⟨M, hM⟩ := Finite.exists_le C
  have hgg' : ∀ y, ‖y - π c.center‖ < c.r → g' y = c.g y := fun y hy ↦ by
    simp only [g', φ.one_of_mem_closedBall (mem_closedBall_iff_norm.2 hy.le), one_mul]
  exact ⟨M, c.replaceGraph g' hg'.continuous
    ⟨hg', fun j hj y ↦ (hC ⟨j, Nat.lt_succ_of_le hj⟩ y).trans (hM _)⟩ hgg',
    c.cylinder_replaceGraph (half_le_self c.r_pos.le) _⟩

/-- **Existence of a `C^k` atlas.** A bounded set with `C^k` boundary (`k` finite) in a
finite-dimensional space has a `C^k` atlas with uniform bounds on the derivatives of order `≤ k`
of the graph functions. -/
theorem HasCkBoundary.nonempty_ckAtlas [FiniteDimensional ℝ E] {k : ℕ} (h : HasCkBoundary k Ω)
    (hb : IsBounded Ω) : Nonempty (CkAtlas k Ω) := by
  have hc := hb.isCompact_closure
  obtain ⟨n, c, hcov⟩ := HasGraphBoundary.exists_finite_chart_cover h
    (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  choose M c' hc' using fun i ↦ exists_cutoff_chart (c i)
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le M
  let c'' : Fin n → GraphChart
      (fun _ g ↦ ContDiff ℝ k g ∧ ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ M₀) Ω := fun i ↦
    (c' i).replaceGraph (c' i).g (c' i).continuous_g
      ⟨(c' i).mem_class.1, fun j hj y ↦ ((c' i).mem_class.2 j hj y).trans (hM₀ i)⟩
      fun _ _ ↦ rfl
  obtain ⟨A⟩ := GraphAtlas.nonempty_of_finite_cover c'' hc fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    refine mem_iUnion.2 ⟨i, ?_⟩
    change x ∈ (c' i).cylinder ((c' i).r / 2) (c' i).h
    rw [hc' i]
    exact hi
  exact ⟨{ toGraphAtlas := A.mono fun _ _ _ hg ↦ hg.1
           M := M₀
           norm_iteratedFDeriv_le := fun i ↦ (A.chart i).mem_class.2 }⟩

end Existence

end PDEResLib
