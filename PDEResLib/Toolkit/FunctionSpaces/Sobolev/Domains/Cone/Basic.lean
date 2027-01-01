import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The cone condition

Let `E` be a real normed space. The **finite cone** with vertex `x`, axis `d`, height `h` and
aperture `θ` is
`finiteCone x d h θ = {x + t • w | 0 < t < h, ‖w - d‖ < θ}`
(the vertex is not included). A set `A` satisfies the **cone condition inside** `U` with height `h`
and aperture `θ` (`PDEResLib.ConeConditionOn U A h θ`) if every `x ∈ A` is the vertex of a finite
cone `finiteCone x d h θ ⊆ U` with a unit axis `d`, which may depend on `x`. A set `Ω` has the
**cone condition** (`PDEResLib.HasConeCondition Ω`) if `ConeConditionOn Ω Ω h θ` holds for some
`h, θ > 0`. Everything is basis-free; balls are those of the norm of `E`.

## Main definitions

* `PDEResLib.finiteCone x d h θ`: the open finite cone.
* `PDEResLib.ConeConditionOn U A h θ`: the cone condition of `A` inside `U`, with constants.
* `PDEResLib.HasConeCondition Ω`: the cone condition of `Ω`.

## Main results

* Geometry of a cone: `isOpen_finiteCone`, `finiteCone_subset_ball` (a cone lies in
  `ball x (h (‖d‖ + θ))`), `norm_sub_le_of_mem_insert_finiteCone`, `ball_subset_finiteCone` (it
  contains `ball (x + (h/2) d) (hθ/2)`),
  `convex_insert_finiteCone` (the cone together with its vertex is convex),
  `isClosed_setOf_finiteCone_subset` (the vertices of cones inside `U` form a closed set).
* `le_measure_finiteCone`: **the measure of a cone**,
  `(hθ/2)ⁿ μ(B₁) ≤ μ(finiteCone x d h θ)` for an additive Haar measure `μ`, `n = dim E`;
  `measure_finiteCone_ne_top`: it is finite.
* Monotonicity: `ConeConditionOn.mono`, `ConeConditionOn.mono_height`,
  `ConeConditionOn.mono_aperture`, `ConeConditionOn.iUnion`, `HasConeCondition.of_coneConditionOn`.
* Invariance: `ConeConditionOn.vadd`, `HasConeCondition.vadd` (translations),
  `ConeConditionOn.image_linearIsometryEquiv`, `HasConeCondition.image_linearIsometryEquiv`,
  `ConeConditionOn.image_continuousLinearEquiv` (constants `h / ‖L⁻¹‖`, `θ / (‖L‖ ‖L⁻¹‖)`) and
  `HasConeCondition.image_continuousLinearEquiv`.
* Examples: `coneConditionOn_of_convex` (explicit constants `r/4`, `min 1 (r/R)` for a convex set
  between `ball x₀ r` and `ball x₀ R`), `Convex.hasConeCondition` (**every bounded convex set with
  nonempty interior**), `hasConeCondition_ball`, `hasConeCondition_closedBall`,
  `coneConditionOn_ball`.
* Finitely many axes suffice: `exists_finset_forall_coneConditionOn` (a finite set of unit
  axes, depending only on `θ` and `E`, serves every set with the cone condition at aperture `θ`,
  at aperture `θ / 2`).
* Old-style cones: `coneConditionOn_of_closedBall_subset`,
  `finiteCone_subset_of_closedBall_subset`, `closedBall_subset_of_forall_add_smul_mem`,
  `coneConditionOn_of_forall_add_smul_mem`.

Auxiliary: `mem_finiteCone`, `add_smul_mem_finiteCone`, `finiteCone_mono`,
`finiteCone_subset_finiteCone`, `vadd_finiteCone`, `mem_insert_finiteCone_iff`.

## Comparison with the cone notions of the old Sobolev layer

All old cone notions are of one shape: for `0 < ρ < r₀` and `x ∈ A`,
`closedBall (x - ρ • v) ρ ⊆ U` for a fixed vector `v` (in the old files `v = Λ • w`,
`‖w‖ ≤ 1`, `Λ ≥ 0`, or `v = a`), possibly piece by piece on a finite cover `A = ⋃ i, A i`:

* `Sobolev.HasConeCondition U A w Λ r₀` (`Fin d → ℝ`, sup norm): `∀ ρ ∈ (0, r₀), ∀ x ∈ A, ∀ k`,
  `‖k + (Λ ρ) • w‖ ≤ ρ → ∀ t ∈ [0, 1], x + t • k ∈ U`. At `t = 1` this is
  `closedBall (x - ρ • (Λ • w)) ρ ⊆ U`.
* `LipschitzChart.exists_local_cone` and `Sobolev.exists_cone_cover_*` (`EN m` and `RN m`):
  the same condition on the pieces `Ω ∩ R i` of a finite cover, with `v = (1 + L) T(eₙ)`, resp.
  `v = Λ i • w i`.
* The "inward cone condition" `closedBall (P - ε • a) ε ⊆ U` (`0 < ε < r₀`, `P ∈ U ∩ R`) of
  `SmoothApproximationUpToBoundaryWkp`: the same with `v = a`.
* `Core/Domains/DESIGN.md` §2.4 (planned): the same with `v = -(Λ • w i)`.

**Old ⇒ new** (`coneConditionOn_of_closedBall_subset`, proved in Lean; for the literal old
definition `coneConditionOn_of_forall_add_smul_mem`): if `‖v‖ ≤ M` and
`closedBall (x - ρ • v) ρ ⊆ U` for all `0 < ρ < r₀`, `x ∈ A`, then
`ConeConditionOn U A (r₀ / 2) (1 / (M + 1))` (in a nontrivial `E`). On paper: let `a = ‖v‖` and
`d` a unit vector with `v = -a • d`. For `y = x + t • w`, `0 < t < r₀/2`, `‖w - d‖ < θ = 1/(M+1)`,
put `c = (1 + θ)/(1 + a)` and `ρ = t c < r₀`. Since `a θ ≤ 1`, `c a ≤ 1` and
`‖w + c • v‖ = ‖(w - d) + (1 - c a) • d‖ < θ + 1 - c a = c`, so
`‖y - (x - ρ • v)‖ = t ‖w + c • v‖ ≤ ρ`. On a finite cover with `‖v i‖ ≤ M` for all pieces,
`ConeConditionOn.iUnion` collects the pieces with the common constants `r₀ / 2`, `1 / (M + 1)`.
So every old cone hypothesis (together with its standing assumption `0 < r₀`) implies the new
one; the dimension `d ≥ 1` of the old model spaces gives `Nontrivial E`. The old notions also give
`A ⊆ U` (at `t = 0`); in Core this is a separate hypothesis wherever it is needed.

**Why this form.** It is the classical cone condition (Adams–Fournier, §4.6) with the cone written
basis-free as `x + (0, h) • ball d θ`.
* The axis may depend on the vertex. The old notions fix the axis on each piece, which is stronger.
* The cone is open (open interval, open ball) and excludes the vertex, so it asks least.
* `ConeConditionOn U A` separates the vertices `A` from the ambient set `U`. This covers the old
  piecewise notions and the relative embeddings `‖u‖_{L^q(A)} ≤ C ‖u‖_{W^{1,p}(U)}`.
* The constants are explicit parameters of `ConeConditionOn`. Constants of embeddings and
  compactness theorems depend only on `h`, `θ` (and `E`, `μ`, the exponents), never on the set.
* A norm-ball neighbourhood of the axis replaces an angle, since `E` carries no inner product. In
  finite dimension every two norms are equivalent, and the condition changes only by constants
  (`ConeConditionOn.image_continuousLinearEquiv`).
-/

open Set Metric MeasureTheory Module Bornology
open scoped Pointwise ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Finite cones -/

/-- The **finite cone** with vertex `x`, axis `d`, height `h` and aperture `θ`:
`{x + t • w | 0 < t < h, ‖w - d‖ < θ}`. The vertex itself is not included. -/
def finiteCone (x d : E) (h θ : ℝ) : Set E :=
  {y | ∃ t ∈ Ioo (0 : ℝ) h, ∃ w ∈ ball d θ, x + t • w = y}

/-- Membership in a finite cone. -/
theorem mem_finiteCone {x d y : E} {h θ : ℝ} :
    y ∈ finiteCone x d h θ ↔ ∃ t ∈ Ioo (0 : ℝ) h, ∃ w ∈ ball d θ, x + t • w = y :=
  Iff.rfl

/-- `x + t • w` lies in the cone for `0 < t < h` and `‖w - d‖ < θ`. -/
theorem add_smul_mem_finiteCone {x d w : E} {h θ t : ℝ} (ht : t ∈ Ioo 0 h)
    (hw : w ∈ ball d θ) : x + t • w ∈ finiteCone x d h θ :=
  ⟨t, ht, w, hw, rfl⟩

/-- Finite cones increase with the height and the aperture. -/
theorem finiteCone_mono {x d : E} {h h' θ θ' : ℝ} (hh : h ≤ h') (hθ : θ ≤ θ') :
    finiteCone x d h θ ⊆ finiteCone x d h' θ' := by
  rintro _ ⟨t, ht, w, hw, rfl⟩
  exact ⟨t, ⟨ht.1, ht.2.trans_le hh⟩, w, ball_subset_ball hθ hw, rfl⟩

/-- A cone over a smaller ball of axes is smaller. -/
theorem finiteCone_subset_finiteCone {x d d' : E} {h θ θ' : ℝ} (hb : ball d θ ⊆ ball d' θ') :
    finiteCone x d h θ ⊆ finiteCone x d' h θ' := by
  rintro _ ⟨t, ht, w, hw, rfl⟩
  exact ⟨t, ht, w, hb hw, rfl⟩

/-- Translating a finite cone translates its vertex. -/
theorem vadd_finiteCone (a x d : E) (h θ : ℝ) :
    a +ᵥ finiteCone x d h θ = finiteCone (a + x) d h θ := by
  ext y
  simp only [mem_vadd_set, mem_finiteCone, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨t, ht, w, hw, rfl⟩, rfl⟩
    exact ⟨t, ht, w, hw, by abel⟩
  · rintro ⟨t, ht, w, hw, rfl⟩
    exact ⟨_, ⟨t, ht, w, hw, rfl⟩, by abel⟩

/-- A point of a finite cone lies within `h (‖d‖ + θ)` of the vertex. -/
theorem finiteCone_subset_ball (x d : E) (h θ : ℝ) :
    finiteCone x d h θ ⊆ ball x (h * (‖d‖ + θ)) := by
  rintro _ ⟨t, ht, w, hw, rfl⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
  rw [mem_ball, dist_eq_norm] at hw
  have hw' : ‖w‖ < ‖d‖ + θ := by
    calc ‖w‖ = ‖(w - d) + d‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - d‖ + ‖d‖ := norm_add_le _ _
      _ < ‖d‖ + θ := by linarith
  have hpos : 0 < ‖d‖ + θ := (norm_nonneg w).trans_lt hw'
  calc t * ‖w‖ ≤ t * (‖d‖ + θ) := mul_le_mul_of_nonneg_left hw'.le ht.1.le
    _ < h * (‖d‖ + θ) := mul_lt_mul_of_pos_right ht.2 hpos

/-- Points of the closed cone `{x} ∪ finiteCone x c h r` lie within `h (‖c‖ + r)` of `x`. -/
theorem norm_sub_le_of_mem_insert_finiteCone {x c y : E} {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hy : y ∈ insert x (finiteCone x c h r)) : ‖y - x‖ ≤ h * (‖c‖ + r) := by
  rcases hy with rfl | hy
  · rw [sub_self, norm_zero]; positivity
  · have := finiteCone_subset_ball x c h r hy
    rw [mem_ball, dist_eq_norm] at this
    exact this.le

/-- A point lies in a finite cone if and only if `‖y - (x + t • d)‖ < t θ` for some `0 < t < h`. -/
theorem mem_finiteCone_iff_dist_lt {x d y : E} {h θ : ℝ} :
    y ∈ finiteCone x d h θ ↔ ∃ t ∈ Ioo (0 : ℝ) h, dist y (x + t • d) < t * θ := by
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ht.1.le]
    exact mul_lt_mul_of_pos_left hw ht.1
  · intro hy
    refine ⟨t⁻¹ • (y - x), ?_, by rw [smul_inv_smul₀ ht.1.ne', add_sub_cancel]⟩
    rw [mem_ball, ← mul_lt_mul_iff_right₀ ht.1]
    rwa [← Real.norm_of_nonneg ht.1.le, ← dist_smul₀, Real.norm_of_nonneg ht.1.le,
      smul_inv_smul₀ ht.1.ne', ← dist_add_left x, add_sub_cancel]

/-- A finite cone contains the ball `ball (x + (h/2) • d) (h θ / 2)`. -/
theorem ball_subset_finiteCone {x d : E} {h θ : ℝ} (hh : 0 < h) :
    ball (x + (h / 2) • d) (h / 2 * θ) ⊆ finiteCone x d h θ :=
  fun _ hy ↦ mem_finiteCone_iff_dist_lt.2 ⟨h / 2, ⟨half_pos hh, half_lt_self hh⟩, hy⟩

/-- Finite cones are open. -/
theorem isOpen_finiteCone (x d : E) (h θ : ℝ) : IsOpen (finiteCone x d h θ) := by
  have : finiteCone x d h θ = ⋃ t ∈ Ioo (0 : ℝ) h, ball (x + t • d) (t * θ) := by
    ext y
    simp [mem_finiteCone_iff_dist_lt]
  rw [this]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- The set of vertices `x` whose cone `finiteCone x d h θ` lies in `U` is closed, for any `U`. -/
theorem isClosed_setOf_finiteCone_subset (U : Set E) (d : E) (h θ : ℝ) :
    IsClosed {x : E | finiteCone x d h θ ⊆ U} := by
  have : {x : E | finiteCone x d h θ ⊆ U} =
      ⋂ t ∈ Ioo (0 : ℝ) h, ⋂ y ∈ Uᶜ, {x | t * θ ≤ dist y (x + t • d)} := by
    ext x
    simp only [subset_def, mem_finiteCone_iff_dist_lt, mem_iInter, mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun H t ht y hy ↦ not_lt.1 fun hlt ↦ hy (H y ⟨t, ht, hlt⟩),
      fun H y ⟨t, ht, hlt⟩ ↦ by_contra fun hy ↦ (H t ht y hy).not_gt hlt⟩
  rw [this]
  exact isClosed_biInter fun t _ ↦ isClosed_biInter fun y _ ↦
    isClosed_le continuous_const (by fun_prop)

/-- The points of a finite cone together with its vertex are the `x + t • w`, `0 ≤ t < h`,
`‖w - d‖ < θ` (for `0 < h`, `0 < θ`). -/
theorem mem_insert_finiteCone_iff {x d y : E} {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) :
    y ∈ insert x (finiteCone x d h θ) ↔ ∃ t ∈ Ico (0 : ℝ) h, ∃ w ∈ ball d θ, x + t • w = y := by
  constructor
  · rintro (rfl | ⟨t, ht, w, hw, rfl⟩)
    · exact ⟨0, ⟨le_rfl, hh⟩, d, mem_ball_self hθ, by simp⟩
    · exact ⟨t, ⟨ht.1.le, ht.2⟩, w, hw, rfl⟩
  · rintro ⟨t, ht, w, hw, rfl⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · exact Or.inr ⟨t, ⟨ht0, ht.2⟩, w, hw, rfl⟩

/-- A finite cone together with its vertex is convex. -/
theorem convex_insert_finiteCone (x d : E) (h θ : ℝ) :
    Convex ℝ (insert x (finiteCone x d h θ)) := by
  -- the segments from the vertex
  have hx : ∀ y ∈ finiteCone x d h θ, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a • x + b • y ∈ finiteCone x d h θ := by
    rintro _ ⟨t, ht, w, hw, rfl⟩ a b ha hb hab
    refine ⟨b * t, ⟨mul_pos hb ht.1, by nlinarith [ht.1, ht.2]⟩, w, hw, ?_⟩
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul]
  refine convex_iff_forall_pos.2 fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_
  rcases hy₁ with rfl | hy₁ <;> rcases hy₂ with rfl | hy₂
  · exact Or.inl (Convex.combo_self hab _)
  · exact Or.inr (hx _ hy₂ a b ha hb hab)
  · exact Or.inr (add_comm (a • y₁) _ ▸ hx _ hy₁ b a hb ha ((add_comm _ _).trans hab))
  obtain ⟨t₁, ht₁, h₁⟩ := mem_finiteCone_iff_dist_lt.1 hy₁
  obtain ⟨t₂, ht₂, h₂⟩ := mem_finiteCone_iff_dist_lt.1 hy₂
  refine Or.inr (mem_finiteCone_iff_dist_lt.2 ⟨a * t₁ + b * t₂,
    convex_Ioo 0 h ht₁ ht₂ ha.le hb.le hab, ?_⟩)
  have e : a • y₁ + b • y₂ - (x + (a * t₁ + b * t₂) • d) =
      a • (y₁ - (x + t₁ • d)) + b • (y₂ - (x + t₂ • d)) := by
    obtain rfl : a = 1 - b := by linarith
    module
  rw [dist_eq_norm] at h₁ h₂ ⊢
  calc _ ≤ a * ‖y₁ - (x + t₁ • d)‖ + b * ‖y₂ - (x + t₂ • d)‖ := by
        rw [e, ← norm_smul_of_nonneg ha.le, ← norm_smul_of_nonneg hb.le]
        exact norm_add_le _ _
    _ < a * (t₁ * θ) + b * (t₂ * θ) := by gcongr
    _ = _ := by ring

/-- **The measure of a finite cone**: `(h θ / 2)ⁿ μ(B₁) ≤ μ(finiteCone x d h θ)` for an additive
Haar measure `μ` on a finite-dimensional `E`, `n = dim E`, and `0 < h`, `0 < θ`. -/
theorem le_measure_finiteCone [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x d : E) {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) :
    ENNReal.ofReal ((h / 2 * θ) ^ finrank ℝ E) * μ (ball 0 1) ≤ μ (finiteCone x d h θ) := by
  rw [← Measure.addHaar_ball_of_pos μ (x + (h / 2) • d) (by positivity)]
  exact measure_mono (ball_subset_finiteCone hh)

/-- Finite cones have finite measure. -/
theorem measure_finiteCone_ne_top [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (x d : E) (h θ : ℝ) : μ (finiteCone x d h θ) ≠ ∞ :=
  ((measure_mono (finiteCone_subset_ball x d h θ)).trans_lt measure_ball_lt_top).ne

/-! ### The cone condition -/

/-- **The cone condition of `A` inside `U`** with height `h` and aperture `θ`: every point `x ∈ A`
is the vertex of a finite cone `finiteCone x d h θ ⊆ U` whose axis `d` (depending on `x`) is a
unit vector. -/
def ConeConditionOn (U A : Set E) (h θ : ℝ) : Prop :=
  ∀ x ∈ A, ∃ d : E, ‖d‖ = 1 ∧ finiteCone x d h θ ⊆ U

/-- **The cone condition**: for some `h > 0` and `θ > 0`, every point of `Ω` is the vertex of a
finite cone of height `h` and aperture `θ` around a unit axis, contained in `Ω`. -/
def HasConeCondition (Ω : Set E) : Prop :=
  ∃ h θ : ℝ, 0 < h ∧ 0 < θ ∧ ConeConditionOn Ω Ω h θ

namespace ConeConditionOn

variable {U U' A A' : Set E} {h h' θ θ' : ℝ}

/-- The cone condition is monotone: larger ambient set, fewer vertices, smaller cones. -/
theorem mono (hc : ConeConditionOn U A h θ) (hU : U ⊆ U') (hA : A' ⊆ A) (hh : h' ≤ h)
    (hθ : θ' ≤ θ) : ConeConditionOn U' A' h' θ' := fun x hx ↦ by
  obtain ⟨d, hd, hsub⟩ := hc x (hA hx)
  exact ⟨d, hd, (finiteCone_mono hh hθ).trans (hsub.trans hU)⟩

/-- The cone condition persists for smaller heights. -/
theorem mono_height (hc : ConeConditionOn U A h θ) (hh : h' ≤ h) : ConeConditionOn U A h' θ :=
  hc.mono subset_rfl subset_rfl hh le_rfl

/-- The cone condition persists for smaller apertures. -/
theorem mono_aperture (hc : ConeConditionOn U A h θ) (hθ : θ' ≤ θ) :
    ConeConditionOn U A h θ' :=
  hc.mono subset_rfl subset_rfl le_rfl hθ

/-- The cone condition (with common constants) passes to unions of the vertex sets. -/
theorem iUnion {ι : Sort*} {A : ι → Set E} (hc : ∀ i, ConeConditionOn U (A i) h θ) :
    ConeConditionOn U (⋃ i, A i) h θ := fun x hx ↦ by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact hc i x hi

/-- The cone condition is invariant under translations. -/
theorem vadd (hc : ConeConditionOn U A h θ) (a : E) : ConeConditionOn (a +ᵥ U) (a +ᵥ A) h θ := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, hd, hsub⟩ := hc x hx
  refine ⟨d, hd, ?_⟩
  change finiteCone (a + x) d h θ ⊆ a +ᵥ U
  rw [← vadd_finiteCone]
  exact vadd_set_mono hsub

/-- The cone condition is invariant under linear isometric equivalences. -/
theorem image_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hc : ConeConditionOn U A h θ) (L : E ≃ₗᵢ[ℝ] E') : ConeConditionOn (L '' U) (L '' A) h θ := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, hd, hsub⟩ := hc x hx
  refine ⟨L d, by rw [L.norm_map, hd], ?_⟩
  rintro _ ⟨t, ht, w', hw', rfl⟩
  refine ⟨x + t • L.symm w', hsub ⟨t, ht, L.symm w', ?_, rfl⟩, by simp⟩
  rw [mem_ball, dist_eq_norm] at hw' ⊢
  rwa [← L.symm.norm_map, map_sub, L.symm_apply_apply] at hw'

/-- The cone condition under a continuous linear equivalence `L`: the height becomes
`h / ‖L⁻¹‖` and the aperture `θ / (‖L‖ ‖L⁻¹‖)`. -/
theorem image_continuousLinearEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hc : ConeConditionOn U A h θ) (L : E ≃L[ℝ] E') :
    ConeConditionOn (L '' U) (L '' A)
      (h / ‖(L.symm : E' →L[ℝ] E)‖) (θ / (‖(L : E →L[ℝ] E')‖ * ‖(L.symm : E' →L[ℝ] E)‖)) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, hd, hsub⟩ := hc x hx
  have hL0 : L d ≠ 0 := L.map_eq_zero_iff.not.2 (norm_ne_zero_iff.1 (hd ▸ one_ne_zero))
  set N := ‖(L : E →L[ℝ] E')‖
  set N' := ‖(L.symm : E' →L[ℝ] E)‖
  set a := ‖L d‖
  have ha0 : 0 < a := norm_pos_iff.2 hL0
  have ha1 : 1 ≤ N' * a := by
    simpa [hd] using (L.symm : E' →L[ℝ] E).le_opNorm (L d)
  have haN : a ≤ N := by simpa [hd] using (L : E →L[ℝ] E').le_opNorm d
  have hN'0 : 0 < N' := pos_of_mul_pos_left (one_pos.trans_le ha1) ha0.le
  refine ⟨a⁻¹ • L d, norm_smul_inv_norm (𝕜 := ℝ) hL0, fun y hy ↦ ⟨L.symm y, hsub ?_, by simp⟩⟩
  obtain ⟨t, ht, hy⟩ := mem_finiteCone_iff_dist_lt.1 hy
  have hN0 : 0 < N := ha0.trans_le haN
  have hθ : 0 < θ / (N * N') := pos_of_mul_pos_right (dist_nonneg.trans_lt hy) ht.1.le
  refine mem_finiteCone_iff_dist_lt.2 ⟨t / a, ⟨div_pos ht.1 ha0, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ ha0]
    calc t < h / N' := ht.2
      _ ≤ h / N' * (N' * a) := le_mul_of_one_le_right (ht.1.trans ht.2).le ha1
      _ = h * a := by field_simp
  · have e : L.symm y - (x + (t / a) • d) = L.symm (y - (L x + t • a⁻¹ • L d)) := by
      simp [smul_smul, div_eq_mul_inv]
    rw [dist_eq_norm] at hy ⊢
    calc _ ≤ N' * ‖y - (L x + t • a⁻¹ • L d)‖ := e ▸ (L.symm : E' →L[ℝ] E).le_opNorm _
      _ < N' * (t * (θ / (N * N'))) := by gcongr
      _ = t / N * θ := by field_simp
      _ ≤ t / a * θ := by
          have : 0 < θ := (div_pos_iff_of_pos_right (by positivity)).1 hθ
          have := ht.1
          gcongr

end ConeConditionOn

namespace HasConeCondition

variable {Ω : Set E}

/-- `ConeConditionOn Ω Ω h θ` with `h, θ > 0` gives the cone condition. -/
theorem of_coneConditionOn {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) (hc : ConeConditionOn Ω Ω h θ) :
    HasConeCondition Ω :=
  ⟨h, θ, hh, hθ, hc⟩

/-- The cone condition is invariant under translations. -/
theorem vadd (hc : HasConeCondition Ω) (a : E) : HasConeCondition (a +ᵥ Ω) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hc
  exact ⟨h, θ, hh, hθ, hc.vadd a⟩

/-- The cone condition is invariant under linear isometric equivalences. -/
theorem image_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hc : HasConeCondition Ω) (L : E ≃ₗᵢ[ℝ] E') : HasConeCondition (L '' Ω) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hc
  exact ⟨h, θ, hh, hθ, hc.image_linearIsometryEquiv L⟩

/-- The cone condition under a continuous linear equivalence. -/
theorem image_continuousLinearEquiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hc : HasConeCondition Ω) (L : E ≃L[ℝ] E') : HasConeCondition (L '' Ω) := by
  obtain ⟨h, θ, hh, hθ, hc⟩ := hc
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, 1, one_pos, one_pos, by simp [ConeConditionOn]⟩
  obtain ⟨d, hd, -⟩ := hc x hx
  have h1 : 1 ≤ ‖(L.symm : E' →L[ℝ] E)‖ * ‖(L : E →L[ℝ] E')‖ := by
    calc (1 : ℝ) = ‖L.symm (L d)‖ := by rw [L.symm_apply_apply, hd]
      _ ≤ ‖(L.symm : E' →L[ℝ] E)‖ * ‖L d‖ := (L.symm : E' →L[ℝ] E).le_opNorm _
      _ ≤ ‖(L.symm : E' →L[ℝ] E)‖ * (‖(L : E →L[ℝ] E')‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left ((L : E →L[ℝ] E').le_opNorm d) (norm_nonneg _)
      _ = _ := by rw [hd, mul_one]
  have hN' : 0 < ‖(L.symm : E' →L[ℝ] E)‖ := by
    rcases (norm_nonneg (L.symm : E' →L[ℝ] E)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h1; linarith
    · exact h0
  have hN : 0 < ‖(L : E →L[ℝ] E')‖ := by
    rcases (norm_nonneg (L : E →L[ℝ] E')).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h1; linarith
    · exact h0
  exact ⟨_, _, div_pos hh hN', div_pos hθ (mul_pos hN hN'), hc.image_continuousLinearEquiv L⟩

end HasConeCondition

/-! ### Convex sets and balls -/

/-- Every vector is a nonnegative multiple of a unit vector. -/
private theorem exists_norm_smul_eq [Nontrivial E] (v : E) : ∃ d : E, ‖d‖ = 1 ∧ ‖v‖ • d = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨d, hd⟩ := exists_norm_eq E zero_le_one
    exact ⟨d, hd, by simp⟩
  · exact ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv, smul_inv_smul₀ (norm_ne_zero_iff.2 hv) v⟩

/-- **Convex sets have the cone condition**, with explicit constants: if `Ω` is convex and
`ball x₀ r ⊆ Ω ⊆ ball x₀ R`, then `ConeConditionOn Ω Ω (r / 4) (min 1 (r / R))`. -/
theorem coneConditionOn_of_convex [Nontrivial E] {Ω : Set E} (hΩ : Convex ℝ Ω) {x₀ : E}
    {r R : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ Ω) (hR : Ω ⊆ ball x₀ R) :
    ConeConditionOn Ω Ω (r / 4) (min 1 (r / R)) := by
  intro x hx
  have hxR : ‖x₀ - x‖ < R := by simpa [dist_eq_norm, norm_sub_rev] using hR hx
  -- the axis points towards `x₀`
  obtain ⟨d, hd, hdx⟩ := exists_norm_smul_eq (x₀ - x)
  refine ⟨d, hd, fun y hy ↦ ?_⟩
  obtain ⟨t, ht, hy⟩ := mem_finiteCone_iff_dist_lt.1 hy
  have ht0 := ht.1
  set L := ‖x₀ - x‖
  rcases lt_or_ge L (r / 2) with hL | hL
  · refine hball (mem_ball.2 ?_)
    have h1 : dist (x + t • d) x₀ ≤ t + L := by
      rw [dist_eq_norm, show x + t • d - x₀ = t • d - (x₀ - x) by abel]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul_of_nonneg ht0.le, hd, mul_one])
    have h2 : t * min 1 (r / R) ≤ t := mul_le_of_le_one_right ht0.le (min_le_left _ _)
    linarith [dist_triangle y (x + t • d) x₀, ht.2]
  · have hL0 : 0 < L := by linarith
    have hR0 : 0 < R := hL0.trans hxR
    have hz : x + (L / t) • (y - x) ∈ Ω := hball <| by
      have e : x + (L / t) • (y - x) - x₀ = (L / t) • (y - (x + t • d)) := by
        rw [← sub_sub, smul_sub _ (y - x), smul_smul, div_mul_cancel₀ _ ht0.ne', hdx]
        abel
      rw [dist_eq_norm] at hy
      rw [mem_ball, dist_eq_norm, e, norm_smul_of_nonneg (by positivity)]
      calc _ < L / t * (t * min 1 (r / R)) := by gcongr
        _ = L * min 1 (r / R) := by field_simp
        _ ≤ R * (r / R) := by gcongr; exact min_le_right _ _
        _ = r := by field_simp
    have hmem := hΩ.add_smul_sub_mem hx hz (t := t / L)
      ⟨by positivity, (div_le_one hL0).2 (by linarith [ht.2])⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hL0.ne', div_self ht0.ne', one_smul,
      add_sub_cancel] at hmem

/-- **Every bounded convex set with nonempty interior has the cone condition.** -/
theorem _root_.Convex.hasConeCondition [Nontrivial E] {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hb : IsBounded Ω) (hint : (interior Ω).Nonempty) : HasConeCondition Ω := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  obtain ⟨R, hR⟩ := hb.subset_ball x₀
  have hR0 : 0 < R := by
    have := hR (interior_subset hx₀); rwa [mem_ball, dist_self] at this
  exact ⟨_, _, by positivity, lt_min one_pos (div_pos hr hR0),
    coneConditionOn_of_convex hΩ hr hball hR⟩

/-- Balls have the cone condition with height `r / 4` and aperture `1`. -/
theorem coneConditionOn_ball [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    ConeConditionOn (ball x r) (ball x r) (r / 4) 1 := by
  simpa [div_self hr.ne'] using
    coneConditionOn_of_convex (convex_ball x r) hr subset_rfl subset_rfl

/-- Open balls have the cone condition. -/
theorem hasConeCondition_ball [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    HasConeCondition (ball x r) :=
  ⟨_, _, by positivity, one_pos, coneConditionOn_ball x hr⟩

/-- Closed balls of positive radius have the cone condition. -/
theorem hasConeCondition_closedBall [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    HasConeCondition (closedBall x r) :=
  Convex.hasConeCondition (convex_closedBall x r) isBounded_closedBall
    ⟨x, interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩

/-! ### Finitely many axes -/

/-- **Finitely many axes suffice.** For `θ > 0` there is a finite set `D` of unit vectors,
depending only on `θ` (and `E`), such that whenever `ConeConditionOn U A h θ`, every `x ∈ A` is
the vertex of a cone `finiteCone x d h (θ / 2) ⊆ U` with an axis `d ∈ D`. -/
theorem exists_finset_forall_coneConditionOn [FiniteDimensional ℝ E] {θ : ℝ} (hθ : 0 < θ) :
    ∃ D : Finset E, (∀ d ∈ D, ‖d‖ = 1) ∧ ∀ (U A : Set E) (h : ℝ), ConeConditionOn U A h θ →
      A ⊆ ⋃ d ∈ D, {x | finiteCone x d h (θ / 2) ⊆ U} := by
  obtain ⟨t, hts, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : E) 1) (half_pos hθ)
  refine ⟨htf.toFinset, fun d hd ↦ ?_, fun U A h hc x hx ↦ ?_⟩
  · have := hts ((Set.Finite.mem_toFinset htf).1 hd)
    rwa [mem_sphere_zero_iff_norm] at this
  obtain ⟨d, hd, hsub⟩ := hc x hx
  have hds : d ∈ sphere (0 : E) 1 := by rwa [mem_sphere_zero_iff_norm]
  obtain ⟨d', hd't, hdd'⟩ := mem_iUnion₂.1 (hcov hds)
  refine mem_iUnion₂.2 ⟨d', (Set.Finite.mem_toFinset htf).2 hd't, ?_⟩
  refine (finiteCone_subset_finiteCone (ball_subset_ball' ?_)).trans hsub
  rw [mem_ball, dist_comm] at hdd'
  linarith

/-! ### Cones of the old shape -/

/-- **Old cones give the new cone condition with a fixed axis.** If
`closedBall (x - ρ • v) ρ ⊆ U` for all `0 < ρ < r₀` and `x ∈ A`, then every `x ∈ A` is the vertex
of `finiteCone x (-v) r₀ 1 ⊆ U`. -/
theorem finiteCone_subset_of_closedBall_subset {U A : Set E} {v : E} {r₀ : ℝ}
    (hball : ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) :
    ∀ x ∈ A, finiteCone x (-v) r₀ 1 ⊆ U := by
  rintro x hx _ ⟨t, ht, b, hb, rfl⟩
  refine hball t ht x hx ?_
  rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hb
  rw [mem_closedBall, dist_eq_norm, show x + t • b - (x - t • v) = t • (b + v) by
    rw [smul_add]; abel, norm_smul, Real.norm_of_nonneg ht.1.le]
  exact mul_le_of_le_one_right ht.1.le hb.le

/-- **Old cone conditions imply the new one.** If `‖v‖ ≤ M` and
`closedBall (x - ρ • v) ρ ⊆ U` for all `0 < ρ < r₀` and `x ∈ A`, then
`ConeConditionOn U A (r₀ / 2) (1 / (M + 1))`. This covers `Sobolev.HasConeCondition U A w Λ r₀`
(`v = Λ • w`), the Lipschitz cone covers (piecewise, see `ConeConditionOn.iUnion`) and the inward
cone condition `closedBall (P - ε • a) ε ⊆ U` (`v = a`); see the module docstring. -/
theorem coneConditionOn_of_closedBall_subset [Nontrivial E] {U A : Set E} {v : E} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : ‖v‖ ≤ M)
    (hball : ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • v) ρ ⊆ U) :
    ConeConditionOn U A (r₀ / 2) (1 / (M + 1)) := by
  obtain ⟨d, hd, hdv⟩ := exists_norm_smul_eq (-v)
  rw [norm_neg] at hdv
  set a := ‖v‖
  have ha : 0 ≤ a := norm_nonneg v
  set θ := 1 / (M + 1) with hθ_def
  have hθ0 : 0 < θ := one_div_pos.2 (by linarith)
  have hθ1 : θ * (M + 1) = 1 := one_div_mul_cancel (by linarith)
  set c := (1 + θ) / (1 + a)
  have hc0 : 0 < c := by positivity
  have hc1 : c * (1 + a) = 1 + θ := div_mul_cancel₀ _ (by positivity)
  have hca : c * a ≤ 1 := by nlinarith
  have hθM : 0 ≤ θ * M := mul_nonneg hθ0.le (ha.trans hM)
  have hc2 : c ≤ 2 := by nlinarith [mul_nonneg hc0.le ha]
  refine fun x hx ↦ ⟨d, hd, fun y hy ↦ ?_⟩
  obtain ⟨t, ht, hy⟩ := mem_finiteCone_iff_dist_lt.1 hy
  have ht0 := ht.1
  refine hball (t * c) ⟨by positivity, by nlinarith [ht.2]⟩ x hx (mem_closedBall.2 ?_)
  have h1 : dist (x + t • d) (x - (t * c) • v) = t * (1 - c * a) := by
    rw [dist_eq_norm, show x + t • d - (x - (t * c) • v) = (t * (1 - c * a)) • d by
      rw [← neg_neg v, ← hdv]; module, norm_smul, hd, mul_one,
      Real.norm_of_nonneg (mul_nonneg ht0.le (by linarith))]
  nlinarith [dist_triangle y (x + t • d) (x - (t * c) • v)]

/-- The segment form of the old cone condition (`Sobolev.HasConeCondition U A w Λ r₀` unfolds to
the hypothesis, on `Fin d → ℝ` with the sup norm) gives the closed-ball form of
`coneConditionOn_of_closedBall_subset` (only `t = 1` is used). -/
theorem closedBall_subset_of_forall_add_smul_mem {U A : Set E} {w : E} {Λ r₀ : ℝ}
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ∀ x ∈ A, ∀ k : E, ‖k + (Λ * ρ) • w‖ ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, x + t • k ∈ U) :
    ∀ ρ ∈ Ioo 0 r₀, ∀ x ∈ A, closedBall (x - ρ • (Λ • w)) ρ ⊆ U := by
  intro ρ hρ x hx y hy
  have hk : ‖(y - x) + (Λ * ρ) • w‖ ≤ ρ := by
    rw [mem_closedBall, dist_eq_norm] at hy
    rwa [show y - x + (Λ * ρ) • w = y - (x - ρ • (Λ • w)) by rw [smul_smul, mul_comm]; abel]
  simpa using h ρ hρ.1 hρ.2 x hx (y - x) hk 1 ⟨zero_le_one, le_rfl⟩

/-- **The old cone condition implies the new one.** If (the unfolding of)
`Sobolev.HasConeCondition U A w Λ r₀` holds with `0 < r₀`, `‖w‖ ≤ 1`, `0 ≤ Λ`, then `A ⊆ U` and
`ConeConditionOn U A (r₀ / 2) (1 / (Λ + 1))`. -/
theorem coneConditionOn_of_forall_add_smul_mem [Nontrivial E] {U A : Set E} {w : E} {Λ r₀ : ℝ}
    (hr₀ : 0 < r₀) (hw : ‖w‖ ≤ 1) (hΛ : 0 ≤ Λ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ∀ x ∈ A, ∀ k : E, ‖k + (Λ * ρ) • w‖ ≤ ρ →
      ∀ t ∈ Icc (0 : ℝ) 1, x + t • k ∈ U) :
    A ⊆ U ∧ ConeConditionOn U A (r₀ / 2) (1 / (Λ + 1)) := by
  refine ⟨fun x hx ↦ ?_, coneConditionOn_of_closedBall_subset hr₀ ?_
    (closedBall_subset_of_forall_add_smul_mem h)⟩
  · simpa using h (r₀ / 2) (by positivity) (by linarith) x hx (-((Λ * (r₀ / 2)) • w))
      (by simp only [neg_add_cancel, norm_zero]; positivity) 0 ⟨le_rfl, zero_le_one⟩
  · rw [norm_smul, Real.norm_of_nonneg hΛ]
    exact mul_le_of_le_one_right hΛ hw

end PDEResLib
