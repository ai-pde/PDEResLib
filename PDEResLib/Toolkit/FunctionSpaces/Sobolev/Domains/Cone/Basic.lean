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

/-- A finite cone contains the ball `ball (x + (h/2) • d) (h θ / 2)`. -/
theorem ball_subset_finiteCone {x d : E} {h θ : ℝ} (hh : 0 < h) :
    ball (x + (h / 2) • d) (h / 2 * θ) ⊆ finiteCone x d h θ := by
  intro y hy
  have hh2 : 0 < h / 2 := by positivity
  refine ⟨h / 2, ⟨hh2, by linarith⟩, (h / 2)⁻¹ • (y - x), ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm] at hy ⊢
    have e : (h / 2)⁻¹ • (y - x) - d = (h / 2)⁻¹ • (y - (x + (h / 2) • d)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hh2.ne', one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh2.le), inv_mul_lt_iff₀ hh2]
    exact hy
  · rw [smul_smul, mul_inv_cancel₀ hh2.ne', one_smul, add_sub_cancel]

/-- Perturbing the axis vector of a point of a cone: if `‖w - d‖ < θ`, `t > 0` and
`‖e‖ < t (θ - ‖w - d‖)`, then `w + t⁻¹ • e ∈ ball d θ`. -/
private theorem add_inv_smul_mem_ball {d w e : E} {t θ : ℝ} (ht : 0 < t)
    (he : ‖e‖ < t * (θ - ‖w - d‖)) : w + t⁻¹ • e ∈ ball d θ := by
  rw [mem_ball, dist_eq_norm]
  have h1 : ‖t⁻¹ • e‖ < θ - ‖w - d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), inv_mul_lt_iff₀ ht]
    exact he
  calc ‖w + t⁻¹ • e - d‖ = ‖(w - d) + t⁻¹ • e‖ := by congr 1; abel
    _ ≤ ‖w - d‖ + ‖t⁻¹ • e‖ := norm_add_le _ _
    _ < θ := by linarith

/-- If `t ≠ 0`, then `t • (w + t⁻¹ • e)` equals `t • w + e`. -/
private theorem smul_add_inv_smul {w e : E} {t : ℝ} (ht : t ≠ 0) :
    t • (w + t⁻¹ • e) = t • w + e := by
  rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- Finite cones are open. -/
theorem isOpen_finiteCone (x d : E) (h θ : ℝ) : IsOpen (finiteCone x d h θ) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨t, ht, w, hw, rfl⟩
  have hw' : ‖w - d‖ < θ := by rwa [mem_ball, dist_eq_norm] at hw
  refine ⟨t * (θ - ‖w - d‖), mul_pos ht.1 (by linarith), fun y hy ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hy
  refine ⟨t, ht, _, add_inv_smul_mem_ball ht.1 hy, ?_⟩
  rw [smul_add_inv_smul ht.1.ne']
  abel

/-- The set of vertices `x` whose cone `finiteCone x d h θ` lies in `U` is closed, for any `U`. -/
theorem isClosed_setOf_finiteCone_subset (U : Set E) (d : E) (h θ : ℝ) :
    IsClosed {x : E | finiteCone x d h θ ⊆ U} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_subset] at hx
  obtain ⟨_, ⟨t, ht, w, hw, rfl⟩, hy⟩ := hx
  have hw' : ‖w - d‖ < θ := by rwa [mem_ball, dist_eq_norm] at hw
  refine ⟨t * (θ - ‖w - d‖), mul_pos ht.1 (by linarith), fun x' hx' ↦ ?_⟩
  rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hx'
  simp only [mem_compl_iff, mem_ofPred_eq, not_subset]
  refine ⟨_, ⟨t, ht, _, add_inv_smul_mem_ball ht.1 hx', rfl⟩, ?_⟩
  rwa [smul_add_inv_smul ht.1.ne', show x' + (t • w + (x - x')) = x + t • w by abel]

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
  rcases le_or_gt h 0 with hh | hh
  · have : finiteCone x d h θ = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨t, ht, _⟩ ↦ by linarith [ht.1, ht.2]
    rw [this, insert_empty_eq]
    exact convex_singleton x
  rcases le_or_gt θ 0 with hθ | hθ
  · have : finiteCone x d h θ = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, _, w, hw, _⟩ ↦ by
      rw [ball_eq_empty.2 hθ] at hw; exact hw
    rw [this, insert_empty_eq]
    exact convex_singleton x
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_insert_finiteCone_iff hh hθ] at hy₁ hy₂ ⊢
  obtain ⟨t₁, ht₁, w₁, hw₁, rfl⟩ := hy₁
  obtain ⟨t₂, ht₂, w₂, hw₂, rfl⟩ := hy₂
  set τ := a * t₁ + b * t₂ with hτ
  have hτ0 : 0 ≤ τ := by have := ht₁.1; have := ht₂.1; positivity
  have hτh : τ < h := by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp only [τ, zero_mul, zero_add, one_mul]; exact ht₂.2
    calc τ < a * h + b * h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁.2 ha')
          (mul_le_mul_of_nonneg_left ht₂.2.le hb)
      _ = h := by rw [← add_mul, hab, one_mul]
  rcases hτ0.eq_or_lt with hτ0 | hτ0
  · have h₁ : a * t₁ = 0 := by have := ht₁.1; have := ht₂.1; nlinarith
    have h₂ : b * t₂ = 0 := by have := ht₁.1; have := ht₂.1; nlinarith
    refine ⟨0, ⟨le_rfl, hh⟩, d, mem_ball_self hθ, ?_⟩
    rw [zero_smul, add_zero, smul_add, smul_add, smul_smul, smul_smul, h₁, h₂, zero_smul,
      zero_smul, add_zero, add_zero, ← add_smul, hab, one_smul]
  · refine ⟨τ, ⟨hτ0.le, hτh⟩, (a * t₁ / τ) • w₁ + (b * t₂ / τ) • w₂, ?_, ?_⟩
    · refine convex_ball d θ hw₁ hw₂ (by have := ht₁.1; positivity)
        (by have := ht₂.1; positivity) ?_
      rw [← add_div, div_self hτ0.ne']
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hτ0.ne',
        mul_div_cancel₀ _ hτ0.ne', smul_add, smul_add, smul_smul, smul_smul]
      calc x + ((a * t₁) • w₁ + (b * t₂) • w₂)
          = (a + b) • x + ((a * t₁) • w₁ + (b * t₂) • w₂) := by rw [hab, one_smul]
        _ = _ := by rw [add_smul]; abel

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
  set N := ‖(L : E →L[ℝ] E')‖
  set N' := ‖(L.symm : E' →L[ℝ] E)‖
  set a := ‖L d‖
  have hdd : L.symm (L d) = d := L.symm_apply_apply d
  have ha1 : 1 ≤ N' * a := by
    calc (1 : ℝ) = ‖L.symm (L d)‖ := by rw [hdd, hd]
      _ ≤ N' * a := (L.symm : E' →L[ℝ] E).le_opNorm _
  have haN : a ≤ N := by
    calc a ≤ N * ‖d‖ := (L : E →L[ℝ] E').le_opNorm d
      _ = N := by rw [hd, mul_one]
  have ha0 : 0 < a := by
    rcases (norm_nonneg (L d)).eq_or_lt with h0 | h0
    · have : a = 0 := h0.symm
      rw [this, mul_zero] at ha1; linarith
    · exact h0
  have hN'0 : 0 < N' := by
    rcases (norm_nonneg (L.symm : E' →L[ℝ] E)).eq_or_lt with h0 | h0
    · have : N' = 0 := h0.symm
      rw [this, zero_mul] at ha1; linarith
    · exact h0
  refine ⟨a⁻¹ • L d, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le),
    inv_mul_cancel₀ ha0.ne'], ?_⟩
  rintro _ ⟨t, ht, w', hw', rfl⟩
  rw [mem_ball, dist_eq_norm] at hw'
  refine ⟨x + (t / a) • (a • L.symm w'), hsub ⟨t / a, ⟨div_pos ht.1 ha0, ?_⟩, _, ?_, rfl⟩, ?_⟩
  · rw [div_lt_iff₀ ha0]
    calc t < h / N' := ht.2
      _ ≤ h / N' * (N' * a) :=
          le_mul_of_one_le_right (ht.1.trans ht.2).le ha1
      _ = h * a := by field_simp
  · rw [mem_ball, dist_eq_norm]
    have e : a • L.symm w' - d = L.symm (a • (w' - a⁻¹ • L d)) := by
      rw [map_smul, map_sub, map_smul, hdd, smul_sub, smul_smul, mul_inv_cancel₀ ha0.ne',
        one_smul]
    rw [e]
    calc ‖L.symm (a • (w' - a⁻¹ • L d))‖ ≤ N' * ‖a • (w' - a⁻¹ • L d)‖ :=
          (L.symm : E' →L[ℝ] E).le_opNorm _
      _ = N' * a * ‖w' - a⁻¹ • L d‖ := by
          rw [norm_smul, Real.norm_of_nonneg ha0.le, mul_assoc]
      _ ≤ N' * N * ‖w' - a⁻¹ • L d‖ := by gcongr
      _ < N' * N * (θ / (N * N')) := mul_lt_mul_of_pos_left hw' (by
          have := ha0.trans_le haN; positivity)
      _ = θ := by have := ha0.trans_le haN; field_simp
  · rw [map_add, map_smul, map_smul, L.apply_symm_apply, smul_smul, div_mul_cancel₀ _ ha0.ne']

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

/-- **Convex sets have the cone condition**, with explicit constants: if `Ω` is convex and
`ball x₀ r ⊆ Ω ⊆ ball x₀ R`, then `ConeConditionOn Ω Ω (r / 4) (min 1 (r / R))`. -/
theorem coneConditionOn_of_convex [Nontrivial E] {Ω : Set E} (hΩ : Convex ℝ Ω) {x₀ : E}
    {r R : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ Ω) (hR : Ω ⊆ ball x₀ R) :
    ConeConditionOn Ω Ω (r / 4) (min 1 (r / R)) := by
  intro x hx
  have hxR : ‖x₀ - x‖ < R := by
    have := hR hx; rwa [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at this
  set L := ‖x₀ - x‖
  have hw2 : ∀ {d w : E}, ‖d‖ = 1 → w ∈ ball d (min 1 (r / R)) → ‖w‖ < 2 := by
    intro d w hd hw
    rw [mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - d) + d‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - d‖ + ‖d‖ := norm_add_le _ _
      _ < 2 := by linarith [min_le_left 1 (r / R)]
  rcases lt_or_ge L (r / 2) with hL | hL
  · -- the vertex is close to `x₀`: any axis works
    obtain ⟨d, hd⟩ := exists_norm_eq E zero_le_one
    refine ⟨d, hd, ?_⟩
    rintro _ ⟨t, ht, w, hw, rfl⟩
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    calc ‖x + t • w - x₀‖ = ‖t • w - (x₀ - x)‖ := by congr 1; abel
      _ ≤ ‖t • w‖ + L := norm_sub_le _ _
      _ < r := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          nlinarith [hw2 hd hw, ht.1, ht.2, norm_nonneg w]
  · -- the axis points towards `x₀`
    have hL0 : 0 < L := by linarith
    have hR0 : 0 < R := hL0.trans hxR
    refine ⟨L⁻¹ • (x₀ - x), by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le),
      inv_mul_cancel₀ hL0.ne'], ?_⟩
    rintro _ ⟨t, ht, w, hw, rfl⟩
    have hz : x + L • w ∈ Ω := by
      refine hball ?_
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have e : x + L • w - x₀ = L • (w - L⁻¹ • (x₀ - x)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hL0.ne', one_smul]; abel
      rw [e, norm_smul, Real.norm_of_nonneg hL0.le]
      calc L * ‖w - L⁻¹ • (x₀ - x)‖ ≤ R * ‖w - L⁻¹ • (x₀ - x)‖ :=
            mul_le_mul_of_nonneg_right hxR.le (norm_nonneg _)
        _ < R * (r / R) := mul_lt_mul_of_pos_left (hw.trans_le (min_le_right _ _)) hR0
        _ = r := by field_simp
    have hmem := hΩ.add_smul_sub_mem hx hz (t := t / L)
      ⟨div_nonneg ht.1.le hL0.le, (div_le_one hL0).2 (by linarith [ht.2])⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hL0.ne'] at hmem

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
  set a := ‖v‖ with ha_def
  have ha : 0 ≤ a := norm_nonneg v
  have hM0 : 0 ≤ M := ha.trans hM
  -- a unit axis `d` with `v = -a • d`
  obtain ⟨d, hd, hvd⟩ : ∃ d : E, ‖d‖ = 1 ∧ v = -(a • d) := by
    rcases eq_or_ne v 0 with hv | hv
    · obtain ⟨d, hd⟩ := exists_norm_eq E zero_le_one
      exact ⟨d, hd, by simp [ha_def, hv]⟩
    · have ha0 : 0 < a := norm_pos_iff.2 hv
      refine ⟨-(a⁻¹ • v), ?_, ?_⟩
      · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha), inv_mul_cancel₀ ha0.ne']
      · rw [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  set θ := 1 / (M + 1) with hθ_def
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ_def, div_le_one (by linarith)]; linarith
  have haθ : a * θ ≤ 1 := by
    rw [hθ_def, mul_one_div, div_le_one (by linarith)]; linarith
  set c := (1 + θ) / (1 + a) with hc_def
  have hc0 : 0 < c := by positivity
  have hca : c * a ≤ 1 := by
    rw [hc_def, div_mul_eq_mul_div, div_le_one (by linarith)]; nlinarith
  have hc1 : c * (1 + a) = 1 + θ := by rw [hc_def]; field_simp
  have hc2 : c ≤ 2 := by
    rw [hc_def, div_le_iff₀ (by linarith)]; nlinarith
  intro x hx
  refine ⟨d, hd, ?_⟩
  rintro _ ⟨t, ht, w, hw, rfl⟩
  rw [mem_ball, dist_eq_norm] at hw
  have hρ : t * c ∈ Ioo 0 r₀ := ⟨mul_pos ht.1 hc0, by nlinarith [ht.1, ht.2]⟩
  refine hball _ hρ x hx ?_
  rw [mem_closedBall, dist_eq_norm]
  have e : x + t • w - (x - (t * c) • v) = t • ((w - d) + (1 - c * a) • d) := by
    rw [hvd]
    module
  rw [e, norm_smul, Real.norm_of_nonneg ht.1.le]
  refine mul_le_mul_of_nonneg_left ?_ ht.1.le
  calc ‖(w - d) + (1 - c * a) • d‖ ≤ ‖w - d‖ + ‖(1 - c * a) • d‖ := norm_add_le _ _
    _ = ‖w - d‖ + (1 - c * a) := by
        rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (by linarith)]
    _ ≤ θ + (1 - c * a) := by linarith
    _ = c := by linarith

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
