import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Graph.GraphCoordinates

/-!
# Flattening a graph: shear and reflection

Let `E` be a real normed space, `ℓ : E →L[ℝ] ℝ`, `v : E` with `ℓ v = 1`, `π = kerProjAlong ℓ hv`
the projection onto `ker ℓ` along `v`, and `g : ker ℓ → ℝ`. The graph of `g` is
`{x | ℓ x = g (π x)}`; the region above it is `{x | g (π x) < ℓ x}` (`HasGraphBoundary`,
`Sobolev/Domains/Graph/Defs.lean`). This file studies two maps attached to the graph.

* The **shear** `shearAlong ℓ hv g c x = x - (g (π x) - c) • v` moves each point along `v`
  and flattens the graph to the hyperplane `{ℓ = c}`: it maps the region above the graph onto
  the half-space `{c < ℓ}`. It is a bijection with inverse `x ↦ x + (g (π x) - c) • v`, a
  homeomorphism for continuous `g`, preserves every additive Haar measure for measurable `g`,
  and is bi-Lipschitz for Lipschitz `g`.
* The **reflection** `reflectAlong ℓ hv g x = x + (2 * (g (π x) - ℓ x)) • v` across the graph is an
  involution fixing the graph and swapping its two sides; it preserves Haar measure for measurable
  `g` and is Lipschitz for Lipschitz `g`. For `x` and `y` on opposite sides of the graph,
  `‖x - reflectAlong y‖ ≤ C ‖x - y‖` (`norm_sub_reflectAlong_le`).

In graph coordinates `x ↦ (π x, ℓ x)` (`kerProdEquivAlong`) these are `(y, t) ↦ (y, t - g y + c)`
and `(y, t) ↦ (y, 2 g y - t)`.

## Main definitions

* `PDEResLib.shearAlong ℓ hv g c : E ≃ E`, with bundled versions `PDEResLib.shearAlongHomeomorph`
  and `PDEResLib.shearAlongMeasurableEquiv`.
* `PDEResLib.reflectAlong ℓ hv g : E ≃ E`, an involution.

## Main results

* `PDEResLib.image_shearAlong_setOf_lt`: the shear maps `{g (π x) < ℓ x}` onto `{c < ℓ z}`;
  `PDEResLib.image_shearAlong_setOf_eq`: the graph onto the hyperplane `{ℓ z = c}`.
* `PDEResLib.measurePreserving_shearAlong`, `PDEResLib.measurePreserving_reflectAlong`.
* `PDEResLib.lipschitzWith_shearAlong`, `PDEResLib.lipschitzWith_shearAlong_symm`:
  Lipschitz constant `1 + ‖v‖ L ‖π‖`; `PDEResLib.lipschitzWith_reflectAlong`: constant
  `‖π‖ + ‖v‖ (‖ℓ‖ + 2 L ‖π‖)`.
* `PDEResLib.norm_sub_reflectAlong_le`: for `x` above and `y` below the graph,
  `‖x - reflectAlong y‖ ≤ (‖π‖ + ‖v‖ (‖ℓ‖ + 2 L ‖π‖)) ‖x - y‖`; also the mirror case
  `PDEResLib.norm_sub_reflectAlong_le'` and the general form
  `PDEResLib.norm_sub_reflectAlong_le_of_mul_nonpos`.

Here `‖π‖ ≤ 1 + ‖ℓ‖ ‖v‖` (`PDEResLib.norm_kerProjAlong_le`); for an orthogonal splitting of an
inner product space with `‖ℓ‖ = ‖v‖ = 1`, `‖π‖ ≤ 1` and the constants become `1 + L` (shear) and
`2 + 2L` (reflection; the classical bound for `‖x - reflectAlong y‖` is `4 + 2L`).

## Implementation notes

Design: `Sobolev/Domains/DESIGN.md` §2.4 (local flattening) and §3 (measure-preserving shear
by a measurable `g`, Haar-null graphs). The maps are stated for arbitrary `(ℓ, v, g)`; charts
instantiate them. Lipschitz constants are stated with `‖π‖` (sharp in the orthogonal case) and
can be weakened with `PDEResLib.norm_kerProjAlong_le`.
-/

open MeasureTheory Set
open scoped NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E}

/-- A Lipschitz `g` on `ker ℓ` gives `|g (π x) - g (π y)| ≤ L ‖π‖ ‖x - y‖`. -/
private theorem abs_sub_comp_kerProjAlong_le (hv : ℓ v = 1)
    {g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (x y : E) :
    |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)| ≤
      L * ‖kerProjAlong ℓ hv‖ * ‖x - y‖ := by
  have := (hg.comp (kerProjAlong ℓ hv).lipschitzWith).dist_le_mul x y
  simpa [Real.dist_eq, dist_eq_norm] using this

/-! ### The shear -/

section Shear

variable (ℓ) (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ) (c : ℝ)

/-- The **shear** `x ↦ x - (g (π x) - c) • v` along `v`, which flattens the graph
`{ℓ x = g (π x)}` to the hyperplane `{ℓ x = c}`. Its inverse is `x ↦ x + (g (π x) - c) • v`. -/
noncomputable def shearAlong : E ≃ E where
  toFun x := x - (g (kerProjAlong ℓ hv x) - c) • v
  invFun x := x + (g (kerProjAlong ℓ hv x) - c) • v
  left_inv x := by simp
  right_inv x := by simp

/-- The shear is `x ↦ x - (g (π x) - c) • v`. -/
@[simp]
theorem shearAlong_apply (x : E) : shearAlong ℓ hv g c x
    = x - (g (kerProjAlong ℓ hv x) - c) • v := rfl

/-- The inverse shear is `x ↦ x + (g (π x) - c) • v`. -/
@[simp]
theorem shearAlong_symm_apply (x : E) :
    (shearAlong ℓ hv g c).symm x = x + (g (kerProjAlong ℓ hv x) - c) • v := rfl

variable {g c}

/-- The shear moves points along `v`, so it does not change `π`. -/
@[simp]
theorem kerProjAlong_shearAlong (x : E) :
    kerProjAlong ℓ hv (shearAlong ℓ hv g c x) = kerProjAlong ℓ hv x := by
  simp

/-- The inverse shear does not change `π`. -/
@[simp]
theorem kerProjAlong_shearAlong_symm (x : E) :
    kerProjAlong ℓ hv ((shearAlong ℓ hv g c).symm x) = kerProjAlong ℓ hv x := by
  simp

/-- The shear moves the height `ℓ x - g (π x)` above the graph to the height `ℓ - c`. -/
theorem apply_shearAlong (x : E) : ℓ (shearAlong ℓ hv g c x)
    = ℓ x - g (kerProjAlong ℓ hv x) + c := by
  simp [hv]; ring

/-- The inverse shear maps the height `ℓ - c` back to the height above the graph. -/
theorem apply_shearAlong_symm (x : E) :
    ℓ ((shearAlong ℓ hv g c).symm x) = ℓ x + g (kerProjAlong ℓ hv x) - c := by
  simp [hv]; ring

/-- The shear maps any set described by the base point `π x` and the height `ℓ x - g (π x)`
above the graph to the set described by `π z` and the height `ℓ z - c` above `{ℓ = c}`. -/
theorem image_shearAlong_setOf (P : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ → Prop) :
    shearAlong ℓ hv g c '' {x | P (kerProjAlong ℓ hv x) (ℓ x - g (kerProjAlong ℓ hv x))} =
      {z | P (kerProjAlong ℓ hv z) (ℓ z - c)} := by
  rw [Equiv.image_eq_preimage_symm]
  ext z
  simp only [mem_preimage, mem_ofPred_eq, kerProjAlong_shearAlong_symm, apply_shearAlong_symm]
  ring_nf

/-- The shear maps the region above the graph onto the half-space `{c < ℓ}`. -/
theorem image_shearAlong_setOf_lt :
    shearAlong ℓ hv g c '' {x | g (kerProjAlong ℓ hv x) < ℓ x} = {z | c < ℓ z} := by
  simpa only [sub_pos] using image_shearAlong_setOf ℓ hv (g := g) (c := c) fun _ s ↦ 0 < s

/-- The shear maps the closed region above the graph onto the closed half-space `{c ≤ ℓ}`. -/
theorem image_shearAlong_setOf_le :
    shearAlong ℓ hv g c '' {x | g (kerProjAlong ℓ hv x) ≤ ℓ x} = {z | c ≤ ℓ z} := by
  simpa only [sub_nonneg] using image_shearAlong_setOf ℓ hv (g := g) (c := c) fun _ s ↦ 0 ≤ s

/-- The shear maps the graph onto the hyperplane `{ℓ = c}`. -/
theorem image_shearAlong_setOf_eq :
    shearAlong ℓ hv g c '' {x | ℓ x = g (kerProjAlong ℓ hv x)} = {z | ℓ z = c} := by
  simpa only [sub_eq_zero] using image_shearAlong_setOf ℓ hv (g := g) (c := c) fun _ s ↦ s = 0

/-- The shear is continuous for continuous `g`. -/
theorem continuous_shearAlong (hg : Continuous g) : Continuous (shearAlong ℓ hv g c) := by
  change Continuous fun x ↦ x - (g (kerProjAlong ℓ hv x) - c) • v
  fun_prop

/-- The inverse shear is continuous for continuous `g`. -/
theorem continuous_shearAlong_symm (hg : Continuous g) : Continuous (shearAlong ℓ hv g c).symm := by
  change Continuous fun x ↦ x + (g (kerProjAlong ℓ hv x) - c) • v
  fun_prop

/-- The shear as a homeomorphism, for continuous `g`. -/
noncomputable def shearAlongHomeomorph (hg : Continuous g) : E ≃ₜ E where
  toEquiv := shearAlong ℓ hv g c
  continuous_toFun := continuous_shearAlong ℓ hv hg
  continuous_invFun := continuous_shearAlong_symm ℓ hv hg

/-- `shearAlongHomeomorph` is the shear. -/
@[simp]
theorem coe_shearAlongHomeomorph (hg : Continuous g) : ⇑(shearAlongHomeomorph ℓ hv (c := c) hg) =
    shearAlong ℓ hv g c := rfl

/-- The inverse of `shearAlongHomeomorph` is the inverse shear. -/
@[simp]
theorem coe_shearAlongHomeomorph_symm (hg : Continuous g) :
    ⇑(shearAlongHomeomorph ℓ hv (c := c) hg).symm = (shearAlong ℓ hv g c).symm := rfl

/-- The shear is Lipschitz with constant `1 + ‖v‖ L ‖π‖` for an `L`-Lipschitz `g`. -/
theorem lipschitzWith_shearAlong {L : ℝ≥0} (hg : LipschitzWith L g) :
    LipschitzWith (1 + ‖v‖₊ * L * ‖kerProjAlong ℓ hv‖₊) (shearAlong ℓ hv g c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy : shearAlong ℓ hv g c x - shearAlong ℓ hv g c y =
      (x - y) - (g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)) • v := by
    simp only [shearAlong_apply]; module
  rw [dist_eq_norm, dist_eq_norm, hxy]
  have h := abs_sub_comp_kerProjAlong_le hv hg x y
  calc _ ≤ ‖x - y‖ + |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)| * ‖v‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ + L * ‖kerProjAlong ℓ hv‖ * ‖x - y‖ * ‖v‖ := by gcongr
    _ = _ := by push_cast; ring

/-- The inverse shear is Lipschitz with constant `1 + ‖v‖ L ‖π‖` for an `L`-Lipschitz `g`. -/
theorem lipschitzWith_shearAlong_symm {L : ℝ≥0} (hg : LipschitzWith L g) :
    LipschitzWith (1 + ‖v‖₊ * L * ‖kerProjAlong ℓ hv‖₊) (shearAlong ℓ hv g c).symm := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy : (shearAlong ℓ hv g c).symm x - (shearAlong ℓ hv g c).symm y =
      (x - y) + (g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)) • v := by
    simp only [shearAlong_symm_apply]; module
  rw [dist_eq_norm, dist_eq_norm, hxy]
  have h := abs_sub_comp_kerProjAlong_le hv hg x y
  calc _ ≤ ‖x - y‖ + |g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)| * ‖v‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ + L * ‖kerProjAlong ℓ hv‖ * ‖x - y‖ * ‖v‖ := by gcongr
    _ = _ := by push_cast; ring

section Measure

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The shear is measurable for measurable `g`. -/
theorem measurable_shearAlong (hg : Measurable g) : Measurable (shearAlong ℓ hv g c) := by
  exact measurable_id.sub
    (((hg.comp (kerProjAlong ℓ hv).continuous.measurable).sub_const c).smul_const v)

/-- The inverse shear is measurable for measurable `g`. -/
theorem measurable_shearAlong_symm (hg : Measurable g) : Measurable (shearAlong ℓ hv g c).symm := by
  exact measurable_id.add
    (((hg.comp (kerProjAlong ℓ hv).continuous.measurable).sub_const c).smul_const v)

/-- The shear as a measurable equivalence, for measurable `g`. -/
noncomputable def shearAlongMeasurableEquiv (hg : Measurable g) : E ≃ᵐ E where
  toEquiv := shearAlong ℓ hv g c
  measurable_toFun := measurable_shearAlong ℓ hv hg
  measurable_invFun := measurable_shearAlong_symm ℓ hv hg

/-- `shearAlongMeasurableEquiv` is the shear. -/
@[simp]
theorem coe_shearAlongMeasurableEquiv (hg : Measurable g) :
    ⇑(shearAlongMeasurableEquiv ℓ hv (c := c) hg) = shearAlong ℓ hv g c := rfl

/-- The inverse of `shearAlongMeasurableEquiv` is the inverse shear. -/
@[simp]
theorem coe_shearAlongMeasurableEquiv_symm (hg : Measurable g) :
    ⇑(shearAlongMeasurableEquiv ℓ hv (c := c) hg).symm = (shearAlong ℓ hv g c).symm := rfl

omit [SecondCountableTopology E] in
/-- **The shear preserves Haar measure** for measurable `g`. -/
theorem measurePreserving_shearAlong [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hg : Measurable g) : MeasurePreserving (shearAlong ℓ hv g c) μ μ := by
  have h := measurePreserving_fiberwise hv μ (φ := fun y t ↦ t - (g y - c))
    (by change Measurable fun p : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ ↦ p.2 - (g p.1 - c)
        fun_prop)
    (.of_forall (fun y ↦ (measurePreserving_sub_right volume (g y - c)).map_eq))
  convert h using 1
  ext x
  simp only [shearAlong_apply, coe_kerProjAlong]
  module

omit [SecondCountableTopology E] in
/-- The inverse shear preserves Haar measure for measurable `g`. -/
theorem measurePreserving_shearAlong_symm [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hg : Measurable g) : MeasurePreserving (shearAlong ℓ hv g c).symm μ μ :=
  (measurePreserving_shearAlong ℓ hv μ hg).symm (shearAlongMeasurableEquiv ℓ hv hg)

end Measure

end Shear

/-! ### The reflection across a graph -/

section Reflect

variable (ℓ) (hv : ℓ v = 1) (g : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) → ℝ)

/-- The **reflection** `x ↦ x + (2 * (g (π x) - ℓ x)) • v` across the graph `{ℓ x = g (π x)}`
along `v`, an involution. In graph coordinates it is `(y, t) ↦ (y, 2 g y - t)`. -/
noncomputable def reflectAlong : E ≃ E :=
  Function.Involutive.toPerm (fun x ↦ x + (2 * (g (kerProjAlong ℓ hv x) - ℓ x)) • v)
    fun x ↦ by simp [hv]; module

/-- The reflection is `x ↦ x + (2 * (g (π x) - ℓ x)) • v`. -/
theorem reflectAlong_apply (x : E) :
    reflectAlong ℓ hv g x = x + (2 * (g (kerProjAlong ℓ hv x) - ℓ x)) • v := rfl

/-- The reflection is its own inverse. -/
@[simp]
theorem reflectAlong_symm : (reflectAlong ℓ hv g).symm = reflectAlong ℓ hv g := rfl

/-- The reflection is an involution. -/
@[simp]
theorem reflectAlong_reflectAlong (x : E) : reflectAlong ℓ hv g (reflectAlong ℓ hv g x) = x :=
  (reflectAlong ℓ hv g).apply_symm_apply x

/-- The reflection is an involution. -/
theorem reflectAlong_involutive : Function.Involutive (reflectAlong ℓ hv g) :=
  reflectAlong_reflectAlong ℓ hv g

variable {g}

/-- The reflection moves points along `v`, so it does not change `π`. -/
@[simp]
theorem kerProjAlong_reflectAlong (x : E) :
    kerProjAlong ℓ hv (reflectAlong ℓ hv g x) = kerProjAlong ℓ hv x := by
  simp [reflectAlong_apply]

/-- The reflection maps the height `ℓ x - g (π x)` above the graph to its negative. -/
@[simp]
theorem apply_reflectAlong (x : E) :
    ℓ (reflectAlong ℓ hv g x) = 2 * g (kerProjAlong ℓ hv x) - ℓ x := by
  simp [reflectAlong_apply, hv]; ring

/-- The reflection fixes exactly the graph. -/
theorem reflectAlong_eq_self_iff {x : E} : reflectAlong ℓ hv g x = x
    ↔ ℓ x = g (kerProjAlong ℓ hv x) := by
  rw [reflectAlong_apply, add_eq_left, smul_eq_zero, or_iff_left (ne_zero_of_apply_eq_one hv),
    mul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero, eq_comm]

/-- The reflection maps the region below the graph to the region above it. -/
theorem lt_apply_reflectAlong_iff {x : E} :
    g (kerProjAlong ℓ hv (reflectAlong ℓ hv g x)) < ℓ (reflectAlong ℓ hv g x) ↔
      ℓ x < g (kerProjAlong ℓ hv x) := by
  rw [kerProjAlong_reflectAlong, apply_reflectAlong]; constructor <;> intro h <;> linarith

/-- The reflection maps the region above the graph to the region below it. -/
theorem apply_reflectAlong_lt_iff {x : E} :
    ℓ (reflectAlong ℓ hv g x) < g (kerProjAlong ℓ hv (reflectAlong ℓ hv g x)) ↔
      g (kerProjAlong ℓ hv x) < ℓ x := by
  rw [kerProjAlong_reflectAlong, apply_reflectAlong]; constructor <;> intro h <;> linarith

/-- The reflection maps the region above the graph onto the region below it. -/
theorem image_reflectAlong_setOf_lt :
    reflectAlong ℓ hv g '' {x | g (kerProjAlong ℓ hv x) < ℓ x} =
      {x | ℓ x < g (kerProjAlong ℓ hv x)} := by
  rw [Equiv.image_eq_preimage_symm, reflectAlong_symm]
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  exact lt_apply_reflectAlong_iff ℓ hv

/-- The reflection maps the region below the graph onto the region above it. -/
theorem image_reflectAlong_setOf_gt :
    reflectAlong ℓ hv g '' {x | ℓ x < g (kerProjAlong ℓ hv x)} =
      {x | g (kerProjAlong ℓ hv x) < ℓ x} := by
  rw [Equiv.image_eq_preimage_symm, reflectAlong_symm]
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  exact apply_reflectAlong_lt_iff ℓ hv

/-- The reflection is continuous for continuous `g`. -/
theorem continuous_reflectAlong (hg : Continuous g) : Continuous (reflectAlong ℓ hv g) := by
  change Continuous fun x ↦ x + (2 * (g (kerProjAlong ℓ hv x) - ℓ x)) • v
  fun_prop

/-- The reflection is measurable for measurable `g`. -/
theorem measurable_reflectAlong [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hg : Measurable g) :
    Measurable (reflectAlong ℓ hv g) := by
  exact measurable_id.add ((measurable_const.mul
    ((hg.comp (kerProjAlong ℓ hv).continuous.measurable).sub ℓ.continuous.measurable)).smul_const v)

/-- **The reflection preserves Haar measure** for measurable `g`. -/
theorem measurePreserving_reflectAlong [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hg : Measurable g) :
    MeasurePreserving (reflectAlong ℓ hv g) μ μ := by
  have h := measurePreserving_fiberwise hv μ (φ := fun y t ↦ 2 * g y - t)
    (by change Measurable fun p : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ ↦ 2 * g p.1 - p.2
        fun_prop)
    (.of_forall (fun y ↦ (Measure.measurePreserving_sub_left volume (2 * g y)).map_eq))
  convert h using 1
  ext x
  simp only [reflectAlong_apply, coe_kerProjAlong]
  module

/-- `‖π x + t • v‖ ≤ ‖π‖ ‖x‖ + |t| ‖v‖`. -/
private theorem norm_coe_kerProjAlong_add_smul_le (x : E) (t : ℝ) :
    ‖(kerProjAlong ℓ hv x : E) + t • v‖ ≤ ‖kerProjAlong ℓ hv‖ * ‖x‖ + |t| * ‖v‖ :=
  (norm_add_le _ _).trans (add_le_add ((kerProjAlong ℓ hv).le_opNorm x)
    (by rw [norm_smul, Real.norm_eq_abs]))

/-- The reflection is Lipschitz with constant `‖π‖ + ‖v‖ (‖ℓ‖ + 2 L ‖π‖)`. -/
theorem lipschitzWith_reflectAlong {L : ℝ≥0} (hg : LipschitzWith L g) :
    LipschitzWith (‖kerProjAlong ℓ hv‖₊ + ‖v‖₊ * (‖ℓ‖₊ + 2 * L * ‖kerProjAlong ℓ hv‖₊))
      (reflectAlong ℓ hv g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set d := g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)
  have hxy : reflectAlong ℓ hv g x - reflectAlong ℓ hv g y =
      (kerProjAlong ℓ hv (x - y) : E) + (2 * d - ℓ (x - y)) • v := by
    rw [coe_kerProjAlong]; simp only [reflectAlong_apply, map_sub, d]; module
  rw [dist_eq_norm, dist_eq_norm, hxy]
  have h : |d| ≤ L * ‖kerProjAlong ℓ hv‖ * ‖x - y‖ := abs_sub_comp_kerProjAlong_le hv hg x y
  have hℓ : |ℓ (x - y)| ≤ ‖ℓ‖ * ‖x - y‖ := by simpa using ℓ.le_opNorm (x - y)
  have habs : |2 * d - ℓ (x - y)| ≤ (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  calc _ ≤ ‖kerProjAlong ℓ hv‖ * ‖x - y‖ + |2 * d - ℓ (x - y)| * ‖v‖ :=
        norm_coe_kerProjAlong_add_smul_le ℓ hv _ _
    _ ≤ ‖kerProjAlong ℓ hv‖ * ‖x - y‖ +
        (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ * ‖v‖ := by gcongr
    _ = _ := by push_cast; ring

/-- **Distance to the reflected point**, general form: if `x` and `y` lie on opposite closed sides
of the graph, i.e. `(ℓ x - g (π x)) (ℓ y - g (π y)) ≤ 0`, then
`‖x - reflectAlong y‖ ≤ (‖π‖ + ‖v‖ (‖ℓ‖ + 2 L ‖π‖)) ‖x - y‖`. -/
theorem norm_sub_reflectAlong_le_of_mul_nonpos {L : ℝ≥0} (hg : LipschitzWith L g) {x y : E}
    (hxy : (ℓ x - g (kerProjAlong ℓ hv x)) * (ℓ y - g (kerProjAlong ℓ hv y)) ≤ 0) :
    ‖x - reflectAlong ℓ hv g y‖ ≤
      (‖kerProjAlong ℓ hv‖ + ‖v‖ * (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖)) * ‖x - y‖ := by
  set a := ℓ x - g (kerProjAlong ℓ hv x)
  set b := ℓ y - g (kerProjAlong ℓ hv y)
  set d := g (kerProjAlong ℓ hv x) - g (kerProjAlong ℓ hv y)
  have he : x - reflectAlong ℓ hv g y = (kerProjAlong ℓ hv (x - y) : E) + (a + b + d) • v := by
    rw [coe_kerProjAlong]; simp only [reflectAlong_apply, map_sub, a, b, d]; module
  have hab : |a + b| ≤ |a - b| := sq_le_sq.1 (by nlinarith)
  have h : |d| ≤ L * ‖kerProjAlong ℓ hv‖ * ‖x - y‖ := abs_sub_comp_kerProjAlong_le hv hg x y
  have hℓ : |ℓ (x - y)| ≤ ‖ℓ‖ * ‖x - y‖ := by simpa using ℓ.le_opNorm (x - y)
  have hab' : |a - b| ≤ (‖ℓ‖ + L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ := by
    have : a - b = ℓ (x - y) - d := by simp only [a, b, d, map_sub]; ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have habd : |a + b + d| ≤ (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ :=
    (abs_add_le _ _).trans (by linarith)
  rw [he]
  calc _ ≤ ‖kerProjAlong ℓ hv‖ * ‖x - y‖ + |a + b + d| * ‖v‖ :=
        norm_coe_kerProjAlong_add_smul_le ℓ hv _ _
    _ ≤ ‖kerProjAlong ℓ hv‖ * ‖x - y‖ +
        (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖) * ‖x - y‖ * ‖v‖ := by gcongr
    _ = _ := by ring

/-- **Distance to the reflected point** (Di Nezza–Palatucci–Valdinoci, Lemma 5.2): for `x` on or
above the graph and `y` on or below it,
`‖x - reflectAlong y‖ ≤ (‖π‖ + ‖v‖ (‖ℓ‖ + 2 L ‖π‖)) ‖x - y‖`. -/
theorem norm_sub_reflectAlong_le {L : ℝ≥0} (hg : LipschitzWith L g) {x y : E}
    (hx : g (kerProjAlong ℓ hv x) ≤ ℓ x) (hy : ℓ y ≤ g (kerProjAlong ℓ hv y)) :
    ‖x - reflectAlong ℓ hv g y‖ ≤
      (‖kerProjAlong ℓ hv‖ + ‖v‖ * (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖)) * ‖x - y‖ :=
  norm_sub_reflectAlong_le_of_mul_nonpos ℓ hv hg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx) (sub_nonpos.2 hy))

/-- The mirror case of `norm_sub_reflectAlong_le`: `x` on or below the graph, `y` on or above it. -/
theorem norm_sub_reflectAlong_le' {L : ℝ≥0} (hg : LipschitzWith L g) {x y : E}
    (hx : ℓ x ≤ g (kerProjAlong ℓ hv x)) (hy : g (kerProjAlong ℓ hv y) ≤ ℓ y) :
    ‖x - reflectAlong ℓ hv g y‖ ≤
      (‖kerProjAlong ℓ hv‖ + ‖v‖ * (‖ℓ‖ + 2 * L * ‖kerProjAlong ℓ hv‖)) * ‖x - y‖ :=
  norm_sub_reflectAlong_le_of_mul_nonpos ℓ hv hg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hy))

end Reflect

end PDEResLib
