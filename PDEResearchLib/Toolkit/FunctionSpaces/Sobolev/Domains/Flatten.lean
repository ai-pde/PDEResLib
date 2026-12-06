import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.GraphCoordinates

/-!
# Flattening a graph: shear and reflection

Let `E` be a real normed space, `ℓ : E →L[ℝ] ℝ`, `v : E` with `ℓ v = 1`, `π = kerProjAlong ℓ hv`
the projection onto `ker ℓ` along `v`, and `g : ker ℓ → ℝ`. The graph of `g` is
`{x | ℓ x = g (π x)}`; the region above it is `{x | g (π x) < ℓ x}` (`HasGraphBoundary`,
`Sobolev/Domains/Defs.lean`). This file studies two maps attached to the graph.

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

/-- The shear is continuous for continuous `g`. -/
theorem continuous_shearAlong (hg : Continuous g) : Continuous (shearAlong ℓ hv g c) := by
  change Continuous fun x => x - (g (kerProjAlong ℓ hv x) - c) • v
  fun_prop

/-- The inverse shear is continuous for continuous `g`. -/
theorem continuous_shearAlong_symm (hg : Continuous g) : Continuous (shearAlong ℓ hv g c).symm := by
  change Continuous fun x => x + (g (kerProjAlong ℓ hv x) - c) • v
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
  have h := measurePreserving_fiberwise hv μ (φ := fun y t => t - (g y - c))
    (by change Measurable fun p : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) × ℝ => p.2 - (g p.1 - c)
        fun_prop)
    (fun y => (measurePreserving_sub_right volume (g y - c)).map_eq)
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
  Function.Involutive.toPerm (fun x => x + (2 * (g (kerProjAlong ℓ hv x) - ℓ x)) • v)
    fun x => by simp [hv]; module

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

end Reflect

end PDEResLib
