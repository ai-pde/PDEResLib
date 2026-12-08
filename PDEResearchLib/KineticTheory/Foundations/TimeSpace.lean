import PDEResearchLib.KineticTheory.Foundations.Basic

/-!
# Time-space

Kinetic equations on the whole space depend on time `t ∈ ℝ` and position `x ∈ ℝᵈ`. Most of the
library writes a time-space point as a pair `(t, x) : ℝ × Vel d`. Fourier analysis in `(t, x)` needs
a Euclidean space instead: `TimeSpace d = EuclideanSpace ℝ (Option (Fin d))`, with time indexed by
`none` and the spatial coordinates by `some i`.

## Main definitions

* `KineticTheory.TimeSpace d`: the Euclidean time-space `ℝ^{1+d}`.
* `KineticTheory.timeSpaceIsometry : WithLp 2 (ℝ × Vel d) ≃ₗᵢ[ℝ] TimeSpace d`: the isometry for
  the `L²` product norm `‖(t, x)‖² = t² + ‖x‖²`.
* `KineticTheory.timeSpaceEquiv : (ℝ × Vel d) ≃L[ℝ] TimeSpace d`: the same map on the product
  `ℝ × Vel d` used elsewhere in the library.

## Main results

* `timeSpaceEquiv_apply_none`, `timeSpaceEquiv_apply_some`, `timeSpaceEquiv_symm_apply`: the
  coordinates.
* `norm_timeSpaceEquiv_sq`: `‖timeSpaceEquiv (t, x)‖² = t² + ‖x‖²`.
* `measurePreserving_timeSpaceEquiv`, `measurePreserving_timeSpaceEquiv_symm`: both directions
  preserve Lebesgue measure.

## Implementation notes

The product `ℝ × Vel d` carries the sup norm, so `timeSpaceEquiv` is a continuous linear
equivalence and not an isometry. The isometry is `timeSpaceIsometry`, defined on the `L²` product
`WithLp 2 (ℝ × Vel d)`; `timeSpaceEquiv` is `timeSpaceIsometry` composed with the identity
`ℝ × Vel d ≃ WithLp 2 (ℝ × Vel d)`, which preserves Lebesgue measure
(`WithLp.volume_preserving_toLp`).
-/

open MeasureTheory

noncomputable section

namespace KineticTheory

/-- Time-space coordinates, with time indexed by `none`. -/
abbrev TimeSpace (d : ℕ) := EuclideanSpace ℝ (Option (Fin d))

variable {d : ℕ}

/-- The coordinates `(t, x)` of time-space as a linear equivalence. -/
private def timeSpaceLinearEquiv : WithLp 2 (ℝ × Vel d) ≃ₗ[ℝ] TimeSpace d where
  toFun q := WithLp.toLp 2 fun i => Option.elim i (WithLp.ofLp q).1 fun j => (WithLp.ofLp q).2 j
  invFun z := WithLp.toLp 2 (z none, WithLp.toLp 2 fun j => z (some j))
  map_add' q q' := by
    ext i
    cases i <;> rfl
  map_smul' c q := by
    ext i
    cases i <;> rfl
  left_inv q := rfl
  right_inv z := by
    ext i
    cases i <;> rfl

/-- Time-space is `ℝ × Vel d` with the `L²` product norm: the coordinates `(t, x)` as a linear
isometry equivalence. -/
def timeSpaceIsometry : WithLp 2 (ℝ × Vel d) ≃ₗᵢ[ℝ] TimeSpace d :=
  timeSpaceLinearEquiv.isometryOfInner fun q q' => by
    simp [timeSpaceLinearEquiv, EuclideanSpace.inner_eq_star_dotProduct, WithLp.prod_inner_apply,
      dotProduct, Fintype.sum_option, mul_comm]

/-- The coordinates `(t, x) ↦ z`, `z none = t`, `z (some i) = xᵢ`, on the product `ℝ × Vel d`. -/
def timeSpaceEquiv : (ℝ × Vel d) ≃L[ℝ] TimeSpace d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Vel d)).symm.trans
    timeSpaceIsometry.toContinuousLinearEquiv

/-- `timeSpaceEquiv q none` equals `q.1`. -/
@[simp]
theorem timeSpaceEquiv_apply_none (q : ℝ × Vel d) : timeSpaceEquiv q none = q.1 :=
  rfl

/-- `timeSpaceEquiv q (some i)` equals `q.2 i`. -/
@[simp]
theorem timeSpaceEquiv_apply_some (q : ℝ × Vel d) (i : Fin d) :
    timeSpaceEquiv q (some i) = q.2 i :=
  rfl

/-- `timeSpaceEquiv.symm z` equals `(z none, WithLp.toLp 2 fun i => z (some i))`. -/
theorem timeSpaceEquiv_symm_apply (z : TimeSpace d) :
    timeSpaceEquiv.symm z = (z none, WithLp.toLp 2 fun i => z (some i)) :=
  rfl

/-- `timeSpaceEquiv q` equals `timeSpaceIsometry (WithLp.toLp 2 q)`. -/
theorem timeSpaceEquiv_eq_timeSpaceIsometry (q : ℝ × Vel d) :
    timeSpaceEquiv q = timeSpaceIsometry (WithLp.toLp 2 q) :=
  rfl

/-- `‖(t, x)‖² = t² + ‖x‖²` in time-space. -/
theorem norm_timeSpaceEquiv_sq (q : ℝ × Vel d) : ‖timeSpaceEquiv q‖ ^ 2 = q.1 ^ 2 + ‖q.2‖ ^ 2 := by
  rw [timeSpaceEquiv_eq_timeSpaceIsometry, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rfl

/-- `timeSpaceEquiv (d := d)` preserves volume. -/
theorem measurePreserving_timeSpaceEquiv :
    MeasurePreserving (timeSpaceEquiv (d := d)) :=
  (timeSpaceIsometry.measurePreserving).comp (WithLp.volume_preserving_toLp ℝ (Vel d))

/-- The inverse time-space coordinate equivalence preserves volume. -/
theorem measurePreserving_timeSpaceEquiv_symm :
    MeasurePreserving (timeSpaceEquiv (d := d)).symm :=
  (WithLp.volume_preserving_ofLp ℝ (Vel d)).comp timeSpaceIsometry.symm.measurePreserving

end KineticTheory
