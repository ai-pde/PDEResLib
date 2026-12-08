import PDEResearchLib.Toolkit.FunctionalAnalysis.Hypocoercivity.OffDiagonal

/-!
# Example: the linear relaxation operator

[DMS09] treat the linear relaxation (BGK-type) collision operator `L = P - 1`, `P` the orthogonal
projection onto the local equilibria `U`. For it the collision hypotheses of the hypocoercivity
theorem hold with explicit constants, for any transport:

* (H1) with `λm = 1` (an equality): `-re ⟪L f, f⟫ = ‖(1 - P) f‖²`;
* `P L = 0`;
* the collision part of (H4) with constant `½`: `‖A L f‖ ≤ ½ ‖(1 - P) f‖` (`A L = -A`), for the
  compensator `A` of `(1 - P) T P`, without parity.

## Main results

* `LinearRelaxation.microscopic_coercivity`: (H1) with `λm = 1`.
* `LinearRelaxation.starProjection_relaxation`: `P L = 0`.
* `LinearRelaxation.norm_macroscopicCompensator_relaxation_le`: the collision part of (H4).

## References

* [DMS09] J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for kinetic equations with
  linear relaxation terms*, C. R. Math. Acad. Sci. Paris 347 (2009) 511–516.
-/

open scoped InnerProductSpace

namespace LinearRelaxation

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (U : Submodule 𝕜 H) [U.HasOrthogonalProjection]

/-- The linear relaxation operator `L = P - 1`. -/
noncomputable def relaxation : H →L[𝕜] H := U.starProjection - 1

/-- `L f = P f - f`. -/
theorem relaxation_apply (f : H) : relaxation U f = U.starProjection f - f := rfl

/-- `P L = 0`. -/
theorem starProjection_relaxation (f : H) : U.starProjection (relaxation U f) = 0 := by
  rw [relaxation_apply, map_sub,
    Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem f), sub_self]

/-- (H1) with `λm = 1`: `‖(1 - P) f‖² ≤ -re ⟪L f, f⟫` (an equality). -/
theorem microscopic_coercivity (f : H) :
    1 * ‖f - U.starProjection f‖ ^ 2 ≤ -RCLike.re ⟪relaxation U f, f⟫_𝕜 := by
  have h0 : ⟪f - U.starProjection f, U.starProjection f⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal (U.starProjection_apply_mem f)
      (U.sub_starProjection_mem_orthogonal f)
  have h : ⟪f - U.starProjection f, f⟫_𝕜 = ⟪f - U.starProjection f, f - U.starProjection f⟫_𝕜 := by
    rw [inner_sub_right _ f, h0, sub_zero]
  have e : U.starProjection f - f = -(f - U.starProjection f) := (neg_sub _ _).symm
  rw [relaxation_apply, e, inner_neg_left, _root_.map_neg, neg_neg, h, inner_self_eq_norm_sq,
    one_mul]

variable [CompleteSpace H] {T : H →ₗ.[𝕜] H}

/-- The collision part of (H4) with constant `½`: `‖A L f‖ ≤ ½ ‖(1 - P) f‖`, `A` the compensator
of `(1 - P) T P`. -/
theorem norm_macroscopicCompensator_relaxation_le
    (hB : ((T.starProjectionComp Uᗮ).compStarProjection U).IsClosed) (f : H) :
    ‖T.macroscopicCompensator U (relaxation U f)‖ ≤ 1 / 2 * ‖f - U.starProjection f‖ := by
  rw [relaxation_apply, map_sub, LinearPMap.macroscopicCompensator_starProjection hB, zero_sub,
    norm_neg]
  exact LinearPMap.norm_macroscopicCompensator_le hB f

end LinearRelaxation
