import PDEResLib.Toolkit.FunctionalAnalysis.Operators.SquareRootSeries
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.Examples
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Square roots of positive symbols

Let `T` be a symbol of order `0` whose values are self-adjoint operators on a finite-dimensional
Hilbert space with `c ‖u‖² ≤ Re ⟪T(x, ξ) u, u⟫` for a constant `c > 0`. Then `T` is the square of a
self-adjoint symbol of order `0`.

## Main results

* `ContinuousLinearMap.norm_one_sub_smul_le`: `‖1 − c K⁻² T‖ ≤ √(1 − c² K⁻²)` for an operator with
  `c ‖u‖² ≤ Re ⟪T u, u⟫` and `‖T‖ ≤ K`.
* `IsSymbol.exists_sqrt`: **the square root of a positive symbol**.

## Implementation notes

The square root is the binomial series of `√(1 − S)` with `S = 1 − c K⁻² T`, up to a constant
factor. The bound for `‖S‖` shows that the values of `S` lie in a compact subset of the unit ball,
where the series is a smooth function.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Section 18.1.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If `c ‖u‖² ≤ Re ⟪T u, u⟫` and `‖T‖ ≤ K`, then `‖1 − c K⁻² T‖ ≤ √(1 − c² K⁻²)`. -/
theorem _root_.ContinuousLinearMap.norm_one_sub_smul_le {T : F →L[ℂ] F} {c K : ℝ} (hc : 0 ≤ c)
    (hK : 0 < K) (hTK : ‖T‖ ≤ K) (hT : ∀ u, c * ‖u‖ ^ 2 ≤ (⟪T u, u⟫_ℂ).re) :
    ‖1 - (c / K ^ 2) • T‖ ≤ √(1 - c ^ 2 / K ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  let ε : ℝ := c / K ^ 2
  have hε : 0 ≤ ε := by positivity
  have h1 : ‖T u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le hTK u) 2
  have h2 : ‖(1 - ε • T) u‖ ^ 2 ≤ (1 - c ^ 2 / K ^ 2) * ‖u‖ ^ 2 := by
    have h3 : (1 - ε • T) u = u - (ε : ℂ) • T u := by
      rw [Complex.coe_smul]
      rfl
    have h4 : (⟪u, (ε : ℂ) • T u⟫_ℂ).re = ε * (⟪T u, u⟫_ℂ).re := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm u (T u), Complex.conj_re]
    have h5 := norm_sub_sq (𝕜 := ℂ) u ((ε : ℂ) • T u)
    simp only [RCLike.re_to_complex] at h5
    rw [h3, h5, h4, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε, mul_pow]
    have h6 := mul_le_mul_of_nonneg_left (hT u) hε
    have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have h8 : ε * c = c ^ 2 / K ^ 2 := by simp only [ε]; ring
    have h9 : ε ^ 2 * K ^ 2 = c ^ 2 / K ^ 2 := by simp only [ε]; field_simp
    calc _ ≤ ‖u‖ ^ 2 - 2 * (ε * (c * ‖u‖ ^ 2)) + ε ^ 2 * (K ^ 2 * ‖u‖ ^ 2) := by linarith
      _ = ‖u‖ ^ 2 - 2 * (ε * c) * ‖u‖ ^ 2 + ε ^ 2 * K ^ 2 * ‖u‖ ^ 2 := by ring
      _ = _ := by rw [h8, h9]; ring
  refine (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h2)).2 h2 |>.trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

variable [CompleteSpace F] [FiniteDimensional ℂ F] {ρ δ : ℝ} {T : E × E → F →L[ℂ] F}

/-- **The square root of a positive symbol**: a symbol `T` of order `0` with self-adjoint values and
`c ‖u‖² ≤ Re ⟪T(x, ξ) u, u⟫` for a constant `c > 0` is the square of a symbol of order `0` with
self-adjoint values. -/
theorem IsSymbol.exists_sqrt (hT : IsSymbol ρ δ 0 T) (hsa : ∀ z, IsSelfAdjoint (T z)) {c : ℝ}
    (hc : 0 < c) (hpos : ∀ z u, c * ‖u‖ ^ 2 ≤ (⟪T z u, u⟫_ℂ).re) :
    ∃ b : E × E → F →L[ℂ] F, IsSymbol ρ δ 0 b ∧ (∀ z, IsSelfAdjoint (b z)) ∧
      ∀ z, b z ∘L b z = T z := by
  obtain ⟨K₀, -, hK₀⟩ := hT.norm_le
  simp only [Real.rpow_zero, mul_one] at hK₀
  let K : ℝ := max K₀ c
  have hK : 0 < K := hc.trans_le (le_max_right _ _)
  let ε : ℝ := c / K ^ 2
  have hε : 0 < ε := by positivity
  let q : ℝ := √(1 - c ^ 2 / K ^ 2)
  have hq : q < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact sub_lt_self _ (by positivity)
  let S : E × E → F →L[ℂ] F := fun z ↦ 1 - ε • T z
  have hS (z) : ‖S z‖ ≤ q := ContinuousLinearMap.norm_one_sub_smul_le hc.le hK
    ((hK₀ z).trans (le_max_left _ _)) (hpos z)
  have hSs : IsSymbol ρ δ 0 S :=
    (isSymbol_const _).sub (hT.clm_comp (ε • ContinuousLinearMap.id ℝ (F →L[ℂ] F)))
  have : ProperSpace (F →L[ℂ] F) := FiniteDimensional.proper ℂ _
  have h1 : IsSymbol ρ δ 0 fun z ↦ sqrtOneSub (S z) :=
    hSs.comp_contDiffOn Metric.isOpen_ball (isCompact_closedBall 0 q)
      (Metric.closedBall_subset_ball hq) contDiffOn_sqrtOneSub
      fun z ↦ mem_closedBall_zero_iff.2 (hS z)
  refine ⟨fun z ↦ (√ε)⁻¹ • sqrtOneSub (S z),
    h1.clm_comp ((√ε)⁻¹ • ContinuousLinearMap.id ℝ (F →L[ℂ] F)), fun z ↦ ?_, fun z ↦ ?_⟩
  · refine IsSelfAdjoint.smul (.all _) (IsSelfAdjoint.sqrtOneSub ?_)
    exact (IsSelfAdjoint.one _).sub ((IsSelfAdjoint.all ε).smul (hsa z))
  · change ((√ε)⁻¹ • sqrtOneSub (S z)) * ((√ε)⁻¹ • sqrtOneSub (S z)) = T z
    rw [smul_mul_smul_comm, sqrtOneSub_mul_self ((hS z).trans_lt hq), ← mul_inv,
      Real.mul_self_sqrt hε.le, sub_sub_cancel, inv_smul_smul₀ hε.ne']

end PDEResLib
