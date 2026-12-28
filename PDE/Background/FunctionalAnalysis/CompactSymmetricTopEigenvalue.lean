import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The top eigenvalue of a compact positive symmetric operator

Let `T` be a compact, symmetric, positive (`⟪T x, x⟫ ≥ 0`) bounded operator on a real Hilbert
space `E`, `T ≠ 0`. Then

* `‖T‖` is an eigenvalue of `T`, with a unit eigenvector (`exists_eigenvector_norm`);
* `‖T‖ = max_{‖x‖ = 1} ⟪T x, x⟫`, the maximum being attained
  (`isGreatest_inner_apply_self_sphere`);
* every eigenvalue `μ` of `T` satisfies `μ ≤ ‖T‖` (`eigenvalue_le_norm`).

The proof combines Mathlib's `ContinuousLinearMap.spectralRadius_eq_nnnorm` (spectral radius of a
self-adjoint operator equals its norm), compactness of the spectrum, and the Fredholm alternative
`IsCompactOperator.hasEigenvalue_iff_mem_spectrum` (nonzero spectral points of a compact operator
are eigenvalues); positivity excludes the eigenvalue `−‖T‖`.
-/

open scoped InnerProductSpace NNReal ENNReal

namespace CompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟪T x, x⟫ ≤ ‖T‖ ‖x‖²`. -/
theorem inner_apply_self_le_norm (T : E →L[ℝ] E) (x : E) : ⟪T x, x⟫_ℝ ≤ ‖T‖ * ‖x‖ ^ 2 :=
  calc ⟪T x, x⟫_ℝ ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- For a positive operator, every eigenvalue is nonnegative. -/
theorem eigenvalue_nonneg_of_nonneg (T : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) μ) : 0 ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : T v = μ • v := hv.apply_eq_smul
  have h2 : ⟪T v, v⟫_ℝ = μ * ‖v‖ ^ 2 := by
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity [norm_pos_iff.mpr hv.2]
  have := hpos v
  rw [h2] at this
  exact nonneg_of_mul_nonneg_left this hv2

/-- Every eigenvalue satisfies `μ ≤ ‖T‖`. -/
theorem eigenvalue_le_norm (T : E →L[ℝ] E) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) μ) : μ ≤ ‖T‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : T v = μ • v := hv.apply_eq_smul
  have h2 : ⟪T v, v⟫_ℝ = μ * ‖v‖ ^ 2 := by
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity [norm_pos_iff.mpr hv.2]
  have := inner_apply_self_le_norm T v
  rw [h2] at this
  exact le_of_mul_le_mul_right this hv2

variable [CompleteSpace E]

/-- **The norm of a compact positive symmetric nonzero operator is an eigenvalue**, with a unit
eigenvector. -/
theorem exists_eigenvector_norm (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hs : (T : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : T ≠ 0) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = ‖T‖ • x := by
  have hsa : IsSelfAdjoint T := hs.isSelfAdjoint
  have hrad : spectralRadius ℝ T = ‖T‖₊ := ContinuousLinearMap.spectralRadius_eq_nnnorm T hsa
  -- the spectrum is nonempty since `‖T‖ ≠ 0`
  have hne : (spectrum ℝ T).Nonempty := by
    by_contra h
    have hempty : spectrum ℝ T = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have h0 : spectralRadius ℝ T = 0 := by
      rw [spectralRadius_eq_of_unital, hempty]; simp
    rw [hrad] at h0
    exact hT (nnnorm_eq_zero.mp (by exact_mod_cast h0))
  obtain ⟨k, hk, hkrad⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hne
  rw [hrad] at hkrad
  have hknorm : ‖k‖ = ‖T‖ := by
    have : ‖k‖₊ = ‖T‖₊ := ENNReal.coe_injective hkrad
    exact congrArg NNReal.toReal this
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hknorm
    exact hT (norm_eq_zero.mp hknorm.symm)
  have heig : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) k :=
    (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hc hk0).mpr hk
  have hk_nonneg : 0 ≤ k := eigenvalue_nonneg_of_nonneg T hpos heig
  have hkT : k = ‖T‖ := by rw [← hknorm, Real.norm_eq_abs, abs_of_nonneg hk_nonneg]
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hTv : T v = k • v := hv.apply_eq_smul
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_⟩
  rw [map_smul, hTv, smul_comm, hkT]

/-- **`‖T‖ = max_{‖x‖=1} ⟪T x, x⟫`**, the maximum being attained, for a compact positive symmetric
nonzero operator. -/
theorem isGreatest_inner_apply_self_sphere (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hs : (T : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : T ≠ 0) :
    IsGreatest {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ ⟪T x, x⟫_ℝ = r} ‖T‖ := by
  obtain ⟨x, hx1, hTx⟩ := exists_eigenvector_norm T hc hs hpos hT
  refine ⟨⟨x, hx1, ?_⟩, ?_⟩
  · rw [hTx, real_inner_smul_left, real_inner_self_eq_norm_sq, hx1]; ring
  · rintro r ⟨y, hy1, rfl⟩
    have := inner_apply_self_le_norm T y
    rwa [hy1, one_pow, mul_one] at this

/-- `‖T‖` is an eigenvalue of a compact positive symmetric nonzero operator. -/
theorem hasEigenvalue_norm (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hs : (T : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : T ≠ 0) :
    Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) ‖T‖ := by
  obtain ⟨x, hx1, hTx⟩ := exists_eigenvector_norm T hc hs hpos hT
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hTx, hx0⟩

end CompactSymmetric
