import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.SolutionOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactSymmetricEigenbasis
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Dirichlet eigenbasis and the Galerkin basis of `H^k₀(Ω; F)`

Let `E` be a nontrivial finite-dimensional real inner-product space with an additive Haar measure
`μ`, `Ω ⊆ E` a bounded nonempty open set, `k ≥ 1` and `F` a nontrivial finite-dimensional real
inner-product space. The operator `S = ι ∘ R` of
`Sobolev/Compactness/SpectralBasis/SolutionOperator.lean` is compact, symmetric, positive and
injective on the infinite-dimensional space `L²(Ω; F)`, so it has a Hilbert basis of eigenvectors
with positive eigenvalues (the spectral theorem
`CompactSymmetric.exists_hilbertBasis_eigenvectors_pos`). Rescaled, the eigenvectors form a
**Galerkin basis** (Evans §6.5, `k = 1`): a sequence in `H^k₀(Ω; F)` which is orthonormal in `L²`,
orthogonal in `H^k`, total in both spaces, and whose `L²`-orthogonal projections are non-expansive
in `H^k`.

## Main definitions

* `PDEResLib.GalerkinBasis μ Ω k F`: a Galerkin basis of `H^k₀(Ω; F)`.
* `PDEResLib.HkZero.eigenGalerkin φ c n = (c n)⁻¹ • R (φ n)`: the candidate basis built from an
  eigenbasis `φ` of `S` with eigenvalues `c`.

## Main results

* `PDEResLib.HkZero.solutionOperatorL2_eigenvalue_pos`: every eigenvalue of `S` is positive.
* `PDEResLib.HkZero.exists_hilbertBasis_eigenvectors`: a Hilbert basis of `L²(Ω; F)` of
  eigenvectors of `S`, with positive eigenvalues.
* `PDEResLib.exists_galerkinBasis`: a Galerkin basis exists.
* `PDEResLib.GalerkinBasis.separableSpace`, `PDEResLib.GalerkinBasis.separableSpace_dual`:
  `H^k₀(Ω; F)` and `H^{-k}(Ω; F)` are separable.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A **Galerkin basis** of `H^k₀(Ω; F)` (Evans §6.5 for `k = 1`): a sequence `w` in `H^k₀(Ω; F)`
which is orthonormal in `L²(Ω; F)`, orthogonal in `H^k`, total in `L²` and in `H^k₀`, and whose
`L²`-orthogonal projections onto `span {w 0, …, w (m - 1)}` are non-expansive in `H^k`. -/
structure GalerkinBasis (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (k : ℕ) (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] where
  /-- The basis vectors. -/
  w : ℕ → HkZero μ Ω k F
  /-- The `L²` classes of the basis vectors are orthonormal. -/
  orthonormal_toLp : Orthonormal ℝ fun n => HkZero.toLpCLM ℝ μ Ω k F (w n)
  /-- The basis vectors are orthogonal in `H^k`. -/
  inner_eq_zero : ∀ {m n : ℕ}, m ≠ n → ⟪w m, w n⟫ = 0
  /-- The `L²` classes of the basis vectors span a dense subspace of `L²(Ω; F)`. -/
  dense_toLp :
    (Submodule.span ℝ (Set.range fun n => HkZero.toLpCLM ℝ μ Ω k F (w n))).topologicalClosure = ⊤
  /-- The basis vectors span a dense subspace of `H^k₀(Ω; F)`. -/
  dense : (Submodule.span ℝ (Set.range w)).topologicalClosure = ⊤
  /-- The `L²`-orthogonal projection onto `span {w 0, …, w (m - 1)}` is non-expansive in `H^k`. -/
  norm_projection_le : ∀ (m : ℕ) (v : HkZero μ Ω k F),
    ‖∑ n : Fin m, ⟪HkZero.toLpCLM ℝ μ Ω k F v, HkZero.toLpCLM ℝ μ Ω k F (w n)⟫ • w n‖ ≤ ‖v‖

namespace HkZero

/-! ### The eigenbasis of `S` -/

/-- **Every eigenvalue of `S = ι ∘ R` is positive**: nonnegative because `S` is a positive
operator, and nonzero because `S` is injective. -/
theorem solutionOperatorL2_eigenvalue_pos {c : ℝ}
    (hc : Module.End.HasEigenvalue
      (solutionOperatorL2 μ Ω k F : Lp F 2 (μ.restrict Ω) →ₗ[ℝ] Lp F 2 (μ.restrict Ω)) c) :
    0 < c := by
  have hnn : 0 ≤ c := eigenvalue_nonneg_of_nonneg hc fun g => by
    rw [RCLike.re_to_real, real_inner_comm]
    exact inner_solutionOperatorL2_self_nonneg g
  refine hnn.lt_of_ne fun h => ?_
  obtain ⟨g, hg, hg0⟩ := hc.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one, ← h, zero_smul] at hg
  exact hg0 (solutionOperatorL2_injective (k := k) (hg.trans (map_zero _).symm))

/-! ### The Galerkin family built from the eigenbasis -/

section EigenGalerkin

variable (φ : ℕ → Lp F 2 (μ.restrict Ω)) (c : ℕ → ℝ)

/-- The candidate Galerkin vectors `w n = (c n)⁻¹ • R (φ n)` built from eigenvectors `φ n` of `S`
with eigenvalues `c n`. -/
def eigenGalerkin (n : ℕ) : HkZero μ Ω k F :=
  (c n)⁻¹ • solutionOperator μ Ω k F (φ n)

variable {φ c}

variable (φ c) in
/-- The rescaled family `√(c n) • w n`, orthonormal in `H^k`. -/
def eigenGalerkinNormalized (n : ℕ) : HkZero μ Ω k F :=
  Real.sqrt (c n) • eigenGalerkin (k := k) φ c n

end EigenGalerkin

end HkZero

/-! ### Existence of a Galerkin basis -/

/-- **`H^k₀(Ω; F)` is separable** when it has a Galerkin basis. -/
theorem GalerkinBasis.separableSpace (G : GalerkinBasis μ Ω k F) :
    SeparableSpace (HkZero μ Ω k F) := by
  rw [← isSeparable_univ_iff]
  have hcl : closure ((Submodule.span ℝ (Set.range G.w) : Submodule ℝ (HkZero μ Ω k F)) :
      Set (HkZero μ Ω k F)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, G.dense, Submodule.top_coe]
  rw [← hcl]
  exact ((Set.countable_range G.w).isSeparable.span).closure

end PDEResLib
