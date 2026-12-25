import Mathlib.Analysis.InnerProductSpace.Spectrum

import PDE.Background.FunctionalAnalysis.CompactSymmetricEigenbasis
import PDE.Background.MeasureTheory.L2InfiniteDimensional
import PDE.Methods.Galerkin.Basis.EllipticInverse

/-!
# The eigenbasis of the solution operator (G4)

The spectral glue for the Galerkin basis: the compact symmetric positive injective operator
`S = ι ∘ R` admits an orthonormal eigenbasis `φ : ℕ → L²(U)` with eigenvalues `μₖ > 0` and
dense span (`exists_eigenbasis`).  Every eigenvalue of `S` is positive
(`solOpL2_eigenvalue_pos`).

The general ingredients live outside the Galerkin folder: the abstract Hilbert–Schmidt theorem
`CompactSymmetric.exists_hilbertBasis_eigenvectors_pos`
(`PDE.Background.FunctionalAnalysis.CompactSymmetricEigenbasis`) and the infinite-dimensionality
of `L²(U)` for nonempty open `U`, `not_finiteDimensional_L2`
(`PDE.Background.MeasureTheory.L2InfiniteDimensional`).
-/

open MeasureTheory ENNReal Filter Topology NNReal Metric
open scoped Convolution

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-! ## G4: the eigenbasis of the solution operator -/

/-- **Every eigenvalue of `S = ι ∘ R` is strictly positive** (T3 extraction, guide §17.4):
nonnegative because `S` is a positive operator, and nonzero because `S` is injective -
an eigenvector for `0` would be a nonzero kernel element. -/
lemma solOpL2_eigenvalue_pos {U : Set (Fin d → ℝ)} {hU : IsOpen U} {μv : ℝ}
    (hμv : Module.End.HasEigenvalue
      ((solOpL2 (d := d) (U := U) (hU := hU) :
        Lp ℝ 2 (μU d U) →L[ℝ] Lp ℝ 2 (μU d U)) :
          Lp ℝ 2 (μU d U) →ₗ[ℝ] Lp ℝ 2 (μU d U)) μv) :
    0 < μv := by
  set Tl : Lp ℝ 2 (μU d U) →ₗ[ℝ] Lp ℝ 2 (μU d U) :=
    ((solOpL2 (d := d) (U := U) (hU := hU) :
      Lp ℝ 2 (μU d U) →L[ℝ] Lp ℝ 2 (μU d U)) :
        Lp ℝ 2 (μU d U) →ₗ[ℝ] Lp ℝ 2 (μU d U)) with hTl
  have hnonneg : 0 ≤ μv := by
    refine eigenvalue_nonneg_of_nonneg hμv ?_
    intro g
    have h1 := solOpL2_inner_self_nonneg (hU := hU) g
    have h2 : (inner ℝ g (Tl g) : ℝ) = inner ℝ (solOpL2 (hU := hU) g) g :=
      real_inner_comm _ _
    simpa [h2] using h1
  rcases hnonneg.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨w0, hw1, hw2⟩ := hμv.exists_hasEigenvector
    simp only [Module.End.mem_genEigenspace_one] at hw1
    have hzero : solOpL2 (hU := hU) w0 = 0 := by
      have : Tl w0 = μv • w0 := hw1
      rw [← h, zero_smul] at this
      exact this
    exact hw2 (solOpL2_injective w0 hzero)

/-- **G4 (spectral glue): an orthonormal eigenbasis of `S = ι ∘ R` on `L²(U)`** for `U`
open, bounded and nonempty: an orthonormal sequence `φ` with `S φₖ = μₖ φₖ`, `μₖ > 0`,
whose span is dense in `L²(U)`.  Mathlib's spectral theorem for compact self-adjoint
operators + per-eigenspace `stdOrthonormalBasis` + countability
(`Orthonormal.countable_of_separable`) + infinitude (`not_finiteDimensional_L2`). -/
theorem exists_eigenbasis {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (hUbdd : Bornology.IsBounded U) (hne : U.Nonempty) :
    ∃ (φ : ℕ → Lp ℝ 2 (μU d U)) (μs : ℕ → ℝ),
      Orthonormal ℝ φ ∧ (∀ k, 0 < μs k) ∧
      (∀ k, solOpL2 (hU := hU) (φ k) = μs k • φ k) ∧
      (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ := by
  have hinj : Function.Injective (solOpL2 (d := d) (U := U) (hU := hU)) :=
    (injective_iff_map_eq_zero _).2 fun f hf => solOpL2_injective f hf
  obtain ⟨φ, μs, hμ, heig⟩ := CompactSymmetric.exists_hilbertBasis_eigenvectors_pos
    (not_finiteDimensional_L2 hU hne) (solOpL2 (d := d) (U := U) (hU := hU))
    (isCompactOperator_solOpL2 hUbdd) solOpL2_isSymmetric hinj
    fun f => solOpL2_inner_self_nonneg f
  exact ⟨φ, μs, φ.orthonormal, hμ, heig, φ.dense_span⟩
