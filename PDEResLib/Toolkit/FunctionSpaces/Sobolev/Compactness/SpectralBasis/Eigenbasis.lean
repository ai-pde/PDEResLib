import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.SolutionOperator
import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.CompactSymmetricEigenbasis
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

/-- **The Dirichlet eigenbasis**: for `Ω` bounded and nonempty, `k ≥ 1`, `E` nontrivial and `F`
nontrivial and finite-dimensional, `L²(Ω; F)` has a Hilbert basis `φ` of eigenvectors of
`S = ι ∘ R`, `S (φ n) = c n • φ n`, with positive eigenvalues `c n`. -/
theorem exists_hilbertBasis_eigenvectors [Nontrivial E] [Nontrivial F] [FiniteDimensional ℝ F]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty) (hk : 1 ≤ k) :
    ∃ (φ : HilbertBasis ℕ ℝ (Lp F 2 (μ.restrict Ω))) (c : ℕ → ℝ), (∀ n, 0 < c n) ∧
      ∀ n, solutionOperatorL2 μ Ω k F (φ n) = c n • φ n := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact CompactSymmetric.exists_hilbertBasis_eigenvectors_pos
    (not_finiteDimensional_Lp_restrict Ω.isOpen hne) (solutionOperatorL2 μ Ω k F)
    (isCompactOperator_solutionOperatorL2 hΩ hk) isSymmetric_solutionOperatorL2
    solutionOperatorL2_injective inner_solutionOperatorL2_self_nonneg

/-! ### The Galerkin family built from the eigenbasis -/

section EigenGalerkin

variable (φ : ℕ → Lp F 2 (μ.restrict Ω)) (c : ℕ → ℝ)

/-- The candidate Galerkin vectors `w n = (c n)⁻¹ • R (φ n)` built from eigenvectors `φ n` of `S`
with eigenvalues `c n`. -/
def eigenGalerkin (n : ℕ) : HkZero μ Ω k F :=
  (c n)⁻¹ • solutionOperator μ Ω k F (φ n)

variable {φ c}

/-- The `L²` class of `w n` is the eigenvector:
`ι ((c n)⁻¹ • R (φ n)) = (c n)⁻¹ • S (φ n) = φ n`. -/
theorem toLpCLM_eigenGalerkin (hc : ∀ n, 0 < c n)
    (hφ : ∀ n, solutionOperatorL2 μ Ω k F (φ n) = c n • φ n) (n : ℕ) :
    HkZero.toLpCLM ℝ μ Ω k F (eigenGalerkin (k := k) φ c n) = φ n := by
  rw [eigenGalerkin, map_smul, ← solutionOperatorL2_apply, hφ n, smul_smul,
    inv_mul_cancel₀ (hc n).ne', one_smul]

/-- The `H^k` pairing with `w n` is the rescaled `L²` pairing with `φ n`:
`⟪w n, v⟫_{H^k} = (c n)⁻¹ ⟪φ n, ι v⟫_{L²}`. -/
theorem inner_eigenGalerkin (n : ℕ) (v : HkZero μ Ω k F) :
    ⟪eigenGalerkin (k := k) φ c n, v⟫ = (c n)⁻¹ * ⟪φ n, HkZero.toLpCLM ℝ μ Ω k F v⟫ := by
  rw [eigenGalerkin, real_inner_smul_left, inner_solutionOperator]

/-- `⟪w m, w n⟫_{H^k} = (c m)⁻¹ ⟪φ m, φ n⟫_{L²}`. -/
theorem inner_eigenGalerkin_eigenGalerkin (hc : ∀ n, 0 < c n)
    (hφ : ∀ n, solutionOperatorL2 μ Ω k F (φ n) = c n • φ n) (m n : ℕ) :
    ⟪eigenGalerkin (k := k) φ c m, eigenGalerkin (k := k) φ c n⟫ =
      (c m)⁻¹ * ⟪φ m, φ n⟫ := by
  rw [inner_eigenGalerkin, toLpCLM_eigenGalerkin hc hφ]

variable (φ c) in
/-- The rescaled family `√(c n) • w n`, orthonormal in `H^k`. -/
def eigenGalerkinNormalized (n : ℕ) : HkZero μ Ω k F :=
  Real.sqrt (c n) • eigenGalerkin (k := k) φ c n

/-- For an orthonormal family of eigenvectors, `√(c n) • w n` is orthonormal in `H^k`. -/
theorem orthonormal_eigenGalerkinNormalized (hc : ∀ n, 0 < c n)
    (hφ : ∀ n, solutionOperatorL2 μ Ω k F (φ n) = c n • φ n) (hon : Orthonormal ℝ φ) :
    Orthonormal ℝ (eigenGalerkinNormalized (k := k) φ c) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [eigenGalerkinNormalized, eigenGalerkinNormalized, real_inner_smul_left,
    real_inner_smul_right, inner_eigenGalerkin_eigenGalerkin hc hφ,
    orthonormal_iff_ite.1 hon m n]
  split_ifs with h
  · subst h
    have h1 : Real.sqrt (c m) * Real.sqrt (c m) = c m := Real.mul_self_sqrt (hc m).le
    field_simp [(hc m).ne']
    nlinarith [h1]
  · simp

/-- **The projection bound**: the `L²`-orthogonal projection onto `span {w 0, …, w (m - 1)}` is
non-expansive in `H^k` (Bessel's inequality for the `H^k`-orthonormal family `√(c n) • w n`). -/
theorem norm_sum_inner_smul_eigenGalerkin_le (hc : ∀ n, 0 < c n)
    (hφ : ∀ n, solutionOperatorL2 μ Ω k F (φ n) = c n • φ n) (hon : Orthonormal ℝ φ) (m : ℕ)
    (v : HkZero μ Ω k F) :
    ‖∑ n : Fin m, ⟪HkZero.toLpCLM ℝ μ Ω k F v,
        HkZero.toLpCLM ℝ μ Ω k F (eigenGalerkin (k := k) φ c n)⟫ •
      eigenGalerkin (k := k) φ c n‖ ≤ ‖v‖ := by
  set u := eigenGalerkinNormalized (k := k) φ c
  have hu : Orthonormal ℝ fun n : Fin m => u n :=
    (orthonormal_eigenGalerkinNormalized hc hφ hon).comp _ Fin.val_injective
  have hterm : ∀ n : ℕ, ⟪HkZero.toLpCLM ℝ μ Ω k F v,
      HkZero.toLpCLM ℝ μ Ω k F (eigenGalerkin (k := k) φ c n)⟫ • eigenGalerkin (k := k) φ c n =
      ⟪u n, v⟫ • u n := fun n => by
    have hs : Real.sqrt (c n) * Real.sqrt (c n) = c n := Real.mul_self_sqrt (hc n).le
    simp only [u, eigenGalerkinNormalized, real_inner_smul_left, inner_eigenGalerkin,
      toLpCLM_eigenGalerkin hc hφ, smul_smul]
    congr 1
    rw [real_inner_comm]
    field_simp [(hc n).ne']
    rw [Real.sq_sqrt (hc n).le]
  simp only [hterm]
  have h2 : ‖∑ n : Fin m, ⟪u n, v⟫ • u n‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hu.inner_sum]
    refine le_trans (le_of_eq ?_) (hu.sum_inner_products_le (s := Finset.univ) v)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [conj_trivial, Real.norm_eq_abs, sq_abs, sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- If the span of the `φ n` is dense in `L²`, the span of the `w n` is dense in `H^k₀`: a vector
orthogonal to every `w n` has `L²` class orthogonal to every `φ n`, hence `0`. -/
theorem dense_eigenGalerkin (hc : ∀ n, 0 < c n)
    (hdense : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤) :
    (Submodule.span ℝ (Set.range (eigenGalerkin (k := k) φ c))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have h1 : ∀ n, ⟪φ n, HkZero.toLpCLM ℝ μ Ω k F v⟫ = 0 := fun n => by
    have := (Submodule.mem_orthogonal _ v).1 hv _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [inner_eigenGalerkin] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (hc n).ne')
  have h2 : HkZero.toLpCLM ℝ μ Ω k F v ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy => obtain ⟨n, rfl⟩ := hy; exact h1 n
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul a y _ hy => rw [real_inner_smul_left, hy, mul_zero]
  rw [Submodule.topologicalClosure_eq_top_iff.1 hdense] at h2
  have h3 : HkZero.toLpCLM ℝ μ Ω k F v = 0 := h2
  refine Subtype.ext (WkpSpace.ext ?_)
  simpa using h3

end EigenGalerkin

end HkZero

/-! ### Existence of a Galerkin basis -/

/-- **Existence of a Galerkin basis** (Evans §6.5): for `Ω` bounded and nonempty, `k ≥ 1`, `E`
nontrivial and `F` nontrivial and finite-dimensional, `H^k₀(Ω; F)` has a Galerkin basis, made of
rescaled eigenvectors of `S = ι ∘ R`. -/
theorem exists_galerkinBasis [Nontrivial E] [Nontrivial F] [FiniteDimensional ℝ F]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty) (hk : 1 ≤ k) :
    Nonempty (GalerkinBasis μ Ω k F) := by
  obtain ⟨φ, c, hc, hφ⟩ := HkZero.exists_hilbertBasis_eigenvectors (μ := μ) (F := F) hΩ hne hk
  have htoLp : (fun n => HkZero.toLpCLM ℝ μ Ω k F (HkZero.eigenGalerkin (k := k) φ c n)) = φ :=
    funext (HkZero.toLpCLM_eigenGalerkin hc hφ)
  refine ⟨⟨HkZero.eigenGalerkin φ c, ?_, fun {m n} hmn => ?_, ?_,
    HkZero.dense_eigenGalerkin hc φ.dense_span, HkZero.norm_sum_inner_smul_eigenGalerkin_le hc hφ
      φ.orthonormal⟩⟩
  · rw [htoLp]; exact φ.orthonormal
  · rw [HkZero.inner_eigenGalerkin_eigenGalerkin hc hφ,
      φ.orthonormal.inner_eq_zero hmn, mul_zero]
  · rw [htoLp]; exact φ.dense_span

/-- **`H^k₀(Ω; F)` is separable** when it has a Galerkin basis. -/
theorem GalerkinBasis.separableSpace (G : GalerkinBasis μ Ω k F) :
    SeparableSpace (HkZero μ Ω k F) := by
  rw [← isSeparable_univ_iff]
  have hcl : closure ((Submodule.span ℝ (Set.range G.w) : Submodule ℝ (HkZero μ Ω k F)) :
      Set (HkZero μ Ω k F)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, G.dense, Submodule.top_coe]
  rw [← hcl]
  exact ((Set.countable_range G.w).isSeparable.span).closure

/-- **`H^{-k}(Ω; F)` is separable** when `H^k₀(Ω; F)` has a Galerkin basis (Riesz isometry). -/
theorem GalerkinBasis.separableSpace_dual (G : GalerkinBasis μ Ω k F) :
    SeparableSpace (HkNeg μ Ω k F) :=
  haveI := G.separableSpace
  (HkZero.riesz μ Ω k F).surjective.denseRange.separableSpace (HkZero.riesz μ Ω k F).continuous

end PDEResLib
