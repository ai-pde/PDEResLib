import Mathlib.Analysis.InnerProductSpace.Spectrum
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness

/-!
# Eigenbasis of a compact symmetric operator (abstract Hilbert-space form)

The **Hilbert–Schmidt spectral theorem**: a compact, symmetric, injective operator `T` on an
infinite-dimensional separable real Hilbert space `E` has an `ℕ`-indexed Hilbert basis
`φ : HilbertBasis ℕ ℝ E` of eigenvectors, `T φ_k = μ_k φ_k`, with nonzero eigenvalues
(`exists_hilbertBasis_eigenvectors`); if `T` is positive the eigenvalues are positive
(`exists_hilbertBasis_eigenvectors_pos`).

This is the abstract core behind every eigenfunction expansion of a self-adjoint elliptic
operator with compact resolvent (Dirichlet, Neumann, Robin Laplacians, Sturm–Liouville
operators): apply it to the solution operator `S = ι ∘ R : L² → L²` of the resolvent problem.

Proof: Mathlib's spectral theorem for compact self-adjoint operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) gives that the eigenspaces
span a dense subspace; each eigenspace for a nonzero eigenvalue is finite-dimensional
(`ContinuousLinearMap.finite_dimensional_eigenspace`) and carries an orthonormal basis; the
assembled family is orthonormal (`LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`), countable
(separability) and infinite (`E` is infinite-dimensional), hence can be reindexed by `ℕ`.
-/

open scoped InnerProductSpace

namespace CompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An eigenvector relation `T v = μ • v` with `v ≠ 0` pins the eigenvalue through the quadratic
form: `⟪T v, v⟫ = μ ‖v‖²`. -/
theorem inner_apply_self_of_eq_smul (T : E →L[ℝ] E) {μ : ℝ} {v : E} (h : T v = μ • v) :
    ⟪T v, v⟫_ℝ = μ * ‖v‖ ^ 2 := by
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- If `⟪T x, x⟫ ≤ ‖x‖²` for all `x`, every eigenvalue of `T` is `≤ 1`. -/
theorem eigenvalue_le_one_of_inner_le (T : E →L[ℝ] E) (hle : ∀ x, ⟪T x, x⟫_ℝ ≤ ‖x‖ ^ 2)
    {μ : ℝ} {v : E} (hv : v ≠ 0) (h : T v = μ • v) : μ ≤ 1 := by
  have h1 := hle v
  rw [inner_apply_self_of_eq_smul T h] at h1
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith

/-- If `0 ≤ ⟪T x, x⟫` for all `x`, every eigenvalue of `T` is `≥ 0`. -/
theorem eigenvalue_nonneg_of_inner_nonneg (T : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ)
    {μ : ℝ} {v : E} (hv : v ≠ 0) (h : T v = μ • v) : 0 ≤ μ := by
  have h1 := hpos v
  rw [inner_apply_self_of_eq_smul T h] at h1
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith

/-- **Spectral theorem (Hilbert–Schmidt).** A compact, symmetric, injective operator `T` on an
infinite-dimensional separable real Hilbert space has an `ℕ`-indexed Hilbert basis of
eigenvectors, with nonzero eigenvalues. -/
theorem exists_hilbertBasis_eigenvectors [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective T) :
    ∃ (φ : HilbertBasis ℕ ℝ E) (μ : ℕ → ℝ), (∀ k, μ k ≠ 0) ∧ ∀ k, T (φ k) = μ k • φ k := by
  classical
  let V (μ : ℝ) : Submodule ℝ E := Module.End.eigenspace (T : E →ₗ[ℝ] E) μ
  -- the eigenspaces, also the trivial one for the eigenvalue `0`, are finite-dimensional
  have hV0 : V 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ hinj <| by
    simpa using Module.End.mem_eigenspace_iff.1 hx
  have hfd (μ : ℝ) : FiniteDimensional ℝ (V μ) := by
    by_cases h : μ = 0
    · rw [h, hV0]; infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ h
  let b (μ : ℝ) := stdOrthonormalBasis ℝ (V μ)
  let v (p : Σ μ : ℝ, Fin (Module.finrank ℝ (V μ))) : E := b p.1 p.2
  have hv : Orthonormal ℝ v :=
    hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ ↦ (b μ).orthonormal
  have hdense : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, ← le_bot_iff,
      ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym]
    refine Submodule.orthogonal_le (iSup_le fun μ ↦ ?_)
    rw [← Submodule.map_subtype_top (Module.End.eigenspace _ μ), ← (b μ).toBasis.span_eq,
      Submodule.map_span, (b μ).coe_toBasis]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨μ, i⟩, rfl⟩
  have := hv.countable_of_separable
  have : Infinite (Σ μ : ℝ, Fin (Module.finrank ℝ (V μ))) := by
    refine not_finite_iff_infinite.1 fun _ ↦ hinf ?_
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    rw [(Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq] at hdense
    exact Module.finite_def.2 (hdense ▸ Module.Finite.iff_fg.1 this)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ)
    (β := Σ μ : ℝ, Fin (Module.finrank ℝ (V μ)))
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range (v ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp, hdense]
  have hmem (k : ℕ) : v (e k) ∈ V (e k).1 := (b (e k).1 (e k).2).property
  refine ⟨HilbertBasis.mk (hv.comp _ e.injective) hsp, fun k ↦ (e k).1, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · refine hv.ne_zero (e k) ((Submodule.mem_bot ℝ).1 ?_)
    rw [← hV0, ← hk]
    exact hmem k
  · rw [HilbertBasis.coe_mk]
    exact Module.End.mem_eigenspace_iff.1 (hmem k)

/-- **Positive version**: if moreover `⟪T x, x⟫ ≥ 0` for all `x`, the eigenvalues are positive. -/
theorem exists_hilbertBasis_eigenvectors_pos [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective T)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) :
    ∃ (φ : HilbertBasis ℕ ℝ E) (μ : ℕ → ℝ), (∀ k, 0 < μ k) ∧ ∀ k, T (φ k) = μ k • φ k := by
  obtain ⟨φ, μ, hne, heig⟩ := exists_hilbertBasis_eigenvectors hinf T hc hsym hinj
  refine ⟨φ, μ, fun k ↦ ?_, heig⟩
  have hφk : φ k ≠ 0 := by
    intro h
    have := φ.orthonormal.norm_eq_one k
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact lt_of_le_of_ne (eigenvalue_nonneg_of_inner_nonneg T hpos hφk (heig k)) (hne k).symm

end CompactSymmetric
