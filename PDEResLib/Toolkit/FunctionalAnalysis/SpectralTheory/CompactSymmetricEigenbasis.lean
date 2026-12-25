import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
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
  set Tl : E →ₗ[ℝ] E := (T : E →ₗ[ℝ] E) with hTl
  -- all eigenvalues are nonzero
  have hne0 : ∀ μv : ℝ, Module.End.HasEigenvalue Tl μv → μv ≠ 0 := by
    intro μv hμv h0
    obtain ⟨w0, hw1, hw2⟩ := hμv.exists_hasEigenvector
    simp only [Module.End.mem_genEigenspace_one] at hw1
    have : T w0 = 0 := by
      have h : Tl w0 = μv • w0 := hw1
      rw [h0, zero_smul] at h
      exact h
    exact hw2 (hinj (this.trans (map_zero T).symm))
  -- per-eigenvalue finite-dimensional eigenspaces with orthonormal bases
  have hfdE : ∀ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
      FiniteDimensional ℝ (Module.End.eigenspace Tl μv.1) := fun μv =>
    ContinuousLinearMap.finite_dimensional_eigenspace hc μv.1 (hne0 μv.1 μv.2)
  let B : ∀ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
      OrthonormalBasis (Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1))) ℝ
        (Module.End.eigenspace Tl μv.1) := fun μv =>
    letI := hfdE μv
    stdOrthonormalBasis ℝ _
  let v : (Σ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
      Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1))) → E :=
    fun p => ↑(B p.1 p.2)
  -- orthonormality of the assembled family
  have hv_on : Orthonormal ℝ v := by
    constructor
    · intro p
      show ‖(↑(B p.1 p.2) : E)‖ = 1
      rw [Submodule.norm_coe]
      exact (B p.1).orthonormal.norm_eq_one p.2
    · rintro ⟨μ₁, i₁⟩ ⟨μ₂, i₂⟩ hne'
      by_cases hμeq : μ₁ = μ₂
      · subst hμeq
        have hij : i₁ ≠ i₂ := by
          intro h
          exact hne' (by rw [h])
        show (inner ℝ (↑(B μ₁ i₁) : E) ↑(B μ₁ i₂) : ℝ) = 0
        rw [← Submodule.coe_inner]
        exact (B μ₁).orthonormal.inner_eq_zero hij
      · have hvals : (μ₁ : ℝ) ≠ μ₂ := fun h => hμeq (Subtype.ext h)
        exact hsym.orthogonalFamily_eigenspaces hvals (B μ₁ i₁) (B μ₂ i₂)
  haveI hcnt : Countable (Σ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
      Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1))) :=
    Orthonormal.countable_of_separable hv_on
  -- density of the span (spectral theorem)
  have hdense : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    have hsup : (⨆ μv : ℝ, Module.End.eigenspace Tl μv)
        ≤ Submodule.span ℝ (Set.range v) := by
      refine iSup_le fun μv => ?_
      by_cases hμv : Module.End.HasEigenvalue Tl μv
      · set μE : {μv : ℝ // Module.End.HasEigenvalue Tl μv} := ⟨μv, hμv⟩
        have hcalc : Module.End.eigenspace Tl μv
            = Submodule.span ℝ ((Module.End.eigenspace Tl μv).subtype ''
                Set.range ⇑(B μE)) := by
          conv_lhs => rw [← Submodule.map_subtype_top (Module.End.eigenspace Tl μv)]
          rw [← (B μE).toBasis.span_eq, Submodule.map_span, (B μE).coe_toBasis]
        rw [hcalc]
        refine Submodule.span_mono ?_
        rintro y ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨⟨μE, i⟩, rfl⟩
      · have hbot : Module.End.eigenspace Tl μv = ⊥ := by
          by_contra hb
          exact hμv (Module.End.hasEigenvalue_iff.mpr hb)
        rw [hbot]
        exact bot_le
    have hspec := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym
    refine le_bot_iff.mp (le_trans (Submodule.orthogonal_le hsup) ?_)
    exact hspec.le
  -- infinitude of the family
  haveI hinf' : Infinite (Σ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
      Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1))) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hclosed :=
      (Submodule.closed_of_finiteDimensional
        (Submodule.span ℝ (Set.range v))).submodule_topologicalClosure_eq
    have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
      rw [← hclosed]
      exact hdense
    haveI : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ inferInstance
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  -- reindex by ℕ
  obtain ⟨eqv⟩ : Nonempty (ℕ ≃ (Σ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
      Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1)))) := by
    haveI : Encodable (Σ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
        Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1))) := Encodable.ofCountable _
    haveI : Denumerable (Σ μv : {μv : ℝ // Module.End.HasEigenvalue Tl μv},
        Fin (Module.finrank ℝ (Module.End.eigenspace Tl μv.1))) :=
      Denumerable.ofEncodableOfInfinite _
    exact ⟨(Denumerable.eqv _).symm⟩
  have hon : Orthonormal ℝ (v ∘ eqv) := hv_on.comp _ eqv.injective
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range (v ∘ eqv))).topologicalClosure := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hdense]
  refine ⟨HilbertBasis.mk hon hsp, fun k => ((eqv k).1.1 : ℝ), fun k => hne0 _ (eqv k).1.2, ?_⟩
  intro k
  rw [HilbertBasis.coe_mk]
  have hmem : (↑(B (eqv k).1 (eqv k).2) : E)
      ∈ Module.End.eigenspace Tl (eqv k).1.1 := (B (eqv k).1 (eqv k).2).2
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- **Positive version**: if moreover `⟪T x, x⟫ ≥ 0` for all `x`, the eigenvalues are positive. -/
theorem exists_hilbertBasis_eigenvectors_pos [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective T)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) :
    ∃ (φ : HilbertBasis ℕ ℝ E) (μ : ℕ → ℝ), (∀ k, 0 < μ k) ∧ ∀ k, T (φ k) = μ k • φ k := by
  obtain ⟨φ, μ, hne, heig⟩ := exists_hilbertBasis_eigenvectors hinf T hc hsym hinj
  refine ⟨φ, μ, fun k => ?_, heig⟩
  have hφk : φ k ≠ 0 := by
    intro h
    have := φ.orthonormal.norm_eq_one k
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact lt_of_le_of_ne (eigenvalue_nonneg_of_inner_nonneg T hpos hφk (heig k)) (hne k).symm

end CompactSymmetric
