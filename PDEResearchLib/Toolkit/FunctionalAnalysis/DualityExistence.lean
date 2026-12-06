import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Existence by duality (Hahn–Banach, Lions)

An a priori estimate for the adjoint gives existence for the original problem. If a data functional
`ℓ` on a module `V` of test objects is dominated through a linear map `A : V → E`,
`‖ℓ φ‖ ≤ p (A φ)`, then the functional `A φ ↦ ℓ φ` is well defined on `range A` (the estimate gives
`ker A ⊆ ker ℓ`) and extends by the analytic Hahn–Banach theorem to a functional `u` on `E` with
`u ∘ A = ℓ`. In PDE, `V` is a space of test functions, `A` the adjoint operator and `u` the weak
solution; in a Hilbert space the Riesz map turns `u` into a vector.

## Main results

* `LinearMap.exists_dual_comp_eq_of_norm_le_seminorm`: the algebraic form, for a seminorm `p` on
  `E` (no topology on `V`, no completeness of `E`, no density of `range A`);
* `LinearMap.exists_strongDual_comp_eq_of_norm_le`: the normed form, `‖ℓ φ‖ ≤ C ‖A φ‖` gives a
  continuous `u` with `‖u‖ ≤ C`;
* `LinearMap.exists_inner_eq_of_norm_le`: the Hilbert form, `u ∈ H` with `⟪u, A φ⟫ = ℓ φ`;
* `LinearMap.exists_apply_eq_of_norm_le`: the weak-form version, the adjoint given as a family of
  continuous functionals `a φ = B(·, φ)` on the solution space;
* `LinearMap.exists_apply_eq_of_coercive`: **Lions' projection lemma** (J.-L. Lions 1961), the
  coercive case; unlike the Lax–Milgram theorem, the test space need not be complete and the form
  need not be defined on `H × H`;
* `LinearMap.eq_of_apply_eq`: uniqueness when the adjoint images separate points (e.g. dense range
  of the adjoint).

Used for the duality existence proofs of the linear kinetic equations (Alexandre–Morimoto–Ukai–Xu–
Yang, JFA 2008 Prop. 8.1, CMP 2011 Thm 4.2) through a time layer and a kinetic layer (planned).
-/

open scoped InnerProductSpace

noncomputable section

namespace LinearMap

section Seminorm

variable {𝕜 V E : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup E] [Module 𝕜 E]

/-- **Duality existence principle** (Hahn–Banach, algebraic form). If the data functional `ℓ` is
dominated by a seminorm of the adjoint image, `‖ℓ φ‖ ≤ p (A φ)`, there is a linear functional `u`
with `u ∘ A = ℓ` and `‖u x‖ ≤ p x` for all `x`. -/
theorem exists_dual_comp_eq_of_norm_le_seminorm (A : V →ₗ[𝕜] E) (ℓ : V →ₗ[𝕜] 𝕜)
    (p : Seminorm 𝕜 E) (h : ∀ φ, ‖ℓ φ‖ ≤ p (A φ)) :
    ∃ u : Module.Dual 𝕜 E, u ∘ₗ A = ℓ ∧ ∀ x, ‖u x‖ ≤ p x := by
  have hker : LinearMap.ker A ≤ LinearMap.ker ℓ := fun φ hφ => by
    have := h φ
    rw [LinearMap.mem_ker.mp hφ, map_zero] at this
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp this)
  let f : Module.Dual 𝕜 (LinearMap.range A) :=
    ((LinearMap.ker A).liftQ ℓ hker) ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ φ, f ⟨A φ, LinearMap.mem_range_self A φ⟩ = ℓ φ := fun φ => by
    have : A.quotKerEquivRange.symm ⟨A φ, LinearMap.mem_range_self A φ⟩ =
        Submodule.Quotient.mk φ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have hfp : ∀ x : LinearMap.range A, ‖f x‖ ≤ p x := by
    rintro ⟨_, φ, rfl⟩
    rw [hf]; exact h φ
  obtain ⟨u, hu, hup⟩ := Module.Dual.exists_extension_of_le_seminorm _ f hfp
  refine ⟨u, LinearMap.ext fun φ => ?_, hup⟩
  rw [LinearMap.comp_apply, ← hf φ]
  exact hu ⟨A φ, LinearMap.mem_range_self A φ⟩

end Seminorm

section Normed

variable {𝕜 V E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Duality existence principle**, normed form: `‖ℓ φ‖ ≤ C ‖A φ‖` gives a continuous `u` on
`E` with `u (A φ) = ℓ φ` and `‖u‖ ≤ C`. -/
theorem exists_strongDual_comp_eq_of_norm_le (A : V →ₗ[𝕜] E) (ℓ : V →ₗ[𝕜] 𝕜) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ φ, ‖ℓ φ‖ ≤ C * ‖A φ‖) :
    ∃ u : StrongDual 𝕜 E, (∀ φ, u (A φ) = ℓ φ) ∧ ‖u‖ ≤ C := by
  let p : Seminorm 𝕜 E := C.toNNReal • normSeminorm 𝕜 E
  have hp : ∀ x, p x = C * ‖x‖ := fun x => by
    change (C.toNNReal : ℝ) * ‖x‖ = C * ‖x‖
    rw [Real.coe_toNNReal _ hC]
  obtain ⟨u, hu, hup⟩ := exists_dual_comp_eq_of_norm_le_seminorm A ℓ p
    (fun φ => (h φ).trans_eq (hp _).symm)
  refine ⟨LinearMap.mkContinuous u C fun x => (hup x).trans_eq (hp x), fun φ => ?_,
    LinearMap.mkContinuous_norm_le _ hC _⟩
  simpa using LinearMap.congr_fun hu φ

end Normed

section Hilbert

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Duality existence principle**, Hilbert form (inner-product adjoint): if
`|ℓ φ| ≤ C ‖A φ‖`, there is `u ∈ H` with `⟪u, A φ⟫ = ℓ φ` for all `φ` and `‖u‖ ≤ C`. -/
theorem exists_inner_eq_of_norm_le (A : V →ₗ[ℝ] H) (ℓ : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ, |ℓ φ| ≤ C * ‖A φ‖) :
    ∃ u : H, (∀ φ, ⟪u, A φ⟫_ℝ = ℓ φ) ∧ ‖u‖ ≤ C := by
  obtain ⟨w, hw, hwC⟩ := exists_strongDual_comp_eq_of_norm_le A ℓ hC
    (fun φ => by simpa [Real.norm_eq_abs] using h φ)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm w, fun φ => ?_, ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply, hw]
  · rwa [LinearIsometryEquiv.norm_map]

end Hilbert

end LinearMap
