import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gelfand triples

A **Gelfand triple** (evolution triple, rigged Hilbert space) `V ⊂ H ⊂ V'` consists of a real
Banach space `V`, a real Hilbert space `H` and a continuous injective linear map `ι : V → H` with
dense range. Identifying `H` with its dual by the Riesz map, the transpose of `ι` gives the
continuous injective map

  `j : H → V'`,   `j h v = ⟪h, ι v⟫`,

so that `V → H → V'` and `⟨j (ι u), v⟩ = ⟪ι u, ι v⟫`. This is the abstract setting of the
variational theory of evolution equations (`u ∈ Lᵖ(0, T; V)`, `u' ∈ L^{p'}(0, T; V')`).

## Main definitions

* `PDEResLib.GelfandTriple V H`: the embedding `ι : V →L[ℝ] H`, injective with dense range.
* `PDEResLib.GelfandTriple.j`: the map `H →L[ℝ] StrongDual ℝ V`, `h ↦ ⟪h, ι ·⟫`.
* `PDEResLib.GelfandTriple.jι`: the composite embedding `V →L[ℝ] StrongDual ℝ V`,
  `u ↦ ⟪ι u, ι ·⟫`.
* `PDEResLib.GelfandTriple.refl H`: the trivial triple `H ⊂ H ⊂ H'` (`ι = id`).

## Main results

* `GelfandTriple.j_apply`, `GelfandTriple.jι_apply`: `j h v = ⟪h, ι v⟫`, `jι u v = ⟪ι u, ι v⟫`.
* `GelfandTriple.j_injective`: `j` is injective, because `ι` has dense range;
  `GelfandTriple.jι_injective`.
* `GelfandTriple.norm_j_apply_le`, `GelfandTriple.norm_j_le`: `‖j h‖ ≤ ‖ι‖ ‖h‖`;
  `GelfandTriple.norm_jι_apply_le`: `‖jι u‖ ≤ ‖ι‖² ‖u‖`.
* `GelfandTriple.not_finiteDimensional`: if `H` is infinite-dimensional, so is `V`.
* For a Hilbert space `V`: `GelfandTriple.denseRange_adjoint` (the adjoint `ι† : H → V` has dense
  range) and `GelfandTriple.separableSpace_of_separable` (if `H` is separable, so is `V`).

## Implementation notes

* `V` is only assumed to be a Banach space: reflexivity and separability of `V`, and a Hilbert
  structure on `V`, are not part of the structure. Theorems whose proofs need them assume them.
  A triple with `V` a Hilbert space is the special case of a `V` with `InnerProductSpace ℝ V`
  (no separate constructor is needed).
* `j h` is `(innerSL ℝ h).comp ι`, i.e. Mathlib's `ContinuousLinearMap.toSesqForm ι h`, the
  transpose of `ι` composed with the Riesz map of `H`. Mathlib's `toSesqForm` is conjugate-linear
  in `h`, so for real scalars `j` is built as a linear map with the bound `‖j h‖ ≤ ‖ι‖ ‖h‖`.
* The dual `V'` is Mathlib's `StrongDual ℝ V = V →L[ℝ] ℝ` with the operator norm.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-- A **Gelfand triple** `V ⊂ H ⊂ V'`: a continuous injective linear map `ι : V → H` with dense
range, from a real Banach space `V` to a real Hilbert space `H`. The map `H → V'` is
`GelfandTriple.j`. -/
structure GelfandTriple (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The embedding `V → H`. -/
  ι : V →L[ℝ] H
  /-- The embedding is injective. -/
  injective : Function.Injective ι
  /-- The embedding has dense range. -/
  denseRange : DenseRange ι

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : GelfandTriple V H)

/-- The map `j : H → V'`, `j h v = ⟪h, ι v⟫`: the transpose of `ι` composed with the Riesz map of
`H`. -/
def j : H →L[ℝ] StrongDual ℝ V :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (innerSL ℝ h).comp G.ι
      map_add' := fun h k ↦ by ext v; simp
      map_smul' := fun c h ↦ by ext v; simp }
    ‖G.ι‖ fun h ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      calc ‖⟪h, G.ι v⟫‖ ≤ ‖h‖ * ‖G.ι v‖ := norm_inner_le_norm _ _
        _ ≤ ‖h‖ * (‖G.ι‖ * ‖v‖) := by gcongr; exact G.ι.le_opNorm v
        _ = ‖G.ι‖ * ‖h‖ * ‖v‖ := by ring

/-- `G.j h v` equals `⟪h, G.ι v⟫`. -/
@[simp]
theorem j_apply (h : H) (v : V) : G.j h v = ⟪h, G.ι v⟫ :=
  rfl

/-- `⟨j (ι u), v⟩ = ⟪ι u, ι v⟫`. -/
theorem j_ι_apply (u v : V) : G.j (G.ι u) v = ⟪G.ι u, G.ι v⟫ :=
  rfl

/-- `‖j‖ ≤ ‖ι‖`. -/
theorem norm_j_le : ‖G.j‖ ≤ ‖G.ι‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- `‖j h‖ ≤ ‖ι‖ ‖h‖`. -/
theorem norm_j_apply_le (h : H) : ‖G.j h‖ ≤ ‖G.ι‖ * ‖h‖ :=
  G.j.le_of_opNorm_le G.norm_j_le h

/-- An element of `H` orthogonal to the range of `ι` is zero (`ι` has dense range). -/
theorem eq_zero_of_inner_ι_eq_zero {h : H} (hh : ∀ v, ⟪h, G.ι v⟫ = 0) : h = 0 := by
  have hall : ∀ x : H, ⟪h, x⟫ = 0 := fun x ↦
    G.denseRange.induction_on x (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const) hh
  exact inner_self_eq_zero.1 (hall h)

/-- `j` is injective, because `ι` has dense range. -/
theorem j_injective : Function.Injective G.j := by
  refine (injective_iff_map_eq_zero G.j).2 fun h hh ↦ G.eq_zero_of_inner_ι_eq_zero fun v ↦ ?_
  rw [← j_apply, hh]; rfl

/-- The composite embedding `V → H → V'`, `u ↦ ⟪ι u, ι ·⟫`. -/
def jι : V →L[ℝ] StrongDual ℝ V :=
  G.j.comp G.ι

/-- `G.jι u v` equals `⟪G.ι u, G.ι v⟫`. -/
@[simp]
theorem jι_apply (u v : V) : G.jι u v = ⟪G.ι u, G.ι v⟫ :=
  rfl

/-- `G.jι u` equals `G.j (G.ι u)`. -/
theorem jι_apply_eq (u : V) : G.jι u = G.j (G.ι u) :=
  rfl

/-- The embedding `V → V'` is injective. -/
theorem jι_injective : Function.Injective G.jι :=
  G.j_injective.comp G.injective

/-- `‖jι u‖ ≤ ‖ι‖² ‖u‖`. -/
theorem norm_jι_apply_le (u : V) : ‖G.jι u‖ ≤ ‖G.ι‖ ^ 2 * ‖u‖ := by
  calc ‖G.jι u‖ ≤ ‖G.ι‖ * ‖G.ι u‖ := G.norm_j_apply_le _
    _ ≤ ‖G.ι‖ * (‖G.ι‖ * ‖u‖) := by gcongr; exact G.ι.le_opNorm u
    _ = ‖G.ι‖ ^ 2 * ‖u‖ := by ring

/-- The **trivial Gelfand triple** `H ⊂ H ⊂ H'` of a Hilbert space (`ι = id`); its map `j` is the
Riesz map. -/
def refl (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    GelfandTriple H H where
  ι := ContinuousLinearMap.id ℝ H
  injective := Function.injective_id
  denseRange := denseRange_id

/-- `(refl H).ι` equals `ContinuousLinearMap.id ℝ H`. -/
@[simp]
theorem refl_ι : (refl H).ι = ContinuousLinearMap.id ℝ H :=
  rfl

/-- The map `j` of the trivial triple is the Riesz map `InnerProductSpace.toDual`. -/
theorem refl_j_apply (h : H) : (refl H).j h = InnerProductSpace.toDual ℝ H h := by
  ext v
  simp

include G in
/-- If `H` is infinite-dimensional, so is `V`: otherwise `ι(V)` would be a finite-dimensional,
hence closed, dense subspace, i.e. all of `H`. -/
theorem not_finiteDimensional (hH : ¬FiniteDimensional ℝ H) : ¬FiniteDimensional ℝ V := by
  intro hV
  apply hH
  have hcl : IsClosed (LinearMap.range (G.ι : V →ₗ[ℝ] H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hcl
  have hrange : Set.range G.ι = Set.univ := by
    rw [← hcl.closure_eq, G.denseRange.closure_range]
  exact Module.Finite.of_surjective (G.ι : V →ₗ[ℝ] H) fun h ↦
    (Set.ext_iff.1 hrange h).2 (Set.mem_univ h)

/-! ### Hilbert spaces `V` -/

section Hilbert

variable {V₁ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  (G₁ : GelfandTriple V₁ H)

/-- For a Hilbert space `V`, the adjoint `ι† : H → V` has dense range, because `ι` is injective. -/
theorem denseRange_adjoint : DenseRange (ContinuousLinearMap.adjoint G₁.ι) := by
  have h := ContinuousLinearMap.orthogonal_range (ContinuousLinearMap.adjoint G₁.ι)
  rw [ContinuousLinearMap.adjoint_adjoint, LinearMap.ker_eq_bot.2 G₁.injective] at h
  have hcl : ((ContinuousLinearMap.adjoint G₁.ι).range).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
  intro x
  have hx : x ∈ ((ContinuousLinearMap.adjoint G₁.ι).range).topologicalClosure := hcl ▸ trivial
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe] at hx

include G₁ in
/-- For a Hilbert space `V`: if `H` is separable, so is `V` (the adjoint `ι† : H → V` has dense
range). -/
theorem separableSpace_of_separable [TopologicalSpace.SeparableSpace H] :
    TopologicalSpace.SeparableSpace V₁ :=
  G₁.denseRange_adjoint.separableSpace (ContinuousLinearMap.adjoint G₁.ι).continuous

end Hilbert

end GelfandTriple

end PDEResLib
