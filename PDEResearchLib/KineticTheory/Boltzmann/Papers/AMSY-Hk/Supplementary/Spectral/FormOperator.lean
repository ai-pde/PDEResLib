import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.FormOperator

/-!
# The operator `T†T` of a closed densely defined operator

For a closed, densely defined operator `T : E →ₗ.[𝕜] F` between Hilbert spaces, the operator
`T†T` is self-adjoint and nonnegative, and `1 + T†T` is onto (von Neumann's theorem). This is the
operator associated with the closed quadratic form `x ↦ ‖T x‖²` with form domain `D(T)`
(Kato, *Perturbation theory for linear operators*, Theorems V.3.24 and VI.2.1).

The construction serves the spectral part of Alonso–Morimoto–Sun–Yang (AMSY): the linearized
Boltzmann operator is `L(µ) = -T†T`, where `T` sends a perturbation to half its collision
difference.

## Main definitions

* `LinearPMap.adjointCompSelf T`: the operator `T†T`, with domain `{x ∈ D(T) | T x ∈ D(T†)}`.

## Main results

* `LinearPMap.inner_adjointCompSelf`: `⟪T†T x, y⟫ = ⟪T x, T y⟫` for `y ∈ D(T)`;
* `LinearPMap.exists_add_adjointCompSelf_eq`: `1 + T†T` is onto when `T` is closed;
* `LinearPMap.isSelfAdjoint_adjointCompSelf`: `T†T` is self-adjoint;
* `LinearPMap.isSelfAdjoint_neg`: negation preserves self-adjointness.
-/

open RCLike WithLp Submodule
open scoped InnerProductSpace

noncomputable section

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Local notation for `inner 𝕜 x y`. -/
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

variable {T : E →ₗ.[𝕜] F}

/-- `⟪T†T x, x⟫ = ‖T x‖²`. -/
theorem inner_adjointCompSelf_self (hT : Dense (T.domain : Set E))
    (x : T.adjointCompSelf.domain) :
    ⟪T.adjointCompSelf x, (x : E)⟫ =
      ((‖T ⟨x, T.adjointCompSelf_domain_le x.2⟩‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_adjointCompSelf hT x ⟨x, T.adjointCompSelf_domain_le x.2⟩,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `T†T` is symmetric. -/
theorem isFormalAdjoint_adjointCompSelf (hT : Dense (T.domain : Set E)) :
    T.adjointCompSelf.IsFormalAdjoint T.adjointCompSelf := by
  intro x y
  rw [inner_adjointCompSelf hT x ⟨y, T.adjointCompSelf_domain_le y.2⟩,
    ← inner_conj_symm (x : E), inner_adjointCompSelf hT y ⟨x, T.adjointCompSelf_domain_le x.2⟩,
    inner_conj_symm]

/-- If `(T.domain : Set E)` is dense and `⟪(x : E) + T.adjointCompSelf x, (x : E)⟫ = 0`, then `(x
: E)` vanishes. -/
private theorem eq_zero_of_add_adjointCompSelf (hT : Dense (T.domain : Set E))
    (x : T.adjointCompSelf.domain) (h : ⟪(x : E) + T.adjointCompSelf x, (x : E)⟫ = 0) :
    (x : E) = 0 := by
  rw [inner_add_left] at h
  have hre : re ⟪(x : E), (x : E)⟫ + re ⟪T.adjointCompSelf x, (x : E)⟫ = 0 := by
    rw [← _root_.map_add, h, _root_.map_zero]
  rw [inner_adjointCompSelf_self hT, ofReal_re, inner_self_eq_norm_sq] at hre
  have h1 : ‖(x : E)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(x : E)‖, sq_nonneg ‖T ⟨x, T.adjointCompSelf_domain_le x.2⟩‖]
  simpa using h1

/-- The domain of `T†T` is dense. -/
theorem dense_adjointCompSelf_domain [CompleteSpace F] (hT : Dense (T.domain : Set E))
    (hc : T.IsClosed) :
    Dense (T.adjointCompSelf.domain : Set E) := by
  have hbot : T.adjointCompSelf.domainᗮ = ⊥ := by
    refine eq_bot_iff.2 fun y hy => ?_
    obtain ⟨x, hx⟩ := exists_add_adjointCompSelf_eq hT hc y
    have hxy : ⟪y, (x : E)⟫ = 0 := inner_right_of_mem_orthogonal x.2 hy |>.symm ▸
      (inner_eq_zero_symm.1 (inner_right_of_mem_orthogonal x.2 hy))
    have hx0 := eq_zero_of_add_adjointCompSelf hT x (by rw [hx]; exact hxy)
    rw [Submodule.mem_bot, ← hx, hx0, zero_add]
    have hz : (x : T.adjointCompSelf.domain) = 0 := Subtype.ext hx0
    rw [hz, map_zero]
  rw [← Submodule.dense_iff_topologicalClosure_eq_top.symm.trans Iff.rfl,
    ← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]

/-- **von Neumann's theorem.** For a closed densely defined operator `T`, `T†T` is
self-adjoint. -/
theorem isSelfAdjoint_adjointCompSelf [CompleteSpace F] (hT : Dense (T.domain : Set E))
    (hc : T.IsClosed) :
    IsSelfAdjoint T.adjointCompSelf := by
  set A := T.adjointCompSelf
  have hA : Dense (A.domain : Set E) := dense_adjointCompSelf_domain hT hc
  have hle : A ≤ A† := (isFormalAdjoint_adjointCompSelf hT).le_adjoint hA
  refine LinearPMap.isSelfAdjoint_def.2 (eq_of_le_of_domain_eq hle ?_).symm
  refine le_antisymm hle.1 fun y hy => ?_
  obtain ⟨x, hx⟩ := exists_add_adjointCompSelf_eq hT hc (y + A† ⟨y, hy⟩)
  have hxA : (x : E) ∈ A†.domain := hle.1 x.2
  have hAx : A† ⟨x, hxA⟩ = A x := (hle.2 rfl).symm
  let w : A†.domain := ⟨y, hy⟩ - ⟨x, hxA⟩
  have hw : (w : E) + A† w = 0 := by
    rw [map_sub, hAx]
    change (y - x : E) + (A† ⟨y, hy⟩ - A x) = 0
    rw [← sub_eq_zero.2 hx.symm]
    abel
  have horth (z : A.domain) : ⟪(w : E), (z : E) + A z⟫ = 0 := by
    rw [inner_add_right, ← adjoint_isFormalAdjoint hA w z, ← inner_add_left, hw, inner_zero_left]
  obtain ⟨z, hz⟩ := exists_add_adjointCompSelf_eq hT hc (w : E)
  have h0 : (w : E) = 0 := by
    have := horth z
    rw [hz] at this
    exact inner_self_eq_zero.1 this
  have hyx : y = x := sub_eq_zero.1 h0
  exact hyx ▸ x.2

/-- `T†T` is nonnegative: `0 ≤ re ⟪T†T x, x⟫`. -/
theorem re_inner_adjointCompSelf_nonneg (hT : Dense (T.domain : Set E))
    (x : T.adjointCompSelf.domain) : 0 ≤ re ⟪T.adjointCompSelf x, (x : E)⟫ := by
  rw [inner_adjointCompSelf_self hT, ofReal_re]
  positivity

/-- The adjoint of `-A` is `-A†`. -/
theorem adjoint_neg {A : E →ₗ.[𝕜] E} (hA : Dense (A.domain : Set E)) : (-A)† = -A† := by
  have hA' : Dense ((-A).domain : Set E) := hA
  have hdom : (-A)†.domain = A†.domain := by
    ext y
    rw [mem_adjoint_domain_iff, mem_adjoint_domain_iff]
    have he : ⇑((innerₛₗ 𝕜 y).comp (-A).toFun) = -⇑((innerₛₗ 𝕜 y).comp A.toFun) := by
      funext z
      change ⟪y, -A.toFun z⟫ = -⟪y, A.toFun z⟫
      rw [inner_neg_right]
    rw [he, continuous_neg_iff]
  refine eq_of_le_of_domain_eq ⟨hdom.le, fun y z hyz => ?_⟩ hdom
  rw [neg_apply]
  refine adjoint_apply_eq hA' y fun x => ?_
  have h := adjoint_isFormalAdjoint hA z x
  rw [inner_neg_left, h, neg_apply, inner_neg_right, ← hyz]

/-- Negation preserves self-adjointness. -/
theorem isSelfAdjoint_neg {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) : IsSelfAdjoint (-A) := by
  rw [LinearPMap.isSelfAdjoint_def, adjoint_neg hA.dense_domain]
  exact congrArg Neg.neg hA

end LinearPMap
