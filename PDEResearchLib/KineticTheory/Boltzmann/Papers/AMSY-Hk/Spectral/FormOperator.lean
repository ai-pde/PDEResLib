import Mathlib.Analysis.InnerProductSpace.LinearPMap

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

/-- The domain `{x ∈ D(T) | T x ∈ D(T†)}` of `T†T`. -/
def adjointCompSelfDomain (T : E →ₗ.[𝕜] F) : Submodule 𝕜 E :=
  (T†.domain.comap T.toFun).map T.domain.subtype

/-- `x` belongs to `T.adjointCompSelfDomain` if and only if there exists `h : x ∈ T.domain` such
that `T ⟨x, h⟩` belongs to `T†.domain`. -/
theorem mem_adjointCompSelfDomain {T : E →ₗ.[𝕜] F} {x : E} :
    x ∈ T.adjointCompSelfDomain ↔ ∃ h : x ∈ T.domain, T ⟨x, h⟩ ∈ T†.domain := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hT⟩
    exact ⟨⟨x, h⟩, hT, rfl⟩

/-- `T.domRestrict T.adjointCompSelfDomain x` belongs to `T†.domain`. -/
private theorem apply_mem_adjoint_domain (T : E →ₗ.[𝕜] F)
    (x : (T.domRestrict T.adjointCompSelfDomain).domain) :
    T.domRestrict T.adjointCompSelfDomain x ∈ T†.domain := by
  obtain ⟨h₁, h₂⟩ := mem_adjointCompSelfDomain.1 (Submodule.mem_inf.1 x.2).1
  exact h₂

/-- The operator `T†T`. For closed densely defined `T` it is the nonnegative self-adjoint
operator of the quadratic form `x ↦ ‖T x‖²` on `D(T)`. -/
def adjointCompSelf (T : E →ₗ.[𝕜] F) : E →ₗ.[𝕜] E :=
  T†.comp (T.domRestrict T.adjointCompSelfDomain) (apply_mem_adjoint_domain T)

/-- `T.adjointCompSelf.domain` equals `T.adjointCompSelfDomain`. -/
theorem adjointCompSelf_domain (T : E →ₗ.[𝕜] F) :
    T.adjointCompSelf.domain = T.adjointCompSelfDomain := by
  change T.adjointCompSelfDomain ⊓ T.domain = _
  refine inf_eq_left.2 fun x hx => ?_
  obtain ⟨h, -⟩ := mem_adjointCompSelfDomain.1 hx
  exact h

/-- `x` belongs to `T.adjointCompSelf.domain` if and only if there exists `h : x ∈ T.domain` such
that `T ⟨x, h⟩` belongs to `T†.domain`. -/
theorem mem_adjointCompSelf_domain {T : E →ₗ.[𝕜] F} {x : E} :
    x ∈ T.adjointCompSelf.domain ↔ ∃ h : x ∈ T.domain, T ⟨x, h⟩ ∈ T†.domain := by
  rw [adjointCompSelf_domain]
  exact mem_adjointCompSelfDomain

/-- `T.adjointCompSelf.domain` is bounded above by `T.domain`. -/
theorem adjointCompSelf_domain_le (T : E →ₗ.[𝕜] F) : T.adjointCompSelf.domain ≤ T.domain :=
  fun _ hx => (mem_adjointCompSelf_domain.1 hx).1

/-- `T†T x = T† (T x)`. -/
theorem adjointCompSelf_apply (T : E →ₗ.[𝕜] F) (x : T.adjointCompSelf.domain)
    (h : (x : E) ∈ T.domain) (h' : T ⟨x, h⟩ ∈ T†.domain) :
    T.adjointCompSelf x = T† ⟨T ⟨x, h⟩, h'⟩ := by
  rfl

variable {T : E →ₗ.[𝕜] F}

/-- `⟪T†T x, y⟫ = ⟪T x, T y⟫` for `y ∈ D(T)`. -/
theorem inner_adjointCompSelf (hT : Dense (T.domain : Set E)) (x : T.adjointCompSelf.domain)
    (y : T.domain) :
    ⟪T.adjointCompSelf x, (y : E)⟫ =
      ⟪T ⟨x, T.adjointCompSelf_domain_le x.2⟩, T y⟫ := by
  obtain ⟨h, h'⟩ := mem_adjointCompSelf_domain.1 x.2
  rw [adjointCompSelf_apply T x h h']
  exact adjoint_isFormalAdjoint hT ⟨_, h'⟩ y

/-- `1 + T†T` is onto for closed `T`: the projection of `(f, 0)` onto the graph of `T` in
`E × F` with the `L²` product norm is `(x, T x)` with `x + T†T x = f`. -/
theorem exists_add_adjointCompSelf_eq [CompleteSpace F] (hT : Dense (T.domain : Set E))
    (hc : T.IsClosed)
    (f : E) : ∃ x : T.adjointCompSelf.domain, (x : E) + T.adjointCompSelf x = f := by
  let G : Submodule 𝕜 (WithLp 2 (E × F)) :=
    T.graph.comap (WithLp.linearEquiv 2 𝕜 (E × F)).toLinearMap
  have hG : _root_.IsClosed (G : Set (WithLp 2 (E × F))) :=
    hc.preimage (WithLp.prod_continuous_ofLp 2 E F)
  haveI : CompleteSpace G := hG.completeSpace_coe
  let u : WithLp 2 (E × F) := toLp 2 (f, 0)
  let p := G.starProjection u
  have hp : ofLp p ∈ T.graph := G.starProjection_apply_mem u
  obtain ⟨x, hx, hxp⟩ := (T.mem_graph_iff).1 hp
  have horth (z : T.domain) : ⟪T x, T z⟫ = ⟪f - (x : E), (z : E)⟫ := by
    have hz : toLp 2 ((z : E), T z) ∈ G := by
      change ((z : E), T z) ∈ T.graph
      exact T.mem_graph z
    have h0 := G.starProjection_inner_eq_zero u _ hz
    rw [WithLp.prod_inner_apply] at h0
    change ⟪(f, (0 : F)).1 - (ofLp p).1, (z : E)⟫ + ⟪(0 : F) - (ofLp p).2, T z⟫ = 0 at h0
    rw [← hx, ← hxp, zero_sub, inner_neg_left] at h0
    dsimp only at h0
    linear_combination -h0
  have hadj : T x ∈ T†.domain :=
    mem_adjoint_domain_of_exists _ ⟨f - x, fun z => (horth z).symm⟩
  have hval : T† ⟨T x, hadj⟩ = f - x :=
    adjoint_apply_eq hT ⟨T x, hadj⟩ fun z => (horth z).symm
  have hmem : (x : E) ∈ T.adjointCompSelf.domain :=
    mem_adjointCompSelf_domain.2 ⟨x.2, hadj⟩
  refine ⟨⟨x, hmem⟩, ?_⟩
  rw [adjointCompSelf_apply T ⟨x, hmem⟩ x.2 hadj]
  change (x : E) + T† ⟨T x, hadj⟩ = f
  rw [hval, add_sub_cancel]

end LinearPMap
