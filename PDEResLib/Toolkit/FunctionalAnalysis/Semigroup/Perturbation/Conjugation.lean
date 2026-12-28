import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generator

/-!
# Conjugation of partial linear maps and of `C₀`-semigroups

For a linear equivalence `Φ : E ≃ F`, a partial linear map `g` on `F` pulls back to the partial
linear map `Φ⁻¹ g Φ` on `E`, with domain `Φ⁻¹ D(g)`; a `C₀`-semigroup `T` on `F` pulls back to
the `C₀`-semigroup `Φ⁻¹ T(t) Φ` on `E`. When `Φ` is a topological isomorphism, conjugation
commutes with closures and with taking generators.

## Main definitions

* `LinearPMap.conj Φ g`: the partial linear map `Φ⁻¹ g Φ`, for `Φ : E ≃ₗ[R] F`;
* `C0Semigroup.conj Φ T`: the semigroup `Φ⁻¹ T(t) Φ`, for `Φ : E ≃L[𝕜] F`.

## Main statements

* `LinearPMap.graph_conj`: the graph of `Φ⁻¹ g Φ` is the preimage of the graph of `g`
  under `Φ × Φ`;
* `LinearPMap.closure_conj`: `closure (Φ⁻¹ g Φ) = Φ⁻¹ (closure g) Φ` for closable `g`;
* `C0Semigroup.generator_conj`: the generator of `Φ⁻¹ T Φ` is `Φ⁻¹ A Φ`;
* `C0Semigroup.IsBound.conj`: `‖T t‖ ≤ M e^{ωt}` gives `‖Φ⁻¹ T(t) Φ‖ ≤ ‖Φ⁻¹‖ M ‖Φ‖ e^{ωt}`;
  `C0Semigroup.IsBound.conj_isometry`: the bound `M e^{ωt}` is kept when `Φ` is isometric.
-/

open Filter Topology

noncomputable section

namespace LinearPMap

section Algebra

variable {R E F : Type*} [Ring R] [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]

/-- The conjugate `Φ⁻¹ g Φ` of a partial linear map on `F`, with domain `Φ⁻¹ D(g)`. -/
def conj (Φ : E ≃ₗ[R] F) (g : F →ₗ.[R] F) : E →ₗ.[R] E where
  domain := g.domain.comap (Φ : E →ₗ[R] F)
  toFun := (Φ.symm : F →ₗ[R] E).comp (g.toFun.comp
    (((Φ : E →ₗ[R] F).domRestrict _).codRestrict g.domain fun x ↦ x.property))

/-- `g.conj Φ x` equals `Φ.symm (g ⟨Φ x, x.2⟩)`. -/
theorem conj_apply (Φ : E ≃ₗ[R] F) (g : F →ₗ.[R] F) (x : (g.conj Φ).domain) :
    g.conj Φ x = Φ.symm (g ⟨Φ x, x.property⟩) := rfl

/-- `x` belongs to `(g.conj Φ).domain` if and only if `Φ x` belongs to `g.domain`. -/
theorem mem_domain_conj (Φ : E ≃ₗ[R] F) (g : F →ₗ.[R] F) {x : E} :
    x ∈ (g.conj Φ).domain ↔ Φ x ∈ g.domain := Iff.rfl

/-- `(g.conj Φ).graph` equals `g.graph.comap ((Φ : E →ₗ[R] F).prodMap (Φ : E →ₗ[R] F))`. -/
theorem graph_conj (Φ : E ≃ₗ[R] F) (g : F →ₗ.[R] F) :
    (g.conj Φ).graph = g.graph.comap ((Φ : E →ₗ[R] F).prodMap (Φ : E →ₗ[R] F)) := by
  ext ⟨x, y⟩
  simp only [mem_graph_iff, Submodule.mem_comap, LinearMap.prodMap_apply]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨⟨Φ z, z.property⟩, rfl, by simp [conj_apply]⟩
  · rintro ⟨z, hz, hy⟩
    refine ⟨⟨x, show Φ x ∈ g.domain from hz ▸ z.property⟩, rfl, ?_⟩
    have : (⟨Φ x, hz ▸ z.property⟩ : g.domain) = z := Subtype.ext hz.symm
    simp only [conj_apply]
    rw [this, hy]
    simp

end Algebra

section Topology

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]
  [TopologicalSpace E] [TopologicalSpace F] [ContinuousAdd E] [ContinuousAdd F]
  [TopologicalSpace R] [ContinuousSMul R E] [ContinuousSMul R F]

/-- The graph closure of `Φ⁻¹ g Φ` is the graph of `Φ⁻¹ (closure g) Φ`. -/
theorem topologicalClosure_graph_conj (Φ : E ≃L[R] F) {g : F →ₗ.[R] F} (hg : g.IsClosable) :
    (g.conj Φ.toLinearEquiv).graph.topologicalClosure = (g.closure.conj Φ.toLinearEquiv).graph := by
  rw [graph_conj, graph_conj, ← hg.graph_closure_eq_closure_graph]
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.comap_coe, Submodule.comap_coe,
    Submodule.topologicalClosure_coe]
  exact ((Φ.toHomeomorph.prodCongr Φ.toHomeomorph).preimage_closure _).symm

/-- Conjugation by the given equivalence preserves closability of the operator. -/
theorem IsClosable.conj (Φ : E ≃L[R] F) {g : F →ₗ.[R] F} (hg : g.IsClosable) :
    (g.conj Φ.toLinearEquiv).IsClosable :=
  ⟨_, topologicalClosure_graph_conj Φ hg⟩

/-- Closure commutes with conjugation by a topological isomorphism. -/
theorem closure_conj (Φ : E ≃L[R] F) {g : F →ₗ.[R] F} (hg : g.IsClosable) :
    (g.conj Φ.toLinearEquiv).closure = g.closure.conj Φ.toLinearEquiv := by
  apply eq_of_eq_graph
  rw [← (hg.conj Φ).graph_closure_eq_closure_graph, topologicalClosure_graph_conj Φ hg]

end Topology

end LinearPMap

namespace C0Semigroup

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The conjugate semigroup `Φ⁻¹ T(t) Φ`. -/
def conj (Φ : E ≃L[𝕜] F) (T : C0Semigroup 𝕜 F) : C0Semigroup 𝕜 E where
  toFun t := (Φ.symm : F →L[𝕜] E).comp ((T t).comp (Φ : E →L[𝕜] F))
  map_zero' := by ext x; simp
  map_add' s t hs ht := by ext x; simp [T.map_add_apply hs ht]
  continuousOn_apply' x := Φ.symm.continuous.comp_continuousOn (T.continuousOn_apply (Φ x))

/-- `T.conj Φ t x` equals `Φ.symm (T t (Φ x))`. -/
theorem conj_apply (Φ : E ≃L[𝕜] F) (T : C0Semigroup 𝕜 F) (t : ℝ) (x : E) :
    T.conj Φ t x = Φ.symm (T t (Φ x)) := rfl

/-- `‖T t‖ ≤ M e^{ωt}` gives `‖Φ⁻¹ T(t) Φ‖ ≤ ‖Φ⁻¹‖ M ‖Φ‖ e^{ωt}`. -/
theorem IsBound.conj (Φ : E ≃L[𝕜] F) {T : C0Semigroup 𝕜 F} {M ω : ℝ} (hT : T.IsBound M ω) :
    (T.conj Φ).IsBound (‖(Φ.symm : F →L[𝕜] E)‖ * M * ‖(Φ : E →L[𝕜] F)‖) ω := by
  intro t ht
  calc ‖(Φ.symm : F →L[𝕜] E).comp ((T t).comp (Φ : E →L[𝕜] F))‖
      ≤ ‖(Φ.symm : F →L[𝕜] E)‖ * (‖T t‖ * ‖(Φ : E →L[𝕜] F)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖(Φ.symm : F →L[𝕜] E)‖ * (M * Real.exp (ω * t) * ‖(Φ : E →L[𝕜] F)‖) := by
        gcongr; exact hT t ht
    _ = _ := by ring

/-- Conjugation by an isometric isomorphism keeps the bound `M e^{ωt}`. -/
theorem IsBound.conj_isometry (Φ : E ≃ₗᵢ[𝕜] F) {T : C0Semigroup 𝕜 F} {M ω : ℝ}
    (hT : T.IsBound M ω) : (T.conj Φ.toContinuousLinearEquiv).IsBound M ω := by
  intro t ht
  have hM : 0 ≤ M * Real.exp (ω * t) :=
    le_trans (norm_nonneg _) (hT t ht)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  change ‖Φ.symm (T t (Φ x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc ‖T t (Φ x)‖ ≤ ‖T t‖ * ‖Φ x‖ := (T t).le_opNorm _
    _ ≤ M * Real.exp (ω * t) * ‖x‖ := by
      rw [LinearIsometryEquiv.norm_map]; gcongr; exact hT t ht

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- The infinitesimal generator takes `x` to `y` if and only if the infinitesimal generator takes
`Φ x` to `Φ y`. -/
theorem hasGenAt_conj (Φ : E ≃L[𝕜] F) (T : C0Semigroup 𝕜 F) {x y : E} :
    (T.conj Φ).HasGenAt x y ↔ T.HasGenAt (Φ x) (Φ y) := by
  have hf : (fun h : ℝ ↦ h⁻¹ • (T.conj Φ h x - x)) =
      Φ.symm ∘ fun h : ℝ ↦ h⁻¹ • (T h (Φ x) - Φ x) := by
    funext h
    have := (Φ.symm : F →L[𝕜] E).map_smul_of_tower h⁻¹ (T h (Φ x) - Φ x)
    rw [ContinuousLinearEquiv.coe_coe] at this
    rw [Function.comp_apply, this, _root_.map_sub,
      ContinuousLinearEquiv.symm_apply_apply, conj_apply]
  rw [HasGenAt, HasGenAt, hf, Φ.symm.toHomeomorph.isInducing.tendsto_nhds_iff (y := Φ y)]
  simp

/-- The generator of `Φ⁻¹ T Φ` is `Φ⁻¹ A Φ`. -/
theorem generator_conj (Φ : E ≃L[𝕜] F) (T : C0Semigroup 𝕜 F) :
    (T.conj Φ).generator = T.generator.conj Φ.toLinearEquiv := by
  have hdom : (T.conj Φ).generator.domain = (T.generator.conj Φ.toLinearEquiv).domain := by
    ext x
    rw [mem_domain_iff, LinearPMap.mem_domain_conj, mem_domain_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨Φ y, (hasGenAt_conj Φ T).1 hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨Φ.symm y, (hasGenAt_conj Φ T).2 (by simpa using hy)⟩
  refine LinearPMap.ext hdom fun x z hxz ↦ ?_
  refine generator_eq_of_hasGenAt _ z ((hasGenAt_conj Φ T).2 ?_)
  rw [LinearPMap.conj_apply]
  simpa using T.hasGenAt_generator ⟨Φ x, hxz⟩

end C0Semigroup
