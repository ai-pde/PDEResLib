import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Multiplication

/-!
# Transfer of weak time derivatives through compatible operators

If `u' = w` in the dual of a Gelfand triple `V₁ ⊂ H₁ ⊂ V₁'`, then everything obtained from `u` by
a bounded operator compatible with the triples is again weakly differentiable in time, with the
derivative obtained by applying the dual action of the operator to `w`. In applications the
operator is a spatial derivative, a velocity moment, a projection, or a multiplication by a weight;
this is what justifies "applying `P` to the equation" on weak solutions.

## Main results

* `GelfandTriple.MemW.map`: for `P : V₁ →L V₂` and `P♯ : V₁' →L V₂'` with
  `P♯ ∘ G₁.jι = G₂.jι ∘ P`, `G₁.MemW a b p q u w` gives `G₂.MemW a b p q (P ∘ u) (P♯ ∘ w)`.
* `GelfandTriple.MemW.map_of_inner_eq`: the case of an *adjoint pair*: `Q : H₁ →L H₂` with
  `ι₂ ∘ P = Q ∘ ι₁` and an operator `T : V₂ →L V₁` with `⟪Q h, ι₂ φ⟫ = ⟪h, ι₁ (T φ)⟫`; the
  derivative of `P ∘ u` is `t ↦ (w t) ∘ T`.
* `GelfandTriple.MemW.map_mulL2`: multiplication by a bounded real weight on `L²(μ)`.
* `TimeDependent.momentL2`, `TimeDependent.tensorL2`, `TimeDependent.inner_momentL2_eq`: the
  velocity moment `f ↦ ∫ f(·, y) ψ(y) dν(y)` from `L²(μ × ν)` to `L²(μ)` and its adjoint
  `φ ↦ φ ⊗ ψ`, the pivot-level identity behind the moment instances of `map_of_inner_eq`.
* `GelfandTriple.MemW.map_momentL2`: velocity moments of a weak solution, for any triples
  `V₁ ⊂ L²(μ × ν)` and `V₂ ⊂ L²(μ)` on which the moment and tensor maps restrict.
* `GelfandTriple.MemW.map_starProjection`: orthogonal projections (e.g. onto a finite-dimensional
  space of macroscopic profiles) restricting to `V`.

## Implementation notes

No new notion is introduced: compatibility is an explicit hypothesis. For the moment map the
energy spaces `V₁`, `V₂` belong to an application, so `MemW.map_momentL2` takes the restricted
maps `P` (moment) and `T` (tensor) as arguments with their restriction identities; an application
supplies these two identities once. Unbounded operators (spatial derivatives) are handled
through time primitives in `ClosedOperators.lean`.

## References

* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer 1972, Ch. 1 §2–3.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS 2010, §5.9.
* R. Temam, *Navier–Stokes Equations*, North-Holland 1977, Ch. III, Lemma 1.2.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

namespace GelfandTriple

variable {V₁ H₁ V₂ H₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {G₁ : GelfandTriple V₁ H₁} {G₂ : GelfandTriple V₂ H₂}
  {a b : ℝ} {p q : ℝ≥0∞} {u : ℝ → V₁} {w : ℝ → StrongDual ℝ V₁}

/-- **Transfer through a compatible pair**: if `P♯ ∘ G₁.jι = G₂.jι ∘ P`, then `u' = w` in `V₁'`
gives `(P ∘ u)' = P♯ ∘ w` in `V₂'`. -/
theorem MemW.map (hW : G₁.MemW a b p q u w) (P : V₁ →L[ℝ] V₂)
    (Ps : StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₂) (hP : ∀ x, Ps (G₁.jι x) = G₂.jι (P x)) :
    G₂.MemW a b p q (fun t => P (u t)) (fun t => Ps (w t)) :=
  ⟨P.comp_memLp' hW.1, Ps.comp_memLp' hW.2.1,
    (hW.2.2.continuousLinearMap_comp Ps).congr_ae (Eventually.of_forall fun t => hP (u t))
      EventuallyEq.rfl⟩

/-- **Transfer through an adjoint pair**: let `Q : H₁ →L H₂` and `T : V₂ →L V₁` satisfy
`⟪Q h, ι₂ φ⟫ = ⟪h, ι₁ (T φ)⟫`, and let `P : V₁ →L V₂` be the restriction of `Q`
(`ι₂ ∘ P = Q ∘ ι₁`). Then `u' = w` gives `(P ∘ u)' = t ↦ (w t) ∘ T`. -/
theorem MemW.map_of_inner_eq (hW : G₁.MemW a b p q u w) (P : V₁ →L[ℝ] V₂) (Q : H₁ →L[ℝ] H₂)
    (T : V₂ →L[ℝ] V₁) (hPQ : ∀ x, G₂.ι (P x) = Q (G₁.ι x))
    (hQT : ∀ h φ, ⟪Q h, G₂.ι φ⟫ = ⟪h, G₁.ι (T φ)⟫) :
    G₂.MemW a b p q (fun t => P (u t)) (fun t => (w t).comp T) := by
  refine hW.map P ((ContinuousLinearMap.compL ℝ V₂ V₁ ℝ).flip T) fun x => ?_
  ext φ
  simp [jι_apply, hPQ, hQT]

/-- **Self-adjoint operators preserving `V`**: if `M` is self-adjoint on `H` and `P : V →L V`
satisfies `ι ∘ P = M ∘ ι`, then `u' = w` gives `(P ∘ u)' = t ↦ (w t) ∘ P`. -/
theorem MemW.map_of_isSelfAdjoint {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple V H} {u : ℝ → V} {w : ℝ → StrongDual ℝ V} (hW : G.MemW a b p q u w)
    (M : H →L[ℝ] H) (hM : IsSelfAdjoint M) (P : V →L[ℝ] V) (hPM : ∀ x, G.ι (P x) = M (G.ι x)) :
    G.MemW a b p q (fun t => P (u t)) (fun t => (w t).comp P) :=
  hW.map_of_inner_eq P M P hPM fun h φ => by
    rw [hPM, ← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]

end GelfandTriple

namespace TimeDependent

/-! ### Multiplication by a bounded weight on `L²` -/

section Weight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Multiplication by a bounded real function is self-adjoint on `L²(μ)`. -/
theorem isSelfAdjoint_mulL2 (g : α → ℝ) (hg : AEStronglyMeasurable g μ) (C : ℝ)
    (hC : ∀ x, ‖g x‖ ≤ C) : IsSelfAdjoint (C0Semigroup.mulL2 g hg C hC) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  change ⟪C0Semigroup.mulL2 g hg C hC f, h⟫ = ⟪f, C0Semigroup.mulL2 g hg C hC h⟫
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [C0Semigroup.coeFn_mulL2 g hg C hC f, C0Semigroup.coeFn_mulL2 g hg C hC h]
    with x hf hh
  rw [hf, hh]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end Weight

/-! ### Velocity moments on `L²(μ × ν)` -/

section Moment

variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y] {μ : Measure T} {ν : Measure Y}
  [SFinite ν] [IsSeparable ν]

variable (μ ν) in
/-- The joint-`L²` isometry `L²(μ; L²(ν)) ≃ L²(μ × ν)` used for velocity moments. -/
abbrev lpUncurry2 : Lp (Lp ℝ 2 ν) 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 (μ.prod ν) :=
  lpUncurry ℝ (p := 2) ENNReal.ofNat_ne_top

variable (μ) in
/-- The **velocity moment** `f ↦ (t ↦ ∫ f(t, y) ψ(y) dν(y))` from `L²(μ × ν)` to `L²(μ)`. -/
def momentL2 (ψ : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 μ :=
  ((innerSL ℝ ψ).compLpL 2 μ).comp (lpUncurry2 μ ν).symm.toLinearIsometry.toContinuousLinearMap

variable (μ) in
/-- The **tensor map** `φ ↦ φ ⊗ ψ` from `L²(μ)` to `L²(μ × ν)`, the adjoint of `momentL2 μ ψ`. -/
def tensorL2 (ψ : Lp ℝ 2 ν) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  (lpUncurry2 μ ν).toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.toSpanSingleton ℝ ψ).compLpL 2 μ)

/-- **The moment map is adjoint to the tensor map**: `⟪M_ψ f, φ⟫ = ⟪f, φ ⊗ ψ⟫`. -/
theorem inner_momentL2_eq (ψ : Lp ℝ 2 ν) (f : Lp ℝ 2 (μ.prod ν)) (φ : Lp ℝ 2 μ) :
    ⟪momentL2 μ ψ f, φ⟫ = ⟪f, tensorL2 μ ψ φ⟫ := by
  set L := lpUncurry2 μ ν
  have hf : f = L (L.symm f) := (L.apply_symm_apply f).symm
  simp only [momentL2, tensorL2, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  conv_rhs => rw [hf]
  rw [LinearIsometryEquiv.inner_map_map, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL ℝ ψ) (L.symm f),
    ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℝ ψ) φ] with x h₁ h₂
  change ⟪(((innerSL ℝ ψ).compLp (L.symm f) : Lp ℝ 2 μ) : T → ℝ) x, φ x⟫ =
    ⟪(L.symm f : T → Lp ℝ 2 ν) x,
      (((ContinuousLinearMap.toSpanSingleton ℝ ψ).compLp φ : Lp (Lp ℝ 2 ν) 2 μ) : T → _) x⟫
  rw [h₁, h₂]
  simp only [innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, real_inner_comm]
  rw [real_inner_smul_left]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end Moment

end TimeDependent

namespace GelfandTriple

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : ℝ} {p q : ℝ≥0∞}

/-- **Multiplying a weak solution on `L²` by a bounded real weight**: for the trivial triple
`L²(μ) ⊂ L²(μ) ⊂ L²(μ)'`, `u' = w` gives `(g u)' = t ↦ (w t) ∘ (g ·)`. -/
theorem MemW.map_mulL2 {u : ℝ → Lp ℝ 2 μ} {w : ℝ → StrongDual ℝ (Lp ℝ 2 μ)}
    (hW : (refl (Lp ℝ 2 μ)).MemW a b p q u w) (g : α → ℝ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (refl (Lp ℝ 2 μ)).MemW a b p q (fun t => C0Semigroup.mulL2 g hg C hC (u t))
      (fun t => (w t).comp (C0Semigroup.mulL2 g hg C hC)) :=
  hW.map_of_isSelfAdjoint _ (TimeDependent.isSelfAdjoint_mulL2 g hg C hC) _ fun x => by
    simp [refl_ι]

/-! ### Moments and orthogonal projections -/

section Instances

variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y] {μ : Measure T} {ν : Measure Y}
  [SFinite ν] [IsSeparable ν]
  {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [CompleteSpace V₂]
  {G₁ : GelfandTriple V₁ (Lp ℝ 2 (μ.prod ν))} {G₂ : GelfandTriple V₂ (Lp ℝ 2 μ)}
  {u : ℝ → V₁} {w : ℝ → StrongDual ℝ V₁}

/-- **Velocity moments of a weak solution.** Let `V₁ ⊂ L²(μ × ν)` and `V₂ ⊂ L²(μ)` be Gelfand
triples, `ψ ∈ L²(ν)`, `P : V₁ →L V₂` the moment map (`ι₂ ∘ P = M_ψ ∘ ι₁`) and `T : V₂ →L V₁` the
tensor map (`ι₁ ∘ T = (· ⊗ ψ) ∘ ι₂`). Then `u' = w` gives `(P ∘ u)' = t ↦ (w t) ∘ T`. -/
theorem MemW.map_momentL2 (hW : G₁.MemW a b p q u w) (ψ : Lp ℝ 2 ν) (P : V₁ →L[ℝ] V₂)
    (T : V₂ →L[ℝ] V₁) (hP : ∀ x, G₂.ι (P x) = TimeDependent.momentL2 μ ψ (G₁.ι x))
    (hT : ∀ φ, G₁.ι (T φ) = TimeDependent.tensorL2 μ ψ (G₂.ι φ)) :
    G₂.MemW a b p q (fun t => P (u t)) (fun t => (w t).comp T) :=
  hW.map_of_inner_eq P (TimeDependent.momentL2 μ ψ) T hP fun h φ => by
    rw [TimeDependent.inner_momentL2_eq, hT]

/-- **Orthogonal projections of a weak solution** (e.g. the projection onto a finite-dimensional
space of macroscopic profiles): if `K ⊆ H` has an orthogonal projection and `P : V →L V` is its
restriction (`ι ∘ P = proj_K ∘ ι`), then `u' = w` gives `(P ∘ u)' = t ↦ (w t) ∘ P`. -/
theorem MemW.map_starProjection {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple V H} {u : ℝ → V} {w : ℝ → StrongDual ℝ V} (hW : G.MemW a b p q u w)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (P : V →L[ℝ] V)
    (hP : ∀ x, G.ι (P x) = K.starProjection (G.ι x)) :
    G.MemW a b p q (fun t => P (u t)) (fun t => (w t).comp P) :=
  hW.map_of_isSelfAdjoint _ (isSelfAdjoint_starProjection K) P hP

end Instances

end GelfandTriple

end PDEResLib
