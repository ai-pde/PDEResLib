import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeightedGraph

/-! # Real Hilbert spaces of weighted kinetic derivatives -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory

variable {dx dv : ℕ}

/-- The weighted kinetic energy space with its own global Hilbert instances. -/
structure PhaseSobolevSpace (I : PhaseDerivativeSet dx dv) (weight : PhaseWeight dx dv) where
  /-- The graph data representing the weak derivatives of a phase-space Sobolev element. -/
  ofGraph : phaseSobolevGraph I weight

namespace PhaseSobolevSpace

variable {I : PhaseDerivativeSet dx dv} {weight : PhaseWeight dx dv}

/-- The weighted components in the ambient Hilbert product. -/
def components (u : PhaseSobolevSpace I weight) : PhaseComponents I := u.ofGraph.val

/-- The stored components determine a Sobolev element. -/
theorem components_injective : Function.Injective (@components dx dv I weight) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg PhaseSobolevSpace.mk (Subtype.ext h)

/-- The equivalence used to give the space its additive operations. -/
def equivGraph : PhaseSobolevSpace I weight ≃ phaseSobolevGraph I weight where
  toFun := ofGraph
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Addition is inherited from the derivative graph. -/
instance instAddCommGroup : AddCommGroup (PhaseSobolevSpace I weight) :=
  equivGraph.addCommGroup

/-- Scalars act on every weighted component. -/
instance instSMul : SMul ℝ (PhaseSobolevSpace I weight) :=
  ⟨fun c u => ⟨c • u.ofGraph⟩⟩

/-- Real linear structure on the weighted derivative space. -/
instance instModule : Module ℝ (PhaseSobolevSpace I weight) :=
  Function.Injective.module ℝ
    { toFun := components
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    components_injective (fun _ _ => rfl)

/-- The projection to the product, as a real linear map. -/
def componentsLinear : PhaseSobolevSpace I weight →ₗ[ℝ] PhaseComponents I where
  toFun := components
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The norm is the product norm of the stored components. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PhaseSobolevSpace I weight) :=
  NormedAddCommGroup.induced _ _ componentsLinear components_injective

/-- The induced norm is compatible with real scalar multiplication. -/
instance instNormedSpace : NormedSpace ℝ (PhaseSobolevSpace I weight) where
  toModule := instModule
  norm_smul_le c u := norm_smul_le c u.components

/-- The canonical inner product is that of the weighted component product. -/
instance instInnerProductSpace : InnerProductSpace ℝ (PhaseSobolevSpace I weight) where
  inner u v := inner ℝ u.components v.components
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℝ) u.components
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.components v.components
  add_left u v w := inner_add_left (𝕜 := ℝ) u.components v.components w.components
  smul_left u v c := inner_smul_left u.components v.components c

/-- The projection to the ambient product, as a linear isometry. -/
def componentsIsometry : PhaseSobolevSpace I weight →ₗᵢ[ℝ] PhaseComponents I where
  toLinearMap := componentsLinear
  norm_map' _ := rfl

/-- The projection to the ambient product preserves distances. -/
theorem isometry_components : Isometry (@components dx dv I weight) :=
  componentsIsometry.isometry

/-- Completeness follows from the closedness of the graph. -/
instance instCompleteSpace : CompleteSpace (PhaseSobolevSpace I weight) := by
  apply (completeSpace_iff_isComplete_range isometry_components.isUniformInducing).mpr
  have h : Set.range (@components dx dv I weight) = phaseSobolevGraph I weight := by
    ext u
    exact ⟨fun ⟨f, hf⟩ => hf ▸ f.ofGraph.property, fun hu => ⟨⟨⟨u, hu⟩⟩, rfl⟩⟩
  rw [h]
  exact (isClosed_phaseSobolevGraph I weight).isComplete

end PhaseSobolevSpace

/-- The physical order-zero representative of a weighted phase Sobolev field. -/
def PhaseSobolevSpace.representative {I : PhaseDerivativeSet dx dv} {weight : PhaseWeight dx dv}
    (u : PhaseSobolevSpace I weight) : PhaseSpace dx dv → ℝ :=
  phaseComponentRepresentative weight u.components 0

/-- Each coordinate of a graph element is the weighted representative of
the corresponding weak derivative. -/
theorem phaseWeight_mul_componentRepresentative {I : PhaseDerivativeSet dx dv}
    (weight : PhaseWeight dx dv)
    (u : PhaseComponents I) (a : PhaseDerivativeIndex I) (z : PhaseSpace dx dv) :
    weight a.val z.2 * phaseComponentRepresentative weight u a.val z = u a z := by
  rw [phaseComponentRepresentative_apply, weight_mul_unweightPhase]

/-- The physical representative of a Hilbert graph element has the required
weighted weak derivatives. -/
theorem PhaseSobolevSpace.memPhaseSobolev {I : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv}
    (u : PhaseSobolevSpace I weight) : MemPhaseSobolev I weight u.representative := by
  refine ⟨phaseComponentRepresentative weight u.components, rfl,
    (mem_phaseSobolevGraph_iff weight u.components).mp u.ofGraph.property, ?_⟩
  intro a ha
  let i : PhaseDerivativeIndex I := ⟨a, ha⟩
  exact (Lp.memLp (u.components i)).ae_eq (ae_of_all _ fun z =>
    (phaseWeight_mul_componentRepresentative weight u.components i z).symm)

/-- A physical field with the given weighted weak derivatives yields a
Hilbert graph element representing it almost everywhere. -/
theorem MemPhaseSobolev.exists_representative {I : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv}
    {f : PhaseSpace dx dv → ℝ} (hf : MemPhaseSobolev I weight f) :
    ∃ u : PhaseSobolevSpace I weight, u.representative =ᵐ[volume] f := by
  obtain ⟨D, h0, hD, hLp⟩ := hf
  let U : PhaseComponents I := WithLp.toLp 2 fun a =>
    (hLp a.val a.property).toLp _
  have hU (a : PhaseDerivativeIndex I) :
      ⇑(U a) =ᵐ[volume] fun z => weight a.val z.2 * D a.val z :=
    MemLp.coeFn_toLp (hLp a.val a.property)
  have hRep (a : PhaseDerivativeIndex I) :
      phaseComponentRepresentative weight U a.val =ᵐ[volume] D a.val := by
    rw [phaseComponentRepresentative_apply]
    filter_upwards [hU a] with z hz
    rw [unweightPhase, hz, ← mul_assoc, inv_mul_cancel₀ ((weight a.val).pos z.2 (by simp)).ne',
      one_mul]
  have hRep' (a : PhaseDerivativeIndex I) :
      D a.val =ᵐ[volume.restrict (⊤ : TopologicalSpace.Opens (PhaseSpace dx dv))]
        phaseComponentRepresentative weight U a.val := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using (hRep a).symm
  have hWeak : HasPhaseWeakDerivatives I (phaseComponentRepresentative weight U) := by
    intro a i ha
    let e : PhaseDerivativeStep I := ⟨a, i, ha⟩
    exact (hD a i ha).congr_ae (hRep' e.source) (hRep' e.target)
  refine ⟨⟨U, (mem_phaseSobolevGraph_iff weight U).mpr hWeak⟩, ?_⟩
  rw [← h0]
  exact hRep ⟨0, I.zero_mem⟩

/-- The Hilbert graph represents exactly the weighted weak-derivative class. -/
theorem memPhaseSobolev_iff_exists_representative {I : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv}
    {f : PhaseSpace dx dv → ℝ} :
    MemPhaseSobolev I weight f ↔
      ∃ u : PhaseSobolevSpace I weight, u.representative =ᵐ[volume] f :=
  ⟨MemPhaseSobolev.exists_representative, fun ⟨u, hu⟩ => u.memPhaseSobolev.congr_ae hu⟩

/-- A phase Sobolev field is determined by its physical representative
up to equality almost everywhere. -/
theorem PhaseSobolevSpace.ext_ae {I : PhaseDerivativeSet dx dv} {weight : PhaseWeight dx dv}
    {u v : PhaseSobolevSpace I weight}
    (h : u.representative =ᵐ[volume] v.representative) : u = v := by
  have hu := (mem_phaseSobolevGraph_iff weight u.components).mp u.ofGraph.property
  have hv := (mem_phaseSobolevGraph_iff weight v.components).mp v.ofGraph.property
  apply PhaseSobolevSpace.components_injective
  apply PiLp.ext
  intro a
  apply Lp.ext
  filter_upwards [hu.ae_eq hv h a.val a.property] with z hz
  rw [← phaseWeight_mul_componentRepresentative weight u.components a z,
    ← phaseWeight_mul_componentRepresentative weight v.components a z, hz]

/-- The squared energy is the sum of the squared weighted component norms. -/
theorem PhaseSobolevSpace.norm_sq {I : PhaseDerivativeSet dx dv} {weight : PhaseWeight dx dv}
    (u : PhaseSobolevSpace I weight) :
    ‖u‖ ^ 2 = ∑ a : PhaseDerivativeIndex I, ‖u.components a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u.components

/-- The Hilbert norm agrees with the physical sum of weighted derivative
energies used in the paper. -/
theorem PhaseSobolevSpace.norm_sq_eq_integral {I : PhaseDerivativeSet dx dv}
    {weight : PhaseWeight dx dv}
    (u : PhaseSobolevSpace I weight) :
    ‖u‖ ^ 2 = ∑ a : PhaseDerivativeIndex I,
      ∫ z, (weight a.val z.2 *
        phaseComponentRepresentative weight u.components a.val z) ^ 2 := by
  rw [u.norm_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change inner ℝ (u.components a z) (u.components a z) =
    (weight a.val z.2 * phaseComponentRepresentative weight u.components a.val z) ^ 2
  simp only [Real.inner_apply, phaseWeight_mul_componentRepresentative, pow_two]

end KineticTheory
