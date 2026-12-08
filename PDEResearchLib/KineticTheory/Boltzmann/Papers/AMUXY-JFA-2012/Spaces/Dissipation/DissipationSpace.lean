import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph

/-! # The intersection of phase energy and non-isotropic dissipation

The solutions of [AMUXY12] lie in an energy space `H` (for instance `H^N_ℓ(ℝ⁶)`) and have finite
dissipation `∑_{α, β} ∫ |||W^{ℓ-|β|} ∂^α_β g(x, ·)|||² dx` (the space `B^N_ℓ` of Section 4). In the
soft
range the dissipation does not control the energy, so the solution space is the intersection
`W = H ∩ {finite dissipation}`, normed by `‖u‖²_W = ‖u‖²_H + D(u)`. This file builds `W` as a real
Hilbert space: the closed graph of the collision increment vectors of the weighted components
inside `H × ∏_a L²(collision measure)`.

## Main definitions

* `phaseDissipation K u = ∑_a ∫ |||(weighted component a of u)(x, ·)|||² dx`, in `ℝ≥0∞`.
* `phaseDissipationGraph K I weight`: the graph of the collision increments.
* `PhaseDissipationSpace K I weight`: the Hilbert space `W`, with `toEnergy : W →L[ℝ] H`.

## Main results

* `isClosed_phaseDissipationGraph`, `PhaseDissipationSpace.instCompleteSpace`: completeness.
* `PhaseDissipationSpace.toEnergy_injective`, `PhaseDissipationSpace.range_toEnergy`: `W` is
  exactly the set of energy-space elements with finite dissipation.
* `PhaseDissipationSpace.norm_sq`: `‖u‖²_W = ‖u‖²_H + D(u)`.

## Implementation notes

`PhaseDissipationSpace` is a one-field structure wrapping an element of the graph, with its
algebraic, normed and inner product structures declared as named global instances.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3} {K : CollisionKernel 3}

/-- The extended sum of the squared non-isotropic energies of the weighted derivatives:
`∑_a ∫ |||u_a(x, ·)|||² dx` over the weighted components `u_a` of `u`. -/
def phaseDissipation (K : CollisionKernel 3) (u : PhaseSobolevSpace I weight) : ℝ≥0∞ :=
  ∑ a : PhaseDerivativeIndex I, sliceDissipation K (u.components a)

/-- Finiteness requires square integrability of each collision vector. -/
theorem phaseDissipation_ne_top_iff (K : CollisionKernel 3) (u : PhaseSobolevSpace I weight) :
    phaseDissipation K u ≠ ⊤ ↔ ∀ a : PhaseDerivativeIndex I,
      MemLp (phaseCollisionVector (u.components a)) 2 (phaseCollisionMeasure K) := by
  simp only [phaseDissipation, ENNReal.sum_ne_top, Finset.mem_univ, true_implies]
  exact forall_congr' fun a =>
    (memLp_phaseCollisionVector_iff K (Lp.stronglyMeasurable _).measurable).symm

/-- The graph stores the energy-space field and the two increments of each
weighted derivative, with the product Hilbert norm. -/
abbrev PhaseDissipationProduct (K : CollisionKernel 3) (I : PhaseDerivativeSet 3 3)
    (weight : PhaseWeight 3 3) :=
  WithLp 2 (PhaseSobolevSpace I weight × PiLp 2 (fun _ : PhaseDerivativeIndex I => CollisionL2 K))

/-- The collision increment vector is homogeneous. -/
private theorem phaseCollisionVector_smul (r : ℝ) (f : Phase → ℝ) (y : PhaseCollision) :
    phaseCollisionVector (r • f) y = r • phaseCollisionVector f y := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [phaseCollisionVector, smul_eq_mul] <;> ring

/-- The graph of the phase collision vectors. Ordinary energy stays in the
graph norm even when the dissipation controls a weaker velocity weight. -/
def phaseDissipationGraph (K : CollisionKernel 3) (I : PhaseDerivativeSet 3 3)
    (weight : PhaseWeight 3 3) : Submodule ℝ (PhaseDissipationProduct K I weight) where
  carrier := {p | ∀ a, ⇑(p.snd a) =ᵐ[phaseCollisionMeasure K]
    phaseCollisionVector (p.fst.components a)}
  zero_mem' := by
    intro a
    change ⇑(0 : CollisionL2 K) =ᵐ[phaseCollisionMeasure K] phaseCollisionVector (0 : PhaseL2 3 3)
    have h := phaseCollisionVector_congr_ae K (Lp.coeFn_zero ℝ 2 (volume : Measure Phase))
    filter_upwards [Lp.coeFn_zero (WithLp 2 (ℝ × ℝ)) 2 (phaseCollisionMeasure K), h] with y hy he
    rw [hy, he]
    simp [phaseCollisionVector]
    rfl
  add_mem' := by
    intro p q hp hq a
    change ⇑(p.snd a + q.snd a) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector (p.fst.components a + q.fst.components a : PhaseL2 3 3)
    have h := phaseCollisionVector_congr_ae K
      (Lp.coeFn_add (p.fst.components a) (q.fst.components a))
    filter_upwards [Lp.coeFn_add (p.snd a) (q.snd a), hp a, hq a, h] with y hy hu hv he
    simpa only [Pi.add_apply, phaseCollisionVector_add] using
      hy.trans ((congrArg₂ (· + ·) hu hv).trans (he.trans (phaseCollisionVector_add _ _ _)).symm)
  smul_mem' := by
    intro r p hp a
    change ⇑(r • p.snd a) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector (r • p.fst.components a : PhaseL2 3 3)
    have h := phaseCollisionVector_congr_ae K (Lp.coeFn_smul r (p.fst.components a))
    filter_upwards [Lp.coeFn_smul r (p.snd a), hp a, h] with y hy hu he
    exact hy.trans ((congrArg (r • ·) hu).trans (he.trans (phaseCollisionVector_smul _ _ _)).symm)

/-- The full graph is closed because each component collision graph is closed. -/
theorem isClosed_phaseDissipationGraph (K : CollisionKernel 3) (I : PhaseDerivativeSet 3 3)
    (weight : PhaseWeight 3 3) :
    IsClosed (phaseDissipationGraph K I weight : Set (PhaseDissipationProduct K I weight)) := by
  change IsClosed {p : PhaseDissipationProduct K I weight | ∀ a : PhaseDerivativeIndex I,
    ⇑(p.snd a) =ᵐ[phaseCollisionMeasure K] phaseCollisionVector (p.fst.components a)}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun a => ?_
  let A (p : PhaseDissipationProduct K I weight) : PhaseL2 3 3 × CollisionL2 K :=
    (p.fst.components a, p.snd a)
  change IsClosed (A ⁻¹' {p | ⇑p.2 =ᵐ[phaseCollisionMeasure K] phaseCollisionVector p.1})
  have hF : Continuous (fun p : PhaseDissipationProduct K I weight => p.fst) :=
    WithLp.continuous_fst 2 _ _
  have hS : Continuous (fun p : PhaseDissipationProduct K I weight => p.snd) :=
    WithLp.continuous_snd 2 _ _
  have hC : Continuous (fun u : PhaseSobolevSpace I weight => u.components a) :=
    (PiLp.continuous_apply 2 _ a).comp PhaseSobolevSpace.isometry_components.continuous
  exact (isClosed_componentCollisionGraph K).preimage
    ((hC.comp hF).prodMk ((PiLp.continuous_apply 2 _ a).comp hS))

/-- The phase dissipation space with its own real Hilbert structure: the energy-space elements
with finite dissipation, together with the collision increments of their weighted components. -/
structure PhaseDissipationSpace (K : CollisionKernel 3) (I : PhaseDerivativeSet 3 3)
    (weight : PhaseWeight 3 3) where
  /-- The weighted graph data realizing the phase dissipation space. -/
  ofGraph : phaseDissipationGraph K I weight

namespace PhaseDissipationSpace

/-- The energy and collision coordinates. -/
def coordinates (u : PhaseDissipationSpace K I weight) : PhaseDissipationProduct K I weight :=
  u.ofGraph.val

/-- The coordinates determine the graph element. -/
theorem coordinates_injective : Function.Injective (@coordinates I weight K) :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg PhaseDissipationSpace.mk (Subtype.ext h)

/-- The graph coordinates determine the additive operations. -/
def equivGraph : PhaseDissipationSpace K I weight ≃ phaseDissipationGraph K I weight where
  toFun := ofGraph
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive group induced by the graph. -/
instance instAddCommGroup : AddCommGroup (PhaseDissipationSpace K I weight) :=
  equivGraph.addCommGroup

/-- Real scalars act on both sets of coordinates. -/
instance instSMul : SMul ℝ (PhaseDissipationSpace K I weight) :=
  ⟨fun c u => ⟨c • u.ofGraph⟩⟩

/-- The real module structure is inherited from the ambient product. -/
instance instModule : Module ℝ (PhaseDissipationSpace K I weight) :=
  Function.Injective.module ℝ
    { toFun := coordinates
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    coordinates_injective (fun _ _ => rfl)

/-- The inclusion into the ambient product is linear. -/
def coordinatesLinear :
    PhaseDissipationSpace K I weight →ₗ[ℝ] PhaseDissipationProduct K I weight where
  toFun := coordinates
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The norm is the product norm on the graph. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PhaseDissipationSpace K I weight) :=
  NormedAddCommGroup.induced _ _ coordinatesLinear coordinates_injective

/-- The product norm is compatible with real scalars. -/
instance instNormedSpace : NormedSpace ℝ (PhaseDissipationSpace K I weight) where
  toModule := instModule
  norm_smul_le c u := norm_smul_le c u.coordinates

/-- The inner product is the sum of the phase energy and collision inner products. -/
instance instInnerProductSpace : InnerProductSpace ℝ (PhaseDissipationSpace K I weight) where
  inner u v := inner ℝ u.coordinates v.coordinates
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℝ) u.coordinates
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.coordinates v.coordinates
  add_left u v w := inner_add_left (𝕜 := ℝ) u.coordinates v.coordinates w.coordinates
  smul_left u v c := inner_smul_left u.coordinates v.coordinates c

/-- Graph coordinates are a linear isometry into the product. -/
def coordinatesIsometry : PhaseDissipationSpace K I weight →ₗᵢ[ℝ]
    PhaseDissipationProduct K I weight where
  toLinearMap := coordinatesLinear
  norm_map' _ := rfl

/-- The closed graph is complete. -/
instance instCompleteSpace : CompleteSpace (PhaseDissipationSpace K I weight) := by
  have h : Set.range (@coordinates I weight K) = phaseDissipationGraph K I weight := by
    ext p
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ofGraph.property, fun hp => ⟨⟨⟨p, hp⟩⟩, rfl⟩⟩
  apply (completeSpace_iff_isComplete_range coordinatesIsometry.isometry.isUniformInducing).mpr
  change IsComplete (Set.range (@coordinates I weight K))
  rw [h]
  exact (isClosed_phaseDissipationGraph K I weight).isComplete

/-- The canonical continuous inclusion of the dissipation graph into the phase energy space. -/
def toEnergy : PhaseDissipationSpace K I weight →L[ℝ] PhaseSobolevSpace I weight where
  toFun u := u.coordinates.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have h : Continuous (fun p : PhaseDissipationProduct K I weight => p.fst) :=
      WithLp.continuous_fst 2 _ _
    exact h.comp (coordinatesIsometry : PhaseDissipationSpace K I weight →ₗᵢ[ℝ]
      PhaseDissipationProduct K I weight).continuous

/-- Equality of the order-zero energy fields determines the collision coordinates. -/
theorem toEnergy_injective : Function.Injective (@toEnergy I weight K) := by
  intro u v he
  apply coordinates_injective
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact congrArg (fun w : PhaseSobolevSpace I weight => w) he
  · apply PiLp.ext
    intro a
    apply Lp.ext
    have h : phaseCollisionVector ((toEnergy u).components a) =ᵐ[phaseCollisionMeasure K]
        phaseCollisionVector ((toEnergy v).components a) := by rw [he]
    exact (u.ofGraph.property a).trans (h.trans (v.ofGraph.property a).symm)

/-- The phase energy norm is bounded by the intersection norm. -/
theorem norm_toEnergy_le (u : PhaseDissipationSpace K I weight) : ‖u.toEnergy‖ ≤ ‖u‖ :=
  WithLp.norm_fst_le _ u.coordinates

/-- Every element of the intersection has finite slice dissipation. -/
theorem finite_dissipation (u : PhaseDissipationSpace K I weight) :
    phaseDissipation K u.toEnergy ≠ ⊤ := by
  apply (phaseDissipation_ne_top_iff K u.toEnergy).2
  intro a
  exact (Lp.memLp (u.coordinates.snd a)).ae_eq (u.ofGraph.property a)

/-- Every energy-space field of finite dissipation occurs in the intersection. -/
theorem exists_toEnergy_eq (u : PhaseSobolevSpace I weight)
    (h : phaseDissipation K u ≠ ⊤) :
    ∃ w : PhaseDissipationSpace K I weight, w.toEnergy = u := by
  let hm (a : PhaseDerivativeIndex I) := (phaseDissipation_ne_top_iff K u).1 h a
  let z : PiLp 2 (fun _ : PhaseDerivativeIndex I => CollisionL2 K) :=
    WithLp.toLp 2 (fun a => (hm a).toLp _)
  refine ⟨⟨⟨WithLp.toLp 2 (u, z), fun a => MemLp.coeFn_toLp (hm a)⟩⟩, rfl⟩

/-- The intersection consists exactly of the energy-space fields of finite dissipation. -/
theorem range_toEnergy :
    Set.range (@toEnergy I weight K) = {u | phaseDissipation K u ≠ ⊤} := by
  ext u
  exact ⟨fun ⟨v, hv⟩ => hv ▸ v.finite_dissipation, fun h => exists_toEnergy_eq u h⟩

/-- At each derivative index the collision component norm is the slice dissipation. -/
private theorem component_norm_sq (u : PhaseDissipationSpace K I weight)
    (a : PhaseDerivativeIndex I) :
    ‖u.coordinates.snd a‖ ^ 2 = (sliceDissipation K (u.toEnergy.components a)).toReal := by
  have he : ⇑(u.coordinates.snd a) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector (u.toEnergy.components a) := u.ofGraph.property a
  rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
    ← eLpNorm_congr_ae (p := 2) he, ← Lp.enorm_def, ENNReal.toReal_pow, toReal_enorm]

/-- The graph norm squares add the energy and the full slice dissipation. -/
theorem norm_sq (u : PhaseDissipationSpace K I weight) :
    ‖u‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + (phaseDissipation K u.toEnergy).toReal := by
  change ‖u.coordinates‖ ^ 2 = ‖u.toEnergy‖ ^ 2 + _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  congr 1
  unfold phaseDissipation
  rw [ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ => component_norm_sq u a
  · intro a _
    exact ENNReal.lt_top_of_sum_ne_top u.finite_dissipation (Finset.mem_univ a) |>.ne

end PhaseDissipationSpace

end KineticTheory.Boltzmann.AMUXY.JFA
