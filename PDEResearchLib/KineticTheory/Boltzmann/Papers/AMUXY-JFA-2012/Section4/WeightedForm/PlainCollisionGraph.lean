import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionExtension

/-!
# Lifting a single collision component to the order-zero graph

The weighted estimates of Proposition 4.6 and the test-domain extensions of Proposition 4.3 work
with single components `W^{ℓ−|β|} ∂^α_β g` of a dissipation-space element. This file introduces the
order-zero ("plain") collision graph, which holds one phase field together with its collision
increment vector, and maps every component of a dissipation-space element into it by a bounded
linear map.

## Main results

* `exists_plainCollisionGraph`: a measurable test with finite `L²` and collision integrals has a
  plain graph representative.
* `plainCollisionGraph_norm_eq`: the collision norm on the graph is the raw test energy.
* `PhaseDissipationSpace.plainComponent`, `PhaseDissipationSpace.plainComponentCLM`: the component
  maps and their boundedness.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "I" => derivativeOrders 0 0
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => (ContinuousWeight.bracketRpow V ∘
  fun a => (0 : ℝ) * polynomialWeightExponent 0 a)

/-- The only multi-index of the order-zero index set is `0`. -/
theorem eq_zero_of_mem_zeroDerivativeOrders {a : PhaseMultiIndex 3 3} (h : a ∈ (derivativeOrders 0
  0).indices) :
    a = 0 := by
  funext i
  have hs : (∑ i, a i) = 0 := Nat.eq_zero_of_le_zero h.1
  have hi := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hs] at hi
  exact Nat.eq_zero_of_le_zero hi

/-- Every family has the weak derivatives required by the order-zero index set, since that set
contains no derivative. -/
private theorem no_derivatives_zeroOrders (D : PhaseMultiIndex 3 3 → Phase → ℝ) :
    HasPhaseWeakDerivatives I D := by
  intro a i ha
  have he := congrFun (eq_zero_of_mem_zeroDerivativeOrders ha) i
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at he
  omega

/-- A measurable test with finite ordinary and collision integrals has
an order-zero graph representative. -/
theorem exists_plainCollisionGraph {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (hD : sliceDissipation K f ≠ ⊤) :
    ∃ w : PlainCollisionGraph K, w.toEnergy.representative =ᵐ[volume] f ∧
      ∀ a : Ix I, (w.toEnergy.components a : Phase → ℝ) =ᵐ[volume] f := by
  obtain ⟨w, hw, h⟩ := exists_dissipation_representative (K := K) (wt := W)
    (no_derivatives_zeroOrders (fun _ => f)) (fun _ _ => hf) (fun a _ => by
      have he : (fun z : Phase => W a z.2 * f z) = f := by
        funext z
        change bracket z.2 ^ ((0 : ℝ) * polynomialWeightExponent 0 a) * f z = f z
        simp only [zero_mul, Real.rpow_zero, one_mul]
      rw [he]
      exact (phaseComponentNorm_ne_top hf).2 ⟨h₂, hD⟩)
  refine ⟨w, hw, fun a => ?_⟩
  have he : (fun z : Phase => W a.val z.2 * f z) = f := by
    funext z
    change bracket z.2 ^ ((0 : ℝ) * polynomialWeightExponent 0 a.val) * f z = f z
    simp only [zero_mul, Real.rpow_zero, one_mul]
  exact (h a).trans (Filter.EventuallyEq.of_eq he)

/-- The single coordinate of the ordinary graph is its unweighted
representative. -/
theorem plainCollisionGraph_component_eq {K : CollisionKernel 3}
    (w : PlainCollisionGraph K) (a : Ix I) :
    (w.toEnergy.components a : Phase → ℝ) = w.toEnergy.representative := by
  funext z
  have ha := eq_zero_of_mem_zeroDerivativeOrders a.property
  rw [← phaseWeight_mul_componentRepresentative W _ a z, ha]
  change bracket z.2 ^ ((0 : ℝ) * polynomialWeightExponent 0 0) * _ = _
  simp only [zero_mul, Real.rpow_zero, one_mul, PhaseSobolevSpace.representative]

/-- The order-zero coordinate of the ordinary velocity graph. -/
def plainZeroIndex : Ix I := ⟨0, (derivativeOrders 0 0).zero_mem⟩

/-- The representative of a plain graph element is measurable. -/
theorem measurable_plainRepresentative {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    Measurable u.toEnergy.representative := by
  rw [← plainCollisionGraph_component_eq u plainZeroIndex]
  exact (Lp.stronglyMeasurable _).measurable

/-- The integrated collision energy of a plain graph element is the squared norm of its single
collision coordinate. -/
theorem sliceDissipation_plainRepresentative {K : CollisionKernel 3} (u : PlainCollisionGraph K) :
    sliceDissipation K u.toEnergy.representative = ‖u.coordinates.snd plainZeroIndex‖ₑ ^ 2 := by
  rw [sliceDissipation_eq_eLpNorm_sq K (measurable_plainRepresentative u), Lp.enorm_def]
  have h : ⇑(u.coordinates.snd plainZeroIndex) =ᵐ[phaseCollisionMeasure K]
      phaseCollisionVector (u.toEnergy.components plainZeroIndex) := u.ofGraph.property plainZeroIndex
  rw [eLpNorm_congr_ae h, plainCollisionGraph_component_eq]

/-- The collision norm on the graph agrees with the raw test energy. -/
theorem plainCollisionGraph_norm_eq {K : CollisionKernel 3} (w : PlainCollisionGraph K)
    {f : Phase → ℝ} (hf : Measurable f) (he : w.toEnergy.representative =ᵐ[volume] f) :
    ‖w.coordinates.snd‖ₑ = sliceDissipation K f ^ (1 / 2 : ℝ) := by
  let a : Ix I := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  have ha (b : Ix I) : b = a := Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders b.property)
  have hW : phaseDissipation K w.toEnergy = sliceDissipation K (w.toEnergy.components a) := by
    unfold phaseDissipation
    exact Finset.sum_eq_single a (fun b _ hab => False.elim (hab (ha b))) (by simp)
  rw [← phaseDissipation_root_eq_coordinates, hW,
    sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
    sliceDissipation_eq_eLpNorm_sq K hf]
  exact congrArg (fun r : ℝ≥0∞ => (r ^ (2 : ℕ)) ^ (1 / 2 : ℝ))
    (eLpNorm_congr_ae (phaseCollisionVector_congr_ae K
      ((Filter.EventuallyEq.of_eq (plainCollisionGraph_component_eq w a)).trans he)))

/-- For each available coordinate, view the stored weighted derivative
and its collision vector as an element of the unweighted test graph. -/
def PhaseDissipationSpace.plainComponent {K : CollisionKernel 3}
    {J : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3} (a : Ix J)
    (u : PhaseDissipationSpace K J w) : PlainCollisionGraph K := by
  let c : PhaseComponents I := WithLp.toLp 2 (fun _ => u.toEnergy.components a)
  let F : PhaseSobolevSpace I W := ⟨⟨c,
    (mem_phaseSobolevGraph_iff W c).2 (no_derivatives_zeroOrders _)⟩⟩
  let d := WithLp.toLp 2 (fun (_ : Ix I) => u.coordinates.snd a)
  exact ⟨⟨WithLp.toLp 2 (F, d), fun _ => u.ofGraph.property a⟩⟩

/-- An individual component is bounded by the whole graph norm. -/
def PhaseDissipationSpace.plainComponentCLM {K : CollisionKernel 3}
    {J : PhaseDerivativeSet 3 3} {w : PhaseWeight 3 3} (a : Ix J) :
    PhaseDissipationSpace K J w →L[ℝ] PlainCollisionGraph K := by
  let L : PhaseDissipationSpace K J w →ₗ[ℝ] PlainCollisionGraph K :=
    { toFun := PhaseDissipationSpace.plainComponent a
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine L.mkContinuous 1 fun u => ?_
  rw [one_mul]
  have hE (r : Ix I) : ‖(L u).toEnergy.components r‖ = ‖u.toEnergy.components a‖ := rfl
  have hD (r : Ix I) : ‖(L u).coordinates.snd r‖ = ‖u.coordinates.snd a‖ := rfl
  let r : Ix I := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  have hr (i : Ix I) : i = r := Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders i.property)
  have hsum (A : Ix I → ℝ) : ∑ i, A i = A r :=
    Finset.sum_eq_single r (fun i _ hir => False.elim (hir (hr i))) (by simp)
  have hsq : ‖L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    change ‖(L u).coordinates‖ ^ 2 ≤ ‖u.coordinates‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(L u).toEnergy‖ ^ 2 + ‖(L u).coordinates.snd‖ ^ 2 ≤
      ‖u.toEnergy‖ ^ 2 + ‖u.coordinates.snd‖ ^ 2
    rw [PhaseSobolevSpace.norm_sq, PiLp.norm_sq_eq_of_L2, hsum, hsum, hE r, hD r]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u.toEnergy.components a) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le u.coordinates.snd a) 2)
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) hsq

end KineticTheory.Boltzmann.AMUXY.JFA
