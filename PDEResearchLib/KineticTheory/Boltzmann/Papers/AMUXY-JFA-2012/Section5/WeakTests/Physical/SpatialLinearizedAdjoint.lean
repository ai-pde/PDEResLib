import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.CoreAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialTransportLift

/-!
# Adjoints of the spatial linearized collision terms

The linear terms `(∂^α_x L₁ g, ∂^α_x ψ)` and `(∂^α_x L₂ g, ∂^α_x ψ)` of the spatial energy equation
are transformed like the nonlinear one: since `L₁` and `L₂` act only in velocity, all spatial
derivatives fall on `g`, and spatial integration by parts moves them to the test. On the compact
smooth core this gives `(L g, A* ψ)`, and the physical linearized pairing of the weak formulation is
the sum of the two fixed-Maxwellian pairings.

## Main results

* `IsPowerLawNonCutoff.spatialLinearizedPairing_eq_coreAdjoint`: the differentiated linearized
  pairings against the adjoint.
* `IsPowerLawNonCutoff.physicalFixedPairing_eq_core`,
  `IsPowerLawNonCutoff.physicalLinearizedPairing_eq_core`: agreement with the smooth forms on the
  core.
-/

open MeasureTheory PDEResLib
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex

/-- For a purely spatial derivative word, the linearized Leibniz expansion has a single term, with
all derivatives on the field. -/
private theorem AMUXY.JFA.fixedTerms_eq_single_spatial (l : List (Fin 3 ⊕ Fin 3))
    (h : ∀ j ∈ l, ∃ i : Fin 3, j = Sum.inl i) (t : FixedCollisionInput.Term) :
    FixedCollisionInput.terms l t = [{t with field := t.field + phaseWordIndex l}] := by
  induction l generalizing t with
  | nil =>
    cases t
    simp [FixedCollisionInput.terms, phaseWordIndex]
  | cons j l ih =>
    obtain ⟨i, rfl⟩ := h j List.mem_cons_self
    rw [FixedCollisionInput.terms, ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp [phaseWordIndex, add_assoc]

/-- Spatial integration by parts in the fixed-input pairing:
`(L_i ∂^α_x f, h) = (−1)^{|α|} (L_i f, ∂^α_x h)` for a purely spatial multi-index. -/
private theorem AMUXY.JFA.pairing_spatialMultiDerivative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) {a : A}
    (ha : velocityOrder a = 0) (f h : S) :
    side.pairing K [] [] (smoothPhaseDerivatives f a) h =
      (-1 : ℝ) ^ (∑ i, a i) * side.pairing K [] [] f (smoothPhaseDerivatives h a) := by
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a
  have h := side.leibnizPairing_eq_tested hK l ⟨0, [], []⟩ f.property.1 h.property.1
    f.property.2 h.property.2
  have hL := fixedTerms_eq_single_spatial l (spatialWord_of_velocityOrder_zero l (hl.symm ▸ ha))
    ⟨0, [], []⟩
  have hlen : (∑ i, a i) = l.length := hl ▸ phaseOrder_wordIndex l
  simpa only [FixedCollisionInput.leibnizPairing, hL, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, zero_add, hl, hlen, smoothPhaseDerivatives_zero] using h

/-- Spatial differentiated linearized pairings agree with testing against
the spatial differential adjoint on compact smooth phase fields. -/
theorem NonCutoff.IsPowerLawNonCutoff.spatialLinearizedPairing_eq_coreAdjoint
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (N : ℕ) (f h : S) :
    (∑ a : Ix (derivativeOrders N 0), -side.pairing K [] []
      (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val)) =
      -side.pairing K [] [] f
        (phaseEnergyTestAdjointCore (derivativeOrders N 0) (fun _ => 0) h) := by
  rw [← side.sum_energyComponentCore_eq hK]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₀ := pairing_spatialMultiDerivative hK side (Nat.eq_zero_of_le_zero a.property.2)
    f (smoothCollisionCoreDerivative a.val h)
  have hW : phaseBracketMul 0 (smoothPhaseDerivatives h a.val) =
      smoothPhaseDerivatives h a.val := by
    funext z
    simp [phaseBracketMul]
  rw [FixedCollisionInput.energyComponentCore_apply, mul_zero, hW]
  exact congrArg Neg.neg h₀

/-- On the compact core the weak physical pairing with one Maxwellian
input has the same value as the smooth fixed-input form. -/
theorem NonCutoff.IsPowerLawNonCutoff.physicalFixedPairing_eq_core
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (f h : S) :
    let q (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
    (match side with
      | .first => physicalPhaseCollision K q f h
      | .second => physicalPhaseCollision K f q h) = side.pairing K [] [] f h := by
  intro q
  have hq : (maxwellianDerivative [] : Vel 3 → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) := by
    funext v
    simp [maxwellianDerivative, Real.sqrt_eq_rpow]
  cases side
  · change physicalPhaseCollision K q f h = FixedCollisionInput.first.pairing K [] [] f h
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      let F := smoothVelocitySlice f f.property.1 f.property.2 x
      let G := smoothVelocitySlice h h.property.1 h.property.2 x
      change collisionForm K (fun v => Real.sqrt (stdMaxwellian 3 v)) F G =
        backgroundCollisionPairing K (maxwellianDerivative []) (maxwellianDerivative []) F G
      rw [← hq, hK.backgroundCollisionPairing_nil_eq_collisionForm]
  · change physicalPhaseCollision K f q h = FixedCollisionInput.second.pairing K [] [] f h
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      let F := smoothVelocitySlice f f.property.1 f.property.2 x
      let G := smoothVelocitySlice h h.property.1 h.property.2 x
      change collisionForm K F (fun v => Real.sqrt (stdMaxwellian 3 v)) G =
        backgroundCollisionPairing K (maxwellianDerivative []) F (maxwellianDerivative []) G
      rw [← hq, hK.backgroundCollisionPairing_nil_eq_collisionForm]

/-- On the compact smooth core the physical linearized pairing is the
sum of the two fixed Maxwellian pairings. -/
theorem NonCutoff.IsPowerLawNonCutoff.physicalLinearizedPairing_eq_core
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f h : S) :
    physicalLinearizedPairing K f h =
      -(FixedCollisionInput.first.pairing K [] [] f h +
        FixedCollisionInput.second.pairing K [] [] f h) := by
  exact congrArg Neg.neg (congrArg₂ (· + ·)
    (hK.physicalFixedPairing_eq_core .first f h) (hK.physicalFixedPairing_eq_core .second f h))

end KineticTheory.Boltzmann
