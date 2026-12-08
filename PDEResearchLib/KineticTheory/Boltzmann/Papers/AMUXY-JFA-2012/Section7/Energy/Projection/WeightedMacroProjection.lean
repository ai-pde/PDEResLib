import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Interface.WeightedMacroMicro
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.ComponentForm

/-! # The macroscopic projection on the weighted energy pivot

This file constructs the projection `P` onto the null space `𝒩` (p. 920), acting at each position,
as a bounded operator on the mixed weighted energy `H(derivativeOrders N M, ⟨v⟩^p)`. The projection
`P g` only depends on the five moments of `g`. These moments, with all spatial derivatives of order
`≤ N`, are controlled by the unweighted spatial restriction of `g`, which exists since `p ≥ 0` on
pure spatial indices. Velocity derivatives and weights then fall on the fixed Gaussian profiles.

## Main definitions and results

* `weightedMacroEnergy`: `P` on the weighted pivot.
* `weightedMacroEnergy_restriction`, `weightedMacroEnergy_representative`: after restriction to
  unweighted order-zero fields it is the physical projection `phaseMacroProjection`.
* `weightedMacroEnergy_toEnergy`: it agrees with the projection `weightedMacroPart` on the collision
  graph from Section 6 (`Section6/Interface/WeightedMacroMicro.lean`).

## Implementation notes

The weighted projection is characterized through the unweighted spatial restriction, which is
injective on the order-zero coordinate. This avoids redoing the projection estimates of Section 6 in
the weighted graph.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)
local notation "Hₛ" => fun N => H N 0 (fun _ => 0)

/-! ### The order-zero spatial coordinate -/

/-- The order-zero `L²` coordinate of the unweighted spatial energy. -/
private def spatialL2Restriction (N : ℕ) : Hₛ N →L[ℝ] PhaseL2 3 3 :=
  phaseComponentCLM ⟨0, (derivativeOrders N 0).zero_mem⟩

/-- The `L²` coordinate is the physical representative. -/
private theorem spatialL2Restriction_representative {N : ℕ} (u : Hₛ N) :
    ((spatialL2Restriction N u : PhaseL2 3 3) : Phase → ℝ) = u.representative := by
  funext z
  let a : PhaseDerivativeIndex (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
  change u.components a z = phaseComponentRepresentative _ _ a.val z
  rw [phaseComponentRepresentative_apply]
  change _ = (bracket z.2 ^ (0 : ℝ))⁻¹ * u.components a z
  rw [Real.rpow_zero, inv_one, one_mul]

/-- The `L²` coordinate determines an element of the unweighted spatial energy. -/
private theorem spatialL2Restriction_injective (N : ℕ) : Function.Injective (spatialL2Restriction
  N) := by
  intro u v h
  apply PhaseSobolevSpace.ext_ae
  rw [← spatialL2Restriction_representative u, ← spatialL2Restriction_representative v, h]

/-- Every `u` has a weighted element whose spatial restriction is the physical projection of the
spatial restriction of `u`. -/
private theorem exists_weightedMacroEnergy_aux
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : H N M p) :
    ∃ v : H N M p, spatialL2Restriction N (spatialEnergyRestriction hp v) =
      phaseMacroProjectionCLM (volume : Measure V) 3
        (spatialL2Restriction N (spatialEnergyRestriction hp u)) := by
  let R := spatialEnergyRestriction hp (M := M)
  obtain ⟨v, hv, _⟩ := hK.exists_weightedMacroProfile (M := M) p (R u)
  refine ⟨v.toEnergy, Lp.ext ?_⟩
  rw [spatialL2Restriction_representative]
  have h₁ := energyRestriction_representative (spatialDerivativeOrders_subset N M) hp v.toEnergy
  have h₂ := phaseMacroProjectionCLM_apply_ae (volume : Measure V) (spatialL2Restriction N (R u))
  rw [spatialL2Restriction_representative] at h₂
  exact h₁.trans (hv.trans h₂.symm)

/-! ### The projection and its identification -/

/-- The Gaussian projection `P` is bounded on the mixed weighted pivot. Its graph is closed because
it agrees with the ordinary velocity projection after restriction to unweighted order-zero fields.
The map is constructed by the closed graph theorem. Its value at `u` is the unique element whose
spatial restriction is the projection of the spatial restriction of `u`
(`exists_weightedMacroEnergy_aux`, `spatialL2Restriction_injective`). -/
def weightedMacroEnergy {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    H N M p →L[ℝ] H N M p := by
  let R := (spatialL2Restriction N).comp (spatialEnergyRestriction hp (M := M))
  let P := (phaseMacroProjectionCLM (volume : Measure V) 3).comp R
  have hi : Function.Injective R := (spatialL2Restriction_injective N).comp
    (energyRestriction_injective (spatialDerivativeOrders_subset N M) hp)
  let g (u : H N M p) := (exists_weightedMacroEnergy_aux hK hp u).choose
  have hg (u : H N M p) : R (g u) = P u :=
    (exists_weightedMacroEnergy_aux hK hp u).choose_spec
  let F : H N M p →ₗ[ℝ] H N M p :=
    { toFun := g
      map_add' := fun u v => hi (by rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun c u => hi (by rw [RingHom.id_apply, map_smul, hg, hg, map_smul]) }
  refine ⟨F, F.continuous_of_isClosed_graph ?_⟩
  have he : (F.graph : Set (H N M p × H N M p)) = {z | R z.2 = P z.1} := by
    ext z
    change z ∈ F.graph ↔ _
    rw [LinearMap.mem_graph_iff]
    change z.2 = g z.1 ↔ R z.2 = P z.1
    rw [← hg]
    exact hi.eq_iff.symm
  rw [he]
  exact isClosed_eq (R.continuous.comp continuous_snd) (P.continuous.comp continuous_fst)

/-- The spatial `L²` restriction of `P u` is the physical projection of the spatial `L²` restriction
of `u`. -/
theorem weightedMacroEnergy_restriction {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : H N M p) :
    spatialL2Restriction N (spatialEnergyRestriction hp (weightedMacroEnergy hK hp u)) =
      phaseMacroProjectionCLM (volume : Measure V) 3
        (spatialL2Restriction N (spatialEnergyRestriction hp u)) :=
  (exists_weightedMacroEnergy_aux hK hp u).choose_spec

/-- The weighted energy projection represents the physical Maxwellian projection of the unweighted
spatial restriction. -/
theorem weightedMacroEnergy_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : H N M p) :
    (weightedMacroEnergy hK hp u).representative =ᵐ[volume]
      phaseMacroProjection (spatialEnergyRestriction hp u).representative := by
  have h₁ := energyRestriction_representative (spatialDerivativeOrders_subset N M) hp
    (weightedMacroEnergy hK hp u)
  have h₂ := phaseMacroProjectionCLM_apply_ae (volume : Measure V)
    (spatialL2Restriction N (spatialEnergyRestriction hp u))
  rw [← weightedMacroEnergy_restriction hK hp u, spatialL2Restriction_representative,
    spatialL2Restriction_representative] at h₂
  exact h₁.symm.trans h₂

/-- The energy projection restricts to the previously constructed projection on the collision
dissipation graph. -/
theorem weightedMacroEnergy_toEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (u : W K N M p) :
    weightedMacroEnergy hK hp u.toEnergy = (weightedMacroPart hK hp u).toEnergy := by
  apply energyRestriction_injective (spatialDerivativeOrders_subset N M) hp
  apply spatialL2Restriction_injective N
  change spatialL2Restriction N (spatialEnergyRestriction hp (weightedMacroEnergy hK hp
    u.toEnergy)) =
    spatialL2Restriction N (spatialEnergyRestriction hp (weightedMacroPart hK hp u).toEnergy)
  rw [weightedMacroEnergy_restriction, ← spatialDissipationRestriction_toEnergy hK hp u,
    ← spatialDissipationRestriction_toEnergy hK hp (weightedMacroPart hK hp u),
    spatialDissipationRestriction_weightedMacroPart]
  let v := spatialDissipationRestriction hK hp u
  have h₁ := phaseMacroProjectionCLM_apply_ae (volume : Measure V) (spatialL2Restriction N
    v.toEnergy)
  rw [spatialL2Restriction_representative] at h₁
  change _ = spatialL2Restriction N (spatialMacroPart hK v).toEnergy
  apply Lp.ext
  rw [spatialL2Restriction_representative]
  exact h₁.trans (hK.exists_spatialMacroProjection_graph v).choose_spec.1.symm

end KineticTheory.Boltzmann.AMUXY.JFA
