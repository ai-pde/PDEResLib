import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.WeightedMacroProjection

/-! # The macroscopic projection from the weighted pivot to the collision graph

`P u` has finite collision norm even if `u` only lies in the energy, because its velocity profiles
are fixed Gaussians. So `P` lifts to a bounded map from the weighted energy into the weighted
collision graph. This gives the macroscopic norms used for the mixed terms `K₁₁₂`, `K₁₂₁` of (6.13).
On p. 1002 the paper uses "the fact that any `ψ ∈ 𝒩` is in `𝒮(ℝ³_v)`".

## Main definitions and results

* `weightedMacroGraphLift`: the lift `H → B̃`.
* `exists_weightedMacroPart_norm_le`: `‖P u‖_{H̃} + ‖P u‖_{B̃} ≤ C ‖u‖_{H̃}`.

## Implementation notes

The lift is defined pointwise through `exists_weightedMacroGraphLift`. It is linear because
`toEnergy` is injective, and continuous by the closed graph theorem: its graph is
`{(u, w) | w.toEnergy = P u}`, which is closed.
-/

open Filter MeasureTheory PDEResLib Set

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)

/-- For each `u` in the energy there is an element of the collision graph whose energy part is
`P u`. -/
private theorem exists_weightedMacroGraphLift
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : H N M p) :
    ∃ v : W K N M p, v.toEnergy = weightedMacroEnergy hK hp u := by
  obtain ⟨v, hv, _⟩ := hK.exists_weightedMacroProfile p (spatialEnergyRestriction hp u)
  exact ⟨v, PhaseSobolevSpace.ext_ae (hv.trans (weightedMacroEnergy_representative hK hp u).symm)⟩

/-- The Gaussian projection is bounded into the weighted collision graph already on the pivot. The
physical field of the lift is the energy projection. -/
def weightedMacroGraphLift {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    H N M p →L[ℝ] W K N M p := by
  let f (u : H N M p) := (exists_weightedMacroGraphLift hK hp u).choose
  let T := weightedMacroEnergy hK hp (M := M)
  have hf (u : H N M p) : (f u).toEnergy = T u :=
    (exists_weightedMacroGraphLift hK hp u).choose_spec
  let F : H N M p →ₗ[ℝ] W K N M p :=
    { toFun := f
      map_add' := fun u v => PhaseDissipationSpace.toEnergy_injective (by
        rw [hf, map_add, map_add, hf, hf])
      map_smul' := fun c u => PhaseDissipationSpace.toEnergy_injective (by
        rw [RingHom.id_apply, hf, map_smul, map_smul, hf]) }
  refine ⟨F, F.continuous_of_isClosed_graph ?_⟩
  have h : (F.graph : Set (H N M p × W K N M p)) =
      {z | z.2.toEnergy = T z.1} := by
    ext z
    change z ∈ F.graph ↔ z.2.toEnergy = T z.1
    rw [LinearMap.mem_graph_iff]
    change z.2 = f z.1 ↔ _
    rw [← hf]
    exact PhaseDissipationSpace.toEnergy_injective.eq_iff.symm
  rw [h]
  exact isClosed_eq (PhaseDissipationSpace.toEnergy.continuous.comp continuous_snd)
    (T.continuous.comp continuous_fst)

/-- The energy part of the lift is `weightedMacroEnergy u`. -/
theorem weightedMacroGraphLift_toEnergy {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : H N M p) :
    (weightedMacroGraphLift hK hp u).toEnergy = weightedMacroEnergy hK hp u :=
  (exists_weightedMacroGraphLift hK hp u).choose_spec

/-- On the collision graph, the lift of the energy part is `weightedMacroPart`. -/
theorem weightedMacroGraphLift_eq_weightedMacroPart {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : W K N M p) :
    weightedMacroGraphLift hK hp u.toEnergy = weightedMacroPart hK hp u :=
  PhaseDissipationSpace.toEnergy_injective
    ((weightedMacroGraphLift_toEnergy hK hp u.toEnergy).trans
      (weightedMacroEnergy_toEnergy hK hp u))

/-- Both macroscopic norms needed in the mixed terms of (6.13), energy and collision, are controlled
by the energy of the original weighted field. -/
theorem exists_weightedMacroPart_norm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W K N M p),
      ‖(weightedMacroPart hK hp u).toEnergy‖ + phaseCollisionNorm (weightedMacroPart hK hp u) ≤
        C * ‖u.toEnergy‖ := by
  let L := weightedMacroGraphLift hK hp (M := M)
  refine ⟨2 * ‖L‖, by positivity, fun u => ?_⟩
  rw [← weightedMacroGraphLift_eq_weightedMacroPart hK hp u]
  change ‖(L u.toEnergy).toEnergy‖ + phaseCollisionNorm (L u.toEnergy) ≤ _
  have hD : phaseCollisionNorm (L u.toEnergy) ≤ ‖L u.toEnergy‖ :=
    WithLp.norm_snd_le _ (L u.toEnergy).coordinates
  exact (add_le_add ((L u.toEnergy).norm_toEnergy_le.trans (L.le_opNorm u.toEnergy))
    (hD.trans (L.le_opNorm u.toEnergy))).trans_eq (by ring)

end KineticTheory.Boltzmann.AMUXY.JFA
