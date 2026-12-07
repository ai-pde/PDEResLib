import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Inclusions
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot

/-! # The real energy pivot for the forward problem -/

open PDEResLib Set
open scoped NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal

/-- The real weighted jet space `WeightedJet.realSubmodule s m k`. -/
local notation "H[" s "," m "," k "]" => WeightedJet.realSubmodule s m k

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `[s, m₀, k]`. -/
local instance (priority := 4000) forwardEnergyPhaseRealNormedSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ H[s, m₀, k] :=
  (WeightedJet.realSubmoduleInnerProductSpace s m₀ k).toNormedSpace

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `weightedEnergyRange s m₀ k`. -/
local instance (priority := 4000) forwardEnergyRangeRealNormedSpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (weightedEnergyRange s m₀ k) :=
  (weightedEnergyRange_real_inner s m₀ k).toNormedSpace

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real forward energy embedding with codomain restricted to the weighted energy range. -/
private def forwardRealEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    H[s, m₀, k] →L[ℝ] weightedEnergyRange s m₀ k :=
  let A := weightedEnergyToRange s m₀ k
  { toFun := fun f => A f.val
    map_add' := fun f g => A.map_add f.val g.val
    map_smul' := fun r f => A.map_smul (r : ℂ) f.val
    cont := A.continuous.comp continuous_subtype_val }

set_option maxHeartbeats 725000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Real subspace of the energy pivot (6.3), with the energy as its squared norm. -/
def forwardEnergySubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Submodule ℝ (weightedEnergyRange s m₀ k) :=
  let A : H[s, m₀, k] →ₗ[ℝ] weightedEnergyRange s m₀ k :=
    (forwardRealEnergyEmbedding s m₀ k).toLinearMap
  LinearMap.range A

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- There exists `C : ℝ≥0` such that `forwardRealEnergyEmbedding s m₀ k` is antilipschitz with
constant `C`. -/
private theorem antilipschitz_forwardRealEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C : ℝ≥0, AntilipschitzWith C (forwardRealEnergyEmbedding s m₀ k) := by
  obtain ⟨C, hC⟩ := exists_antilipschitz_weightedEnergyEmbedding s m₀ k
  refine ⟨C, fun x y => ?_⟩
  exact hC x.val y.val

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- `forwardEnergySubmodule s m₀ k` is complete. -/
instance (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : CompleteSpace (forwardEnergySubmodule s m₀ k) := by
  obtain ⟨C, hC⟩ := antilipschitz_forwardRealEnergyEmbedding s m₀ k
  have hclosed : IsClosed (Set.range (forwardRealEnergyEmbedding s m₀ k)) :=
    hC.isClosed_range (forwardRealEnergyEmbedding s m₀ k).uniformContinuous
  exact hclosed.completeSpace_coe

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `forwardEnergySubmodule s m₀ k`. -/
instance (priority := 4000) forwardEnergySubmoduleNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (forwardEnergySubmodule s m₀ k) :=
  (forwardEnergySubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The seminormed additive group structure on `forwardEnergySubmodule s m₀ k`. -/
instance (priority := 4000) forwardEnergySubmoduleSeminorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    SeminormedAddCommGroup (forwardEnergySubmodule s m₀ k) :=
  (forwardEnergySubmodule s m₀ k).seminormedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `forwardEnergySubmodule s m₀ k`. -/
instance (priority := 4000) forwardEnergySubmoduleInner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (forwardEnergySubmodule s m₀ k) :=
  Submodule.innerProductSpace (forwardEnergySubmodule s m₀ k)

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `forwardEnergySubmodule s m₀ k`. -/
instance (priority := 4000) forwardEnergySubmoduleScalar (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (forwardEnergySubmodule s m₀ k) :=
  (forwardEnergySubmoduleInner s m₀ k).toNormedSpace

/-- The continuous linear equivalence induced by a bijective continuous linear map. -/
private def forwardEquivOfBijective {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (hi : Function.Injective L) (hs : Function.Surjective L) : X ≃L[ℝ] Y :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)

set_option maxHeartbeats 1960000 in
set_option synthInstance.maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real energy coordinates are equivalent to the full phase norm.
Their norm gives (6.3) exactly. -/
def realForwardEnergyEquiv (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    H[s, m₀, k] ≃L[ℝ] forwardEnergySubmodule s m₀ k := by
  let X := H[s, m₀, k]
  let Y := forwardEnergySubmodule s m₀ k
  let A := forwardRealEnergyEmbedding s m₀ k
  let B : X →L[ℝ] Y := A.codRestrict (forwardEnergySubmodule s m₀ k) fun u => ⟨u, rfl⟩
  have hinj : Function.Injective B := by
    obtain ⟨C, hC⟩ := antilipschitz_forwardRealEnergyEmbedding s m₀ k
    exact fun u v h => hC.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective B := by
    rintro ⟨v, u, rfl⟩
    exact ⟨u, rfl⟩
  letI : CompleteSpace X := WeightedJet.realSubmoduleCompleteSpace s m₀ k
  exact forwardEquivOfBijective B hinj hsurj

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The squared norm of `realForwardEnergyEquiv s m₀ k u` equals `u.val.energy`. -/
theorem norm_sq_realForwardEnergyEquiv {s k : ℝ} {m₀ : ℝ≥0} (u : H[s, m₀, k]) :
    ‖realForwardEnergyEquiv s m₀ k u‖ ^ 2 = u.val.energy := by
  simp only [realForwardEnergyEquiv, forwardEquivOfBijective]
  exact norm_sq_weightedEnergyToRange u.val

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `⟪realForwardEnergyEquiv s m₀ k u, realForwardEnergyEquiv s m₀ k v⟫_ℝ` equals
`(⟪u.val.component none, v.val.component none⟫_ℂ + ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
⟪u.val.component (some (.inr a)), v.val.component (some (.inr a))⟫_ℂ).re`. -/
theorem inner_realForwardEnergyEquiv {s k : ℝ} {m₀ : ℝ≥0} (u v : H[s, m₀, k]) :
    ⟪realForwardEnergyEquiv s m₀ k u, realForwardEnergyEquiv s m₀ k v⟫_ℝ =
      (⟪u.val.component none, v.val.component none⟫_ℂ +
        ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪u.val.component (some (.inr a)), v.val.component (some (.inr a))⟫_ℂ).re := by
  simp only [realForwardEnergyEquiv, forwardEquivOfBijective]
  exact inner_weightedEnergyToRange u.val v.val

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Map the forward dissipation space (1.9) into the real energy pivot. -/
def forwardDissipationToEnergy {s γ : ℝ} (m₀ : ℝ≥0) (k : ℝ)
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) : H[s, m₀, k + γ / 2] →L[ℝ] forwardEnergySubmodule 0 m₀ k :=
  (realForwardEnergyEquiv 0 m₀ k).toContinuousLinearMap.comp
    (forwardRealInclusion hs (le_add_of_nonneg_right (by positivity)))

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward trial-space inclusion into the energy space is injective with dense range. -/
theorem forwardTrial_energy_inclusion {s γ : ℝ} (m₀ : ℝ≥0) (k : ℝ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    let I := (forwardDissipationToEnergy m₀ k hs hγ).comp
      (forwardTrialToDissipation m₀ k hs₁ hγ₁)
    Function.Injective I ∧ DenseRange I := by
  intro I
  let h₁ : k ≤ k + γ / 2 := le_add_of_nonneg_right (by positivity)
  let h₂ : k + γ / 2 ≤ k + 3 * m₀ := add_le_add (le_refl k) hγ₁
  let E := realForwardEnergyEquiv 0 m₀ k
  let A := forwardRealInclusion (m₀ := m₀) hs h₁
  let B := forwardRealInclusion (m₀ := m₀) hs₁ h₂
  let C := forwardTrialToViscous m₀ k
  have hA : DenseRange A := denseRange_forwardRealInclusion hs h₁
  have hB : DenseRange B := denseRange_forwardRealInclusion hs₁ h₂
  have hC : DenseRange C := denseRange_forwardTrialToViscous m₀ k
  have hI : Function.Injective (fun v => E (A (B (C v)))) := E.injective.comp
    ((forwardRealInclusion_injective hs h₁).comp
      ((forwardRealInclusion_injective hs₁ h₂).comp (forwardTrialToViscous_injective m₀ k)))
  have hD : DenseRange (fun v => E (A (B (C v)))) :=
    E.surjective.denseRange.comp (hA.comp (hB.comp hC B.continuous) A.continuous) E.continuous
  exact ⟨hI, hD⟩

end KineticTheory.Boltzmann.AMSY
