import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.ComponentForms
/-! # The spatial and selected weighted energy identities -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "J" => plainFieldL2
/-- The inclusion of the unweighted spatial index into the full derivative family. -/
def spatialInclusion {n : ℕ} (a : Ix (I n 0)) : Ix (I n n) :=
  ⟨a.val, spatialDerivativeOrders_subset n n a.property⟩
/-- For a pure spatial derivative, removing the weight and restricting the index set
commute at the level of the energy component. -/
theorem spatialRestriction_component {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (v : FixedEnergy n ℓ) (a : Ix (I n 0)) :
    ((energyRestriction (fun _ ha => ha) (fun _ _ => hℓ) v : FixedEnergy n 0).components
      (spatialInclusion a)) = (spatialEnergyRestriction (fun _ _ => hℓ) v).components a := by
  apply Lp.ext
  exact (energyRestriction_component (fun _ ha => ha) (fun _ _ => hℓ) v (spatialInclusion a)).trans
    (energyRestriction_component (spatialDerivativeOrders_subset n n) (fun _ _ => hℓ) v a).symm
/-- The two restrictions give the same unweighted collision graph component at
a pure spatial index. -/
theorem spatialRestriction_plainComponent {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (u : W K n ℓ) (a : Ix (I n 0)) :
    (restrictFixedDissipation hK hℓ u).plainComponent (spatialInclusion a) =
      (spatialDissipationRestriction hK (fun _ _ => hℓ) u).plainComponent a := by
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  simp_rw [← plainCollisionGraph_component_eq _ plainZeroIndex]
  change ((restrictFixedDissipation hK hℓ u).toEnergy.components (spatialInclusion a) :
      Phase → ℝ) =ᵐ[volume] ((spatialDissipationRestriction hK
        (fun _ _ => hℓ) u).toEnergy.components a : Phase → ℝ)
  rw [spatialDissipationRestriction_toEnergy, restrictFixedDissipation,
    dissipationRestriction_toEnergy hK (fun _ ha => ha) (fun _ _ => hℓ)]
  exact EventuallyEq.of_eq (congrArg (fun f : PhaseL2 3 3 => (f : Phase → ℝ))
    (spatialRestriction_component hℓ u.toEnergy a))
/-- Spatial derivatives commute with transport because the transport coefficient
depends only on velocity. -/
theorem fixedTransportCommutator_of_velocityOrder_zero {K : CollisionKernel 3}
    {n : ℕ} {r : ℝ} (a : Ix (I n n)) (ha : velocityOrder a.val = 0) :
    fixedTransportCommutator (K := K) (r := r) a = 0 := by
  have he (j : Fin 3) : a.val (.inr j) = 0 := by
    have h := Finset.single_le_sum (f := fun i : Fin 3 => a.val (.inr i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact Nat.eq_zero_of_le_zero (h.trans_eq ha)
  simp [fixedTransportCommutator, he]
/-- From the physical equation one obtains all the moments and energy identities needed at a
strictly smaller horizon. The conclusion uses the actual energy components of the solution. -/
theorem physicalSolution_energyIdentities
    {K : CollisionKernel 3} {s γ ℓ T τ M : ℝ} {n : ℕ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) (hn : 3 ≤ n) (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) (hτT : τ < T)
    (F : (a : Ix (I n 0)) → FixedComponentForms hK ℓ 0 (spatialInclusion a))
    (B : (a : Ix (I n n)) → FixedComponentForms hK ℓ ℓ a)
    (u₀ : FixedEnergy n ℓ) (u : ℝ → W K n ℓ) (g : ℝ → Phase → ℝ)
    (hs : IsPhysicalWeakSolution K T u₀.representative g)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (u t).toEnergy.representative =ᵐ[volume] g t)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 τ)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), ‖(u t).toEnergy‖ ≤ M) :
    let hp : ∀ a ∈ (I n 0).indices, 0 ≤ (fun _ => ℓ) a := fun _ _ => hℓ
    let S := spatialEnergyRestriction hp (M := n)
    let R := spatialDissipationRestriction hK hp (M := n)
    HardSpatialMomentPrimitives hK hhard hn τ (S u₀) (fun t => R (u t)) ∧
    (∀ a, ∀ᵐ t ∂volume.restrict (Ioo 0 τ), ‖(R (u t)).toEnergy.components a‖ ^ 2 =
      ‖(S u₀).components a‖ ^ 2 + 2 * ∫ r in 0..t,
        (F a).Q (u r) (u r) ((R (u r)).plainComponent a) -
        (F a).L .first (u r) ((R (u r)).plainComponent a) -
        (F a).L .second (u r) ((R (u r)).plainComponent a)) ∧
    (∀ a, ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      ‖weightedEnergyComponent hK hp a (u t).toEnergy‖ ^ 2 =
        ‖weightedEnergyComponent hK hp a u₀‖ ^ 2 + 2 * ∫ r in 0..t,
          (B a).source le_rfl (u r) (weightedCollisionComponent hK hp a (u r)) -
            if ha : (∑ i, spatialPartIndex a.val i) < n then
              ⟪weightedMacroMaterialSource hK hp a ha (u r),
                J K (weightedCollisionComponent hK hp a (u r))⟫ else 0) := by
  intro hp S R
  let f (a : Ix (I n 0)) (t : ℝ) :=
    (F a).Q (u t) (u t) - (F a).L .first (u t) - (F a).L .second (u t)
  have hComm (a : Ix (I n 0)) : fixedTransportCommutator (K := K) (r := 0)
      (spatialInclusion a) = 0 := fixedTransportCommutator_of_velocityOrder_zero _
    (Nat.eq_zero_of_le_zero a.property.2)
  have hf (a : Ix (I n 0)) : MemLp (f a) 2 (volume.restrict (Ioo 0 τ)) := by
    have h := (F a).source_memLp hℓ hu hM
    simpa only [FixedComponentForms.source, f, hComm, zero_apply, sub_zero] using h
  have hEq (a : Ix (I n 0)) (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (he : ∀ t ≥ τ, η t = 0) :
      let j := hK.smoothGraphLinear 0 0 0
      let y (t : ℝ) := (R (u t)).toEnergy.components a;
      -(∫ t in Ioo 0 τ, ⟪y t, J K (j φ)⟫ * deriv η t) =
        η 0 * ⟪(S u₀).components a, J K (j φ)⟫ + ∫ t in Ioo 0 τ,
          (f a t (j φ) + ⟪y t, J K (j (phaseTransportCore φ))⟫) * η t := by
    have h := physicalSolution_componentTest hK (hhard.trilinear_range hK) hτ hτT le_rfl hℓ
      (spatialInclusion a) ((F a).L .first) ((F a).L .second) (F a).Q u₀ u g hs hrep hu
      ((F a).linear_core .first) ((F a).linear_core .second) (F a).nonlinear_core
      ((F a).source_memLp hℓ hu hM) φ η hη he
    have hComp (v : W K n ℓ) := congrArg (J K) (spatialRestriction_plainComponent hK hℓ v a)
    change ∀ v, (restrictFixedDissipation hK hℓ v).toEnergy.components (spatialInclusion a) =
      (R v).toEnergy.components a at hComp
    have hInit : ((energyRestriction (fun _ ha => ha) (fun _ _ => hℓ) u₀ :
        FixedEnergy n 0).components (spatialInclusion a)) = (S u₀).components a :=
      spatialRestriction_component hℓ u₀ a
    simpa only [hComp, hInit, hComm, zero_apply, sub_zero] using h
  let a₀ : Ix (I n 0) := ⟨0, (I n 0).zero_mem⟩
  have hMom : HardSpatialMomentPrimitives hK hhard hn τ (S u₀) (fun t => R (u t)) := by
    apply hardSpatialMomentPrimitives_of_separatedTests hK hhard hn (R.comp_memLp' hu)
      (M := ‖S‖ * M)
    · exact hM.mono fun t ht => by
        change ‖(spatialDissipationRestriction hK hp (u t)).toEnergy‖ ≤ _
        rw [spatialDissipationRestriction_toEnergy]
        exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    · exact hardSeparatedMomentTests_of_compactEquation hK (hhard.trilinear_range hK) hℓ
        (by omega) ((F a₀).L .first) ((F a₀).L .second) (F a₀).Q u₀ u hu
        ((F a₀).linear_core .first) ((F a₀).linear_core .second) (F a₀).nonlinear_core
        ((hf a₀).integrable one_le_two) (hEq a₀)
  refine ⟨hMom, ?_, ?_⟩
  · intro a
    let v (t : ℝ) := (R (u t)).plainComponent a
    have hv : MemLp v 2 (volume.restrict (Ioo 0 τ)) :=
      (((PhaseDissipationSpace.plainComponentCLM a).comp R).comp_memLp' hu)
    have he := hardComponentEnergy_eq hK hτ ((S u₀).components a) hv (hf a) (hEq a)
    exact he
  · intro a
    let L := restrictFixedDissipation (n := n) hK (r := ℓ) le_rfl
    have he (x : W K n ℓ) : L x = x := PhaseDissipationSpace.toEnergy_injective
      (PhaseSobolevSpace.ext_ae (dissipationRestriction_representative hK _ _ x))
    have he₀ : energyRestriction (fun _ ha => ha) (fun _ _ => le_rfl) u₀ = u₀ :=
      PhaseSobolevSpace.ext_ae (energyRestriction_representative _ _ u₀)
    have ht (φ : X) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hEnd : ∀ t ≥ τ, η t = 0) := by
      have h := physicalSolution_componentTest hK (hhard.trilinear_range hK) hτ hτT hℓ le_rfl a
        ((B a).L .first) ((B a).L .second) (B a).Q u₀ u g hs hrep hu
        ((B a).linear_core .first) ((B a).linear_core .second) (B a).nonlinear_core
        ((B a).source_memLp le_rfl hu hM) φ η hη hEnd
      dsimp only at h
      have hr (x : W K n ℓ) : restrictFixedDissipation hK le_rfl x = x := he x
      have hF (x : W K n ℓ) :
          (B a).Q x x - (B a).L .first x - (B a).L .second x -
            fixedTransportCommutator a x = (B a).source le_rfl x := by
        simp only [FixedComponentForms.source, hr]
      simpa only [hr, he₀, hF] using h
    have hJ (t : ℝ) := weightedCollisionComponent_toEnergy hK hp a (u t)
    by_cases ha : (∑ i, spatialPartIndex a.val i) < n
    · have h := hardMicroscopicComponentEnergy_eq hp hτ hu hMom a ha
        ((B a).source_memLp le_rfl hu hM) ht
      simp_rw [← hJ]
      rw [show weightedEnergyComponent hK hp a u₀ =
          u₀.components a - (weightedMacroEnergy hK hp u₀).components a by
        rw [weightedEnergyComponent, if_pos ha, ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply, map_sub]
        rfl]
      simp only [weightedCollisionComponent, if_pos ha, dif_pos ha,
        ContinuousLinearMap.comp_apply]
      exact h
    · let w (t : ℝ) := (u t).plainComponent a
      have hw : MemLp w 2 (volume.restrict (Ioo 0 τ)) :=
        (PhaseDissipationSpace.plainComponentCLM a).comp_memLp' hu
      have h := hardComponentEnergy_eq hK hτ (u₀.components a) hw
        ((B a).source_memLp le_rfl hu hM) ht
      simp_rw [← hJ]
      simp only [weightedEnergyComponent, if_neg ha, dif_neg ha,
        weightedCollisionComponent, sub_zero]
      exact h
end KineticTheory.Boltzmann.AMUXY.AA
