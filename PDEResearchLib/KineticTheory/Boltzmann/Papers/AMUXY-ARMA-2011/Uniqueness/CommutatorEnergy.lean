import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SlicePairingAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SliceCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CompactVelocityTests

/-! # Evaluation of the commutator in the weighted energy estimate -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- Identify the weighted L² representative of a velocity slice. -/
theorem weightedRepresentation_of_distribution {a w : ℝ} (ha : 0 ≤ a)
    {g : V → ℝ} {u : L²} {Y : Hᵣ a w}
    (hu : (u : V → ℝ) =ᵐ[volume] g)
    (hY : Y.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
      TemperedDistribution V ℂ)) :
    (weightedSobolevToL2 ha Y.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ w * g v : ℝ) : ℂ)) :=
  (weightedSobolevToL2_ae_of_real_repr ha hY).trans (hu.mono fun _ hv => by simp [hv])

/-- The commutator bound applies to the realizations of the source and diagonal
pairings in the energy test. They can use different polynomial placements. -/
theorem enorm_energyCommutator_le_of_compatible_pairings
    {K : CollisionKernel 3} {s γ ρ κ t s' ρ₀ w z w' z' : ℝ} {C : ℝ≥0∞}
    (hs : 0 ≤ s) (hρ : ρ - κ * t < ρ₀)
    {f g h i : Phase → ℝ} {x : V} {M N P Q : ℝ}
    (hf : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) M)
    (hg : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ g x) N)
    (hh : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) P)
    (hi : VelocitySobolevBound s (gaussianWeightedSlice ρ₀ i x) Q)
    (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
    (Γ' : L² →L[ℝ] Hᵣ s w' →L[ℝ] Hᵣ s z' →L[ℝ] ℝ)
    (hΓ : ∀ a b c : S, Γ (a.toLp 2) (jH s w b) (jH s z c) =
      modifiedWeakCollision K ρ κ t a b c)
    (hΓ' : ∀ a b c : S, Γ' (a.toLp 2) (jH s w' b) (jH s z' c) =
      modifiedWeakCollision K ρ κ t a b c) :
    let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
    let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
    let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
    let i₀ := gaussianWeightedSlice (ρ - κ * t) i x
    SliceCommutatorEstimate K s γ ρ κ t s' C f₀ g₀ h₀ h₀ i₀ →
    ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z} {X' : Hᵣ s w'} {Y' : Hᵣ s z'},
      (u : V → ℝ) =ᵐ[volume] f₀ →
      (weightedSobolevToL2 hs X.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w * g₀ v : ℝ) : ℂ)) →
      (weightedSobolevToL2 hs Y.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ z * i₀ v : ℝ) : ℂ)) →
      (weightedSobolevToL2 hs X'.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w' * h₀ v : ℝ) : ℂ)) →
      (weightedSobolevToL2 hs Y'.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ z' * h₀ v : ℝ) : ℂ)) →
      ∃ U : Hᵣ (max (2 * s' - 1) 0) 0,
        U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
          TemperedDistribution V ℂ) ∧
        ‖Γ u X Y - Γ' u X' Y'‖ₑ ≤
          C * collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀ ^
            (1 / 2 : ℝ) * eLpNorm f₀ 2 volume ^ (1 / 2 : ℝ) *
            weightedVelocityEnergy γ h₀ ^ (1 / 2 : ℝ) +
          C * ‖U‖ₑ * weightedVelocityEnergy (γ + 2 * s') h₀ ^ (1 / 2 : ℝ) *
            weightedVelocityEnergy (γ + 2 * s) h₀ ^ (1 / 2 : ℝ) := by
  intro f₀ g₀ h₀ i₀ hC u X Y X' Y' hu hX hY hX' hY'
  obtain ⟨v, vv, r, U, G, GW, H, HW, Λ, hv, hgg, hhh, hU, hG, hH, hW, hΛ, hB⟩ := hC
  obtain ⟨vw, yw, hgw, hhw, hGW, hHW⟩ := hW
  have hve : v = u := Lp.ext (hv.trans hu.symm)
  subst v
  have hfc := hf.mono_order hs
  have h₁ : Γ u X Y = Λ u G HW :=
    eq_modifiedCollision_of_compatible_gaussianSlices hρ hs hs hs hs le_rfl le_rfl le_rfl le_rfl
      hfc hg hi Γ Λ hΓ hΛ hu hX (weightedRepresentation_of_distribution hs hgg hG)
      hY (weightedRepresentation_of_distribution hs hhw hHW)
  have h₂ : Γ' u X' Y' = Λ u GW H :=
    eq_modifiedCollision_of_compatible_gaussianSlices hρ hs hs hs hs le_rfl le_rfl le_rfl le_rfl
      hfc hh hh Γ' Λ hΓ' hΛ hu hX' (weightedRepresentation_of_distribution hs hgw hGW)
      hY' (weightedRepresentation_of_distribution hs hhh hH)
  exact ⟨U, hU, by rw [h₁, h₂]; exact hB⟩

set_option maxHeartbeats 400000 in
/-- The nonnegative diagonal estimate can be used with the same realization
as the unweighted part of the energy commutator. -/
theorem exists_energyDiagonal_le_of_compatible_background_order
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ w z : ℝ}
    (hK : NonCutoff.IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hρ : ρ < ρ₀) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : V, ∀ {f h : Phase → ℝ} {A B : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound (2 * s') (gaussianWeightedSlice ρ₀ f x) A →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) B →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      (0 ≤ᵐ[volume] f₀) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
        (∀ a b c : S, Γ (a.toLp 2) (jH s w b) (jH s z c) =
          modifiedWeakCollision K ρ κ t a b c) →
        ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z},
          (u : V → ℝ) =ᵐ[volume] f₀ →
          (weightedSobolevToL2 hK.s_pos.le X.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ w * h₀ v : ℝ) : ℂ)) →
          (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ z * h₀ v : ℝ) : ℂ)) →
        ∃ (U : Hᵣ s' (γ / 2)) (G : Hᵣ (2 * s') 0) (v : L²),
          (v : V → ℝ) =ᵐ[volume] h₀ ∧
          U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ) ∧
          G.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ) ∧
          let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
          let N := (eLpNorm f₀ 2 volume).toReal
          let E := (weightedVelocityEnergy (γ + 2 * s) h₀).toReal
          Γ u X Y ≤ -(1 / 4 : ℝ) * D.toReal +
            C * (if -(3 / 2 : ℝ) < γ then N * E else min (N * (‖U‖ ^ 2 + E)) (‖G‖ * E)) := by
  obtain ⟨C, hC, hDiag⟩ := exists_modified_diagonal_le_gaussianSlices_of_background_order
    hK hγ hκ hT₀ hT hρ hs' hss' hs'₃ hβ'
  refine ⟨C, hC, ?_⟩
  intro t ht x f h A B hf hh hF hH f₀ h₀ hf₀ Γ hΓ u X Y hu hX hY
  obtain ⟨L, hCut, v, vh, W, W₁, W₂, hv, hvh, hW, hW₁, hW₂, hB⟩ :=
    hDiag t ht x hf hh hF hH hf₀
  have he : v = u := Lp.ext (hv.trans hu.symm)
  subst v
  have hρ' := (sub_le_self ρ (mul_nonneg hκ ht.1)).trans_lt hρ
  have hs := hK.s_pos.le
  let β := max (γ + 2 * s) 0
  obtain ⟨_, _, hLift⟩ := exists_weightedVelocitySobolev_of_gaussianSlice
    (ρ := ρ - κ * t) (b := s) le_rfl hρ' β
  obtain ⟨v', H, hv', hH', _⟩ := hLift hH
  obtain ⟨Λ, hΛ⟩ := exists_diagonal_extension hK hγ hκ hT₀ hT ht
    (add_zero s) (sub_zero s) (zero_add β) neg_zero
  have hf₂ : VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ f x) A :=
    hF.mono_order (by positivity)
  have hSim : (L : Hᵣ s 0 → ℝ) = Λ u H := by
    apply (denseRange_compactVelocitySobolev s 0).equalizer L.continuous (Λ u H).continuous
    funext ψ
    exact tendsto_nhds_unique (hCut ψ.1 ψ.2)
      (modifiedCutoff_tendsto_of_source_repr hK hγ hκ hT₀ hT ht hs hρ Λ hΛ
        hf hh x hf₂ hH hu hv' hH' ψ.1 ψ.2)
  have hEq : Γ u X Y = Λ u H W :=
    eq_modifiedCollision_of_compatible_gaussianSlices hρ' hs hs hs hs le_rfl le_rfl le_rfl le_rfl
      hf₂ hH hH Γ Λ hΓ hΛ hu
      hX (weightedRepresentation_of_distribution hs hv' hH')
      hY (weightedRepresentation_of_distribution hs hvh hW)
  exact ⟨W₁, W₂, vh, hvh, hW₁, hW₂, by rw [hEq, ← congrFun hSim W]; exact hB⟩

/-- The order-2s diagonal estimate on the energy pairing. -/
theorem exists_energyDiagonal_le_of_compatible_pairing
    {K : CollisionKernel 3} {s γ ρ κ T s' ρ₀ w z : ℝ}
    (hK : NonCutoff.IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hρ : ρ < ρ₀) (hs' : 0 < s') (hss' : s' < s) (hs'₃ : s' < 3 / 4)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : V, ∀ {f h : Phase → ℝ} {A B : ℝ},
      Measurable f → Measurable h →
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ f x) A →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) B →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      (0 ≤ᵐ[volume] f₀) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
        (∀ a b c : S, Γ (a.toLp 2) (jH s w b) (jH s z c) =
          modifiedWeakCollision K ρ κ t a b c) →
        ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z},
          (u : V → ℝ) =ᵐ[volume] f₀ →
          (weightedSobolevToL2 hK.s_pos.le X.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ w * h₀ v : ℝ) : ℂ)) →
          (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
            (fun v => ((bracket v ^ z * h₀ v : ℝ) : ℂ)) →
        ∃ (U : Hᵣ s' (γ / 2)) (G : Hᵣ (2 * s') 0) (v : L²),
          (v : V → ℝ) =ᵐ[volume] h₀ ∧
          U.1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ) ∧
          G.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ) ∧
          let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
          let N := (eLpNorm f₀ 2 volume).toReal
          let E := (weightedVelocityEnergy (γ + 2 * s) h₀).toReal
          Γ u X Y ≤ -(1 / 4 : ℝ) * D.toReal +
            C * (if -(3 / 2 : ℝ) < γ then N * E else min (N * (‖U‖ ^ 2 + E)) (‖G‖ * E)) := by
  obtain ⟨C, hC, h⟩ := exists_energyDiagonal_le_of_compatible_background_order
    (w := w) (z := z) hK hγ hκ hT₀ hT hρ hs' hss' hs'₃ hβ'
  exact ⟨C, hC, fun t ht x _ _ _ _ hf hg hF hG =>
    h t ht x hf hg (hF.mono_order (by linarith)) hG⟩

end KineticTheory.Boltzmann.AMUXY.ARMA
