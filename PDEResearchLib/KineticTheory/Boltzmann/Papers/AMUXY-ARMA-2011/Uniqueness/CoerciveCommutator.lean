import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianCollisionEnergy

/-! # The energy weight commutator for coercive backgrounds -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

set_option maxHeartbeats 1200000 in
/-- The weight commutator spends a prescribed part of the diagonal dissipation.
The remaining moment has a coefficient affine in the background Sobolev bound. -/
theorem exists_coercive_energyCommutator_le
    {K : CollisionKernel 3} {s γ ρ κ T ρ₀ α ℓ w z w' z' c M ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ) (_hM : 0 ≤ M) (hε : 0 < ε)
    (hc : max (2 * s - 1) 0 < c) (hcs : c < s) (hcβ : -(3 / 2 : ℝ) < γ + 2 * c)
    (weak : Bool := false) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ∀ {f g h i : Phase → ℝ},
      ∀ {Mf Mg Mh Mi : ℝ}, Measurable f → Measurable h →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ f x) Mf →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ g x) Mg →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ h x) Mh →
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ i x) Mi →
      let f₀ := gaussianWeightedSlice (ρ - κ * t) f x
      let g₀ := gaussianWeightedSlice (ρ - κ * t) g x
      let h₀ := gaussianWeightedSlice (ρ - κ * t) h x
      let i₀ := gaussianWeightedSlice (ρ - κ * t) i x
      (∀ v, h₀ v = phaseVelocityWeight α ℓ (x, v) * g₀ v) →
      (∀ v, i₀ v = phaseVelocityWeight α ℓ (x, v) * h₀ v) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ)
        (Λ : L² →L[ℝ] Hᵣ s w' →L[ℝ] Hᵣ s z' →L[ℝ] ℝ),
      (∀ a b d : S, Γ (a.toLp 2) (jH s w b) (jH s z d) = modifiedWeakCollision K ρ κ t a b d) →
      (∀ a b d : S, Λ (a.toLp 2) (jH s w' b) (jH s z' d) = modifiedWeakCollision K ρ κ t a b d) →
      ∀ {u : L²} {X : Hᵣ s w} {Y : Hᵣ s z} {U : Hᵣ s w'} {Z : Hᵣ s z'},
      (u : V → ℝ) =ᵐ[volume] f₀ → ‖u‖ ≤ M →
      (weightedSobolevToL2 hK.s_pos.le X.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w * g₀ v : ℝ) : ℂ)) →
      (weightedSobolevToL2 hK.s_pos.le Y.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ z * i₀ v : ℝ) : ℂ)) →
      (weightedSobolevToL2 hK.s_pos.le U.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w' * h₀ v : ℝ) : ℂ)) →
      (weightedSobolevToL2 hK.s_pos.le Z.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ z' * h₀ v : ℝ) : ℂ)) →
      nonIsotropicEnergy K h₀ ≠ ⊤ → weightedVelocityEnergy (max (γ + 2 * s) 0) h₀ ≠ ⊤ →
      let D := collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f₀ v|) h₀
      let J := if weak then D else nonIsotropicEnergy K h₀
      Γ u X Y - Λ u U Z ≤ ε * J.toReal +
        (A + B * ‖Mf‖) * (weightedVelocityEnergy (max (γ + 2 * s) 0) h₀).toReal := by
  let j := max (2 * c - 1) 0
  have hs := hK.s_pos.le
  have hj : j ≤ s := max_le (by linarith [hK.s_lt_one]) hs
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  obtain ⟨L, hL, hD⟩ := exists_modified_background_differenceEnergy_le_of_memLp hK hβ hκ hT
  obtain ⟨C, hC, hCom⟩ := @exists_modified_commutator_le_gaussianSlices K s γ ρ κ T c ρ₀
    hK hγ hκ hT₀ hT hρ hc hcs hcβ α ℓ hα hℓ
  obtain ⟨Cj, hCj, hLift⟩ := @exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    j s ρ₀ (ρ - κ * T) ρ hj hρ 0
  let L' : ℝ≥0∞ := if weak then 1 else L * ENNReal.ofReal M
  obtain ⟨A, hA, hYoung⟩ := commutator_le_graphEnergy hε hC
    (L := L') (by dsimp [L']; split_ifs <;> finiteness)
    (N := ENNReal.ofReal M) ENNReal.ofReal_ne_top
  refine ⟨A, C.toReal * Cj, hA, mul_nonneg ENNReal.toReal_nonneg hCj, ?_⟩
  intro t ht x f g h i Mf Mg Mh Mi hf hh hfS hgS hhS hiS f₀ g₀ h₀ i₀ hhW hiW
    Γ Λ hΓ hΛ u X Y U Z hu hNu hX hY hU hZ hFin hE D₀ J₀
  have ht' : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) _, sub_le_self _ (mul_nonneg hκ ht.1)⟩
  have hMeas : Measurable h₀ := by unfold h₀ gaussianWeightedSlice bracket; fun_prop
  have hC₀ : SliceCommutatorEstimate K s γ ρ κ t c C f₀ g₀ h₀
      (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * g₀ v)
      (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * h₀ v) :=
    hCom t ht x hf hh hfS hgS hhS
  rw [show (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * g₀ v) = h₀ from
      funext (fun v => (hhW v).symm),
    show (fun v => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * h₀ v) = i₀ from
      funext (fun v => (hiW v).symm)] at hC₀
  obtain ⟨J, hJ, hQ⟩ := enorm_energyCommutator_le_of_compatible_pairings hs
    (ht'.2.trans_lt hρ) hfS hgS hhS hiS Γ Λ hΓ hΛ hC₀ hu hX hY hU hZ
  have hN : eLpNorm f₀ 2 volume ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_congr_ae hu, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hNu
  have hJ' : ‖J‖ ≤ Cj * ‖Mf‖ := (norm_le_of_same_repr J hu hJ (hLift _ ht' hfS)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hCj)
  have hQ' := hQ.trans (add_le_add_right
    (mul_le_mul_right (ENNReal.rpow_le_rpow (velocityEnergy_mono (le_max_left (γ + 2 * s) 0) h₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)) _) _)
  have hDb : D₀ ≤ L * eLpNorm f₀ 2 volume * nonIsotropicEnergy K h₀ :=
    hD t ht.2 ((Lp.memLp u).ae_eq hu) hMeas hFin
  have hJ₀ : J₀ ≠ ⊤ := by
    dsimp [J₀]
    split_ifs
    · exact ne_top_of_le_ne_top (by have := (Lp.memLp u).ae_eq hu |>.eLpNorm_ne_top; finiteness) hDb
    · exact hFin
  have hDJ : D₀ ≤ L' * J₀ := by
    dsimp only [L', J₀]
    split_ifs
    · rw [one_mul]
    · exact hDb.trans (mul_le_mul_left (mul_le_mul_right hN L) _)
  have he := hYoung
    (E₁ := weightedVelocityEnergy γ h₀) (E₂ := weightedVelocityEnergy (γ + 2 * c) h₀)
    (by finiteness : ‖J‖ₑ ≠ ⊤) hJ₀ hE
    (velocityEnergy_mono (by linarith [le_max_left (γ + 2 * s) 0, hK.s_pos]) h₀)
    (velocityEnergy_mono (by linarith [le_max_left (γ + 2 * s) 0]) h₀)
    hN hDJ hQ'
  rw [toReal_enorm] at he
  refine he.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) _)
  rw [mul_assoc]
  gcongr

end KineticTheory.Boltzmann.AMUXY.ARMA
