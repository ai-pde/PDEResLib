import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Real
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.MaxwellSobolevUpper
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.MaxwellKernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer

/-! # The weighted Sobolev upper bound in Proposition 2.2 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ s ℓ 2`. -/
local notation "H" "[" s "," ℓ "]" => WeightedBesselPotentialSpace V ℂ s ℓ 2
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s ℓ`. -/
local notation "HR" "[" s "," ℓ "]" => WeightedBesselPotentialSpace.realSubmodule V s ℓ

private theorem AMUXY.JFA.weighted_schwartz_norm_shift (s ℓ w : ℝ) (g : 𝓢(V, ℝ)) :
    let G := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ w) g
    ‖(WeightedBesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM) : H[s, ℓ])‖ₑ =
      ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) : H[s, ℓ + w])‖ₑ
    := by
  intro G
  let U : H[s, ℓ] := WeightedBesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM)
  let W : H[s, ℓ + w] := WeightedBesselPotentialSpace.ofSchwartz
    (g.postcompCLM Complex.ofRealCLM)
  change ‖U‖ₑ = ‖W‖ₑ
  have hU : ‖WeightedBesselPotentialSpace.toBessel U‖ₑ = ‖U‖ₑ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s ℓ 2).enorm_map U
  have hW : ‖WeightedBesselPotentialSpace.toBessel W‖ₑ = ‖W‖ₑ :=
    (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ s (ℓ + w) 2).enorm_map W
  rw [← hU, ← hW]
  dsimp only [U, W]
  rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz,
    WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  congr 2
  have hw : (fun v : V => bracket v ^ w).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  ext v
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
  change bracketWeight ℓ v • (G v : ℂ) = bracketWeight (ℓ + w) v • (g v : ℂ)
  dsimp only [G]
  rw [SchwartzMap.smulLeftCLM_apply_apply hw]
  simp only [bracketWeight_eq, smul_eq_mul, ← Complex.ofReal_mul, ← mul_assoc,
    ← Real.rpow_add (bracket_pos v)]

/-- The upper bound of Proposition 2.2 on real Schwartz functions. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_schwartz_energy_le_weightedSobolev
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝓢(V, ℝ),
      nonIsotropicEnergy K g ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz (g.postcompCLM Complex.ofRealCLM) :
          H[s, s + γ / 2])‖ₑ ^ 2 := by
  let J := K.regularizedPower 0
  have hk (r : ℝ) : J.kin r = 1 := by simp [J, CollisionKernel.regularizedPower]
  obtain ⟨B, hB, hMax⟩ := hK.regularized_zero.exists_maxwellSchwartz_energy_le hk
  obtain ⟨D, hD, hTransfer⟩ := hK.exists_bracket_weight_energy_comparison hK.regularized_zero rfl
  refine ⟨D * B, ENNReal.mul_ne_top hD hB, fun g => ?_⟩
  let G := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (γ / 2)) g
  have hw : (fun v : V => bracket v ^ (γ / 2)).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have hG : (G : V → ℝ) = fun v => bracket v ^ (γ / 2) * g v :=
    funext (SchwartzMap.smulLeftCLM_apply_apply hw g)
  have h₁ := (hTransfer g.continuous.measurable).2
  simp only [sub_zero, ← hG] at h₁
  have h₂ := (hMax G)
  change nonIsotropicEnergy J G ≤ _ at h₂
  rw [weighted_schwartz_norm_shift s s (γ / 2) g] at h₂
  exact h₁.trans ((mul_le_mul_right h₂ D).trans_eq (mul_assoc _ _ _).symm)

end KineticTheory.Boltzmann
