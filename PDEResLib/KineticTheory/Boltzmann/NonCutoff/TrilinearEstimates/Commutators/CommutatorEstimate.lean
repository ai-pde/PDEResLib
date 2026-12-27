import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorFar
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.Gain
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalizedSchwartz
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SobolevUpper

/-! # AMUXY JFA 2012, assembly of the weight commutator estimates -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "N₂" => fun (f : V → ℝ) => eLpNorm f 2 volume

/-- The localized test L² norm is controlled by the non-isotropic norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_L2_gaussianLocalized_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : S,
      N₂ (U f : V → ℝ) ≤ A * nonIsotropicEnergy K f ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbnd⟩ := exists_lintegral_weighted_maxwellian_rpow_mul_sq_le
    3 0 (γ + 2 * s) (ρ := 1 / 40) (by norm_num)
  obtain ⟨D, hD, hW⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨(C * D) ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness),
    fun f => ?_⟩
  have h₂ : weightedVelocityEnergy 0 (U f) ≤ C * weightedVelocityEnergy (γ + 2 * s) f := by
    simp only [weightedVelocityEnergy, gaussianLocalized_apply]
    exact hbnd f
  have h₃ := h₂.trans (mul_le_mul' le_rfl (hW f.continuous.measurable))
  rw [weightedVelocityEnergy_eq_eLpNorm_sq_of_aestronglyMeasurable _
      (U f).continuous.aestronglyMeasurable, zero_div] at h₃
  simp only [Real.rpow_zero, one_mul] at h₃
  have h₄ := ENNReal.rpow_le_rpow h₃ (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h₄
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h₄
  simpa only [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))] using h₄

private theorem AMUXY.JFA.exists_gaussianLocalized_L1_add_L2_le (p : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : S,
      eLpNorm (U f : V → ℝ) 1 volume + eLpNorm (U f : V → ℝ) 2 volume ≤
        D * weightedVelocityEnergy p f ^ (1 / 2 : ℝ) := by
  obtain ⟨D, hD, h⟩ := exists_eLpNorm_maxwellianPower_mul_le
    (d := 3) (1 / 40) (by norm_num) (p / 2)
  refine ⟨D, hD, fun f => ?_⟩
  have he (q : ℝ≥0∞) :
      eLpNorm ((U f).postcompCLM Complex.ofRealCLM) q volume = eLpNorm (U f : V → ℝ) q volume :=
    eLpNorm_congr_norm_ae ((U f).postcompCLM Complex.ofRealCLM).continuous.aestronglyMeasurable
      (U f).continuous.aestronglyMeasurable
      (ae_of_all _ fun v => by simp [SchwartzMap.postcompCLM_apply])
  simpa only [← gaussianLocalized_postcomp_ofReal, he,
    eLpNorm_two_bracket_mul_eq_of_aestronglyMeasurable _ f.continuous.aestronglyMeasurable,
    weightedVelocityEnergy, show 2 * (p / 2) = p by ring] using h f

/-- Gaussian localization of any positive width is bounded from the collision energy
to the ordinary velocity Sobolev norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianLocalized_sobolev_le_of_pos
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ h : S,
      ‖(BesselPotentialSpace.ofSchwartz ((gaussianLocalized a ha h).postcompCLM Complex.ofRealCLM) :
        PDEResLib.BesselPotentialSpace V ℂ s 2)‖ₑ ≤ D * nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  obtain ⟨b₀, hb₀, hlimit⟩ := hK.grazing_asymptotic
  obtain ⟨A, hA, h⟩ := exists_enorm_sq_ofSchwartz_maxwellianPower_le_nonIsotropicEnergy
    K hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb₀ hK.forward_supported hK.measurable_angular
    hK.angular_mass_finite hK.kinetic_power hlimit a ha
  refine ⟨A ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA, fun g => ?_⟩
  have hG := ENNReal.rpow_le_rpow (h g) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hG
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hG
  simpa only [← gaussianLocalized_postcomp_ofReal,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))] using hG

private theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianLocalized_sobolev_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ h : S,
      ‖(BesselPotentialSpace.ofSchwartz ((U h).postcompCLM Complex.ofRealCLM) :
        PDEResLib.BesselPotentialSpace V ℂ s 2)‖ₑ ≤ D * nonIsotropicEnergy K h ^ (1 / 2 : ℝ) :=
  hK.exists_gaussianLocalized_sobolev_le_of_pos (1 / 40) (by norm_num)

/-- AMUXY JFA 2012, Proposition 3.13. The sharp commutator bound has
only the two weighted velocity norms and the non-isotropic test norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_sharp
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ₑ ≤ D *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)) *
          nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  obtain ⟨A, hA, hfar⟩ := hK.exists_enorm_far_cutoff_weightCommutator_le ℓ hℓ
  obtain ⟨B, hB, hnear⟩ := hK.exists_enorm_near_cutoff_weightCommutator_le_sharp hβ ℓ hℓ
  obtain ⟨P, hP, hF⟩ := exists_gaussianLocalized_L1_add_L2_le β
  obtain ⟨G, hG, hG'⟩ := exists_gaussianLocalized_L1_add_L2_le (a + β)
  obtain ⟨T, hT, hT'⟩ := hK.exists_gaussianLocalized_sobolev_le
  obtain ⟨E, hE, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let D := B * P * G * T
  refine ⟨A + D, by unfold D; finiteness, fun f g h => ?_⟩
  have hhE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  let W := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  let N : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hN : MeasurableSet N := measurableSet_lt measurable_const (by fun_prop)
  have hNc : Nᶜ = {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1} := by ext x; simp [N]
  let X (x : Z) := f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x, X x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤ (A + D) * W * H := by
    let m := (K.angularTruncation ε).collisionMeasure
    have hX : Integrable X m := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1
    have hf : ‖∫ x in N, X x ∂m‖ₑ ≤ A * W * H := hfar hε f g h hhE
    have hn : ‖∫ x in Nᶜ, X x ∂m‖ₑ ≤ D * W * H := by
      rw [hNc]
      refine (hnear hε f g h).trans ?_
      have hg := (le_add_left le_rfl :
        N₂ (U g : V → ℝ) ≤ eLpNorm (U g : V → ℝ) 1 volume + N₂ (U g : V → ℝ)).trans (hG' g)
      calc
        _ ≤ B * (P * L β f) * (G * L (a + β) g) * (T * H) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul_right (hF f) _) hg) (hT' h)
        _ = D * (L β f * L (a + β) g) * H := by unfold D; ac_rfl
        _ ≤ D * W * H := mul_le_mul_left (mul_le_mul_right le_self_add _) _
    rw [← integral_add_compl hN hX]
    exact (enorm_add_le _ _).trans ((add_le_add hf hn).trans_eq (by simp only [add_mul]))
  have ht := continuous_enorm.continuousAt.tendsto.comp (hK.tendsto_cutoff_weightCommutator ℓ f g h)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto ht (hε.mono hcut)

end KineticTheory.Boltzmann
