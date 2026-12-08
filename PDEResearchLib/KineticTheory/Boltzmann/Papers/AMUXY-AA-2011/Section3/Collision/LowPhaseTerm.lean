import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialProducts
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.VelocityH1Energy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedVelocity
/-! # Low first-input orders in AA Proposition 3.2 -/
open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap LineDeriv
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fun K (f : V → ℝ) => nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
/-- In the hard range the full collision energy controls the unweighted norm. -/
private theorem exists_velocityL2_le_collision {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S, eLpNorm g 2 volume ≤ C * D K g := by
  obtain ⟨A, hA, h⟩ := hK.exists_weightedVelocityEnergy_le
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  refine ⟨A ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg hhalf hA, fun g => ?_⟩
  have hm : weightedVelocityEnergy 0 g ≤ weightedVelocityEnergy (γ + 2 * s) g := by
    apply lintegral_mono
    intro v
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono (le_of_lt hhard)) (sq_nonneg _))
  have hB := ENNReal.rpow_le_rpow (hm.trans (h g.continuous.measurable)) hhalf
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div] at hB
  simpa only [Real.rpow_zero, one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hhalf, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] using hB
/-- Proposition 2.3 for the low first-input case, including the weight
commutator. Only one ordinary velocity derivative of the first input is needed. -/
theorem exists_hardPhasePairing_le_lowFirst {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (dirs : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      ∀ {B : ℝ≥0∞}, B ≠ ⊤ →
        (∀ᵐ x, velocityH1ProfileBound (phaseBracketMul (s + γ / 2) f) x ≤ B) →
        ‖phaseBackgroundPairing K (maxwellianDerivative dirs) f g (phaseBracketMul ℓ h)‖ₑ ≤
          C * B * sliceDissipation K (phaseBracketMul ℓ g) ^ (1 / 2 : ℝ) *
            sliceDissipation K h ^ (1 / 2 : ℝ) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := (by norm_num : -(3 / 2 : ℝ) < 0).trans hhard
  obtain ⟨A, hA, hBound⟩ :=
    hK.exists_weightedBackgroundPairing_le_mixedDissipation hβ ℓ hℓ dirs
  obtain ⟨L, hL, hNorm⟩ := exists_velocityL2_le_collision hK hhard
  obtain ⟨J, hJ, hDeriv⟩ := hK.exists_energy_le_weightedVelocityH1
  let C := A * (L + 1) * J ^ (1 / 2 : ℝ)
  refine ⟨C, by unfold C; finiteness, fun {f g h} hf hg hh hfc hgc hhc {B} hB hSup => ?_⟩
  let p := s + γ / 2
  let F := velocityH1ProfileBound (phaseBracketMul p f)
  let G := velocityDissipationProfile K (phaseBracketMul ℓ g)
  let H := velocityDissipationProfile K h
  have hFp := contDiff_phaseBracketMul p hf
  have hFpc := hasCompactSupport_phaseBracketMul p hfc
  have hW (w : ℝ) (u : Phase → ℝ) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (x : V) :
      weightedSchwartzCLM w (smoothVelocitySlice u hu huc x) =
        smoothVelocitySlice (phaseBracketMul w u) (contDiff_phaseBracketMul w hu)
          (hasCompactSupport_phaseBracketMul w huc) x := by
    ext v
    rw [weightedSchwartzCLM_apply]
    rfl
  have hPair (x : V) :
      ‖backgroundCollisionPairing K (maxwellianDerivative dirs) (fun v => f (x, v))
        (fun v => g (x, v)) (fun v => phaseBracketMul ℓ h (x, v))‖ₑ ≤
        C * (F x * G x * H x) := by
    let f₀ := smoothVelocitySlice f hf hfc x
    let g₀ := smoothVelocitySlice g hg hgc x
    let h₀ := smoothVelocitySlice h hh hhc x
    let g₁ := weightedSchwartzCLM ℓ g₀
    have hF : D K f₀ ≤ J ^ (1 / 2 : ℝ) * F x := by
      have he := hDeriv f₀
      change nonIsotropicEnergy K f₀ ≤ J *
        (eLpNorm (weightedSchwartzCLM p f₀) 2 volume ^ 2 + ∑ j : Fin 3,
          eLpNorm (∂_{b j} (weightedSchwartzCLM p f₀) : S) 2 volume ^ 2) at he
      rw [hW p f hf hfc x] at he
      simp only [sliceLineDeriv_eq] at he
      have hs : velocityL2Profile (phaseBracketMul p f) x ^ 2 +
          ∑ j : Fin 3,
            velocityL2Profile (phaseDirectionalDerivative (0, b j) (phaseBracketMul p f)) x ^ 2 ≤
          F x ^ 2 := by
        unfold F velocityH1ProfileBound
        rw [add_pow_two]
        exact add_le_add le_self_add (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le)
      have hb := ENNReal.rpow_le_rpow (he.trans (mul_le_mul' le_rfl hs))
        (by norm_num : 0 ≤ (1 / 2 : ℝ))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
        ENNReal.rpow_one] at hb
      exact hb
    have hG : D K g₁ = G x := by dsimp only [g₁, g₀]; rw [hW ℓ g hg hgc x]; rfl
    have hLeft := (hBound f₀ g₀ h₀).2
    have hNorm₁ : eLpNorm g₁ 2 volume + D K g₁ ≤ (L + 1) * G x := by
      rw [← hG, add_mul, one_mul]
      exact add_le_add (hNorm g₁) le_rfl
    have hEst := hLeft.trans (mul_le_mul' (mul_le_mul'
      (le_refl A) ((by rw [← mul_add] : _ = D K f₀ *
        (eLpNorm g₁ 2 volume + D K g₁)).le.trans (mul_le_mul' hF hNorm₁))) le_rfl)
    change ‖backgroundCollisionPairing K (maxwellianDerivative dirs) f₀ g₀
      (smoothVelocitySlice (phaseBracketMul ℓ h) (contDiff_phaseBracketMul ℓ hh)
        (hasCompactSupport_phaseBracketMul ℓ hhc) x)‖ₑ ≤ _
    rw [← hW ℓ h hh hhc x]
    refine hEst.trans_eq ?_
    change A * (J ^ (1 / 2 : ℝ) * F x * ((L + 1) * G x)) * H x = _
    unfold C
    ac_rfl
  unfold phaseBackgroundPairing
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hPair).trans ?_)
  have hC : C ≠ ⊤ := by unfold C; finiteness
  rw [lintegral_const_mul' _ _ hC]
  have hProd := (integral_profileProduct_le (f := F) (g := G) (h := H)
    (measurable_velocityH1ProfileBound hFp)
    (measurable_velocityDissipationProfile (contDiff_phaseBracketMul ℓ hg).continuous.measurable)
    (measurable_velocityDissipationProfile hh.continuous.measurable) hB).1 hSup
  dsimp only [G, H] at hProd
  rw [eLpNorm_velocityDissipationProfile, eLpNorm_velocityDissipationProfile] at hProd
  exact (mul_le_mul' le_rfl hProd).trans_eq (by simp only [mul_assoc])
end KineticTheory.Boltzmann.AMUXY.AA
