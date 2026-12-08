import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.UpperBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.Collision.HighWeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialProducts
/-! # The high-first-input contribution to AA Proposition 3.2 -/
open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "cS" => fun f : S => SchwartzMap.postcompCLM Complex.ofRealCLM f
/-- At most two ordinary velocity derivatives of the weighted slice suffice
for the noninteger Sobolev factor in the hard-potential bound. -/
private theorem enorm_weightedVelocityOrder_le {a : ℝ} (ha : a ≤ 2) (w : ℝ) (f : S) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) :
      WeightedBesselPotentialSpace V ℂ a w 2)‖ₑ ≤
      ‖(BesselPotentialSpace.ofSchwartz (cS (weightedSchwartzCLM w f)) :
        BesselPotentialSpace V ℂ 2 2)‖ₑ := by
  rw [WeightedBesselPotentialSpace.enorm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  have hEq : SchwartzMap.smulLeftCLM ℂ (bracketWeight w) (cS f) =
      cS (weightedSchwartzCLM w f) := by
    ext v
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _)]
    simp only [bracketWeight_eq, weightedSchwartzCLM_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [hEq]
  exact enorm_velocityBessel_schwartz_le ha _
/-- Integrate the differentiated version of Proposition 2.4 over position.
A uniform two-velocity-derivative profile of the weighted second input
controls the high-first-input term in Proposition 3.2. -/
theorem exists_hardPhasePairing_le_highFirst {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) {η : ℝ} (hη : 3 / 2 < η)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (dirs : List V) :
    let β := γ + 2 * s
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      ∀ {B : ℝ≥0∞}, B ≠ ⊤ →
        (∀ᵐ x, velocityH2ProfileBound (phaseBracketMul (ℓ + β / 2) g) x ≤ B) →
        ‖phaseBackgroundPairing K (maxwellianDerivative dirs) f g (phaseBracketMul ℓ h)‖ₑ ≤
          C * B * eLpNorm (phaseBracketMul (β + η) f) 2 volume *
            sliceDissipation K h ^ (1 / 2 : ℝ) := by
  intro β
  obtain ⟨A, hA, hTerm⟩ := exists_hardBackgroundPairing_upper hK hhard hη dirs
  obtain ⟨J, hJ, hComm⟩ := exists_hardBackgroundCommutator_le hK hhard hℓ dirs
  let C := A + J
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA, hJ⟩
  refine ⟨C, hC, fun {f g h} hf hg hh hfc hgc hhc {B} hB hSup => ?_⟩
  let F := velocityL2Profile (phaseBracketMul (β + η) f)
  let G := velocityH2ProfileBound (phaseBracketMul (ℓ + β / 2) g)
  let H := velocityDissipationProfile K h
  have hF := (contDiff_phaseBracketMul (β + η) hf).continuous.measurable
  have hG := contDiff_phaseBracketMul (ℓ + β / 2) hg
  have hGc := hasCompactSupport_phaseBracketMul (ℓ + β / 2) hgc
  have hBound (x : V) : ‖backgroundCollisionPairing K (maxwellianDerivative dirs)
      (fun v => f (x, v)) (fun v => g (x, v)) (fun v => phaseBracketMul ℓ h (x, v))‖ₑ ≤
        C * (F x * G x * H x) := by
    let f₀ := smoothVelocitySlice f hf hfc x
    let g₀ := smoothVelocitySlice g hg hgc x
    let h₀ := smoothVelocitySlice h hh hhc x
    let g₁ := weightedSchwartzCLM ℓ g₀
    have he : weightedSchwartzCLM (β / 2) g₁ =
        smoothVelocitySlice (phaseBracketMul (ℓ + β / 2) g) hG hGc x := by
      ext v
      dsimp only [g₁]
      rw [weightedSchwartzCLM_apply, weightedSchwartzCLM_apply, ← mul_assoc, mul_comm
        (bracket v ^ (β / 2)), ← Real.rpow_add (bracket_pos v)]
      rfl
    have h₂ := enorm_weightedVelocityOrder_le (a := 2 * s) (by linarith [hK.s_lt_one])
      (β / 2) g₁
    rw [he] at h₂
    have hGx := h₂.trans (enorm_smoothVelocitySlice_H2_le hG hGc x)
    have hMain :
        ‖backgroundCollisionPairing K (maxwellianDerivative dirs) f₀ g₁ h₀‖ₑ ≤
          A * F x * G x * H x :=
      (hTerm f₀ g₁ h₀).trans (mul_le_mul' (mul_le_mul' le_rfl hGx) le_rfl)
    have hf₀ : weightedVelocityEnergy β f₀ ^ (1 / 2 : ℝ) ≤ F x := by
      rw [show β = 2 * (β / 2) by ring, weightedVelocityRoot_eq_eLpNorm]
      apply eLpNorm_mono_ae
      exact ae_of_all _ fun v => by
        change ‖bracket v ^ (β / 2) * f₀ v‖ ≤ ‖bracket v ^ (β + η) * f₀ v‖
        simp only [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
        apply mul_le_mul_of_nonneg_right (bracket_rpow_mono _) (norm_nonneg _)
        linarith [show 0 < β from hhard]
    have hg₀ : weightedVelocityEnergy (β + 2 * ℓ) g₀ ^ (1 / 2 : ℝ) ≤ G x := by
      rw [show β + 2 * ℓ = 2 * (ℓ + β / 2) by ring, weightedVelocityRoot_eq_eLpNorm]
      exact le_self_add
    have hDiff :
        ‖backgroundWeightCommutator K ℓ (maxwellianDerivative dirs) f₀ g₀ h₀‖ₑ ≤
          J * F x * G x * H x :=
      (hComm f₀ g₀ h₀).trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hf₀) hg₀) le_rfl)
    let m := maxwellianDerivative dirs
    change ‖backgroundCollisionPairing K m f₀ g₀ (fun v => phaseBracketMul ℓ h (x, v))‖ₑ ≤ _
    have htest : (fun v => phaseBracketMul ℓ h (x, v)) = ⇑(weightedSchwartzCLM ℓ h₀) := by
      funext v
      rw [weightedSchwartzCLM_apply]
      rfl
    rw [htest, show backgroundCollisionPairing K m f₀ g₀ (weightedSchwartzCLM ℓ h₀) =
      backgroundCollisionPairing K m f₀ g₁ h₀ +
        backgroundWeightCommutator K ℓ m f₀ g₀ h₀ by unfold backgroundWeightCommutator g₁; ring]
    exact (enorm_add_le _ _).trans ((add_le_add hMain hDiff).trans_eq (by
      simp only [C, add_mul, mul_assoc]))
  unfold phaseBackgroundPairing
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hBound).trans ?_)
  rw [lintegral_const_mul' _ _ hC]
  have hprod := (integral_profileProduct_le (f := F) (g := G) (h := H)
    (measurable_velocityL2Profile hF)
    (measurable_velocityH2ProfileBound hG)
    (measurable_velocityDissipationProfile hh.continuous.measurable) hB).2 hSup
  dsimp only [F, H] at hprod
  rw [eLpNorm_velocityL2Profile hF, eLpNorm_velocityDissipationProfile] at hprod
  exact (mul_le_mul' le_rfl hprod).trans_eq (by simp only [mul_assoc])
end KineticTheory.Boltzmann.AMUXY.AA
