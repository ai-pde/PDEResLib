import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.MixedFormExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.SmoothEnergyCore
/-! # Proposition 3.3 and the continuous second linearized form -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal ContDiff
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "b₀" => (1 / 104 : ℝ)
/-- The fixed-weight energy controls each weighted smooth derivative. -/
theorem weightedDerivative_eLpNorm_le {n : ℕ} {ℓ p : ℝ} (hp : p ≤ ℓ) (f : S)
    (a : Ix (I n n)) :
    eLpNorm (phaseBracketMul p (smoothPhaseDerivatives f a.val)) 2 volume ≤
      ‖smoothEnergyLinear (I n n) (fun _ => ℓ) f‖ₑ := by
  let u := smoothEnergyLinear (I n n) (fun _ => ℓ) f
  refine (show eLpNorm (phaseBracketMul p (smoothPhaseDerivatives f a.val)) 2 volume ≤
      eLpNorm (phaseBracketMul ℓ (smoothPhaseDerivatives f a.val)) 2 volume from ?_).trans ?_
  · refine eLpNorm_mono_ae (ae_of_all _ fun z => ?_)
    simp only [phaseBracketMul, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (bracket_rpow_mono hp) (norm_nonneg _)
  · rw [← eLpNorm_congr_ae ((smoothEnergyLinear_spec (I n n) (fun _ => ℓ) f).2 a),
      ← Lp.enorm_def]
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.components a)
/-- The Gaussian-weighted Sobolev norm of the source in Proposition 3.3
is bounded by the ordinary fixed-weight energy. -/
theorem exists_fixedEnergy_gaussian_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S, phaseIntegerNorm n (gaussianPhaseMul b₀ f) ≤
      C * ‖smoothEnergyLinear (I n n) (fun _ => ℓ) f‖ₑ := by
  choose C hC hBound using fun a : Ix (I n n) =>
    exists_enorm_gaussianPhaseDerivative_le (a := 0) (b := -b₀) (by norm_num) a.val
  have hz (f : Phase → ℝ) : gaussianPhaseMul 0 f = f := by ext z; simp [gaussianPhaseMul]
  have hg (f : Phase → ℝ) : gaussianPhaseMul (-b₀) (gaussianPhaseMul b₀ f) = f := by
    funext z
    simp only [gaussianPhaseMul, ← mul_assoc, ← Real.rpow_add (stdMaxwellian_pos z.2),
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hSum : (∑ a, C a) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => hC a
  refine ⟨(∑ a, C a) * Fintype.card (Ix (I n n)),
    ENNReal.mul_ne_top hSum (ENNReal.natCast_ne_top _), fun f => ?_⟩
  have hNorm : phaseIntegerNorm n f ≤ Fintype.card (Ix (I n n)) *
      ‖smoothEnergyLinear (I n n) (fun _ => ℓ) f‖ₑ := by
    unfold phaseIntegerNorm
    calc
      _ ≤ ∑ _ : Ix (I n n), ‖smoothEnergyLinear (I n n) (fun _ => ℓ) f‖ₑ := by
        apply Finset.sum_le_sum
        intro a _
        have hZero : phaseBracketMul 0 (smoothPhaseDerivatives f a.val) =
            smoothPhaseDerivatives f a.val := by
          funext z
          simp only [phaseBracketMul, Real.rpow_zero, one_mul]
        rw [← hZero]
        exact weightedDerivative_eLpNorm_le hℓ f a
      _ = _ := by simp [nsmul_eq_mul]
  rw [mul_assoc, phaseIntegerNorm, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := hBound a (contDiff_gaussianPhaseMul b₀ f.property.1)
  rw [hz, hg] at h
  exact h.trans (mul_le_mul' le_rfl
    ((phaseIntegerNorm_mono a.property.1 f).trans hNorm))
/-- The (L₂) form in a single energy coordinate extends to the energy
space by the Gaussian estimate of Proposition 3.3. -/
private theorem exists_mixedFixedEnergyComponent {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) :
    ∃ F : FixedEnergy n ℓ →L[ℝ] FixedEnergy n ℓ →L[ℝ] ℝ,
      ∀ f h : S, F (smoothEnergyLinear (I n n) (fun _ => ℓ) f)
        (smoothEnergyLinear (I n n) (fun _ => ℓ) h) =
          FixedCollisionInput.second.energyComponentCore hK a.val ℓ f h := by
  let L := smoothEnergyLinear (I n n) (fun _ => ℓ)
  let B := FixedCollisionInput.second.energyComponentCore hK a.val ℓ
  obtain ⟨C, hC, hC'⟩ := hK.exists_weightedMixedDerivativePairing_le ℓ a.val
  obtain ⟨A, hA, hA'⟩ := exists_fixedEnergy_gaussian_le (n := n) hℓ
  have hCore (f h : S) : ‖B f h‖ ≤ (C * A).toReal * ‖L f‖ * ‖L h‖ := by
    let H := phaseBracketMul ℓ (smoothPhaseDerivatives h a.val)
    have h₁ := hC' f.property.1 (contDiff_phaseBracketMul ℓ
      (contDiff_smoothPhaseDerivatives h.property.1 a.val)) f.property.2
      (hasCompactSupport_phaseBracketMul ℓ
        (hasCompactSupport_smoothPhaseDerivatives h.property.2 a.val))
    rw [show phaseBracketMul ℓ H = _ from phaseBracketMul_twice ℓ
      (smoothPhaseDerivatives h a.val)] at h₁
    have h₂ := (phaseIntegerNorm_mono a.property.1 _).trans (hA' f)
    have h₃ := (eLpNorm_gaussianPhaseMul_le H).trans (weightedDerivative_eLpNorm_le le_rfl h a)
    have hPair := h₁.trans ((mul_le_mul' (mul_le_mul' le_rfl h₂) h₃).trans_eq
      (show C * (A * ‖L f‖ₑ) * ‖L h‖ₑ = C * A * ‖L f‖ₑ * ‖L h‖ₑ by rw [mul_assoc C A]))
    have hfin : C * A * ‖L f‖ₑ * ‖L h‖ₑ ≠ ⊤ := by finiteness
    dsimp only [B]
    rw [FixedCollisionInput.energyComponentCore_apply, norm_neg, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simpa only [ENNReal.toReal_mul, toReal_enorm, FixedCollisionInput.pairing,
      FixedCollisionInput.left, FixedCollisionInput.right, phaseBackgroundPairing,
      phaseMixedBackgroundPairing, velocityOnly] using ENNReal.toReal_mono hfin hPair
  have hd : DenseRange L := denseRange_smoothEnergyLinear _ antitone_const
  obtain ⟨F, _, hF⟩ := exists_extend_phaseCoreBilinear L L hd hd B ENNReal.toReal_nonneg hCore
  exact ⟨F, hF⟩
/-- A finite combination of the second linearized coordinate forms
remains continuous in the fixed-weight energy. -/
theorem exists_mixedFixedEnergyCombination {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (η : Ix (I n n) → ℝ) :
    ∃ F : FixedEnergy n ℓ →L[ℝ] FixedEnergy n ℓ →L[ℝ] ℝ,
      ∀ f h : S, F (smoothEnergyLinear (I n n) (fun _ => ℓ) f)
        (smoothEnergyLinear (I n n) (fun _ => ℓ) h) =
          ∑ a : Ix (I n n),
            η a * FixedCollisionInput.second.energyComponentCore hK a.val ℓ f h := by
  choose F hF using fun a : Ix (I n n) => exists_mixedFixedEnergyComponent hK hℓ a
  exact ⟨∑ a, η a • F a, fun f h => by simp only [sum_apply, smul_apply, smul_eq_mul, hF]⟩
/-- The full second linearized operator acts continuously in the fixed-weight energy.
Its tested action is the sum of the paper's differentiated pairings on smooth fields. -/
theorem exists_mixedFixedEnergyForm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ F : FixedEnergy n ℓ →L[ℝ] FixedEnergy n ℓ →L[ℝ] ℝ,
      ∀ f h : S, F (smoothEnergyLinear (I n n) (fun _ => ℓ) f)
        (smoothEnergyLinear (I n n) (fun _ => ℓ) h) =
          ∑ a : Ix (I n n), FixedCollisionInput.second.energyComponentCore hK a.val ℓ f h := by
  simpa only [one_mul] using exists_mixedFixedEnergyCombination hK hℓ
    (fun _ : Ix (I n n) => (1 : ℝ))
end KineticTheory.Boltzmann.AMUXY.AA
