import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.ParticleFormExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.WeightedMixedDerivative

/-!
# The second linearized operator on the weighted energy space

Proposition 4.5 of the paper (p. 977) bounds the second linearized operator with weights and mixed
derivatives: `|(W^l ∂^α_β L₂ f, h)| ≤ ‖μ^{1/104} f‖_{H^{|α|+|β|}} ‖μ^{1/104} h‖_{L²}`. This file
extends the smooth-core estimate of `WeightedMixedDerivative` to the weighted energy space `H^N_ℓ`,
coordinate by coordinate. The Gaussian factors absorb every polynomial weight, so the bound uses
only the ordinary energy norm; it is the source estimate for `−L₂ f` in the local existence argument
of Section 5.1.

## Main results

* `eLpNorm_gaussianPhaseMul_le`: multiplication by the Gaussian factor is contractive in `L²`.
* `exists_phaseIntegerNorm_gaussian_le`: the Gaussian-weighted integer Sobolev norm is controlled by
  the weighted energy.
* `IsPowerLawNonCutoff.exists_mixedEnergyComponentForm`: Proposition 4.5 in one energy coordinate,
  as a continuous bilinear form.
* `IsPowerLawNonCutoff.exists_mixedEnergyForm`: the sum over all energy coordinates.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "b₀" => (1 / 104 : ℝ)

/-- The Gaussian factor in Proposition 4.5 has supremum at most one. -/
theorem eLpNorm_gaussianPhaseMul_le (f : Phase → ℝ) :
    eLpNorm (gaussianPhaseMul b₀ f) 2 volume ≤ eLpNorm f 2 volume := by
  apply eLpNorm_mono_ae
  exact Eventually.of_forall fun z => by
    have hμ := stdMaxwellian_pos z.2
    have h := Real.rpow_le_one hμ.le (by
      rw [stdMaxwellian_def]
      apply mul_le_one₀
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
          (by norm_num)
      · exact Real.exp_nonneg _
      · exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖z.2‖]))
        (by norm_num : 0 ≤ b₀)
    rw [gaussianPhaseMul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hμ.le _)]
    simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (f z))

/-- The Gaussian-weighted integer derivative norm is bounded by the
weighted Sobolev energy of the input. -/
theorem exists_phaseIntegerNorm_gaussian_le {K : CollisionKernel 3}
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : MixedDerivativeGraph K n ρ ℓ) {f : Phase → ℝ},
      ContDiff ℝ ∞ f →
      (∀ a : Ix (derivativeOrders n n), mixedWeightedComponent u.toEnergy a.val 0 =ᵐ[volume]
        phaseBracketMul 0 (smoothPhaseDerivatives f a.val)) →
      phaseIntegerNorm n (gaussianPhaseMul b₀ f) ≤ C * ‖u.toEnergy‖ₑ := by
  choose C hC hBound using fun a : Ix (derivativeOrders n n) =>
    exists_enorm_gaussianPhaseDerivative_le (a := 0) (b := -b₀) (by norm_num) a.val
  have hz (f : Phase → ℝ) : gaussianPhaseMul 0 f = f := by ext z; simp [gaussianPhaseMul]
  have hg (f : Phase → ℝ) : gaussianPhaseMul (-b₀) (gaussianPhaseMul b₀ f) = f := by
    funext z
    simp only [gaussianPhaseMul, ← mul_assoc, ← Real.rpow_add (stdMaxwellian_pos z.2),
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hw (f : Phase → ℝ) : phaseBracketMul 0 f = f := by ext z; simp [phaseBracketMul]
  have hSum : (∑ a, C a) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => hC a
  refine ⟨(∑ a, C a) * Fintype.card (Ix (derivativeOrders n n)),
    ENNReal.mul_ne_top hSum (ENNReal.natCast_ne_top _),
    fun u {f} hf he => ?_⟩
  have hu : phaseIntegerNorm n f ≤ Fintype.card (Ix (derivativeOrders n n)) *
      ‖u.toEnergy‖ₑ := by
    unfold phaseIntegerNorm
    calc
      _ ≤ ∑ _a : Ix (derivativeOrders n n), ‖u.toEnergy‖ₑ := by
        apply Finset.sum_le_sum
        intro a _
        have hv : (velocityOrder a.val : ℝ) ≤ n := by exact_mod_cast a.property.2
        have hp := mul_nonneg hρ (sub_nonneg.mpr (hv.trans hℓ))
        have hNorm := congrArg (fun g : Phase → ℝ => eLpNorm g 2 volume)
          (hw (smoothPhaseDerivatives f a.val))
        rw [← hNorm]
        exact enorm_phaseBracketMul_smoothPhaseDerivatives_le u f a (he a) hp
      _ = _ := by simp [nsmul_eq_mul]
  rw [mul_assoc, phaseIntegerNorm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  have h := hBound a (contDiff_gaussianPhaseMul b₀ hf)
  rw [hz, hg] at h
  exact h.trans (mul_le_mul' le_rfl
    ((phaseIntegerNorm_mono a.property.1 f).trans hu))

/-- The second linearized form tested in a weighted phase energy coordinate.
Proposition 4.5 gives continuity in the ordinary energy factors. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_mixedEnergyComponentForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u v, ‖F u v‖ ≤ C * ‖u.toEnergy‖ * ‖v.toEnergy‖) ∧
      ∀ f h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ h) =
        FixedCollisionInput.second.energyComponentCore hK a.val
          (ρ * polynomialWeightExponent ℓ a.val) f h := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  let L := hK.smoothGraphLinear n ρ ℓ
  let B := FixedCollisionInput.second.energyComponentCore hK a.val p
  obtain ⟨C, hC, hC'⟩ := hK.exists_weightedMixedDerivativePairing_le p a.val
  obtain ⟨A, hA, hA'⟩ := exists_phaseIntegerNorm_gaussian_le (K := K) hρ hℓ
  have hCore (f h : S) : ‖B f h‖ ≤ (C * A).toReal * ‖(L f).toEnergy‖ *
      ‖(L h).toEnergy‖ := by
    let H := phaseBracketMul p (smoothPhaseDerivatives h a.val)
    have h₁ := hC' f.property.1 (contDiff_phaseBracketMul p
      (contDiff_smoothPhaseDerivatives h.property.1 a.val)) f.property.2
      (hasCompactSupport_phaseBracketMul p
        (hasCompactSupport_smoothPhaseDerivatives h.property.2 a.val))
    rw [show phaseBracketMul p H = _ from phaseBracketMul_twice p
      (smoothPhaseDerivatives h a.val)] at h₁
    have h₂ := hA' (L f) f.property.1 (fun b => (hK.smoothGraphLinear_spec n ρ ℓ f).2 b 0)
    have h₃ := (eLpNorm_gaussianPhaseMul_le H).trans
      (enorm_phaseBracketMul_smoothPhaseDerivatives_le (L h) h a
        ((hK.smoothGraphLinear_spec n ρ ℓ h).2 a p) le_rfl)
    have hPair := h₁.trans ((mul_le_mul' (mul_le_mul' le_rfl
      ((phaseIntegerNorm_mono a.property.1 _).trans h₂)) h₃).trans_eq
        (show C * (A * ‖(L f).toEnergy‖ₑ) * ‖(L h).toEnergy‖ₑ =
          C * A * ‖(L f).toEnergy‖ₑ * ‖(L h).toEnergy‖ₑ by rw [mul_assoc C A]))
    have hfin : C * A * ‖(L f).toEnergy‖ₑ * ‖(L h).toEnergy‖ₑ ≠ ⊤ := by finiteness
    dsimp only [B]
    rw [FixedCollisionInput.energyComponentCore_apply, norm_neg, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simpa only [ENNReal.toReal_mul, toReal_enorm, FixedCollisionInput.pairing,
      FixedCollisionInput.left, FixedCollisionInput.right, phaseBackgroundPairing,
      phaseMixedBackgroundPairing, velocityOnly] using ENNReal.toReal_mono hfin hPair
  have hL := hK.denseRange_smoothGraphLinear hsoft n hρ ℓ
  obtain ⟨F, _, hF⟩ := exists_extend_phaseCoreBilinear L L hL hL B
    ENNReal.toReal_nonneg (fun f h => (hCore f h).trans (by
      gcongr <;> exact PhaseDissipationSpace.norm_toEnergy_le _))
  refine ⟨(C * A).toReal, ENNReal.toReal_nonneg, F, ?_, hF⟩
  have hE := (PhaseDissipationSpace.toEnergy (K := K)
    (I := derivativeOrders n n)
    (weight := ContinuousWeight.bracketRpow (Vel 3) ∘
      (fun a => ρ * polynomialWeightExponent ℓ a))).continuous
  have hClosed : IsClosed {z : MixedDerivativeGraph K n ρ ℓ × MixedDerivativeGraph K n ρ ℓ |
      ‖F z.1 z.2‖ ≤ (C * A).toReal * ‖z.1.toEnergy‖ * ‖z.2.toEnergy‖} :=
    isClosed_le ((F.continuous.comp continuous_fst).clm_apply continuous_snd).norm
      (((hE.comp continuous_fst).norm.const_mul _).mul (hE.comp continuous_snd).norm)
  intro u v
  exact (hL.prodMap hL).induction_on (p := fun z =>
    ‖F z.1 z.2‖ ≤ (C * A).toReal * ‖z.1.toEnergy‖ * ‖z.2.toEnergy‖)
    (u, v) hClosed fun (f, h) => by
      change ‖F (L f) (L h)‖ ≤ (C * A).toReal * ‖(L f).toEnergy‖ * ‖(L h).toEnergy‖
      rw [hF]
      exact hCore f h

/-- Proposition 4.5 summed over the phase energy coordinates. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_mixedEnergyForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] ℝ,
      (∀ u v, ‖F u v‖ ≤ C * ‖u.toEnergy‖ * ‖v.toEnergy‖) ∧
      ∀ f h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ h) =
        ∑ a : Ix (derivativeOrders n n), FixedCollisionInput.second.energyComponentCore hK a.val
          (ρ * polynomialWeightExponent ℓ a.val) f h := by
  choose C hC F hBound hF using fun a : Ix (derivativeOrders n n) =>
    hK.exists_mixedEnergyComponentForm hsoft hρ hℓ a
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ => hC a), ∑ a, F a,
    fun u v => ?_, fun f h => by simp only [sum_apply, hF]⟩
  simp only [sum_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => hBound a u v))

end KineticTheory.Boltzmann.AMUXY.JFA
