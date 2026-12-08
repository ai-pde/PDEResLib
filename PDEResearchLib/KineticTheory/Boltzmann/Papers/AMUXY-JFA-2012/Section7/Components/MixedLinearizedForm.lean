import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.LinearizedCore

/-! # The second differentiated linearized form on independent tests

This file is the analogue of `LinearizedCore.lean` for the second linearized part `L₂ = -Γ(·, √μ)`,
the term `K₅` of (6.12). Here the fixed Maxwellian sits in the second input. The form is bounded by
the energy (not the dissipation) of its input and the plain `L²` norm of the test, as in Proposition
4.5 (p. 977).

## Main result

* `IsPowerLawNonCutoff.exists_mixedDerivativeForm`: the continuous extension to the weighted graph
  times the order-zero graph.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph

/-- Proposition 4.5 bounds the second differentiated core form by the weighted energy of its input
and the ordinary `L²` norm of the independent test. -/
private theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_mixedDerivativeCore_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) :
    let p := ρ * polynomialWeightExponent ℓ a.val
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖FixedCollisionInput.second.derivativeComponentCore hK a.val p f h‖ ≤
        C * ‖(hK.smoothGraphLinear n ρ ℓ f).toEnergy‖ *
          ‖(hK.smoothGraphLinear 0 0 0 h).toEnergy‖ := by
  intro p
  obtain ⟨A, hA, hA'⟩ := exists_phaseIntegerNorm_gaussian_le (K := K) hρ hℓ
  obtain ⟨C, hC, hC'⟩ := hK.exists_weightedMixedDerivativePairing_le p a.val
  refine ⟨(C * A).toReal, ENNReal.toReal_nonneg, fun f h => ?_⟩
  let u := hK.smoothGraphLinear n ρ ℓ f
  let v := hK.smoothGraphLinear 0 0 0 h
  let b : Ix (derivativeOrders 0 0) := plainZeroIndex
  have hb := smoothL2Profile_le b (p := 0) (by simp) v h.property.1
    (hK.smoothGraphLinear_spec 0 0 0 h).2
  have he : (phaseBracketMul 0 (smoothPhaseDerivatives h b.val)) = (h : Phase → ℝ) := by
    change phaseBracketMul 0 (smoothPhaseDerivatives h 0) = _
    rw [smoothPhaseDerivatives_zero]
    funext z
    simp [phaseBracketMul]
  rw [he] at hb
  change eLpNorm (velocityL2Profile (h : Phase → ℝ)) 2 volume ≤ ‖v.toEnergy‖ₑ at hb
  rw [eLpNorm_velocityL2Profile h.property.1.continuous.measurable] at hb
  have hPair := hC' f.property.1 h.property.1 f.property.2 h.property.2
  have hu := hA' u f.property.1 (fun c => (hK.smoothGraphLinear_spec n ρ ℓ f).2 c 0)
  have hUpper := (hPair.trans (mul_le_mul' (mul_le_mul' le_rfl
    ((phaseIntegerNorm_mono a.property.1 _).trans hu))
    ((eLpNorm_gaussianPhaseMul_le h).trans hb))).trans_eq
      (show C * (A * ‖u.toEnergy‖ₑ) * ‖v.toEnergy‖ₑ =
        C * A * ‖u.toEnergy‖ₑ * ‖v.toEnergy‖ₑ by rw [mul_assoc C A])
  have hFin : C * A * ‖u.toEnergy‖ₑ * ‖v.toEnergy‖ₑ ≠ ⊤ := by finiteness
  rw [FixedCollisionInput.derivativeComponentCore_apply, norm_neg, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  simpa only [ENNReal.toReal_mul, toReal_enorm, FixedCollisionInput.pairing,
    FixedCollisionInput.left, FixedCollisionInput.right, phaseBackgroundPairing,
    phaseMixedBackgroundPairing, velocityOnly] using ENNReal.toReal_mono hFin hUpper

/-- The second differentiated linearized form, for `L₂ = -Γ(·, √μ)`, acts continuously on an
independent order-zero collision test. It extends `derivativeComponentCore` for the second side. The
bilinear form extends from the dense smooth core by the bound `exists_mixedDerivativeCore_le`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_mixedDerivativeForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ F : W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ, ∀ f h : S,
      F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val
          (ρ * polynomialWeightExponent ℓ a.val) f h := by
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  obtain ⟨C, hC, hB⟩ := hK.exists_mixedDerivativeCore_le hρ hℓ a
  obtain ⟨F, _, hf⟩ := exists_extend_phaseCoreBilinear L L₀
    (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ)
    (hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0)
    (FixedCollisionInput.second.derivativeComponentCore hK a.val
      (ρ * polynomialWeightExponent ℓ a.val))
    hC (fun f h => (hB f h).trans (by gcongr <;> apply PhaseDissipationSpace.norm_toEnergy_le))
  exact ⟨F, hf⟩

end KineticTheory.Boltzmann.AMUXY.JFA
