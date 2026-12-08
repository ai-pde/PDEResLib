import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.WeightedMixedVelocity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.GaussianPhaseDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.SliceSobolevNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.WeightedPhaseTermBounds

/-! # Gaussian-weighted phase estimates for the second linearized term

This file proves the phase form of Proposition 4.5 in [AMUXY12] for a single Leibniz term. With
the second input of `T` a Maxwellian derivative and the background another one, the pairing

  `∫_x (T(f(x, ·), ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), ⟨v⟩^ℓ h(x, ·)) dx`

is bounded by `‖μ^{1/103} f‖_{L²} ‖μ^{1/104} h‖_{L²}` (the velocity estimate (4.6), integrated in
`x` with Cauchy–Schwarz). The polynomial weight `⟨v⟩^ℓ` on the test is absorbed by the small loss
from `μ^{1/103}` to `μ^{1/104}`. Combined with `GaussianPhaseDerivative`, a phase derivative `∂^j f`
costs `phaseIntegerNorm |j| (μ^{1/104} f)`, the integer Sobolev norm of Proposition 4.5.

## Main definitions

* `AMUXY.JFA.phaseMixedBackgroundPairing K E₁ E₂ f h`: the pairing displayed above (without the
  weight).

## Main results

* `IsPowerLawNonCutoff.exists_weightedPhaseMixedPairing_le`: the weighted `L²` bound.
* `IsPowerLawNonCutoff.exists_weightedPhaseMixedDerivative_le`: the bound for `∂^j f` by
  `phaseIntegerNorm |j| (μ^{1/104} f) ‖μ^{1/104} h‖_{L²}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "a₀" => (1 / 103 : ℝ)
local notation "b₀" => (1 / 104 : ℝ)

/-- The common mixed phase pairing with both fixed Maxwellians
differentiated in velocity: `∫_x (T(f(x, ·), ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), h(x, ·)) dx`. -/
def AMUXY.JFA.phaseMixedBackgroundPairing (K : CollisionKernel 3) (E₁ E₂ : List V)
    (f h : Phase → ℝ) : ℝ :=
  ∫ x : V, backgroundCollisionPairing K (maxwellianDerivative E₂)
    (fun v => f (x, v)) (maxwellianDerivative E₁) (fun v => h (x, v))

/-- Cauchy–Schwarz in `x` for nonnegative profiles: `∫ f g ≤ ‖f‖_{L²} ‖g‖_{L²}`. -/
private theorem AMUXY.JFA.eLpNorm_two_mul_profile_le {f g : V → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    (∫⁻ x : V, f x * g x) ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
    Real.HolderConjugate.two_two hf hg
  have hRoot (F : V → ℝ≥0∞) : (∫⁻ x : V, F x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm F 2 volume := by
    simp only [ENNReal.rpow_two, ← eLpNorm_ennreal_two_sq]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [hRoot, Pi.mul_apply] using h

/-- The spatially integrated bound (4.6) with an arbitrary polynomial
output weight, paid for by a small loss of Gaussian exponent:
`|∫_x (T(f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), ⟨v⟩^ℓ h) dx|` is at most
`C ‖μ^{1/103} f‖_{L²} ‖μ^{1/104} h‖_{L²}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseMixedPairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖phaseMixedBackgroundPairing K E₁ E₂ f (phaseBracketMul ℓ h)‖ₑ ≤
        C * eLpNorm (gaussianPhaseMul a₀ f) 2 volume * eLpNorm (gaussianPhaseMul b₀ h) 2 volume
          := by
  obtain ⟨A, hA, hP⟩ := hK.exists_enorm_mixedBackgroundPairing_le E₁ E₂
  obtain ⟨B, hB, hW⟩ := exists_mixedGaussianNorm_weight_le ℓ
  refine ⟨A * B, by finiteness, fun {f h} hf hh hfc hhc => ?_⟩
  let F := gaussianPhaseMul a₀ f
  let H := gaussianPhaseMul b₀ h
  let P (x : V) := backgroundCollisionPairing K (maxwellianDerivative E₂)
    (fun v => f (x, v)) (maxwellianDerivative E₁) (fun v => phaseBracketMul ℓ h (x, v))
  let N := velocityL2Profile
  have hPoint (x : V) : ‖P x‖ₑ ≤ (A * B) * (N F x * N H x) := by
    let f₀ := smoothVelocitySlice f hf hfc x
    let h₀ := smoothVelocitySlice h hh hhc x
    have hW₀ : (weightedSchwartzCLM ℓ h₀ : V → ℝ) = fun v => phaseBracketMul ℓ h (x, v) := by
      funext v
      rw [weightedSchwartzCLM_apply]
      rfl
    have hF₀ : mixedGaussianNorm f₀ = N F x := rfl
    have hH₀ : (gaussianLocalized b₀ (by norm_num) h₀ : V → ℝ) = fun v => H (x, v) :=
      funext fun v => gaussianLocalized_apply b₀ _ h₀ v
    have hq := hW h₀
    rw [hH₀] at hq
    change mixedGaussianNorm (weightedSchwartzCLM ℓ h₀) ≤ B * N H x at hq
    have hP₀ := hP f₀ (weightedSchwartzCLM ℓ h₀)
    rw [hW₀, hF₀] at hP₀
    change ‖P x‖ₑ ≤ A * N F x * mixedGaussianNorm (fun v => phaseBracketMul ℓ h (x, v)) at hP₀
    rw [← hW₀] at hP₀
    exact hP₀.trans ((mul_le_mul' le_rfl hq).trans_eq (by ac_rfl))
  have hFm : Measurable F := (contDiff_gaussianPhaseMul a₀ hf).continuous.measurable
  have hHm : Measurable H := (contDiff_gaussianPhaseMul b₀ hh).continuous.measurable
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hPoint).trans ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA hB), mul_assoc (A * B)]
  have hs := eLpNorm_two_mul_profile_le
    (measurable_velocityL2Profile hFm).aemeasurable (measurable_velocityL2Profile hHm).aemeasurable
  rw [eLpNorm_velocityL2Profile hFm, eLpNorm_velocityL2Profile hHm] at hs
  exact mul_le_mul' le_rfl hs

/-- A single mixed Leibniz term is controlled by the Gaussian-weighted
integer Sobolev norm in Proposition 4.5: with `∂^j f` as first input,
`|…| ≤ C phaseIntegerNorm |j| (μ^{1/104} f) ‖μ^{1/104} h‖_{L²}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseMixedDerivative_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (E₁ E₂ : List V) (j : PhaseMultiIndex 3 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖phaseMixedBackgroundPairing K E₁ E₂ (smoothPhaseDerivatives f j) (phaseBracketMul ℓ h)‖ₑ ≤
        C * phaseIntegerNorm (∑ i, j i) (gaussianPhaseMul b₀ f) *
          eLpNorm (gaussianPhaseMul b₀ h) 2 volume := by
  obtain ⟨A, hA, hP⟩ := hK.exists_weightedPhaseMixedPairing_le ℓ E₁ E₂
  obtain ⟨B, hB, hG⟩ := exists_enorm_gaussianPhaseDerivative_le (a := a₀) (b := b₀) (by norm_num) j
  refine ⟨A * B, by finiteness, fun {f h} hf hh hfc hhc => ?_⟩
  have hb := hP (contDiff_smoothPhaseDerivatives hf j) hh
    (hasCompactSupport_smoothPhaseDerivatives hfc j) hhc
  exact hb.trans ((mul_le_mul' (mul_le_mul' le_rfl (hG hf)) le_rfl).trans_eq (by ac_rfl))

end KineticTheory.Boltzmann
