import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.MixedCancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.MixedCutoffSplitting
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.MixedExtension

/-! # The Gaussian-weighted mixed pairing in (4.6)

Estimate (4.6) in the proof of Proposition 4.5 of [AMUXY12] reads
`|(T(f, ∂^{β₁} μ^{1/2}, ∂^{β₂} μ^{1/2}), h)| ≲ ‖μ^{1/103} f‖_{L²} ‖μ^{1/103} h‖_{L²}`. This file
proves it for every pair of Maxwellian derivatives, with the norm `mixedGaussianNorm` of
Lemma 2.15. At a positive cutoff the pairing splits (`MixedCutoffSplitting`) into an even
remainder, bounded in `MixedEvenEstimate`, and a scalar cancellation term, bounded in
`MixedCancellationEstimate`; both bounds are uniform in the cutoff, which is then removed.

## Main definitions

* `IsPowerLawNonCutoff.mixedBackgroundPairingSchwartz`: the pairing as a bilinear map on Schwartz
  functions.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_mixedBackgroundPairing_le`: the bound (4.6).
* `IsPowerLawNonCutoff.exists_continuous_mixedBackgroundPairing`: the continuous extension to the
  Gaussian-weighted `L²` space, agreeing with the pairing on Schwartz functions.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Filter PDEResLib
open scoped ENNReal Topology SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- The two Gaussian-weighted (L^2) factors of (4.6), with independently
differentiated Maxwellians on the incoming and outgoing factors:
`|(T(f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), g)| ≤ C ‖μ^{1/103} f‖_{L²} ‖μ^{1/103} g‖_{L²}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_mixedBackgroundPairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E₂) f (maxwellianDerivative E₁) g‖ₑ ≤
        C * mixedGaussianNorm f * mixedGaussianNorm g := by
  obtain ⟨J, hJ, hk, hkin, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC, hEven⟩ := hJ.exists_lintegral_mixedEvenIntegrand_le hk hkin E₁ E₂
  obtain ⟨D, hD, hCancel⟩ := hJ.exists_mixedBackgroundCancellation_le E₁ E₂
  obtain ⟨A, hA, hm, hd⟩ := exists_maxwellianDerivative_bounds E₂
  refine ⟨C + D, by finiteness, fun f g => ?_⟩
  let m₁ := maxwellianDerivative E₁
  let m₂ := maxwellianDerivative E₂
  have ht := hJ.tendsto_testedCollisionT_cutoff m₂ f m₁ g hA hm hd
  change ‖backgroundCollisionPairing K m₂ f m₁ g‖ₑ ≤ _
  rw [show backgroundCollisionPairing K m₂ f m₁ g = backgroundCollisionPairing J m₂ f m₁ g by
    simp only [backgroundCollisionPairing, he]]
  apply le_of_tendsto ht.enorm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [hJ.testedMixedCollision_cutoff_eq hk hkin hε' E₁ E₂ f g]
  refine (enorm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (by rw [add_mul, add_mul]))
  · exact (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono' (collisionMeasure_angularTruncation_le J ε) le_rfl).trans
        (hEven f.continuous.measurable g.continuous.measurable))
  · exact hCancel ε hε'.le f.continuous.measurable g.continuous.measurable

/-- The polarized mixed form on the common Schwartz core:
`(f, g) ↦ (T(f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), g)` as a bilinear map. -/
def NonCutoff.IsPowerLawNonCutoff.mixedBackgroundPairingSchwartz
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E₁ E₂ : List V) : S →ₗ[ℝ] S →ₗ[ℝ] ℝ := by
  let m₁ := maxwellianDerivative E₁
  let m₂ := maxwellianDerivative E₂
  let B (f g : S) := backgroundCollisionPairing K m₂ f m₁ g
  let I (f g : S) := backgroundCollisionIntegrand m₂ f m₁ g
  have hi (f g : S) : Integrable (I f g) K.collisionMeasure := by
    obtain ⟨A, hA, hm, hd⟩ := exists_maxwellianDerivative_bounds E₂
    exact hK.integrable_backgroundCollisionIntegrand_schwartz m₂ f m₁ g hA hm hd
  refine LinearMap.mk₂ ℝ B (fun f f' g => ?_) (fun a f g => ?_)
    (fun f g g' => ?_) (fun a f g => ?_)
  · have he : I (f + f') g = I f g + I f' g := by
      funext x
      simp only [I, backgroundCollisionIntegrand, perturbationInputDifference, add_apply,
        Pi.add_apply]
      ring
    change (1 / 2 : ℝ) * ∫ x, I (f + f') g x ∂K.collisionMeasure = _
    rw [he, integral_add' (hi f g) (hi f' g)]
    exact mul_add _ _ _
  · have he : I (a • f) g = fun x => a * I f g x := by
      funext x
      simp only [I, backgroundCollisionIntegrand, perturbationInputDifference, smul_apply,
        smul_eq_mul]
      ring
    change (1 / 2 : ℝ) * ∫ x, I (a • f) g x ∂K.collisionMeasure = _
    rw [he, integral_const_mul]
    change (1 / 2 : ℝ) * (a * ∫ x, I f g x ∂K.collisionMeasure) =
      a * ((1 / 2 : ℝ) * ∫ x, I f g x ∂K.collisionMeasure)
    ring
  · have he : I f (g + g') = I f g + I f g' := by
      funext x
      simp only [I, backgroundCollisionIntegrand, backgroundTestDifference, add_apply,
        Pi.add_apply]
      ring
    change (1 / 2 : ℝ) * ∫ x, I f (g + g') x ∂K.collisionMeasure = _
    rw [he, integral_add' (hi f g) (hi f g')]
    exact mul_add _ _ _
  · have he : I f (a • g) = fun x => a * I f g x := by
      funext x
      simp only [I, backgroundCollisionIntegrand, backgroundTestDifference, smul_apply,
        smul_eq_mul]
      ring
    change (1 / 2 : ℝ) * ∫ x, I f (a • g) x ∂K.collisionMeasure = _
    rw [he, integral_const_mul]
    change (1 / 2 : ℝ) * (a * ∫ x, I f g x ∂K.collisionMeasure) =
      a * ((1 / 2 : ℝ) * ∫ x, I f g x ∂K.collisionMeasure)
    ring

local notation "X" => Lp ℝ 2 (volume : Measure V)

/-- The full continuous form (4.6) for every pair of Maxwellian
derivatives. The norm is the Gaussian weighted velocity norm of §2. The continuous bilinear form
`L` on `L²` satisfies `L(μ^{1/103} f, μ^{1/103} g) = (T(f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), g)` for
Schwartz `f, g`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_continuous_mixedBackgroundPairing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E₁ E₂ : List V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : X →L[ℝ] X →L[ℝ] ℝ,
      (∀ u v, ‖L u v‖ ≤ C * ‖u‖ * ‖v‖) ∧
      ∀ f g : S, L (mixedGaussianSchwartzToLp f) (mixedGaussianSchwartzToLp g) =
        backgroundCollisionPairing K (maxwellianDerivative E₂) f (maxwellianDerivative E₁) g := by
  obtain ⟨C, hC, h⟩ := hK.exists_enorm_mixedBackgroundPairing_le E₁ E₂
  obtain ⟨L, hL, hL'⟩ := exists_continuous_mixed_pairing_of_bound
    (hK.mixedBackgroundPairingSchwartz E₁ E₂) hC h
  exact ⟨C.toReal, ENNReal.toReal_nonneg, L, hL, hL'⟩

end KineticTheory.Boltzmann
