import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.GaussianDerivativeTransfer
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.MixedBackgroundPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.VelocityIntegerSobolev
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # The weighted mixed linearized velocity estimate of Proposition 4.5

This file proves the velocity form of Proposition 4.5 in [AMUXY12] for one Leibniz term: for a
word `D` of velocity directions and Maxwellian derivatives `∂^{E₁} μ^{1/2}`, `∂^{E₂} μ^{1/2}`,

  `|(T(∂^D f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), ⟨v⟩^ℓ h)|`
  `  ≤ C ‖μ^{1/104} f‖_{H^{|D|}} ‖μ^{1/104} h‖_{L²}`.

It combines the bound (4.6) of `MixedBackgroundPairing` with the absorption of the polynomial
weight by the loss from `μ^{1/103}` to `μ^{1/104}`, and with the transfer of derivatives of
`GaussianDerivativeTransfer`.

## Main results

* `AMUXY.JFA.exists_mixedGaussianNorm_weight_le`: `‖μ^{1/103} ⟨v⟩^ℓ h‖_{L²} ≤ C ‖μ^{1/104} h‖_{L²}`.
* `IsPowerLawNonCutoff.exists_weighted_mixedVelocityTerm_le`: the estimate displayed above.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open PDEResLib MeasureTheory
open scoped ENNReal SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "B[" s ", " g "]" =>
  (BesselPotentialSpace.ofSchwartz (SchwartzMap.postcompCLM Complex.ofRealCLM (g : S)) :
    BesselPotentialSpace V ℂ s 2)
local notation "M" => stdMaxwellian 3
local notation "a₀" => (1 / 103 : ℝ)
local notation "b₀" => (1 / 104 : ℝ)
local notation "U" => gaussianLocalized b₀ (by norm_num)

/-- A small loss of Gaussian exponent absorbs any polynomial weight on
the velocity test in (4.6): `‖μ^{1/103} ⟨v⟩^ℓ h‖_{L²} ≤ C ‖μ^{1/104} h‖_{L²}`. -/
theorem AMUXY.JFA.exists_mixedGaussianNorm_weight_le (ℓ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : S,
      mixedGaussianNorm (weightedSchwartzCLM ℓ h) ≤ C * eLpNorm (U h : V → ℝ) 2 volume := by
  let φ := weightedSchwartzCLM ℓ (stdMaxwellianPowerRealSchwartz 3 (a₀ - b₀) (by norm_num))
  let C := SchwartzMap.seminorm ℝ 0 0 φ
  have hC : 0 ≤ C := apply_nonneg _ _
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun h => ?_⟩
  unfold mixedGaussianNorm
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (U h).continuous.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun v => ?_
  have he : M v ^ a₀ * weightedSchwartzCLM ℓ h v = φ v * U h v := by
    simp only [φ, weightedSchwartzCLM_apply, stdMaxwellianPowerRealSchwartz_apply,
      gaussianLocalized_apply]
    rw [mul_assoc (bracket v ^ ℓ), ← mul_assoc (M v ^ (a₀ - b₀)),
      ← Real.rpow_add (stdMaxwellian_pos v), sub_add_cancel]
    ring
  rw [he, enorm_mul]
  have hφ : ‖φ v‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ φ v)
  exact mul_le_mul' hφ le_rfl

/-- A single term of the differentiated mixed force paired with a
weighted test, using the Gaussian Sobolev norm of the source field: the pairing of
`T(∂^D f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2})` with `⟨v⟩^ℓ h` is at most
`C ‖μ^{1/104} f‖_{H^{|D|}} ‖μ^{1/104} h‖_{L²}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weighted_mixedVelocityTerm_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (D E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f h : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E₂)
        (D.foldr (fun e u => ∂_{e} u) f : S) (maxwellianDerivative E₁)
        (weightedSchwartzCLM ℓ h)‖ₑ ≤
        C * ‖B[D.length, U f]‖ₑ * eLpNorm (U h : V → ℝ) 2 volume := by
  obtain ⟨C, hC, hC'⟩ := hK.exists_enorm_mixedBackgroundPairing_le E₁ E₂
  obtain ⟨A, hA, hA'⟩ := exists_gaussianLocalized_lineDeriv_le
    (a := a₀) (b := b₀) (by norm_num) (by norm_num) D 0
  obtain ⟨B₀, hB₀, hB'⟩ := exists_mixedGaussianNorm_weight_le ℓ
  refine ⟨C * A * B₀, by finiteness, fun f h => ?_⟩
  let g := D.foldr (fun e u => ∂_{e} u) f
  have he : mixedGaussianNorm g = ‖B[0, gaussianLocalized a₀ (by norm_num) g]‖ₑ := by
    rw [enorm_velocityBessel_zero, mixedGaussianNorm]
    exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun v =>
      (gaussianLocalized_apply a₀ (by norm_num) g v).symm)
  have hF : mixedGaussianNorm g ≤ A * ‖B[D.length, U f]‖ₑ := by
    rw [he]
    exact (hA' f).trans_eq (congrArg (fun r : ℝ => A * ‖B[r, U f]‖ₑ)
      (zero_add (D.length : ℝ)))
  exact (hC' g (weightedSchwartzCLM ℓ h)).trans
    ((mul_le_mul' (mul_le_mul' le_rfl hF) (hB' h)).trans_eq (by ac_rfl))

end KineticTheory.Boltzmann
