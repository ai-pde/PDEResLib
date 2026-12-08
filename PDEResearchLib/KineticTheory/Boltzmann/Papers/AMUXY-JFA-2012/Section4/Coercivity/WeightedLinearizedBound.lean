import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.LocalizedWeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundUpperBounds

/-! # Weighted off-diagonal estimates for the first linearized term

For `β ≠ 0` the proof of Proposition 4.8 in [AMUXY12] expands
`∂_β L₁(g) = L₁(∂_β g) + ∑_{|β₁| < |β|} C T(∂^{β₂} μ^{1/2}, ∂^{β₁} g, ∂^{β₃} μ^{1/2})` and bounds
the off-diagonal terms tested against `W^{2ℓ} ∂_β g` by lower-order weighted dissipation norms.
This file proves the velocity estimate for one such term:

  `|(T(∂^{E₁} μ^{1/2}, g, ∂^{E₂} μ^{1/2}), W^ℓ h)| ≤ C |||W^ℓ g||| |||h|||`,  `W^ℓ = ⟨v⟩^ℓ`.

The weight is first commuted past `T`, using the commutator estimate with a fixed Gaussian first
input; the commutator costs only weighted `L²` norms of `g`, which the non-isotropic norm of
`W^ℓ g` controls (Proposition 2.2).

## Main results

* `AMUXY.JFA.le_weightedDissipation`: `‖g‖_{L²_{p/2}} ≤ D^{1/2} |||W^ℓ g|||` for
  `p ≤ γ + 2s + 2ℓ`.
* `IsPowerLawNonCutoff.exists_enorm_weightedLinearizedCommutator_le`: the commutator bound.
* `IsPowerLawNonCutoff.exists_enorm_weightedLinearizedPairing_le`: the full off-diagonal bound.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "J(" K ", " f ")" => nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
local notation "L(" p ", " f ")" => weightedVelocityEnergy p f ^ (1 / 2 : ℝ)
local notation "W" => weightedSchwartzCLM
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)

/-- The weighted L² factor of the commutator is controlled by the
weighted dissipation at any admissible lower exponent: if
`‖u‖²_{L²_{(γ+2s)/2}} ≤ D |||u|||²` for all measurable `u`, then
`‖g‖_{L²_{p/2}} ≤ D^{1/2} |||⟨v⟩^ℓ g|||` whenever `p ≤ γ + 2s + 2ℓ`. -/
theorem AMUXY.JFA.le_weightedDissipation {K : CollisionKernel 3} {s γ ℓ p : ℝ} {D : ℝ≥0∞}
    (h : ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy (γ + 2 * s) g ≤ D * nonIsotropicEnergy K g)
    (hp : p ≤ γ + 2 * s + 2 * ℓ) (g : S) :
    L(p, g) ≤ D ^ (1 / 2 : ℝ) * J(K, W ℓ g) := by
  have he : weightedVelocityEnergy (γ + 2 * s) (W ℓ g) =
      weightedVelocityEnergy (γ + 2 * s + 2 * ℓ) g := by
    rw [show (W ℓ g : V → ℝ) = _ from funext (weightedSchwartzCLM_apply ℓ g)]
    exact weightedVelocityEnergy_weight (γ + 2 * s) ℓ g
  have hp' : weightedVelocityEnergy p g ≤ weightedVelocityEnergy (γ + 2 * s + 2 * ℓ) g :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono hp) (sq_nonneg _))
  have hq : 0 ≤ (1 / 2 : ℝ) := by norm_num
  exact (ENNReal.rpow_le_rpow (hp'.trans (he ▸ h (W ℓ g).continuous.measurable)) hq).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hq)

/-- The weight commutator for each differentiated first linearized
pairing is bounded on the weighted collision-energy and test domains:
`|([W^ℓ, T(∂^{E₁} μ^{1/2}, ·, ∂^{E₂} μ^{1/2})] g, h)| ≤ C |||W^ℓ g||| |||h|||` on Schwartz
`g, h`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_weightedLinearizedCommutator_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g h : S,
      ‖backgroundWeightCommutator K ℓ (maxwellianDerivative E₂)
        (maxwellianDerivative E₁) g h‖ₑ ≤ C * J(K, W ℓ g) * J(K, h) := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_enorm_backgroundWeightCommutator_le ℓ hℓ E₂
  obtain ⟨B, hB, hB'⟩ := hK.exists_gaussianLocalized_sobolev_le_weighted ℓ
  obtain ⟨D, hD, hD'⟩ := hK.exists_weightedVelocityEnergy_le
  let f := maxwellianDerivative E₁
  let F := ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 (U f))
  let X := L(γ + 2 * s, f) + L(0, f)
  let E := X * D ^ (1 / 2 : ℝ) + F * B
  have hF : eLpNorm (U f : V → ℝ) ⊤ volume ≤ F :=
    eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun v => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ (U f) v))
  have hX : X ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (weightedVelocityEnergy_ne_top_ofSchwartz _ f),
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (weightedVelocityEnergy_ne_top_ofSchwartz _ f)⟩
  have hr : D ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hE : E ≠ ⊤ := by unfold E F; finiteness
  refine ⟨A * E, ENNReal.mul_ne_top hA hE, fun g h => ?_⟩
  have hg : L(2 * (ℓ - s) + (γ + 2 * s), g) ≤ D ^ (1 / 2 : ℝ) * J(K, W ℓ g) := by
    have hp : 2 * (ℓ - s) + (γ + 2 * s) ≤ γ + 2 * s + 2 * ℓ := by linarith [hK.s_pos]
    exact le_weightedDissipation hD' hp g
  refine (hA' f g h).trans ?_
  rw [mul_assoc A E]
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  simp only [E, X, add_mul, mul_assoc]
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul' le_rfl hg
    · exact (min_le_left _ _).trans (mul_le_mul' le_rfl hg)
  · exact (min_le_right _ _).trans (mul_le_mul' hF (hB' g))

/-- Control the complete weighted differentiated pairing in the ordinary
weighted dissipation norm. This is the off-diagonal bound of Proposition 4.8:
`|(T(∂^{E₁} μ^{1/2}, g, ∂^{E₂} μ^{1/2}), W^ℓ h)| ≤ C |||W^ℓ g||| |||h|||`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_weightedLinearizedPairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g h : S,
      ‖backgroundCollisionPairing K (maxwellianDerivative E₂)
        (maxwellianDerivative E₁) g (W ℓ h)‖ₑ ≤ C * J(K, W ℓ g) * J(K, h) := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_enorm_weightedLinearizedCommutator_le ℓ hℓ E₁ E₂
  obtain ⟨B, hB, hB'⟩ := hK.exists_backgroundPairing_le_lipschitz E₂
  obtain ⟨D, hD, hE⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let f := maxwellianDerivative E₁
  let m := maxwellianDerivative E₂
  let M := SchwartzMap.seminorm ℝ 0 0 f
  let C := SchwartzMap.seminorm ℝ 0 1 f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hC : 0 ≤ C := apply_nonneg _ _
  let L : ℝ≥0 := ⟨C, hC⟩
  have hLip : LipschitzWith L f := by
    apply lipschitzWith_of_nnnorm_fderiv_le f.differentiable
    intro v
    change ‖fderiv ℝ f v‖ ≤ C
    simpa only [norm_iteratedFDeriv_one] using
      SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 v
  refine ⟨A + B * ENNReal.ofReal (C + 2 * M), by finiteness, fun g h => ?_⟩
  have hg := ne_top_of_le_ne_top (by finiteness) (hE (W ℓ g))
  have hh := ne_top_of_le_ne_top (by finiteness) (hE h)
  have hSup (v : V) : |f v| ≤ M := by
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ f v
  have hw := hB' hM hSup hLip (W ℓ g).continuous.measurable h.continuous.measurable hg hh
  have he : backgroundCollisionPairing K m f g (W ℓ h) =
      backgroundWeightCommutator K ℓ m f g h + backgroundCollisionPairing K m f (W ℓ g) h := by
    unfold backgroundWeightCommutator
    ring
  rw [he]
  exact (enorm_add_le _ _).trans ((add_le_add (hA' g h) hw).trans_eq
    (by simp only [show (L : ℝ) = C from rfl, add_mul]))

end KineticTheory.Boltzmann
