import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.MixedGaussianMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.DampedCancellation

/-! # Bounding the even remainder of the differentiated mixed linear pairing

The even part of the cutoff mixed pairing of Proposition 4.5 in [AMUXY12] has the integrand
`evenCrossBackground m₁ m₂ v' v_* (v - v') f(v_*) g(v')`. By `exists_evenCrossBackground_le` the
even factor is at most `A min(|v - v'|², 1)` times a Gaussian in `v'` and `v_*`, so the
integrand gains the second angular moment `min(|v - v'|², 1)`, which is integrable against the
non-cutoff angular kernel. The resulting weighted norms of `G_{1/160} f` and `G_{1/160} g` are
then bounded by the Gaussian norm `‖μ^{1/103} ·‖_{L²}` of (4.6).

## Main definitions

* `AMUXY.JFA.mixedEvenIntegrand m₁ m₂ f g`: the even remainder integrand.

## Main results

* `AMUXY.JFA.exists_mixedDampedWeight_root_le_gaussianNorm`: any polynomial moment of
  `G_{1/160} f` is bounded by `‖μ^{1/103} f‖_{L²}`.
* `IsPowerLawNonCutoff.exists_lintegral_mixedEvenIntegrand_le`:
  `∫ |mixedEvenIntegrand| dμ_K ≤ C ‖μ^{1/103} f‖_{L²} ‖μ^{1/103} g‖_{L²}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The even remainder in the differentiated mixed pairing after
pre/post reversal: `evenCrossBackground m₁ m₂ v' v_* (v - v') f(v_*) g(v')` at
`x = ((v, v_*), σ)`. -/
def AMUXY.JFA.mixedEvenIntegrand (m₁ m₂ f g : V → ℝ) (x : Z) : ℝ :=
  let v := x.1.1
  let w := x.1.2
  let u := postVel v w x.2
  evenCrossBackground m₁ m₂ u w (v - u) * f w * g u

/-- The Gaussian damping retained after integrating a collision moment
absorbs every fixed polynomial factor: `‖G_{1/160} f‖_{L²_{p/2}} ≤ C^{1/2} ‖μ^{1/103} f‖_{L²}`. -/
theorem AMUXY.JFA.exists_mixedDampedWeight_root_le_gaussianNorm (p : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : V → ℝ,
      (weightedVelocityEnergy p (mixedDampedWeight (1 / 80) f)) ^ (1 / 2 : ℝ) ≤
        C ^ (1 / 2 : ℝ) * mixedGaussianNorm f := by
  obtain ⟨C, hC, h⟩ := exists_damped_weightedVelocityEnergy_le p
  refine ⟨C, hC, fun f => ?_⟩
  let F (v : V) := stdMaxwellian 3 v ^ (1 / 103 : ℝ) * f v
  have he : weightedVelocityEnergy 0 F ^ (1 / 2 : ℝ) = mixedGaussianNorm f := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, zero_div]
    simp only [Real.rpow_zero, one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [mixedGaussianNorm, F]
  have h' := ENNReal.rpow_le_rpow (h f) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show weightedVelocityEnergy 0 _ =
    weightedVelocityEnergy 0 F from rfl, he] at h'
  have he' : mixedDampedWeight (1 / 80) f = fun v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * f v := by
    funext v
    unfold mixedDampedWeight backgroundGaussian
    rw [show (1 / 80 : ℝ) / 2 = 1 / 160 by norm_num]
  rw [he']
  exact h'

/-- The part of the mixed pairing that gains a second angular moment is
bounded in the two Gaussian-weighted L² norms of (4.6), for measurable `f, g` and a kernel with
kinetic factor exactly `|v - v_*|^γ`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_mixedEvenIntegrand_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ‖mixedEvenIntegrand (maxwellianDerivative E₁) (maxwellianDerivative E₂)
        f g x‖ₑ ∂K.collisionMeasure) ≤ C * mixedGaussianNorm f * mixedGaussianNorm g := by
  obtain ⟨A, hA, hEven⟩ := exists_evenCrossBackground_le E₁ E₂
  obtain ⟨B, hB, hMoment⟩ := hK.exists_lintegral_mixedGaussianWeight_min_le hk hkin
  obtain ⟨C, hC, hDamp⟩ := exists_mixedDampedWeight_root_le_gaussianNorm (γ + 2 * s)
  refine ⟨ENNReal.ofReal A * B * C, by finiteness, fun {f g} hf hg => ?_⟩
  let W := mixedGaussianWeight (1 / 80) (fun d => min (d ^ 2) 1)
  let I (x : Z) := W (collisionPair x) * ‖f x.1.2‖ₑ * ‖g (postVel x.1.1 x.1.2 x.2)‖ₑ
  have hI : Measurable I := by unfold I W mixedGaussianWeight backgroundGaussian; fun_prop
  have hR (x : Z) (hx : 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : V)⟫) :
      ‖mixedEvenIntegrand (maxwellianDerivative E₁) (maxwellianDerivative E₂) f g x‖ₑ ≤
        ENNReal.ofReal A * I x := by
    have ht := hEven (postVel x.1.1 x.1.2 x.2) x.1.2 (x.1.1 - postVel x.1.1 x.1.2 x.2)
      (norm_displacement_le_postVel_sub x.1.1 x.1.2 x.2 hx)
    rw [norm_sub_rev x.1.1 (postVel x.1.1 x.1.2 x.2),
      show -(‖postVel x.1.1 x.1.2 x.2‖ ^ 2 + ‖x.1.2‖ ^ 2) / 80 =
        -(1 / 80 * ‖postVel x.1.1 x.1.2 x.2‖ ^ 2) + -(1 / 80 * ‖x.1.2‖ ^ 2) by ring,
      Real.exp_add] at ht
    unfold mixedEvenIntegrand
    simp only [enorm_mul]
    have h := ENNReal.ofReal_le_ofReal ht
    rw [ofReal_norm, mul_assoc, ← mul_assoc (min _ _), ENNReal.ofReal_mul hA] at h
    exact (mul_le_mul_left (mul_le_mul_left h _) _).trans_eq (by
      unfold I W mixedGaussianWeight backgroundGaussian collisionPair
      dsimp only [Prod.fst, Prod.snd]
      ac_rfl)
  refine (lintegral_mono_ae ((collisionMeasure_ae_forward K hk hK.measurable_angular
    hK.forward_supported).mono fun x hx => hR x hx)).trans ?_
  rw [lintegral_const_mul _ hI]
  have hB' := hMoment hf hg
  have hp : 0 ≤ (1 / 2 : ℝ) := by norm_num
  refine (mul_le_mul_right (hB'.trans (mul_le_mul'
    (mul_le_mul_right (hDamp f) B) (hDamp g))) _).trans_eq ?_
  rw [show ENNReal.ofReal A * (B * (C ^ (1 / 2 : ℝ) * mixedGaussianNorm f) *
      (C ^ (1 / 2 : ℝ) * mixedGaussianNorm g)) =
    ENNReal.ofReal A * B * (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) *
      mixedGaussianNorm f * mixedGaussianNorm g by ac_rfl]
  rw [← ENNReal.rpow_add_of_nonneg _ _ hp hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one]

end KineticTheory.Boltzmann
