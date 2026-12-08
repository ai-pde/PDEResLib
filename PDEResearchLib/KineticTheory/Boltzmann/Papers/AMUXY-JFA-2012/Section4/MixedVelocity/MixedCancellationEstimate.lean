import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.MixedEvenEstimate

/-! # The scalar cancellation term of the differentiated mixed pairing

At a positive angular cutoff the mixed pairing `(T(f, ∂^{E₁} μ^{1/2}, ∂^{E₂} μ^{1/2}), g)` of
Proposition 4.5 in [AMUXY12] contains, besides the even remainder, the scalar term

  `∫_w ∂^{E₂} μ^{1/2}(w) f(w) ∫_v ∂^{E₁} μ^{1/2}(v) g(v) S_ε(|v - w|) dv dw`,

where `S_ε` is the kernel of the cancellation lemma. Since `|S_ε(r)| ≲ r^γ` uniformly in `ε`, the
term is bounded by a convolution of `|v - w|^γ` against Gaussians. With `γ > -3` this is finite,
and the result is the Gaussian `L²` bound of (4.6).

## Main results

* `IsPowerLawNonCutoff.exists_mixedBackgroundCancellation_le`: the cancellation term is at most
  `C ‖μ^{1/103} f‖_{L²} ‖μ^{1/103} g‖_{L²}`, uniformly in `ε ≥ 0`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "G" => backgroundGaussian
local notation "ν" => Measure.prod (volume : Measure V) volume

/-- The kernel `|v - w|^γ G_{1/80}(v) G_{1/80}(w)` on pairs of velocities. -/
private def AMUXY.JFA.crossKineticGaussian (γ : ℝ) (p : V × V) : ℝ≥0∞ :=
  ENNReal.ofReal (‖p.1 - p.2‖ ^ γ * G (1 / 80) p.1 * G (1 / 80) p.2)

/-- For `γ > -3`, `∫ |v - w|^γ G_{1/80}(v) dv ≤ C ⟨w⟩^γ`. -/
private theorem AMUXY.JFA.exists_mixedGaussian_convolution_le {γ : ℝ} (hγ : -3 < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : V,
      (∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ * G (1 / 80) v)) ≤
        C * ENNReal.ofReal (bracket w ^ γ) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) γ 0 0 (by simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using hγ)
    (ρ := 1 / 80) (by norm_num)
  refine ⟨C, hC, fun w => ?_⟩
  let F (v : V) := ENNReal.ofReal (‖v - w‖ ^ γ * G (1 / 80) v)
  change (∫⁻ v : V, F v) ≤ _
  rw [← lintegral_add_right_eq_self F w]
  simpa only [F, add_sub_cancel_right, backgroundGaussian, Real.rpow_zero, mul_one, add_zero]
    using h w

/-- Integrating out the first velocity: the kernel against `|f(w)|²` is bounded by
`C ‖G_{1/160} f‖²_{L²_{γ/2}}`. -/
private theorem AMUXY.JFA.lintegral_sq_crossKineticGaussian_le {γ : ℝ} {C : ℝ≥0∞}
    (hC : ∀ w : V, (∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ * G (1 / 80) v)) ≤
      C * ENNReal.ofReal (bracket w ^ γ)) {f : V → ℝ} (hf : Measurable f) :
    (∫⁻ p : V × V, crossKineticGaussian γ p * ‖f p.2‖ₑ ^ 2 ∂ν) ≤
      C * weightedVelocityEnergy γ (mixedDampedWeight (1 / 80) f) := by
  let W (p : V × V) := crossKineticGaussian γ p
  have hW : Measurable W := by unfold W crossKineticGaussian backgroundGaussian; fun_prop
  have hWf : Measurable (fun p : V × V => W p * ‖f p.2‖ₑ ^ 2) :=
    hW.mul ((hf.enorm.comp measurable_snd).pow_const _)
  change (∫⁻ p, W p * ‖f p.2‖ₑ ^ 2 ∂ν) ≤ _
  rw [lintegral_prod_symm _ hWf.aemeasurable]
  have hm : Measurable (fun w : V => ENNReal.ofReal (bracket w ^ γ *
      mixedDampedWeight (1 / 80) f w ^ 2)) := by
    unfold mixedDampedWeight backgroundGaussian
    exact ((continuous_bracket_rpow _).measurable.mul (by fun_prop)).ennreal_ofReal
  rw [weightedVelocityEnergy, ← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro w
  have hF : Measurable (fun v : V => ENNReal.ofReal (‖v - w‖ ^ γ * G (1 / 80) v)) := by
    unfold backgroundGaussian
    fun_prop
  have he (v : V) : crossKineticGaussian γ (v, w) * ‖f w‖ₑ ^ 2 =
      ENNReal.ofReal (‖v - w‖ ^ γ * G (1 / 80) v) *
        ENNReal.ofReal (mixedDampedWeight (1 / 80) f w ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    simp only [crossKineticGaussian, mixedDampedWeight, mul_pow]
    have he : G ((1 / 80 : ℝ) / 2) w ^ 2 = G (1 / 80) w := by
      unfold backgroundGaussian
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he, ← ENNReal.ofReal_mul (by unfold backgroundGaussian; positivity),
      ← ENNReal.ofReal_mul (by unfold backgroundGaussian; positivity)]
    congr 1
    ring
  change (∫⁻ v : V, crossKineticGaussian γ (v, w) * ‖f w‖ₑ ^ 2) ≤ _
  simp_rw [he]
  rw [lintegral_mul_const _ hF]
  refine (mul_le_mul_left (hC w) _).trans_eq ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]

/-- Cauchy–Schwarz with the symmetric kernel: the bilinear integral is bounded by the product of
the damped weighted norms of `f` and `g`. -/
private theorem AMUXY.JFA.exists_lintegral_crossKineticGaussian_mul_le {γ : ℝ} (hγ : -3 < γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ p : V × V, crossKineticGaussian γ p * ‖f p.2‖ₑ * ‖g p.1‖ₑ ∂ν) ≤
        D * (weightedVelocityEnergy γ (mixedDampedWeight (1 / 80) f)) ^ (1 / 2 : ℝ) *
          (weightedVelocityEnergy γ (mixedDampedWeight (1 / 80) g)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hConv⟩ := exists_mixedGaussian_convolution_le hγ
  refine ⟨C, hC, fun {f g} hf hg => ?_⟩
  have hW : Measurable (crossKineticGaussian γ) := by
    unfold crossKineticGaussian backgroundGaussian
    fun_prop
  refine (lintegral_weighted_product_le hW (hf.enorm.comp measurable_snd)
    (hg.enorm.comp measurable_fst)).trans ?_
  have he : (∫⁻ p : V × V, crossKineticGaussian γ p * ‖g p.1‖ₑ ^ 2 ∂ν) =
      ∫⁻ p : V × V, crossKineticGaussian γ p * ‖g p.2‖ₑ ^ 2 ∂ν := by
    rw [← lintegral_prod_swap (fun p : V × V => crossKineticGaussian γ p * ‖g p.2‖ₑ ^ 2)]
    apply lintegral_congr
    intro p
    simp only [crossKineticGaussian, Prod.fst_swap, Prod.snd_swap]
    rw [norm_sub_rev p.2 p.1, mul_right_comm (‖p.1 - p.2‖ ^ γ)]
  simp only [Function.comp_apply]
  rw [he]
  have hp : 0 ≤ (1 / 2 : ℝ) := by norm_num
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_sq_crossKineticGaussian_le hConv hf) hp)
    (ENNReal.rpow_le_rpow (lintegral_sq_crossKineticGaussian_le hConv hg) hp)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [show ∀ (a b c d : ℝ≥0∞), (a * b) * (c * d) = (a * c) * b * d by intros; ac_rfl,
    ← ENNReal.rpow_add_of_nonneg _ _ hp hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one]

/-- The cancellation part of (4.6) obeys the same Gaussian L² bounds as
the even remainder, uniformly in the angular cutoff: the constant `C` serves every `ε ≥ 0` and
all measurable `f, g`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_mixedBackgroundCancellation_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (E₁ E₂ : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      ‖∫ w : V, (maxwellianDerivative E₂ w * f w) * ∫ v : V,
          (maxwellianDerivative E₁ v * g v) *
            cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖‖ₑ ≤
        C * mixedGaussianNorm f * mixedGaussianNorm g := by
  obtain ⟨A₁, hA₁, h₁, _⟩ := exists_maxwellianDerivative_bounds E₁
  obtain ⟨A₂, hA₂, h₂, _⟩ := exists_maxwellianDerivative_bounds E₂
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨B, hB, hB'⟩ := hA.exists_enorm_cancellationKernel_power_le hK.s_lt_one γ
  obtain ⟨D, hD, hD'⟩ := exists_lintegral_crossKineticGaussian_mul_le hK.neg_three_lt_gamma
  obtain ⟨C, hC, hC'⟩ := exists_mixedDampedWeight_root_le_gaussianNorm γ
  let F := ENNReal.ofReal A₁ * ENNReal.ofReal A₂ * B
  have hF : F ≠ ⊤ := by unfold F; finiteness
  refine ⟨F * D * C, by finiteness, fun ε hε {f g} hf hg => ?_⟩
  let W (p : V × V) := crossKineticGaussian γ p * ‖f p.2‖ₑ * ‖g p.1‖ₑ
  have hW : Measurable W := by unfold W crossKineticGaussian backgroundGaussian; fun_prop
  have hSq := (hD' hf hg).trans (mul_le_mul'
    (mul_le_mul_right (hC' f) D) (hC' g))
  have h₁' (v : V) : ‖maxwellianDerivative E₁ v‖ₑ ≤ ENNReal.ofReal (A₁ * G (1 / 80) v) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h₁ v).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖])) hA₁))
  have h₂' (v : V) : ‖maxwellianDerivative E₂ v‖ₑ ≤ ENNReal.ofReal (A₂ * G (1 / 80) v) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h₂ v).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖])) hA₂))
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hpt (w : V) : ‖(maxwellianDerivative E₂ w * f w) * ∫ v : V,
      (maxwellianDerivative E₁ v * g v) *
      cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖‖ₑ ≤ F * ∫⁻ v : V, W (v, w) := by
    simp only [enorm_mul]
    refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
    rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ hF]
    refine lintegral_mono fun v => ?_
    simp only [enorm_mul]
    refine (mul_le_mul' (mul_le_mul_left (h₂' w) _) (mul_le_mul'
      (mul_le_mul_left (h₁' v) _) (hB' ε hε ‖v - w‖ (norm_nonneg _)))).trans_eq ?_
    unfold F W crossKineticGaussian
    dsimp only [Prod.fst, Prod.snd]
    have hγ₀ := Real.rpow_nonneg (norm_nonneg (v - w)) γ
    have hgv : 0 ≤ G (1 / 80) v := Real.exp_nonneg _
    rw [ENNReal.ofReal_mul hA₁, ENNReal.ofReal_mul hA₂,
      ENNReal.ofReal_mul (mul_nonneg hγ₀ hgv), ENNReal.ofReal_mul hγ₀]
    ac_rfl
  refine (lintegral_mono hpt).trans ?_
  have hm : Measurable (fun w => ∫⁻ v : V, W (v, w)) := hW.lintegral_prod_left'
  rw [lintegral_const_mul _ hm, ← lintegral_prod_symm _ hW.aemeasurable]
  refine (mul_le_mul_right hSq F).trans_eq ?_
  rw [show F * (D * (C ^ (1 / 2 : ℝ) * mixedGaussianNorm f) *
      (C ^ (1 / 2 : ℝ) * mixedGaussianNorm g)) =
    F * D * (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) * mixedGaussianNorm f * mixedGaussianNorm g by
      ac_rfl,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one]

end KineticTheory.Boltzmann
