import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundGaussianBounds
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration

/-! # The test estimate for a differentiated Maxwellian

In the Cauchy–Schwarz splitting of the tested operator `(T(f, g, m), h)` with a Gaussian background
`m`, the test side is the moment

  `G_{1/16}(v'_*) (h - h')² + min(|v'_* - v_*|², 1) (G_{1/16}(v_*) h² + G_{1/16}(v'_*) h'²)`.

This file proves that its integral against the collision measure is bounded by the non-isotropic
energy `|||h|||²` of [AMUXY12]. After collision reversal and writing `G_{1/16} = c μ^{1/8}`, the
first term is the increment part of `|||h|||²` with `μ_*^{1/8}` in place of `μ_*`, which is bounded
by `|||h|||²` through the comparison of Maxwellian powers. The clipped terms are of weighted zeroth
order and are controlled by `‖h‖²_{L²_{γ/2+s}}`, which the lower bound of Proposition 2.2 bounds
by `|||h|||²`.

## Main definitions

* `AMUXY.JFA.backgroundTestDifference m h`: the test factor `m_* h - m'_* h'`.
* `AMUXY.JFA.backgroundTestMoment h`: the moment displayed above.

## Main results

* `IsPowerLawNonCutoff.exists_lintegral_backgroundTestMoment_le`:
  `∫ backgroundTestMoment h dμ_K ≤ C |||h|||²` for measurable `h` with `|||h||| < ∞`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "Z" => (V × V) × S
local notation "P" => (V × V) × (V × V)
local notation "G" => backgroundGaussian

/-- The collision test factor with live Gaussian weight at the partner:
`m(v_*) h(v) - m(v'_*) h(v')` on a pre/post pair `((v, v_*), (v', v'_*))`. -/
def AMUXY.JFA.backgroundTestDifference (m h : V → ℝ) (p : P) : ℝ :=
  m p.1.2 * h p.1.1 - m p.2.2 * h p.2.1

/-- The test energy after one Gaussian factor is put on the input square.
The two clipped terms are interchanged by collision reversal. Explicitly,
`G_{1/16}(v'_*) (h(v) - h(v'))²`
`  + min(|v'_* - v_*|², 1) (G_{1/16}(v_*) h(v)² + G_{1/16}(v'_*) h(v')²)`
on a pre/post pair `((v, v_*), (v', v'_*))`. -/
def AMUXY.JFA.backgroundTestMoment (h : V → ℝ) (p : P) : ℝ :=
  G (1 / 16) p.2.2 * (h p.1.1 - h p.2.1) ^ 2 +
    min (‖p.2.2 - p.1.2‖ ^ 2) 1 *
      (G (1 / 16) p.1.2 * h p.1.1 ^ 2 + G (1 / 16) p.2.2 * h p.2.1 ^ 2)

/-- The incoming clipped increment of a test Gaussian is of weighted zeroth order:
`∫ min(|v'_* - v_*|², 1) G_{1/16}(v_*) h(v)² dμ_K ≤ D ‖h‖²_{L²_{(γ+2s)/2}}`, where the
weighted energy is `weightedVelocityEnergy (γ + 2s) h`. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_incomingClippedGaussian_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {h : V → ℝ}, Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal (min (‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ ^ 2) 1 *
        (G (1 / 16) x.1.2 * h x.1.1 ^ 2)) ∂K.collisionMeasure) ≤
        D * weightedVelocityEnergy (γ + 2 * s) h := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨D, hD, hd⟩ := hA.exists_lintegral_min_mul_gaussian_le (by decide)
    hK.s_lt_one (by push_cast; linarith [hK.neg_three_lt_gamma, hK.s_pos]) hkin
    (ρ := 1 / 16) (by norm_num)
  refine ⟨D, hD, fun {h} hh => ?_⟩
  let a (x : Z) := min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * G (1 / 16) x.1.1
  have ha : Measurable a := by unfold a backgroundGaussian; fun_prop
  have ha₀ (x : Z) : 0 ≤ a x :=
    mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.exp_nonneg _)
  have hslice (w : V) :
      (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal (K.B (v - w) σ * a ((v, w), σ))
        ∂sphereMeasure 3) ≤ D * ENNReal.ofReal (bracket w ^ (γ + 2 * s)) := by
    let T (v : V) := ∫⁻ σ : S, ENNReal.ofReal (K.B (v - w) σ * a ((v, w), σ))
      ∂sphereMeasure 3
    change (∫⁻ v, T v) ≤ _
    rw [← lintegral_add_right_eq_self T w]
    simpa only [T, a, backgroundGaussian, add_sub_cancel_right, postVel_sub_self_eq_neg,
      norm_neg, mul_assoc] using hd w
  let F (p : P) := ENNReal.ofReal (min (‖p.2.1 - p.1.1‖ ^ 2) 1 *
    (G (1 / 16) p.1.1 * h p.1.2 ^ 2))
  have hF : Measurable F := by unfold F backgroundGaussian; fun_prop
  change (∫⁻ x : Z, F ((collisionPair x).1.swap, (collisionPair x).2.swap)
    ∂K.collisionMeasure) ≤ _
  rw [← lintegral_collisionPair_swap_labels K hk hK.measurable_angular hF]
  simpa only [F, a, collisionPair, mul_assoc] using
    lintegral_mul_partner_sq_le_of_slice_le K hk hK.measurable_angular ha ha₀ hslice hh

/-- The fixed Gaussian in the velocity difference is a constant multiple of a Maxwellian power:
`G_{1/16} = c μ^{1/8}` with `c = ((2π)^{-3/2})^{-1/8}`. -/
private theorem AMUXY.JFA.backgroundGaussian_eq_maxwellianPower (v : V) :
    G (1 / 16) v = (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 8 : ℝ))⁻¹ *
      stdMaxwellian 3 v ^ (1 / 8 : ℝ) := by
  let c : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 8 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  change G (1 / 16) v = c⁻¹ * (c * Real.exp _)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  unfold backgroundGaussian
  congr 1
  ring

/-- The test moment in the differentiated-background form is bounded by the
unmodified non-isotropic energy, on its whole measurable domain. The constant `C` depends only on
the kernel. The increment term uses the comparison of the `μ^{1/8}`-weighted increment energy with
`|||h|||²`. The two clipped terms are exchanged by collision reversal and bounded by the weighted
`L²` energy, which Proposition 2.2 of [AMUXY12] bounds by `|||h|||²`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_backgroundTestMoment_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {h : V → ℝ}, Measurable h → nonIsotropicEnergy K h ≠ ⊤ →
      (∫⁻ x : Z, ENNReal.ofReal (backgroundTestMoment h (collisionPair x)) ∂K.collisionMeasure) ≤
        C * nonIsotropicEnergy K h := by
  obtain ⟨J, hJ, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨D, hD, hClip⟩ := hJ.exists_lintegral_incomingClippedGaussian_le hk hkin
  obtain ⟨B, hB, hWidth⟩ := hJ.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    (ρ := 1 / 8) (by norm_num)
  obtain ⟨A, hA, hWeight⟩ := hJ.exists_weightedVelocityEnergy_le
  let c : ℝ := (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 8 : ℝ))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨ENNReal.ofReal c * B + 2 * D * A, by finiteness, fun {h} hh hhE => ?_⟩
  rw [he]
  have hE (f : V → ℝ) : nonIsotropicEnergy J f = nonIsotropicEnergy K f := by
    simp only [nonIsotropicEnergy, he]
  rw [← hE h] at hhE ⊢
  let U (p : P) := G (1 / 16) p.1.2 * (h p.2.1 - h p.1.1) ^ 2
  let W (p : P) := min (‖p.2.2 - p.1.2‖ ^ 2) 1 * (G (1 / 16) p.1.2 * h p.1.1 ^ 2)
  have hU : Measurable U := by unfold U backgroundGaussian; fun_prop
  have hW : Measurable W := by unfold W backgroundGaussian; fun_prop
  have hU₀ (p : P) : 0 ≤ U p := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hW₀ (p : P) : 0 ≤ W p := mul_nonneg (le_min (sq_nonneg _) zero_le_one)
    (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  have hs (p : P) : backgroundTestMoment h p = U p.swap + W p + W p.swap := by
    unfold backgroundTestMoment U W
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.1.2 p.2.2, mul_add]
    ring
  have hsym (F : P → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ x : Z, F (collisionPair x).swap ∂J.collisionMeasure) =
        ∫⁻ x : Z, F (collisionPair x) ∂J.collisionMeasure := by
    change (∫⁻ x : Z, F ((Prod.swap ∘ collisionPair) x) ∂J.collisionMeasure) = _
    rw [← lintegral_map hF (measurable_swap.comp continuous_collisionPair.measurable),
      ← map_collisionPair_eq J hk hJ.measurable_angular]
    exact lintegral_map hF continuous_collisionPair.measurable
  have hU' : (∫⁻ x : Z, ENNReal.ofReal (U (collisionPair x)) ∂J.collisionMeasure) ≤
      ENNReal.ofReal c * B * nonIsotropicEnergy J h := by
    change collisionDifferenceEnergyWith J (G (1 / 16)) h ≤ _
    have hg : G (1 / 16) = fun v => c * stdMaxwellian 3 v ^ (1 / 8 : ℝ) :=
      funext backgroundGaussian_eq_maxwellianPower
    rw [hg, collisionDifferenceEnergyWith_mul_const_background J hc, mul_assoc]
    exact mul_le_mul_right (hWidth hh hhE) _
  have hW' : (∫⁻ x : Z, ENNReal.ofReal (W (collisionPair x)) ∂J.collisionMeasure) ≤
      D * (A * nonIsotropicEnergy J h) :=
    (hClip hh).trans (mul_le_mul_right (hWeight hh) D)
  simp_rw [hs, ENNReal.ofReal_add (add_nonneg (hU₀ _) (hW₀ _)) (hW₀ _),
    ENNReal.ofReal_add (hU₀ _) (hW₀ _)]
  have hm1 : Measurable (fun x : Z => ENNReal.ofReal (U (collisionPair x).swap)) :=
    hU.ennreal_ofReal.comp (measurable_swap.comp continuous_collisionPair.measurable)
  have hm2 : Measurable (fun x : Z => ENNReal.ofReal (W (collisionPair x))) :=
    hW.ennreal_ofReal.comp continuous_collisionPair.measurable
  have hm12 : Measurable (fun x : Z =>
      ENNReal.ofReal (U (collisionPair x).swap) + ENNReal.ofReal (W (collisionPair x))) := hm1.add
        hm2
  rw [lintegral_add_left hm12, lintegral_add_left hm1]
  rw [hsym (fun p => ENNReal.ofReal (U p)) hU.ennreal_ofReal,
    hsym (fun p => ENNReal.ofReal (W p)) hW.ennreal_ofReal]
  exact (add_le_add (add_le_add hU' hW') hW').trans_eq (by ring)

end KineticTheory.Boltzmann
