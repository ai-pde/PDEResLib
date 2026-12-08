import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.ContinuousForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinear

/-!
# Velocity moment control for the linear terms of (6.5)

The bound (6.5) of Lemma 6.2 (p. 991) on the linear term `l = −(v·∇_x g₂ + L g₂, e*)` uses
`(W̃^{−1/2} ∂^α g₂, W̃^{1/2} L* e)` with a Schwartz function `L* e`, together with (4.5), to get
`‖∂^α l‖ ≲ ‖∂^α g₂‖_{L²_{s+γ/2}} ≲ ‖g₂‖_{X^N}`. This file proves the two velocity facts behind it:
the collision form with one fixed Schwartz input and a fixed Schwartz test costs only the
non-isotropic energy of the variable input, and a Schwartz moment is controlled by the decaying
weighted velocity norm and hence by the non-isotropic norm.

## Main results

* `IsPowerLawNonCutoff.exists_fixedCollisionMoment_le`: the linearized collision moment bound.
* `IsPowerLawNonCutoff.exists_velocityMoment_le_collisionRoot`: the Schwartz moment bound.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "J(" K ", " f ")" => (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)

/-- Testing one input of the velocity collision form against a fixed
Schwartz profile, with a fixed Schwartz profile in the other input, costs
only the non-isotropic energy of the variable input. This treats both
linearized terms in (6.5). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_fixedCollisionMoment_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (q ψ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      nonIsotropicEnergy K f ≠ ⊤ →
      ‖collisionForm K q f ψ‖ₑ ≤ C * J(K, f) ∧
      ‖collisionForm K f q ψ‖ₑ ≤ C * J(K, f) := by
  let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
  let Q := eLpNorm (q : V → ℝ) 2 volume
  obtain ⟨A, hA, hBound⟩ := hK.exists_collisionForm_le hγ
  obtain ⟨B, hB, hN⟩ := hK.exists_weightedL2_le_collisionRoot
  obtain ⟨C, hC, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hSchFin (u : S) : nonIsotropicEnergy K u ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hSch u)
  have hQ : Q ≠ ⊤ := (q.memLp 2 volume).eLpNorm_ne_top
  have hQN {f : V → ℝ} (hf : Measurable f) : N f ≤ B * J(K, f) := by
    have h := hN hf
    change eLpNorm (fun v => bracket v ^ ((γ + 2 * s) / 2) * f v) 2 volume ≤ _ at h
    simpa only [N, show (γ + 2 * s) / 2 = s + γ / 2 by ring] using h
  have hJ (u : S) : J(K, u) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hSchFin u)
  have hNq := hQN q.continuous.measurable
  have hNqFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hB (hJ q)) hNq
  let M := A * (N q + B * J(K, q) + Q * B) * J(K, ψ)
  have hM : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hNqFin, ENNReal.mul_ne_top hB (hJ q)⟩,
        ENNReal.mul_ne_top hQ hB⟩)) (hJ ψ)
  refine ⟨M, hM, fun {f} hf hfD => ?_⟩
  have hNf := hQN hf
  have hNfFin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfD)) hNf
  have hmin₁ : min (Q * N f) (N q * eLpNorm f 2 volume) ≤ Q * N f := min_le_left _ _
  have hmin₂ : min (eLpNorm f 2 volume * N q) (N f * Q) ≤ Q * N f := by
    rw [mul_comm Q]
    exact min_le_right _ _
  have hF := ENNReal.mul_ne_top hQ hNfFin
  have hE₁ := (hBound q.continuous.measurable hf ψ.continuous.measurable
    (hSchFin q) hfD (hSchFin ψ) (ne_top_of_le_ne_top hF hmin₁)).2
  have hE₂ := (hBound hf q.continuous.measurable ψ.continuous.measurable
    hfD (hSchFin q) (hSchFin ψ) (ne_top_of_le_ne_top hF hmin₂)).2
  have hd : A * (N q * J(K, f) + (B * J(K, f)) * J(K, q) + Q * (B * J(K, f))) *
      J(K, ψ) = M * J(K, f) := by
    unfold M
    ring
  have hm₁ := hmin₁.trans (mul_le_mul' le_rfl hNf)
  have hm₂ := hmin₂.trans (mul_le_mul' le_rfl hNf)
  constructor
  · refine hE₁.trans ?_
    rw [← hd]
    exact mul_le_mul' (mul_le_mul' le_rfl
      (add_le_add (add_le_add le_rfl (mul_le_mul' hNf le_rfl)) hm₁)) le_rfl
  · refine hE₂.trans ?_
    rw [← hd, add_comm (N q * J(K, f))]
    exact mul_le_mul' (mul_le_mul' le_rfl
      (add_le_add (add_le_add (mul_le_mul' hNf le_rfl) le_rfl) hm₂)) le_rfl

/-- The weight `⟨v⟩^r` has temperate growth. -/
private theorem AMUXY.JFA.bracketSchwartz_hasTemperateGrowth (r : ℝ) :
    (fun v : V => bracket v ^ r).HasTemperateGrowth := by
  simp_rw [bracket_rpow_eq]
  fun_prop

/-- Rewrite a moment as `(⟨v⟩^r f) · (⟨v⟩^{−r} ψ)`, moving the weight from the Schwartz test to the
field. -/
private theorem AMUXY.JFA.velocityMoment_weight_identity (r : ℝ) (f : V → ℝ) (ψ : S) :
    (fun v => f v * ψ v) = (fun v => (bracket v ^ r * f v) •
      (SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (-r)) ψ) v) := by
  funext v
  simp only [SchwartzMap.smulLeftCLM_apply_apply (bracketSchwartz_hasTemperateGrowth (-r)),
    smul_eq_mul]
  rw [show bracket v ^ r * f v * (bracket v ^ (-r) * ψ v) =
      (bracket v ^ r * bracket v ^ (-r)) * (f v * ψ v) by ring,
    ← Real.rpow_add (bracket_pos _), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Cauchy–Schwarz for a weighted moment: `|∫ f ψ| ≤ ‖⟨v⟩^{−r} ψ‖_{L²} ‖⟨v⟩^r f‖_{L²}`. -/
private theorem AMUXY.JFA.weightedMoment_holder (r : ℝ) (f : V → ℝ) (hf : Measurable f) (ψ : S) :
    ‖∫ v : V, f v * ψ v‖ₑ ≤
      eLpNorm (SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (-r)) ψ : V → ℝ)
        2 volume * eLpNorm (fun v => bracket v ^ r * f v) 2 volume := by
  let R : S := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (-r)) ψ
  let g (v : V) := bracket v ^ r * f v
  have hg : Measurable g := (continuous_bracket_rpow _).measurable.mul hf
  rw [velocityMoment_weight_identity r f ψ]
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure V))
    (φ := g) (f := (R : V → ℝ)) (p := 2) (q := 2) (r := 1) R.continuous.aestronglyMeasurable
      hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  rw [mul_comm] at h
  exact (enorm_integral_le_lintegral_enorm (fun v : V => g v • R v)).trans h

/-- A Schwartz moment is controlled by the decaying weighted velocity
norm and hence by the non-isotropic collision norm. Use the same
bound with the spatial transport coefficient included in the test. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_velocityMoment_le_collisionRoot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ψ : S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      ‖∫ v : V, f v * ψ v‖ₑ ≤ C * J(K, f) := by
  let r := (γ + 2 * s) / 2
  let R : S := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ (-r)) ψ
  let A := eLpNorm (R : V → ℝ) 2 (volume : Measure V)
  obtain ⟨B, hB, hB'⟩ := hK.exists_weightedL2_le_collisionRoot
  refine ⟨A * B, ENNReal.mul_ne_top (R.memLp 2 volume).eLpNorm_ne_top hB, fun {f} hf => ?_⟩
  rw [mul_assoc]
  exact (weightedMoment_holder r f hf ψ).trans (mul_le_mul' le_rfl (hB' hf))

end KineticTheory.Boltzmann
