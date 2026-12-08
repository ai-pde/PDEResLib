import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.CutoffWeightedBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.VelocityH1Energy

/-! # Fixed smooth inputs in the truncated collision comparison

The identification of the collision forms on the Riesz lift starts from two kinds of fixed inputs:
compact smooth phase functions, and the Maxwellian `√μ` in the linearized terms. This file checks
that every mixed derivative of such an input factors as `G_{1/16}(v) F(z)`. Here the Gaussian
`G_{1/16}` serves as the common factor and `F` is again compact or a fixed Schwartz profile. It also
checks that these inputs have the bounded, Lipschitz, finite-dissipation velocity slices required by
`IsPowerLawNonCutoff.exists_lintegral_phaseBackgroundIntegrand_le_slice`.

## Main results

* `hasSchwartzCollisionSlices_maxwellian`: the Maxwellian field has Schwartz slices.
* `exists_cutoffFactor_of_core`, `exists_cutoffFactor_of_maxwellian`: the Gaussian factorization of
  every mixed derivative.
* `IsPowerLawNonCutoff.exists_cutoffSliceBounds_of_fixedProfile`: uniform slice bounds.

## Implementation notes

The common factor `G_{1/16}` matches the Gaussian bound `G_{3/16}` required of the background in the
uniform cutoff estimate. Two input factors `G_{1/16}` combine with the background through the
Gaussian transfer of `Adjoint/Weights/CutoffGaussianTransfer.lean`.
-/

open Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal LineDeriv NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => (Fin 3 ⊕ Fin 3)
local notation "D" => smoothPhaseDerivatives
local notation "G" => backgroundGaussian

/-! ### The Maxwellian field -/

/-- A mixed phase derivative of the field `z ↦ μ^{1/2}(v)` is zero if it contains a spatial
direction. Otherwise it is the velocity profile `maxwellianDerivative E` for some list `E` of
directions. -/
private theorem AMUXY.JFA.exists_phaseMaxwellianDerivative (a : A) :
    ∃ r : SV, D (fun z : Phase => maxwellianDerivative [] z.2) a = (fun z => r z.2) ∧
      (r = 0 ∨ ∃ E, r = maxwellianDerivative E) := by
  obtain ⟨w, rfl⟩ := exists_phaseWordIndex_eq a
  have hf : ContDiff ℝ ∞ (fun z : Phase => maxwellianDerivative [] z.2) :=
    (maxwellianDerivative []).smooth'.comp contDiff_snd
  induction w with
  | nil =>
    exact ⟨maxwellianDerivative [], by simp [phaseWordIndex], Or.inr ⟨[], rfl⟩⟩
  | cons i w ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    rw [phaseWordIndex, add_comm (Pi.single i 1), ← phaseDirectionalDerivative_coordinate_eq hf,
      hr, dir_velocityProfile]
    let e : Phase := phaseDirection i
    refine ⟨(∂_{e.2} r : SV), rfl, ?_⟩
    rcases hr' with rfl | ⟨E, rfl⟩
    · exact Or.inl (LineDeriv.lineDerivOp_zero e.2)
    rcases i with j | j
    · exact Or.inl (LineDeriv.lineDerivOp_left_zero _)
    · refine Or.inr ⟨e.2 :: E, ?_⟩
      rfl

/-- The spatially constant Maxwellian field `z ↦ μ^{1/2}(v)` has Schwartz velocity slices for every
mixed derivative. -/
theorem AMUXY.JFA.hasSchwartzCollisionSlices_maxwellian :
    HasSchwartzCollisionSlices (fun z : Phase => maxwellianDerivative [] z.2) := by
  intro a x
  obtain ⟨q, hq, _⟩ := exists_phaseMaxwellianDerivative a
  exact ⟨q, fun v => (congrFun hq (x, v)).symm⟩

/-! ### Gaussian factors and slice bounds -/

/-- A fixed compact collision input can supply the common Gaussian factor `G_{1/16}(v)` after taking
any mixed derivative: `∂^a f = G_{1/16}(v) F(z)` with `F` again a compact smooth test. Since `∂^a f`
has compact support and `G_{1/16}` is smooth and positive, `F = G_{1/16}^{-1} ∂^a f` is again
compact and smooth. -/
theorem AMUXY.JFA.exists_cutoffFactor_of_core (f : S) (a : A) :
    ∃ F : S, D f a = fun z => G (1 / 16) z.2 * (F : Phase → ℝ) z := by
  let c (z : Phase) := G (-(1 / 16)) z.2
  have hc : ContDiff ℝ ∞ c := by
    unfold c backgroundGaussian
    exact (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).neg.exp
  let F : S := ⟨c * D f a, hc.mul (contDiff_smoothPhaseDerivatives f.property.1 a),
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 a).mul_left⟩
  refine ⟨F, funext fun z => ?_⟩
  change D f a z = G (1 / 16) z.2 * (G (-(1 / 16)) z.2 * D f a z)
  rw [← mul_assoc]
  unfold backgroundGaussian
  rw [← Real.exp_add, show -((1 / 16 : ℝ) * ‖z.2‖ ^ 2) +
      -(-(1 / 16 : ℝ) * ‖z.2‖ ^ 2) = 0 by ring, Real.exp_zero, one_mul]

/-- Every derivative of the fixed Maxwellian input still supplies the same Gaussian factor
`G_{1/16}(v)` and a fixed Schwartz velocity profile. -/
theorem AMUXY.JFA.exists_cutoffFactor_of_maxwellian (a : A) :
    ∃ F : SV, D (fun z : Phase => maxwellianDerivative [] z.2) a =
      fun z => G (1 / 16) z.2 * F z.2 := by
  obtain ⟨q, hq, hq'⟩ := exists_phaseMaxwellianDerivative a
  rw [hq]
  rcases hq' with rfl | ⟨E, rfl⟩
  · exact ⟨0, by ext z; simp⟩
  obtain ⟨r, hr⟩ := maxwellianDerivative_gaussianProfile E
  let B := cutoffGaussianSchwartz (1 / 8) (by norm_num)
  refine ⟨SchwartzMap.smulLeftCLM ℝ (B : V → ℝ) r, funext fun z => ?_⟩
  rw [hr, SchwartzMap.smulLeftCLM_apply_apply B.hasTemperateGrowth, smul_eq_mul]
  simp only [B, cutoffGaussianSchwartz_apply, ← mul_assoc, backgroundGaussian, ← Real.exp_add]
  congr 2
  ring

/-- A smooth compact phase field or a fixed Schwartz velocity profile has the bounded velocity
slices used in the absolute collision estimate: a uniform bound, a uniform Lipschitz constant in
`v`, and a uniform bound on the non-isotropic energy of each slice. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_cutoffSliceBounds_of_fixedProfile
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f ∨ ∃ q : SV, f = fun z => q z.2) :
    ∃ (A₀ : ℝ) (L : ℝ≥0) (B : ℝ≥0∞), 0 ≤ A₀ ∧ B ≠ ⊤ ∧
      (∀ z, |f z| ≤ A₀) ∧ (∀ x : V, LipschitzWith L (fun v => f (x, v))) ∧
      (∀ x : V, nonIsotropicEnergy K (fun v => f (x, v)) ≤ B) := by
  rcases hc with hfC | ⟨q, rfl⟩
  · obtain ⟨A₀, hA₀, L, hA, hL⟩ := exists_phaseSlice_lipschitz (hf.of_le (by simp)) hfC
    obtain ⟨_, B, hB, hBg⟩ := hK.exists_smoothSliceEnergy_le (hf.of_le (by simp)) hfC
    exact ⟨A₀, L, B, hA₀, hB, hA, hL, hBg⟩
  · obtain ⟨C, hC, hb⟩ := hK.exists_energy_le_velocityH1 hsoft
    have hB : nonIsotropicEnergy K q ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (hb q)
      apply ENNReal.mul_ne_top hC
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (q.memLp 2 volume).eLpNorm_ne_top, ?_⟩
      exact ENNReal.sum_ne_top.mpr fun j _ =>
        ENNReal.pow_ne_top ((∂_{(EuclideanSpace.basisFun (Fin 3) ℝ j)} q : SV).memLp
          2 volume).eLpNorm_ne_top
    exact ⟨SchwartzMap.seminorm ℝ 0 0 q, (SchwartzMap.seminorm ℝ 0 1 q).toNNReal,
      nonIsotropicEnergy K q, apply_nonneg _ _, hB, fun z => SchwartzMap.norm_le_seminorm ℝ q z.2,
      fun _ => schwartz_lipschitzWith q, fun _ => le_rfl⟩

end KineticTheory.Boltzmann
