import Mathlib.Analysis.Normed.Lp.SmoothApprox
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.MixedForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.SobolevUpper
import PDEResearchLib.Toolkit.FunctionalAnalysis.Operators.TrilinearExtension

/-! # The continuous mixed form with Gaussian weighted (L²) data -/

open MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "X" => Lp ℝ 2 (volume : Measure V)
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The Maxwellian power $M^{1/103}$ as a real Schwartz weight. -/
private def mixedGaussianWeight : 𝓢(V, ℝ) :=
  stdMaxwellianPowerRealSchwartz 3 (1 / 103) (by norm_num)

/-- `mixedGaussianWeight v` equals `stdMaxwellian 3 v ^ (1 / 103 : ℝ)`. -/
private theorem mixedGaussianWeight_apply (v : V) :
    mixedGaussianWeight v = stdMaxwellian 3 v ^ (1 / 103 : ℝ) :=
  stdMaxwellianPowerRealSchwartz_apply _ _ _ _

/-- Embed real Schwartz fields into the (L²) representation of the
Gaussian-weighted space in Lemma 2.15. -/
def mixedGaussianSchwartzToLp : 𝓢(V, ℝ) →ₗ[ℝ] X :=
  (SchwartzMap.toLpCLM ℝ ℝ 2 volume).toLinearMap.comp
    (SchwartzMap.smulLeftCLM ℝ (mixedGaussianWeight : V → ℝ)).toLinearMap

/-- The underlying function of `mixedGaussianSchwartzToLp g` agrees with the map `fun v =>
stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v` almost everywhere with respect to `volume`. -/
private theorem coeFn_mixedGaussianSchwartzToLp (g : 𝓢(V, ℝ)) :
    ⇑(mixedGaussianSchwartzToLp g) =ᵐ[volume]
      fun v => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v := by
  filter_upwards [SchwartzMap.coeFn_toLp
    (SchwartzMap.smulLeftCLM ℝ (mixedGaussianWeight : V → ℝ) g) 2 (volume : Measure V)] with v hv
  change ((SchwartzMap.smulLeftCLM ℝ (mixedGaussianWeight : V → ℝ) g).toLp 2 volume) v = _
  rw [hv, SchwartzMap.smulLeftCLM_apply_apply mixedGaussianWeight.hasTemperateGrowth,
    mixedGaussianWeight_apply, smul_eq_mul]

/-- `mixedGaussianSchwartzToLp` has dense range. -/
private theorem denseRange_mixedGaussianSchwartzToLp : DenseRange mixedGaussianSchwartzToLp := by
  refine (Lp.dense_hasCompactSupport_contDiff (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono ?_
  rintro u ⟨f, hf, hc, hs⟩
  have hn (v : V) : mixedGaussianWeight v ≠ 0 := by
    rw [mixedGaussianWeight_apply]
    exact (Real.rpow_pos_of_pos (stdMaxwellian_pos v) _).ne'
  have hF : HasCompactSupport (fun v => f v / mixedGaussianWeight v) :=
    hc.mono (fun v hv hzero => hv (by simp [hzero]))
  let g : 𝓢(V, ℝ) := hF.toSchwartzMap (hs.div mixedGaussianWeight.smooth' hn)
  refine ⟨g, Lp.ext ?_⟩
  filter_upwards [coeFn_mixedGaussianSchwartzToLp g, hf] with v hv hu
  rw [hv, hu, ← mixedGaussianWeight_apply]
  change mixedGaussianWeight v * (f v / mixedGaussianWeight v) = f v
  field_simp [hn v]

/-- Extend a bilinear form bounded in the two Gaussian-weighted L² norms
along the common Schwartz embedding. -/
theorem exists_continuous_mixed_pairing_of_bound
    (T : 𝓢(V, ℝ) →ₗ[ℝ] 𝓢(V, ℝ) →ₗ[ℝ] ℝ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT' : ∀ g h : 𝓢(V, ℝ), ‖T g h‖ₑ ≤ C * mixedGaussianNorm g * mixedGaussianNorm h) :
    ∃ L : X →L[ℝ] X →L[ℝ] ℝ, (∀ u v, ‖L u v‖ ≤ C.toReal * ‖u‖ * ‖v‖) ∧
      ∀ g h : 𝓢(V, ℝ), L (mixedGaussianSchwartzToLp g) (mixedGaussianSchwartzToLp h) = T g h := by
  let F : 𝓢(V, ℝ) →ₗ[ℝ] 𝓢(V, ℝ) →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ :=
    T.compr₂ (LinearMap.id.smulRight (1 : ℝ →ₗ[ℝ] ℝ))
  have hN (g : 𝓢(V, ℝ)) : mixedGaussianNorm g = ‖mixedGaussianSchwartzToLp g‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (coeFn_mixedGaussianSchwartzToLp g)]
    rfl
  have hT (g h : 𝓢(V, ℝ)) :
      ‖T g h‖ ≤ C.toReal * ‖mixedGaussianSchwartzToLp g‖ * ‖mixedGaussianSchwartzToLp h‖ := by
    have hb := hT' g h
    rw [hN, hN] at hb
    simpa only [ENNReal.toReal_mul, toReal_enorm] using
      ENNReal.toReal_mono (by finiteness) hb
  have hF (g h' : 𝓢(V, ℝ)) (z : ℝ) :
      ‖F g h' z‖ ≤ C.toReal * ‖mixedGaussianSchwartzToLp g‖ *
        ‖mixedGaussianSchwartzToLp h'‖ * ‖z‖ := by
    change ‖T g h' * z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hT g h') (norm_nonneg _)
  obtain ⟨Q, hQ, hQ'⟩ := exists_extend_trilinear_of_bound F mixedGaussianSchwartzToLp
    mixedGaussianSchwartzToLp LinearMap.id denseRange_mixedGaussianSchwartzToLp
    denseRange_mixedGaussianSchwartzToLp denseRange_id ENNReal.toReal_nonneg hF
  let L : X →L[ℝ] X →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ X (ℝ →L[ℝ] ℝ) ℝ
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).comp Q
  refine ⟨L, fun u v => ?_, fun g h' => ?_⟩
  · change ‖Q u v 1‖ ≤ _
    simpa only [norm_one, mul_one] using hQ u v 1
  · change Q (mixedGaussianSchwartzToLp g) (mixedGaussianSchwartzToLp h') 1 = _
    have hEq := hQ' g h' (1 : ℝ)
    change Q (mixedGaussianSchwartzToLp g) (mixedGaussianSchwartzToLp h') 1 = F g h' 1 at hEq
    rw [hEq]
    change T g h' * 1 = T g h'

    rw [mul_one]

/-- Lemma 2.15 as a continuous bilinear pairing on the entire Gaussian
weighted (L²) space. Schwartz data identify the extension uniquely. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_continuous_mixed_pairing
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : X →L[ℝ] X →L[ℝ] ℝ,
      (∀ u v, ‖L u v‖ ≤ C * ‖u‖ * ‖v‖) ∧
      ∀ g h : 𝓢(V, ℝ), L (mixedGaussianSchwartzToLp g) (mixedGaussianSchwartzToLp h) =
        symmetricPerturbationPairing K g q h := by
  obtain ⟨J, hJ, hk, _, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨B, hB, hE⟩ := hJ.exists_schwartz_energy_le_weightedSobolev
  have hfin (g : 𝓢(V, ℝ)) : nonIsotropicEnergy J g ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hE g)
  obtain ⟨C, hC, h⟩ := hJ.exists_mixed_pairing_le
  let T := mixedPairingSchwartz J hk hJ.measurable_angular hfin
  obtain ⟨L, hL, hL'⟩ := exists_continuous_mixed_pairing_of_bound T hC
    (fun g h' => h g.continuous.measurable h'.continuous.measurable (hfin g) (hfin h'))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, L, hL, fun g h' => ?_⟩
  rw [hL']
  simp only [T, mixedPairingSchwartz, LinearMap.mk₂_apply, symmetricPerturbationPairing, he]

end KineticTheory.Boltzmann.AMUXY.JFA
