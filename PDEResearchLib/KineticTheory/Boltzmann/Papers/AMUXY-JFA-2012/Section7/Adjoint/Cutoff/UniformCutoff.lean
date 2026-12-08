import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothPhaseCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffKernel

/-! # Uniform cutoffs on differentiated collision tests

A bound for the absolute phase collision integral that does not depend on the cutoffs. The two
inputs `f` and `g` are fixed smooth functions, with `f` bounded and Lipschitz in `v` and `g` of
bounded non-isotropic energy on each slice. Their product vanishes outside a compact set of
positions, and the background `m` is dominated, together with its derivative, by a Gaussian. Then
the absolute integral of the symmetric integrand is at most `C (∫ₓ |||h(x, ·)|||²)^{1/2}`, which
costs only the dissipation of the test.

Since restricted kernels have smaller collision measures, the same bound holds for every angular
cutoff and relative-speed restriction. This provides the domination for the two cutoff limits
(`CutoffPhaseLimits.lean`) and the bound used in `Adjoint/Weights/CutoffWeightedBound.lean`.

## Main result

* `IsPowerLawNonCutoff.exists_lintegral_phaseBackgroundIntegrand_le_slice`.

## Proof outline

At each position the velocity integral of the absolute integrand is bounded by the Lipschitz slice
estimate `exists_lintegral_backgroundCollisionIntegrand_le_lipschitz` of Section 4, in
terms of the bounds on `f(x, ·)`, `g(x, ·)` and `|||h(x, ·)|||`. The slice vanishes for `x ∉ S` by
`phaseBackgroundIntegrand_eq_zero_of_slice`, and Cauchy–Schwarz on the compact set `S` gives the
square root of the integrated test dissipation.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "D" => nonIsotropicEnergy

/-- The phase integrand vanishes at every position `x` where one of the two input slices vanishes
identically. -/
private theorem AMUXY.JFA.phaseBackgroundIntegrand_eq_zero_of_slice {f g h : Phase → ℝ}
    (m : V → ℝ) (x : V)
    (hx : (∀ v, f (x, v) = 0) ∨ (∀ v, g (x, v) = 0)) (z : Z) :
    phaseBackgroundIntegrand m f g h (x, z) = 0 := by
  rcases hx with hf | hg
  · simp [phaseBackgroundIntegrand, backgroundCollisionIntegrand, perturbationInputDifference, hf]
  · simp [phaseBackgroundIntegrand, backgroundCollisionIntegrand, perturbationInputDifference, hg]

/-- With two fixed smooth inputs and bounded spatial support for their product, the absolute phase
integral costs only the test dissipation: `∫ |integrand| ≤ C (∫ₓ |||h(x, ·)|||²)^{1/2}`. At each
position the absolute velocity integral is bounded by the slice estimate. The bounds on `f` and `g`
are uniform in `x`, so it is at most `C |||h(x, ·)|||`, and the integral vanishes off the compact
set `S`. Cauchy–Schwarz on `S` gives the stated bound. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_phaseBackgroundIntegrand_le_slice
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (m : 𝓢(V, ℝ))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hm : ∀ v : V, ‖m v‖ ≤ a₀ * backgroundGaussian (3 / 16) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ a₀ * backgroundGaussian (3 / 16) v)
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ≥0∞} {a : ℝ} {L : ℝ≥0} (ha : 0 ≤ a)
    (hA : ∀ z, |f z| ≤ a) (hL : ∀ x : V, LipschitzWith L (fun v => f (x, v)))
    (hB : B ≠ ⊤) (hBg : ∀ x : V, D K (fun v => g (x, v)) ≤ B)
    {S : Set V} (hS : IsCompact S)
    (hZero : ∀ x ∉ S, (∀ v, f (x, v) = 0) ∨ (∀ v, g (x, v) = 0)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {h : Phase → ℝ}, Measurable h →
      (∀ x : V, D K (fun v => h (x, v)) ≠ ⊤) →
      (∫⁻ q : V × Z, ‖phaseBackgroundIntegrand m f g h q‖ₑ
        ∂((volume : Measure V).prod K.collisionMeasure)) ≤
        C * (∫⁻ x : V, D K (fun v => h (x, v))) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hc⟩ := hK.exists_lintegral_backgroundCollisionIntegrand_le_lipschitz m ha₀ hm hd
  let F := C₀ * ENNReal.ofReal ((L : ℝ) + 2 * a) * B ^ (1 / 2 : ℝ)
  let C := F * volume S ^ (1 / 2 : ℝ)
  have hC : C ≠ ⊤ := by
    have hVol : (volume : Measure V) S ≠ ⊤ := hS.measure_lt_top.ne
    unfold C F
    finiteness
  refine ⟨C, hC, fun {h} hh hD => ?_⟩
  let T (x : V) := D K (fun v => h (x, v))
  let G := phaseBackgroundIntegrand m f g h
  have hG : Measurable G := by
    have hm' := m.continuous.measurable
    unfold G phaseBackgroundIntegrand backgroundCollisionIntegrand
      perturbationInputDifference backgroundTestDifference
    fun_prop
  rw [lintegral_prod _ hG.enorm.aemeasurable]
  refine (lintegral_mono (g := S.indicator (fun x => F * T x ^ (1 / 2 : ℝ))) fun x => ?_).trans ?_
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hg' : Measurable (fun v => g (x, v)) := hg.comp (measurable_const.prodMk measurable_id)
      have hh' : Measurable (fun v => h (x, v)) := hh.comp (measurable_const.prodMk measurable_id)
      exact (hc ha (fun v => hA (x, v)) (hL x) hg' hh'
        (ne_top_of_le_ne_top hB (hBg x)) (hD x)).trans
        (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hBg x) (by norm_num))) le_rfl)
    · rw [indicator_of_notMem hx]
      simp only [G, phaseBackgroundIntegrand_eq_zero_of_slice _ _ (hZero x hx), enorm_zero,
        lintegral_zero, le_rfl]
  · rw [lintegral_indicator hS.measurableSet,
      lintegral_const_mul _ ((measurable_sliceEnergy K hh).pow_const _)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ((volume : Measure V).restrict S)
      Real.HolderConjugate.two_two
      (f := fun _ : V => (1 : ℝ≥0∞)) (g := fun x => T x ^ (1 / 2 : ℝ))
      aemeasurable_const ((measurable_sliceEnergy K hh).pow_const _).aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ,
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hH
    refine (mul_le_mul' le_rfl hH).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num))

end KineticTheory.Boltzmann
