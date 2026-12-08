import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.SmoothPhaseEnergy

/-! # Absolute phase integrability of the tested collision integral on the core

This file defines the phase form of the tested trilinear operator of Section 4 of [AMUXY12],

  `phaseBackgroundPairing K m f g h = ∫_x (T(f(x, ·), g(x, ·), m), h(x, ·)) dx`,

as the spatial integral of the symmetric velocity form `backgroundCollisionPairing`, and proves
that its integrand is absolutely integrable over `ℝ³_x` times the collision variables for smooth
compactly supported fields and every Maxwellian derivative background. The bound uses the Lipschitz
input estimate in velocity at each `x` and the compact spatial support of the test.

## Main definitions

* `AMUXY.JFA.phaseBackgroundIntegrand m f g h`: the symmetric integrand at `(x, collision)`.
* `AMUXY.JFA.phaseBackgroundPairing K m f g h`: the phase pairing.

## Main results

* `IsPowerLawNonCutoff.integrable_phaseBackgroundIntegrand_of_sliceBounds`: integrability under
  uniform slice bounds (`f` bounded and uniformly Lipschitz in `v`, `|||g(x, ·)|||` and
  `|||h(x, ·)|||` bounded) and compact support of `h`.
* `IsPowerLawNonCutoff.integrable_phaseBackgroundIntegrand`: integrability on the `C¹`
  compactly supported core.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The raw symmetric collision integrand on the full phase space: at `(x, z)` it is
`backgroundCollisionIntegrand m` of the three slices at `x`, evaluated at the collision variables
`z`. -/
def AMUXY.JFA.phaseBackgroundIntegrand (m : V → ℝ) (f g h : Phase → ℝ) (z : V × Z) : ℝ :=
  backgroundCollisionIntegrand m (fun v => f (z.1, v)) (fun v => g (z.1, v))
    (fun v => h (z.1, v)) z.2

/-- Spatial integral of the common symmetric velocity collision form:
`∫_x (T(f(x, ·), g(x, ·), m), h(x, ·)) dx`. -/
def AMUXY.JFA.phaseBackgroundPairing (K : CollisionKernel 3) (m : V → ℝ) (f g h : Phase → ℝ) : ℝ :=
  ∫ x : V, backgroundCollisionPairing K m (fun v => f (x, v)) (fun v => g (x, v))
    (fun v => h (x, v))

/-- Phase integrability from uniform slice bounds and compact spatial
support of the test. The velocity Maxwellians need no spatial cutoff. The integrand is bounded at
each `x` by the Lipschitz input estimate, uniformly in `x`, and vanishes outside the spatial
support of `h`. -/
theorem NonCutoff.IsPowerLawNonCutoff.integrable_phaseBackgroundIntegrand_of_sliceBounds
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (E : List V) {f g h : Phase → ℝ}
    (hfM : Measurable f) (hgM : Measurable g) (hhM : Measurable h)
    (hhc : HasCompactSupport h) {a : ℝ} (ha : 0 ≤ a) {L : ℝ≥0}
    (hx : ∀ z, |f z| ≤ a) (hL : ∀ x : V, LipschitzWith L (fun v => f (x, v)))
    {B H : ℝ≥0∞} (hB : B ≠ ⊤) (hH : H ≠ ⊤)
    (hB' : ∀ x : V, nonIsotropicEnergy K (fun v => g (x, v)) ≤ B)
    (hH' : ∀ x : V, nonIsotropicEnergy K (fun v => h (x, v)) ≤ H) :
    Integrable (phaseBackgroundIntegrand (maxwellianDerivative E) f g h)
      ((volume : Measure V).prod K.collisionMeasure) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure; infer_instance
  let m := maxwellianDerivative E
  let I := phaseBackgroundIntegrand m f g h
  have hmM := m.continuous.measurable
  have hI : Measurable I := by
    unfold I phaseBackgroundIntegrand backgroundCollisionIntegrand perturbationInputDifference
      backgroundTestDifference
    fun_prop
  obtain ⟨R, _, hR⟩ := exists_phase_support_radius hhc
  obtain ⟨a₀, ha₀, hm, hd⟩ := exists_maxwellianDerivative_bounds E
  obtain ⟨A, hA, hA'⟩ := hK.exists_lintegral_backgroundCollisionIntegrand_le
  obtain ⟨D, hD, hD'⟩ := hK.exists_weightedVelocityEnergy_le
  obtain ⟨J, hJ, hj, hk, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨U, _, hU, _, hU', _⟩ := hJ.exists_lipschitz_redistributed_squares_le hj hk
  let P := 2 * U * ((ENNReal.ofReal a) ^ 2 * B +
    (ENNReal.ofReal ((L : ℝ) + 2 * a)) ^ 2 * (D * B))
  have hP : P ≠ ⊤ := by unfold P; finiteness
  let C := A * ENNReal.ofReal a₀ * P ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)
  have hC : C ≠ ⊤ := by
    unfold C
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hP))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH)
  refine ⟨hI.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
  rw [lintegral_prod _ hI.enorm.aemeasurable]
  refine ((lintegral_mono (g := (closedBall (0 : V) R).indicator (fun _ => C)) fun x =>
    ?_)).trans_lt ?_
  · by_cases hxR : x ∈ closedBall (0 : V) R
    · rw [indicator_of_mem hxR]
      let F (v : V) := f (x, v)
      let G (v : V) := g (x, v)
      let T (v : V) := h (x, v)
      have hG : Measurable G := hgM.comp (measurable_const.prodMk measurable_id)
      have hT : Measurable T := hhM.comp (measurable_const.prodMk measurable_id)
      have hE (u : V → ℝ) : nonIsotropicEnergy J u = nonIsotropicEnergy K u := by
        simp only [nonIsotropicEnergy, hmeasure]
      have hIn : gaussianWeightedInputEnergy K 1 F G ≤ P := by
        have h := hU' ha (fun v => hx (x, v)) (hL x) hG
          (by rw [hE]; exact ne_top_of_le_ne_top hB (hB' x))
        rw [hE] at h
        rw [show gaussianWeightedInputEnergy K 1 F G = gaussianWeightedInputEnergy J 1 F G by
          simp only [gaussianWeightedInputEnergy, hmeasure]]
        exact h.trans (by
          unfold P
          gcongr
          · exact hB' x
          · exact (hD' hG).trans (mul_le_mul' le_rfl (hB' x)))
      exact (hA' m ha₀ hm hd (hL x).continuous.measurable hG hT
        (ne_top_of_le_ne_top hH (hH' x))).trans (by
          unfold C
          gcongr
          exact hH' x)
    · rw [indicator_of_notMem hxR]
      have he (v : V) : h (x, v) = 0 :=
        not_ne_iff.mp (fun hn => hxR (mem_closedBall_zero_iff.mpr (hR (x, v) hn).1))
      simp only [I, phaseBackgroundIntegrand, backgroundCollisionIntegrand,
        backgroundTestDifference, he, mul_zero, sub_self, enorm_zero, lintegral_zero, le_refl]
  · rw [lintegral_indicator isClosed_closedBall.measurableSet, lintegral_const,
      Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top hC.lt_top (isCompact_closedBall _ _).measure_lt_top

/-- The common symmetric form is absolutely integrable in all its
variables for smooth compactly supported phase inputs; the slice bounds come from
`exists_phaseSlice_lipschitz` and `exists_smoothSliceEnergy_le`. -/
theorem NonCutoff.IsPowerLawNonCutoff.integrable_phaseBackgroundIntegrand
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (E : List V) {f g h : Phase → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    Integrable (phaseBackgroundIntegrand (maxwellianDerivative E) f g h)
      ((volume : Measure V).prod K.collisionMeasure) := by
  obtain ⟨a, ha, L, hx, hL⟩ := exists_phaseSlice_lipschitz hf hfc
  obtain ⟨_, B, hB, hB'⟩ := hK.exists_smoothSliceEnergy_le hg hgc
  obtain ⟨_, H, hH, hH'⟩ := hK.exists_smoothSliceEnergy_le hh hhc
  exact hK.integrable_phaseBackgroundIntegrand_of_sliceBounds E hf.continuous.measurable
    hg.continuous.measurable hh.continuous.measurable hhc ha hx hL hB hH hB' hH'

end KineticTheory.Boltzmann
