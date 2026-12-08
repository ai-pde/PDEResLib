import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothPhaseSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.CompactSupport

/-! # Uniform bounds of the compactly supported phase test core

The weighted estimates of Section 4 of [AMUXY12] are first proved for smooth compactly supported
phase functions `f(x, v)` and then extended by density. This file collects the elementary uniform
bounds for such `f`: its velocity slices `f(x, ·)` have `L²` norms and Lipschitz constants bounded
uniformly in `x`, and consequently, by the Lipschitz input estimate of the non-isotropic norm,
`|||f(x, ·)|||²` is bounded uniformly in `x` and `∫ |||f(x, ·)|||² dx` is finite.

## Main results

* `exists_eLpNorm_phaseSlice_le`: `sup_x ‖f(x, ·)‖_{L²_v} < ∞` for continuous compactly supported
  `f`.
* `exists_phaseSlice_lipschitz`: `f` is bounded and its slices are uniformly Lipschitz.
* `IsPowerLawNonCutoff.exists_smoothSliceEnergy_le`: `sliceDissipation K f < ∞` and
  `sup_x |||f(x, ·)|||² < ∞` for `C¹` compactly supported `f`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3

/-- Norm bounds for a compactly supported phase function give uniform
bounds for its velocity slices: `‖f(x, ·)‖_{L²_v} ≤ C` for all `x`, since the slices are bounded
and supported in a fixed ball. -/
theorem exists_eLpNorm_phaseSlice_le {F : Type*} [NormedAddCommGroup F]
    {f : Phase → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : V, eLpNorm (fun v : V => f (x, v)) 2 volume ≤ C := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Phase)
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hc
  let B := closedBall (0 : V) R
  have h₀ (x v : V) (hv : v ∉ B) : f (x, v) = 0 := by
    by_contra hn
    have h := mem_closedBall_zero_iff.mp (hR (subset_closure hn))
    exact hv (mem_closedBall_zero_iff.mpr ((norm_snd_le (x, v)).trans h))
  let a := max A 0
  let C := ENNReal.ofReal a * (volume B) ^ (1 / 2 : ℝ)
  have hB : (volume : Measure V) B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB), fun x => ?_⟩
  have hle (v : V) : ‖f (x, v)‖ ≤ ‖B.indicator (fun _ => a) v‖ := by
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv, Real.norm_of_nonneg (le_max_right _ _)]
      exact (hA (x, v)).trans (le_max_left _ _)
    · simp only [h₀ x v hv, indicator_of_notMem hv, norm_zero, le_refl]
  refine (eLpNorm_mono hle).trans_eq ?_
  rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet (by norm_num) (by simp),
    ← ofReal_norm, Real.norm_of_nonneg (le_max_right _ _)]
  norm_num only [ENNReal.toReal_ofNat]
  rfl

/-- Phase slices of a compact smooth function are uniformly bounded and
uniformly Lipschitz in velocity: `|f| ≤ A` and every `v ↦ f(x, v)` is `L`-Lipschitz. -/
theorem exists_phaseSlice_lipschitz {f : Phase → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ L : ℝ≥0, (∀ z, |f z| ≤ A) ∧
      ∀ x : V, LipschitzWith L (fun v : V => f (x, v)) := by
  obtain ⟨A, hA⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨L, hL⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨max A 0, le_max_right _ _, L.toNNReal, ?_, fun x => ?_⟩
  · intro z
    rw [← Real.norm_eq_abs]
    exact (hA z).trans (le_max_left _ _)
  · have hLip : LipschitzWith L.toNNReal f := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable one_ne_zero)
      intro z
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
      exact (hL z).trans (le_max_left _ _)
    have hx : LipschitzWith 1 (fun v : V => (x, v)) := by
      intro v w
      rw [Prod.edist_eq, edist_self, zero_max, ENNReal.coe_one, one_mul]
    simpa only [mul_one, Function.comp_def] using hLip.comp hx

/-- The velocity gradients of the slices are bounded in `L²_v` uniformly in `x`. -/
private theorem exists_eLpNorm_velocityGradient_le {f : Phase → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : V,
      eLpNorm (fderiv ℝ (fun v : V => f (x, v))) 2 volume ≤ C := by
  let L : V →L[ℝ] Phase := ContinuousLinearMap.inr ℝ V V
  let F (z : Phase) : V →L[ℝ] ℝ := (fderiv ℝ f z).comp L
  have hF : Continuous F := (ContinuousLinearMap.compL ℝ V Phase ℝ).flip L |>.continuous.comp
    (hf.continuous_fderiv one_ne_zero)
  have hFc : HasCompactSupport F := (hc.fderiv (𝕜 := ℝ)).mono (fun z hz hzero => by
    exact hz (by simp [F, hzero]))
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_phaseSlice_le hF hFc
  refine ⟨C, hC, fun x => ?_⟩
  have he (v : V) : fderiv ℝ (fun w : V => f (x, w)) v = F (x, v) := by
    let G (w : V) := L w + (x, 0)
    have hg : HasFDerivAt G L v := L.hasFDerivAt.add_const _
    have hG (w : V) : G w = (x, w) := by simp [G, L]
    have hd := ((hf.differentiable one_ne_zero (G v)).hasFDerivAt.comp v hg).fderiv
    have hFG : (fun w : V => f (x, w)) = f ∘ G := funext fun w => congrArg f (hG w).symm
    rw [hFG, hd, hG]
  rw [funext he]
  exact h x

/-- Smooth compactly supported phase fields have finite dissipation,
with a uniform pointwise velocity bound: `∫ |||f(x, ·)|||² dx < ∞` and `|||f(x, ·)|||² ≤ C` for
every `x`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_smoothSliceEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {f : Phase → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    sliceDissipation K f ≠ ⊤ ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : V, nonIsotropicEnergy K (fun v => f (x, v)) ≤ C := by
  obtain ⟨R, hR, hR'⟩ := exists_phase_support_radius hc
  obtain ⟨A, hA, hA'⟩ := exists_eLpNorm_phaseSlice_le hf.continuous hc
  obtain ⟨B, hB, hB'⟩ := exists_eLpNorm_velocityGradient_le hf hc
  obtain ⟨C, hC, hC'⟩ := exists_fracDiffENorm_le_of_contDiff
    (μ := (volume : Measure V)) (G := ℝ) (p := 2) (by norm_num) (by simp)
    hK.s_pos hK.s_lt_one
  obtain ⟨D, hD, hD'⟩ := hK.exists_compact_sliceDissipation_comparable hR
  let P := (C * (A + B)) ^ 2 + A ^ 2
  have hP : P ≠ ⊤ := by unfold P; finiteness
  have hsupport (z : Phase) (hz : R < ‖z.2‖) : f z = 0 :=
    not_ne_iff.mp (fun hn => hz.not_ge (hR' z hn).2)
  have hfrac (x : V) :
      fracDiffENorm volume univ 2 s (fun v : V => f (x, v)) ^ (2 : ℝ) ≤
        (C * (A + B)) ^ 2 := by
    have hg : ContDiff ℝ 1 (fun v : V => f (x, v)) := hf.comp (contDiff_const.prodMk contDiff_id)
    rw [ENNReal.rpow_two]
    exact pow_le_pow_left' ((hC' _ hg).trans (mul_le_mul' le_rfl (add_le_add (hA' x) (hB' x)))) 2
  have hInt : velocityFractionalEnergy s f ≠ ⊤ := by
    rw [velocityFractionalEnergy_eq_slices _ hf.continuous.measurable]
    apply ne_top_of_le_ne_top
      (b := volume (closedBall (0 : V) R) * (C * (A + B)) ^ 2)
    · exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (by finiteness)
    · refine (lintegral_mono (g := (closedBall (0 : V) R).indicator (fun _ => (C * (A + B)) ^ 2))
        fun x => ?_).trans_eq ?_
      · by_cases hx : x ∈ closedBall (0 : V) R
        · rw [indicator_of_mem hx]
          exact hfrac x
        · have he : (fun v : V => f (x, v)) = 0 := by
            funext v
            exact not_ne_iff.mp (fun hn => hx (mem_closedBall_zero_iff.mpr (hR' (x, v) hn).1))
          simp [he, indicator_of_notMem hx]
      · rw [lintegral_indicator isClosed_closedBall.measurableSet, lintegral_const,
          Measure.restrict_apply_univ, mul_comm]
  have hLp := hf.continuous.memLp_of_hasCompactSupport hc (p := (2 : ℝ≥0∞))
    (μ := (volume : Measure Phase))
  have hL₂ : eLpNorm f 2 volume ≠ ⊤ := hLp.2.ne
  refine ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top hD (by finiteness))
    (hD' f hf.continuous.measurable hsupport).1, ?_⟩
  obtain ⟨J, hJ, hj, hk, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨a, ha, hlim⟩ := hJ.grazing_asymptotic
  obtain ⟨E, hE, hE'⟩ := exists_nonIsotropicEnergy_comparable_fracDiff_of_support J
    hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma ha hR hJ.forward_supported hj
    hJ.measurable_angular hk hJ.angular_mass_finite hlim
  refine ⟨E * P, ENNReal.mul_ne_top hE hP, fun x => ?_⟩
  have hmeas : Measurable (fun v : V => f (x, v)) :=
    hf.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have h := (hE' (fun v => f (x, v)) hmeas (fun v hv => hsupport (x, v) hv)).1
  rw [show nonIsotropicEnergy K (fun v => f (x, v)) =
    nonIsotropicEnergy J (fun v => f (x, v)) by simp only [nonIsotropicEnergy, he]]
  refine h.trans (mul_le_mul' le_rfl (add_le_add (by
    simpa only [ENNReal.rpow_two] using hfrac x) ?_))
  have he₂ : (∫⁻ v : V, ENNReal.ofReal (f (x, v) ^ 2)) =
      eLpNorm (fun v : V => f (x, v)) 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    apply lintegral_congr
    intro v
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  change (∫⁻ v : V, ENNReal.ofReal (f (x, v) ^ 2)) ≤ A ^ 2
  rw [he₂]
  exact pow_le_pow_left' (hA' x) 2

end KineticTheory.Boltzmann.AMUXY.JFA
