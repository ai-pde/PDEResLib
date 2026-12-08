import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Translation

/-! # Compact velocity support reduces the dissipation to a translation norm

The density of smooth compactly supported functions in the energy-dissipation spaces of
[AMUXY12] is proved by cutoff and mollification. Mollification is easy to control in a norm given
by translations, and Proposition 2.2 shows that on functions supported in a fixed velocity ball the
non-isotropic norm `|||·|||` is equivalent to the `H^s` norm in `v` (the polynomial weights being
bounded there). This file integrates this equivalence in `x` and defines the common phase
mollifier.

## Main definitions

* `AMUXY.JFA.phaseMollifierBump n`, `AMUXY.JFA.phaseMollifier n`: the smooth bump of radius
  `1/(n+1)` on `ℝ⁶` and its normalization.
* `AMUXY.JFA.mollifyPhaseComponent n f`: convolution of `f` with `phaseMollifier n`.

## Main results

* `IsPowerLawNonCutoff.exists_compact_sliceDissipation_comparable`: for `f` vanishing when
  `|v| > R`, `∫ |||f(x, ·)|||² dx` is comparable to `‖f‖²_{L²} + ∫ ‖f(x, ·)‖²_{Ḣ^s_v} dx`.
* `IsPowerLawNonCutoff.mollifyPhaseComponent_converges_of_support`: for compactly supported `f`
  with finite dissipation, the mollifications are smooth, supported in a fixed ball, and converge
  to `f` in `L²` and in the phase dissipation.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff Convolution ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Compactly supported velocity components have equivalent non-isotropic
and fractional norms, with the same constant after integrating in position. Here `E` is the
translation form `velocityFractionalEnergy s f` of `∫ ‖f(x, ·)‖²_{Ḣ^s_v} dx` plus `‖f‖²_{L²}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_compact_sliceDissipation_comparable
    {K : CollisionKernel 3}
    {s γ R : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Phase → ℝ, Measurable f →
      (∀ z, R < ‖z.2‖ → f z = 0) →
      let E := velocityFractionalEnergy s f + eLpNorm f 2 volume ^ 2
      sliceDissipation K f ≤ C * E ∧ E ≤ C * sliceDissipation K f := by
  obtain ⟨J, hJK, hJm, hJ, hCollision⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, has⟩ := hJK.grazing_asymptotic
  have he (g : V → ℝ) : nonIsotropicEnergy K g = nonIsotropicEnergy J g := by
    unfold nonIsotropicEnergy
    rw [hCollision]
  obtain ⟨C, hC, hBound⟩ := exists_nonIsotropicEnergy_comparable_fracDiff_of_support J
    hJK.s_pos hJK.s_lt_one hJK.neg_three_lt_gamma hb hR hJK.forward_supported hJm
    hJK.measurable_angular hJ hJK.angular_mass_finite has
  refine ⟨C, hC, fun f hf hSupp => ?_⟩
  let F (x : V) := fracDiffENorm volume univ 2 s (fun v => f (x, v)) ^ (2 : ℝ)
  let G (x : V) := ∫⁻ v : V, ENNReal.ofReal (f (x, v) ^ 2)
  let E (x : V) := nonIsotropicEnergy K (fun v => f (x, v))
  have hF : Measurable F := measurable_velocityFractionalSlice s hf
  have hG : Measurable G := by
    apply Measurable.lintegral_prod_right
    fun_prop
  have hE : Measurable E := measurable_sliceEnergy K hf
  have hSum : (∫⁻ x, F x + G x) = velocityFractionalEnergy s f + eLpNorm f 2 volume ^ 2 := by
    rw [velocityFractionalEnergy_eq_slices s hf, lintegral_add_left hF, eLpNorm_two_sq]
    congr 1
    have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f z ^ 2)) := by fun_prop
    have hl := lintegral_prod (μ := (volume : Measure V)) (ν := (volume : Measure V))
      _ hmeas.aemeasurable
    rw [← hl]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpoint (x : V) : E x ≤ C * (F x + G x) ∧ F x + G x ≤ C * E x := by
    have hg : Measurable (fun v => f (x, v)) := hf.comp (measurable_const.prodMk measurable_id)
    have h := hBound _ hg (fun v hv => hSupp (x, v) hv)
    simpa only [E, F, G, he] using h
  change (∫⁻ x, E x) ≤ C * _ ∧ _ ≤ C * ∫⁻ x, E x
  have hFG : Measurable (fun x => F x + G x) := hF.add hG
  rw [← hSum, ← lintegral_const_mul _ hFG, ← lintegral_const_mul _ hE]
  exact ⟨lintegral_mono fun x => (hpoint x).1, lintegral_mono fun x => (hpoint x).2⟩

/-- The common phase mollifier before normalization, with radius `1 / (n + 1)`. -/
def AMUXY.JFA.phaseMollifierBump (n : ℕ) : ContDiffBump (0 : Phase) :=
  bumpOfRadius Phase (1 / ((n : ℝ) + 1))

/-- The radius of the common phase mollifier. -/
theorem AMUXY.JFA.phaseMollifierBump_rOut (n : ℕ) :
    (phaseMollifierBump n).rOut = 1 / ((n : ℝ) + 1) :=
  bumpOfRadius_rOut (by positivity)

/-- The common phase mollifier is an approximate identity. -/
theorem AMUXY.JFA.tendsto_phaseMollifierBump_rOut :
    Tendsto (fun n => (phaseMollifierBump n).rOut) atTop (𝓝 0) := by
  simpa only [phaseMollifierBump_rOut] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- The normalized phase mollifier used for every derivative component. -/
def AMUXY.JFA.phaseMollifier (n : ℕ) : Phase → ℝ :=
  (phaseMollifierBump n).normed volume

/-- Convolution with the phase mollifier. -/
def AMUXY.JFA.mollifyPhaseComponent (n : ℕ) (f : Phase → ℝ) : Phase → ℝ :=
  phaseMollifier n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- A compactly supported phase component of finite dissipation has smooth,
compactly supported approximations in both the phase energy and the slice dissipation. The
dissipation convergence uses the equivalence with the translation norm, in which convolution
converges. -/
theorem NonCutoff.IsPowerLawNonCutoff.mollifyPhaseComponent_converges_of_support
    {K : CollisionKernel 3}
    {s γ R : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hR : 0 ≤ R) {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hE : sliceDissipation K f ≠ ⊤)
    (hSupp : ∀ z, R < ‖z‖ → f z = 0) :
    (∀ n, ContDiff ℝ ∞ (mollifyPhaseComponent n f)) ∧
      (∀ n, Function.support (mollifyPhaseComponent n f) ⊆ closedBall 0 (R + 1)) ∧
      Tendsto (fun n => eLpNorm (mollifyPhaseComponent n f - f) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => sliceDissipation K (mollifyPhaseComponent n f - f)) atTop (𝓝 0) := by
  let E (g : Phase → ℝ) := velocityFractionalEnergy s g + eLpNorm g 2 volume ^ 2
  obtain ⟨C, hC, hBound⟩ :=
    hK.exists_compact_sliceDissipation_comparable (R := R + 1) (by linarith)
  have hfSupp (z : Phase) (hz : R + 1 < ‖z.2‖) : f z = 0 :=
    hSupp z (lt_of_lt_of_le (by linarith) (norm_snd_le z))
  have hfin : E f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hE) (hBound f hf hfSupp).2
  let φ := phaseMollifierBump
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let u (n : ℕ) := (φ n).normed volume ⋆[L, volume] f
  have hrOne (n : ℕ) : (φ n).rOut ≤ 1 := by
    rw [phaseMollifierBump_rOut, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht := tendsto_phaseMollifierBump_rOut
  have hSupport (n : ℕ) : Function.support (u n) ⊆ closedBall 0 (R + 1) := by
    refine (support_convolution_subset _).trans ?_
    intro z hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    have ha' := mem_closedBall_zero_iff.mp (support_normed_subset_closedBall (μ := volume) (φ n) ha)
    have hb' : ‖b‖ ≤ R := le_of_not_gt fun hh => hb (hSupp b hh)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by linarith [ha'.trans (hrOne n)])
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left L (φ n).contDiff_normed
      (hf₂.locallyIntegrable (by norm_num))
  have hL2 : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub ht (by norm_num) (by norm_num) hf₂
  have hFrac : Tendsto (fun n => velocityFractionalEnergy s (u n - f)) atTop (𝓝 0) :=
    tendsto_velocityFractionalEnergy_mollification hf hf₂ (ENNReal.add_ne_top.mp hfin).1 ht
  refine ⟨hSmooth, hSupport, hL2, ?_⟩
  change Tendsto (fun n => sliceDissipation K (u n - f)) atTop (𝓝 0)
  have hsum : Tendsto (fun n => C * E (u n - f)) atTop (𝓝 0) := by
    have hsq := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hL2
    simpa [E, Function.comp_def] using
      ENNReal.Tendsto.const_mul (hFrac.add hsq) (a := C) (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) fun n => ?_
  apply (hBound _ ((hSmooth n).continuous.measurable.sub hf) ?_).1
  intro z hz
  have hz' := lt_of_lt_of_le hz (norm_snd_le z)
  have hu : u n z = 0 := Function.notMem_support.mp fun hm =>
    (not_le_of_gt hz') (mem_closedBall_zero_iff.mp (hSupport n hm))
  simp only [Pi.sub_apply, hu, hfSupp z hz, sub_zero]

end KineticTheory.Boltzmann
