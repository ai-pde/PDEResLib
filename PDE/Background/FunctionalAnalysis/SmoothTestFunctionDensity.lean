import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PDE.Background.FunctionalAnalysis.TestFunctionPairingND

/-!
# Density of smooth test functions in `C¹_c(U)` for weak identities

A weak (distributional) identity `∫ Σⱼ ∂_{vⱼ}ψ · Fⱼ = 0` that is known for all **smooth**
compactly supported test functions `ψ` supported in an open set `U` extends to all **`C¹`**
compactly supported test functions supported in `U`, as soon as the flux `F` is continuous on `U`.
This is the standard mollification argument (Evans, Appendix C.4):

* `exists_smooth_approx_of_contDiff_one`: for `φ ∈ C¹_c(U)` the mollifications
  `ψₙ = ηₙ ⋆ φ` (normalised bumps `ηₙ` of radius `→ 0`) are `C^∞`, supported in a fixed compact
  `K ⊆ U` (a closed thickening of `tsupport φ`), uniformly bounded together with each
  directional derivative, and `ψₙ → φ`, `∂_vψₙ → ∂_vφ` pointwise (the directional derivative of
  a convolution is the convolution with the directional derivative;
  Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right`, `convolution_precompR_apply`,
  `ContDiffBump.convolution_tendsto_right_of_continuous`).
* `integral_sum_dirDeriv_mul_eq_zero_of_forall_smooth`: the extension of the weak identity by
  dominated convergence.

The second statement is the *weak divergence-form identity* used for `C¹` test functions such as
`η² ∂ₖu` (`u ∈ C²`) in interior regularity estimates.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution

namespace PDE.Background.FunctionalAnalysis.SmoothTestFunctionDensity

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The convolution of a normalised bump with a bounded measurable function is bounded by the
same constant. -/
theorem abs_normed_convolution_le (ρ : ContDiffBump (0 : E)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g μ) (hM : ∀ x, |g x| ≤ M) (x : E) :
    |(ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have := dist_convolution_le (μ := μ) (x₀ := x) (z₀ := (0 : ℝ)) hM0
    ρ.support_normed_eq.subset ρ.nonneg_normed ρ.integral_normed hg
    (fun y _ => by rw [dist_zero_right, Real.norm_eq_abs]; exact hM y)
  rwa [dist_zero_right, Real.norm_eq_abs] at this

/-- The support of `ρ ⋆ φ` lies in the closed `rOut`-thickening of `tsupport φ`. -/
theorem tsupport_normed_convolution_subset (ρ : ContDiffBump (0 : E)) (φ : E → ℝ) {δ : ℝ}
    (hδ : ρ.rOut ≤ δ) :
    tsupport (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) ⊆ cthickening δ (tsupport φ) := by
  refine closure_minimal ?_ isClosed_cthickening
  refine (support_convolution_subset _).trans ?_
  rintro z ⟨a, ha, b, hb, rfl⟩
  rw [ρ.support_normed_eq, mem_ball_zero_iff] at ha
  refine mem_cthickening_of_dist_le _ b δ _ (subset_tsupport _ hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ha.le.trans hδ

include μ in
/-- **Smooth approximation of a `C¹` test function.**  If `φ ∈ C¹` has compact support
contained in the open set `U`, there are a compact `K ⊆ U` and smooth `ψₙ` supported in `K`
with `ψₙ → φ` and `∂_vψₙ → ∂_vφ` pointwise for every direction `v`, all uniformly bounded.
(The mollification uses the Haar measure `μ`, which does not appear in the statement.) -/
theorem exists_smooth_approx_of_contDiff_one {U : Set E} (hU : IsOpen U) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∃ (K : Set E) (ψ : ℕ → E → ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ (∀ n, tsupport (ψ n) ⊆ K) ∧
      (∃ M, ∀ n x, |ψ n x| ≤ M) ∧ (∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (φ x))) ∧
      (∀ v : E, ∃ M, ∀ n x, |fderiv ℝ (ψ n) x v| ≤ M) ∧
      (∀ (v : E) (x : E),
        Tendsto (fun n => fderiv ℝ (ψ n) x v) atTop (𝓝 (fderiv ℝ φ x v))) := by
  obtain ⟨δ, hδ, hδU⟩ := hφc.exists_cthickening_subset_open hU hφU
  -- the bumps `ρ n` with `rOut = δ / (n + 2) → 0`
  let ρ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨δ / ((n + 2 : ℕ) : ℝ) / 2, δ / ((n + 2 : ℕ) : ℝ), by positivity, by
      have : 0 < δ / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith⟩
  have hρOut : ∀ n, (ρ n).rOut = δ / ((n + 2 : ℕ) : ℝ) := fun n => rfl
  have hρδ : ∀ n, (ρ n).rOut ≤ δ := fun n => by
    rw [hρOut]
    have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    exact div_le_self hδ.le h2
  have hρ0 : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := by
    simp only [hρOut]
    exact (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
  have hρli : ∀ n, LocallyIntegrable ((ρ n).normed μ) μ := fun n =>
    (ρ n).integrable_normed.locallyIntegrable
  let ψ : ℕ → E → ℝ := fun n => (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ
  have hφcont : Continuous φ := hφ.continuous
  have hDφcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  -- the directional derivative of `ψ n` is the convolution with the directional derivative
  have hDψ : ∀ n x v, fderiv ℝ (ψ n) x v =
      ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun a => fderiv ℝ φ a v) x := by
    intro n x v
    have hd := hφc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hρli n) hφ x
    rw [hd.fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hρli n) (hφc.fderiv ℝ)
      hDφcont x v
  refine ⟨cthickening δ (tsupport φ), ψ, hφc.cthickening, hδU, fun n => ?_, fun n => ?_, ?_, ?_,
    fun v => ?_, fun v x => ?_⟩
  · exact (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hφcont.locallyIntegrable)
  · exact tsupport_normed_convolution_subset (ρ n) φ (hρδ n)
  · obtain ⟨M, hM⟩ := hφcont.bounded_above_of_compact_support hφc
    exact ⟨M, fun n x => abs_normed_convolution_le (ρ n) hφcont.aestronglyMeasurable
      (fun y => by simpa [Real.norm_eq_abs] using hM y) x⟩
  · intro x
    exact ContDiffBump.convolution_tendsto_right_of_continuous hρ0 hφcont x
  · have hc : Continuous fun a => fderiv ℝ φ a v := hDφcont.clm_apply continuous_const
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support (hasCompactSupport_dirDeriv hφc v)
    refine ⟨M, fun n x => ?_⟩
    rw [hDψ]
    exact abs_normed_convolution_le (ρ n) hc.aestronglyMeasurable
      (fun y => by simpa [Real.norm_eq_abs] using hM y) x
  · have hc : Continuous fun a => fderiv ℝ φ a v := hDφcont.clm_apply continuous_const
    simp only [hDψ]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hρ0 hc x

/-- **Weak identities extend from smooth to `C¹` test functions.**  Let `F = (Fⱼ)` be a finite
family of functions continuous on the open set `U` and `v = (vⱼ)` directions.  If
`∫ Σⱼ ∂_{vⱼ}ψ · Fⱼ = 0` for every smooth compactly supported `ψ` with `tsupport ψ ⊆ U`, then the
same holds for every `C¹` compactly supported `φ` with `tsupport φ ⊆ U` (mollification and
dominated convergence). -/
theorem integral_sum_dirDeriv_mul_eq_zero_of_forall_smooth {U : Set E} (hU : IsOpen U)
    {ι : Type*} [Fintype ι] (v : ι → E) {F : E → ι → ℝ}
    (hF : ∀ j, ContinuousOn (fun x => F x j) U)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, ∑ j, fderiv ℝ ψ x (v j) * F x j ∂μ = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, ∑ j, fderiv ℝ φ x (v j) * F x j ∂μ = 0 := by
  obtain ⟨K, ψ, hK, hKU, hψs, hψK, -, -, hψM, hψlim⟩ :=
    exists_smooth_approx_of_contDiff_one (μ := μ) hU hφ hφc hφU
  choose M hM using fun j => hψM (v j)
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans (hψK n))
  have hψU : ∀ n, tsupport (ψ n) ⊆ U := fun n => (hψK n).trans hKU
  -- the integrals along the approximating sequence vanish
  have hzero : ∀ n, ∫ x, ∑ j, fderiv ℝ (ψ n) x (v j) * F x j ∂μ = 0 := fun n =>
    h (ψ n) (hψs n) (hψc n) (hψU n)
  -- dominated convergence
  have hDψU : ∀ n j, tsupport (fun x => fderiv ℝ (ψ n) x (v j)) ⊆ U := fun n j =>
    (tsupport_dirDeriv_subset (ψ n) (v j)).trans (hψU n)
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => ∑ j, fderiv ℝ (ψ n) x (v j) * F x j) μ := by
    intro n
    refine Continuous.aestronglyMeasurable (continuous_finsetSum _ fun j _ => ?_)
    have := continuous_mul_of_continuousOn_of_tsupport_subset hU (hF j)
      (contDiff_dirDeriv_infty (hψs n) (v j)).continuous (hDψU n j)
    simpa only [mul_comm] using this
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  set bound : E → ℝ := K.indicator fun x => ∑ j, M j * |F x j| with hbound_def
  have hbound_int : Integrable bound μ := by
    refine IntegrableOn.integrable_indicator ?_ hKmeas
    refine ContinuousOn.integrableOn_compact hK ?_
    exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ((hF j).mono hKU).abs
  have h_bound : ∀ n, ∀ᵐ x ∂μ, ‖∑ j, fderiv ℝ (ψ n) x (v j) * F x j‖ ≤ bound x := by
    intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [hbound_def, indicator_of_mem hx, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM j n x) (abs_nonneg _)
    · have h0 : ∀ j, fderiv ℝ (ψ n) x (v j) = 0 := by
        intro j
        have hx' : x ∉ tsupport (fun y => fderiv ℝ (ψ n) y (v j)) := fun hx' =>
          hx ((tsupport_dirDeriv_subset (ψ n) (v j)).trans (hψK n) hx')
        exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (ψ n) y (v j)) hx'
      simp [hbound_def, indicator_of_notMem hx, h0]
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun n => ∑ j, fderiv ℝ (ψ n) x (v j) * F x j) atTop
      (𝓝 (∑ j, fderiv ℝ φ x (v j) * F x j)) :=
    Eventually.of_forall fun x =>
      tendsto_finsetSum _ fun j _ => (hψlim (v j) x).mul tendsto_const_nhds
  have hconv := tendsto_integral_of_dominated_convergence bound hmeas hbound_int h_bound h_lim
  simp only [hzero] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

end PDE.Background.FunctionalAnalysis.SmoothTestFunctionDensity
