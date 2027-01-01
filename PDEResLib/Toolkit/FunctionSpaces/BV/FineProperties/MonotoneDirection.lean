import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Pointwise.Mollification

/-!
# Functions which are monotone in one direction in the sense of distributions

If the distributional derivatives of `u` on a convex open set satisfy `∂_w u ≥ 0` for all `w` with
`⟪w, ν⟫ ≥ 0`, then `u` is a.e. equal to a monotone function of `⟪x, ν⟫`. This is the step of De
Giorgi's blow-up theorem which identifies sets with constant normal with half-spaces.

## Main results

* `PDEResLib.exists_ae_monotone_inner`: `u z ≤ u z'` whenever `⟪z, ν⟫ ≤ ⟪z', ν⟫`, for `z`, `z'`
  outside a null set.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The derivative of a mollification as an integral over `Ω`. -/
private theorem fderiv_convolution_eq [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) {ρ : E → ℝ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρc : HasCompactSupport ρ) (z w : E) :
    HasFDerivAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator u)
        (fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator u) z) z ∧
      fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator u) z w =
        -∫ y in Ω, fderiv ℝ (fun y ↦ ρ (z - y)) y w * u y ∂μ := by
  have hU : Integrable ((Ω : Set E).indicator u) μ :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hu
  have h := hρc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ.of_le (by exact_mod_cast le_top)) hU.locallyIntegrable z
  refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
  have hex : ConvolutionExistsAt (fderiv ℝ ρ) ((Ω : Set E).indicator u) z
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E) μ :=
    (hρc.fderiv ℝ).convolutionExists_left _
      (hρ.continuous_fderiv (by simp)) hU.locallyIntegrable z
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex,
    ← integral_sub_left_eq_self _ μ z, ← integral_neg,
    ← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hd : fderiv ℝ (fun y ↦ ρ (z - y)) y w = -fderiv ℝ ρ (z - y) w := by
    have h1 : HasFDerivAt (fun y ↦ ρ (z - y))
        ((fderiv ℝ ρ (z - y)) ∘L (-ContinuousLinearMap.id ℝ E)) y :=
      ((hρ.differentiable (by simp) (z - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub z)
    rw [h1.fderiv]
    simp
  dsimp only
  rw [ContinuousLinearMap.precompL_apply, sub_sub_cancel]
  by_cases hy : y ∈ (Ω : Set E)
  · rw [indicator_of_mem hy, indicator_of_mem hy, hd]
    simp
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `∫_Ω u ∂_w φ ≤ 0` for all nonnegative test functions `φ`, then the derivative of a
mollification of `u` in the direction `w` is nonnegative at the points far from the boundary. -/
private theorem fderiv_normed_convolution_nonneg [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) {w : E}
    (h : ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) → ∫ y in Ω, fderiv ℝ φ y w * u y ∂μ ≤ 0)
    [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {z : E} (hz : closedBall z φ.rOut ⊆ Ω) :
    0 ≤ fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator u) z w := by
  have hsupp : tsupport (fun y ↦ φ.normed μ (z - y)) ⊆ closedBall z φ.rOut := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    have h1 : z - y ∈ Function.support (φ.normed μ) := hy
    rw [φ.support_normed_eq, mem_ball_zero_iff] at h1
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact h1.le
  let ψ : 𝓓(Ω, ℝ) := ⟨fun y ↦ φ.normed μ (z - y),
    φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall z _).of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hz⟩
  rw [(fderiv_convolution_eq hu φ.contDiff_normed φ.hasCompactSupport_normed z w).2, neg_nonneg]
  exact h ψ fun y ↦ φ.nonneg_normed _

/-- **Monotonicity in one direction**: let `Ω` be convex and suppose that `∫_Ω u ∂_w φ ≤ 0` for all
nonnegative test functions `φ` and all `w` with `⟪w, ν⟫ ≥ 0`. Then there is a set `N` of measure
zero with `u z ≤ u z'` whenever `z, z' ∈ Ω \ N` and `⟪z, ν⟫ ≤ ⟪z', ν⟫`. -/
theorem exists_ae_monotone_inner (hΩ : Convex ℝ (Ω : Set E)) {u : E → ℝ} (hu : IntegrableOn u Ω μ)
    {ν : E} (h : ∀ w : E, 0 ≤ ⟪w, ν⟫ → ∀ φ : 𝓓(Ω, ℝ), (∀ y, 0 ≤ φ y) →
      ∫ y in Ω, fderiv ℝ φ y w * u y ∂μ ≤ 0) :
    ∃ N : Set E, μ N = 0 ∧ ∀ z ∈ (Ω : Set E) \ N, ∀ z' ∈ (Ω : Set E) \ N, ⟪z, ν⟫ ≤ ⟪z', ν⟫ →
      u z ≤ u z' := by
  have hU : Integrable ((Ω : Set E).indicator u) μ :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hu
  have hae := (ae_restrict_iff' Ω.isOpen.measurableSet).1
    (ae_tendsto_bumpOfRadius_convolution (hU.locallyIntegrable.locallyIntegrableOn Ω))
  refine ⟨_, ae_iff.1 hae, fun z hz z' hz' hzz ↦ ?_⟩
  have hz1 := not_not.1 hz.2 hz.1
  have hz1' := not_not.1 hz'.2 hz'.1
  rw [indicator_of_mem hz.1] at hz1
  rw [indicator_of_mem hz'.1] at hz1'
  refine le_of_tendsto_of_tendsto hz1 hz1' ?_
  -- the segment has positive distance to the complement
  have hseg : IsCompact (segment ℝ z z') := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hseg.exists_cthickening_subset_open Ω.isOpen
    (hΩ.segment_subset hz.1 hz'.1)
  filter_upwards [(tendsto_bumpOfRadius_one_div_rOut E).eventually_lt_const hδ] with k hk
  set φ := bumpOfRadius E (1 / ((k : ℝ) + 1))
  set ρ := φ.normed μ
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := φ.contDiff_normed
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  set g := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator u
  -- the derivative along the segment
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ fderiv ℝ g (z + t • (z' - z)) (z' - z) := by
    have hy₀ : z + t • (z' - z) ∈ segment ℝ z z' := segment_eq_image' ℝ z z' ▸ ⟨t, ht, rfl⟩
    exact fderiv_normed_convolution_nonneg hu (h (z' - z) (by rw [inner_sub_left]; linarith)) φ
      ((closedBall_subset_closedBall hk.le).trans
        ((closedBall_subset_cthickening hy₀ δ).trans hsub))
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ g (z + t • (z' - z)))
      (fderiv ℝ g (z + t • (z' - z)) (z' - z)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ z + t • (z' - z)) (z' - z) t := by
      simpa using ((hasDerivAt_id t).smul_const (z' - z)).const_add z
    exact (fderiv_convolution_eq hu hρ hρc _ (z' - z)).1.comp_hasDerivAt t h1
  have hmono : MonotoneOn (fun t : ℝ ↦ g (z + t • (z' - z))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hd t).deriv]
    exact hder t (interior_subset ht)
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa using this

end PDEResLib
