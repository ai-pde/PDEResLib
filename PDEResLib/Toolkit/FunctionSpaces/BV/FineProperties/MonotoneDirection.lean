import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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

/-- The derivative of a mollification as an integral over `Ω`. -/
private theorem fderiv_convolution_eq {u : E → ℝ} (hu : IntegrableOn u Ω μ) {ρ : E → ℝ}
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
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / (2 * (k + 1)), 1 / (k + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < k + 1 := by positivity
      linarith⟩
  have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hK : ∀ᶠ k in atTop, (φ k).rOut ≤ 2 * (φ k).rIn := .of_forall fun k ↦ by
    change 1 / ((k : ℝ) + 1) ≤ 2 * (1 / (2 * (k + 1)))
    refine le_of_eq ?_
    field_simp
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) hφ hK
    hU.locallyIntegrable
  refine ⟨_, ae_iff.1 hae, fun z hz z' hz' hzz ↦ ?_⟩
  have hz1 := not_not.1 hz.2
  have hz1' := not_not.1 hz'.2
  rw [indicator_of_mem hz.1] at hz1
  rw [indicator_of_mem hz'.1] at hz1'
  refine le_of_tendsto_of_tendsto hz1 hz1' ?_
  -- the segment has positive distance to the complement
  have hseg : IsCompact (segment ℝ z z') := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hseg.exists_cthickening_subset_open Ω.isOpen
    (hΩ.segment_subset hz.1 hz'.1)
  filter_upwards [hφ.eventually_lt_const hδ] with k hk
  set ρ := (φ k).normed μ
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := (φ k).contDiff_normed
  have hρc : HasCompactSupport ρ := (φ k).hasCompactSupport_normed
  set g := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator u
  -- the derivative along the segment
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ fderiv ℝ g (z + t • (z' - z)) (z' - z) := by
    set y₀ := z + t • (z' - z)
    have hy₀ : y₀ ∈ segment ℝ z z' := by
      rw [segment_eq_image']
      exact ⟨t, ht, rfl⟩
    have hsupp : tsupport (fun y ↦ ρ (y₀ - y)) ⊆ closedBall y₀ (φ k).rOut := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
      have h1 : y₀ - y ∈ Function.support ρ := hy
      rw [(φ k).support_normed_eq, mem_ball_zero_iff] at h1
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact h1.le
    let ψ : 𝓓(Ω, ℝ) := ⟨fun y ↦ ρ (y₀ - y), hρ.comp (contDiff_const.sub contDiff_id),
      (isCompact_closedBall y₀ _).of_isClosed_subset (isClosed_tsupport _) hsupp,
      hsupp.trans ((closedBall_subset_closedBall hk.le).trans
        ((closedBall_subset_cthickening hy₀ δ).trans hsub))⟩
    rw [(fderiv_convolution_eq hu hρ hρc y₀ (z' - z)).2, neg_nonneg]
    exact h (z' - z) (by rw [inner_sub_left]; linarith) ψ fun y ↦ (φ k).nonneg_normed _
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
