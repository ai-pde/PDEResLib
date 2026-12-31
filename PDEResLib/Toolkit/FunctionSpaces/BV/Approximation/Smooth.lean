import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Mollification
import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Partition
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Sobolev

/-!
# Smooth approximation with convergence of the variation

Let `Ω` be an arbitrary open set and `u ∈ L¹(Ω; F)`. There are `gₙ ∈ C^∞(Ω; F)` with

  `gₙ → u` in `L¹(Ω)`  and  `|Dgₙ|(Ω) → |Du|(Ω)`

(`PDEResLib.exists_contDiffOn_tendsto_variation`; Evans–Gariepy §5.2, Theorem 2, and
Anzellotti–Giaquinta). If `u ∈ BV(Ω; F)` then `gₙ ∈ W^{1,1}(Ω; F)`
(`PDEResLib.MemBV.exists_memWkp_tendsto_variation`). No regularity of `Ω` is assumed. In general
`gₙ` does not converge to `u` in the norm of `BV`: `W^{1,1}(Ω)` is a closed proper subspace.

## Proof

Let `K m` be a compact exhaustion of `Ω` and `ψ i ≥ 0` a partition of unity with
`∑_{i ≤ m} ψ i = 1` on `K m` (`Approximation/Partition.lean`). The approximant is
`g = ∑ i, ψ i (ρ i ⋆ u)` with mollifiers `ρ i` of small radius. For a test field `Φ` with
`|Φ| ≤ 1` and support in `K m`, sums being over `i ≤ m`,

  `∫ ⟪g, div Φ⟫ = ∑ i, ∫ ⟪ρ i ⋆ u, div (ψ i Φ)⟫ - ∑ i, ∫ ⟪ρ i ⋆ u, Φ ∇ψ i⟫`.

* The first sum is `∫ ⟪u, div Ψ⟫` with `Ψ = ∑ i, ρ i ⋆ (ψ i Φ)`, and
  `|Ψ| ≤ ∑ i, ρ i ⋆ ψ i ≤ ∑ i, ψ i + ε ≤ 1 + ε`. So it is at most `(1 + ε) |Du|(Ω)`.
* In the second sum `ρ i ⋆ u` may be replaced by `ρ i ⋆ u - u`, since `∑ i, ∇ψ i = 0` on `K m`. So
  it is at most `∑ i, ‖∇ψ i‖_∞ ‖ρ i ⋆ u - u‖_{L¹} ≤ ε`.

Hence `|Dg|(Ω) ≤ (1 + ε) |Du|(Ω) + ε`, and lower semicontinuity gives the convergence. The proof
does not use that `Du` is a measure.
-/

open MeasureTheory TopologicalSpace Distributions Module Set Metric Function Filter Topology
open scoped RealInnerProductSpace Convolution ENNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {u : E → F}

/-- The mollification `ρ ⋆ f` with the kernel of the bump function `φ`. -/
local notation:max "ρ[" φ "]⋆" f:max =>
  (ContDiffBump.normed φ μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)

/-! ### The choice of the mollifiers -/

/-- For a smooth `ψ` with compact support in `Ω` and `U ∈ L¹`, a mollifier of small radius keeps the
support in `Ω`, moves `ψ` uniformly by at most `δ`, and moves `U` in `L¹` by at most `η`. -/
private theorem exists_bump {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) {U : E → F} (hU : Integrable U μ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ φ : ContDiffBump (0 : E), cthickening φ.rOut (tsupport ψ) ⊆ Ω ∧
      (∀ x, (ρ[φ]⋆ψ) x ≤ ψ x + δ) ∧ ∫ x, ‖(ρ[φ]⋆U) x - U x‖ ∂μ ≤ η := by
  obtain ⟨r, hr, hrΩ⟩ := hψc.isCompact.exists_cthickening_subset_open Ω.isOpen hψΩ
  obtain ⟨s, hs, hsψ⟩ := Metric.uniformContinuous_iff.1
    (hψc.uniformContinuous_of_continuous hψ) δ hδ
  have hlim := tendsto_eLpNorm_normed_convolution_sub (μ := μ) (tendsto_bumpOfRadius_rOut E) le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 hU)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), eLpNorm (ρ[bumpOfRadius E ε]⋆U - U) 1 μ < ENNReal.ofReal η :=
    hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hη)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < min r s :=
    Ioo_mem_nhdsGT (lt_min hr hs)
  obtain ⟨ε, hε1, hε0, hεr⟩ := (h1.and h2).exists
  refine ⟨bumpOfRadius E ε, ?_, fun x ↦ ?_, ?_⟩
  · rw [bumpOfRadius_rOut hε0]
    exact (cthickening_mono (hεr.le.trans (min_le_left _ _)) _).trans hrΩ
  · have := (bumpOfRadius E ε).dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := δ)
      hψ.aestronglyMeasurable fun y hy ↦ (hsψ (by
        rw [mem_ball, bumpOfRadius_rOut hε0] at hy
        exact hy.trans_le (hεr.le.trans (min_le_right _ _)))).le
    rw [Real.dist_eq] at this
    linarith [(abs_le.1 this).2]
  · have hi : Integrable (ρ[bumpOfRadius E ε]⋆U) μ :=
      (bumpOfRadius E ε).integrable_normed.integrable_convolution _ hU
    have e := integral_norm_eq_lintegral_eNorm (hi.sub hU).aestronglyMeasurable
    simp only [Pi.sub_apply] at e
    rw [e]
    refine ENNReal.toReal_le_of_le_ofReal hη.le ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hU).aestronglyMeasurable] at hε1
    exact hε1.le

/-! ### The estimate against one test field -/

/-- The product of a smooth function with a test field, as a test field. -/
private def smulTest (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (Φ : 𝓓(Ω, HSHom E F)) :
    𝓓(Ω, HSHom E F) :=
  ⟨fun x ↦ ψ x • Φ x, hψ.smul Φ.contDiff,
    Φ.hasCompactSupport.mono (support_smul_subset_right ψ Φ),
    (tsupport_smul_subset_right ψ Φ).trans Φ.tsupport_subset⟩

omit [CompleteSpace F] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ F] in
/-- `|ρ ⋆ (ψ Φ)| ≤ ρ ⋆ ψ` if `ψ ≥ 0` and `|Φ| ≤ 1`. -/
private theorem norm_normed_convolution_smul_le [NormedSpace ℝ F] [IsFiniteMeasureOnCompacts μ]
    (φ : ContDiffBump (0 : E)) {ψ : E → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) {Φ : E → HSHom E F}
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (x : E) : ‖(ρ[φ]⋆(fun y ↦ ψ y • Φ y)) x‖ ≤ (ρ[φ]⋆ψ) x := by
  refine norm_integral_le_of_norm_le (hψc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.integrable_normed.locallyIntegrable hψ x) (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed _), Real.norm_of_nonneg (hψ0 _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hψ0 _) (hΦ _)) (φ.nonneg_normed _)

/-- The main estimate: the integral of `⟪∑ i ∈ I, ψ i (ρ i ⋆ U), div Φ⟫` for a test field `Φ` on
whose support `∑ i ∈ I, ψ i = 1`. -/
private theorem ofReal_integral_sum_le {U : E → F} (hU : Integrable U μ) (I : Finset ℕ)
    {ψ : ℕ → E → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψc : ∀ i, HasCompactSupport (ψ i))
    (hψ0 : ∀ i x, 0 ≤ ψ i x) (hψ1 : ∀ x, ∑ i ∈ I, ψ i x ≤ 1) {B : ℕ → ℝ}
    (hB : ∀ i x, ‖fderiv ℝ (ψ i) x‖ ≤ B i) {φ : ℕ → ContDiffBump (0 : E)}
    (hφΩ : ∀ i, cthickening (φ i).rOut (tsupport (ψ i)) ⊆ Ω) {δ : ℕ → ℝ}
    (hφψ : ∀ i x, (ρ[φ i]⋆(ψ i)) x ≤ ψ i x + δ i)
    (hφU : ∀ i, B i * ∫ x, ‖(ρ[φ i]⋆U) x - U x‖ ∂μ ≤ δ i) {ε : ℝ}
    (hδ : ∑ i ∈ I, δ i ≤ ε) (Φ : 𝓓(Ω, HSHom E F)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1)
    (hIΦ : ∀ x ∈ tsupport Φ, ∑ i ∈ I, ψ i x = 1) :
    ENNReal.ofReal (∫ x, ⟪∑ i ∈ I, ψ i x • (ρ[φ i]⋆U) x, fieldDiv Φ x⟫ ∂μ) ≤
      ENNReal.ofReal (1 + ε) * variation μ Ω U + ENNReal.ofReal ε := by
  set v : ℕ → E → F := fun i ↦ ρ[φ i]⋆U
  have hv : ∀ i, Integrable (v i) μ := fun i ↦
    (φ i).integrable_normed.integrable_convolution _ hU
  let Θ : ℕ → 𝓓(Ω, HSHom E F) := fun i ↦ smulTest (ψ i) (hψ i) Φ
  have hΘ : ∀ i x, Θ i x = ψ i x • Φ x := fun _ _ ↦ rfl
  have hΘs : ∀ i, cthickening (φ i).rOut (tsupport (Θ i)) ⊆ Ω := fun i ↦
    (cthickening_subset_of_subset _ (tsupport_smul_subset_left (ψ i) Φ)).trans (hφΩ i)
  let Ψ : 𝓓(Ω, HSHom E F) := ∑ i ∈ I, mollifyTest (μ := μ) (φ i) (Θ i) (hΘs i)
  -- the error terms `Φ (∇ψ i)`
  set R : ℕ → E → F := fun i x ↦ fieldDiv (Θ i) x - ψ i x • fieldDiv Φ x
  have hdψ : ∀ i x, DifferentiableAt ℝ (ψ i) x := fun i x ↦ (hψ i).differentiable (by simp) x
  have hdΦ : ∀ x, DifferentiableAt ℝ Φ x := fun x ↦ Φ.contDiff.differentiable (by simp) x
  have hR : ∀ i x, ‖R i x‖ ≤ B i := fun i x ↦
    (norm_fieldDiv_smul_sub_le (hdψ i x) (hdΦ x)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hΦ x)).trans (hB i x))
  have hsumΘ : ∑ i ∈ I, Θ i = Φ := TestFunction.ext fun x ↦ by
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [hΘ, ← Finset.sum_smul]
    by_cases hx : x ∈ tsupport Φ
    · rw [hIΦ x hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hdivsum : ∀ (Y : ℕ → 𝓓(Ω, HSHom E F)) x, fieldDiv (∑ i ∈ I, Y i : 𝓓(Ω, HSHom E F)) x =
      ∑ i ∈ I, fieldDiv (Y i) x := fun Y x ↦ by
    have : divTest (∑ i ∈ I, Y i) = ∑ i ∈ I, divTest (Y i) := by simp [divTest]
    rw [← divTest_apply, this, FunLike.coe_sum, Finset.sum_apply]
    simp only [divTest_apply]
  have hsumR : ∀ x, ∑ i ∈ I, R i x = 0 := fun x ↦ by
    simp only [R, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [← hdivsum, hsumΘ]
    by_cases hx : x ∈ tsupport Φ
    · rw [hIΦ x hx, one_smul, sub_self]
    · have : fieldDiv Φ x = 0 := by
        rw [fieldDiv, fderiv_of_notMem_tsupport ℝ hx, map_zero]
      rw [this, smul_zero, sub_zero]
  have hRm : ∀ i, Continuous (R i) := fun i ↦ by
    have h1 := (divTest (Θ i)).continuous
    have h2 := (hψ i).continuous.smul (divTest Φ).continuous
    refine (h1.sub h2).congr fun x ↦ ?_
    rw [Pi.sub_apply, Pi.smul_apply', divTest_apply, divTest_apply]
  -- the pointwise identity
  have hpt : ∀ x, ⟪∑ i ∈ I, ψ i x • v i x, fieldDiv Φ x⟫ =
      ∑ i ∈ I, ⟪v i x, fieldDiv (Θ i) x⟫ - ∑ i ∈ I, ⟪v i x - U x, R i x⟫ := fun x ↦ by
    have h0 : ∑ i ∈ I, ⟪U x, R i x⟫ = 0 := by rw [← inner_sum, hsumR, inner_zero_right]
    simp only [inner_sub_left, Finset.sum_sub_distrib, h0, sub_zero]
    rw [← Finset.sum_sub_distrib, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_sub_right, sub_sub_cancel, real_inner_smul_left, real_inner_smul_right]
  have hi1 : ∀ i, Integrable (fun x ↦ ⟪v i x, fieldDiv (Θ i) x⟫) μ := fun i ↦
    integrable_inner_fieldDiv ((hv i).locallyIntegrable.locallyIntegrableOn _) (Θ i)
  have hb2 : ∀ i x, ‖⟪v i x - U x, R i x⟫‖ ≤ B i * ‖v i x - U x‖ := fun i x ↦ by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hR i x) (norm_nonneg _)
  have hi2 : ∀ i, Integrable (fun x ↦ ⟪v i x - U x, R i x⟫) μ := fun i ↦
    (((hv i).sub hU).norm.const_mul (B i)).mono'
      (((hv i).sub hU).aestronglyMeasurable.inner (hRm i).aestronglyMeasurable)
      (.of_forall (hb2 i))
  have hint : ∫ x, ⟪∑ i ∈ I, ψ i x • v i x, fieldDiv Φ x⟫ ∂μ =
      (∫ x, ⟪U x, fieldDiv Ψ x⟫ ∂μ) - ∑ i ∈ I, ∫ x, ⟪v i x - U x, R i x⟫ ∂μ := by
    simp only [hpt]
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hi1 i)
      (integrable_finsetSum _ fun i _ ↦ hi2 i), integral_finsetSum _ fun i _ ↦ hi1 i,
      integral_finsetSum _ fun i _ ↦ hi2 i]
    congr 1
    simp only [Ψ, hdivsum, inner_sum]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_inner_fieldDiv (hU.locallyIntegrable.locallyIntegrableOn _) _]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_inner_normed_convolution_fieldDiv (φ i) hU (Θ i) (hΘs i)
  have herr : -∑ i ∈ I, ∫ x, ⟪v i x - U x, R i x⟫ ∂μ ≤ ε := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hδ
    refine (neg_le_abs _).trans ((norm_integral_le_of_norm_le
      (((hv i).sub hU).norm.const_mul (B i)) (.of_forall (hb2 i))).trans ?_)
    simp only [Pi.sub_apply]
    rw [integral_const_mul]
    exact hφU i
  have hΨ : ∀ x, ‖Ψ x‖ ≤ 1 + ε := fun x ↦ by
    have e : Ψ x = ∑ i ∈ I, (ρ[φ i]⋆(fun y ↦ ψ i y • Φ y)) x := by
      simp only [Ψ, FunLike.coe_sum, Finset.sum_apply]
      rfl
    rw [e]
    calc ‖∑ i ∈ I, (ρ[φ i]⋆(fun y ↦ ψ i y • Φ y)) x‖
        ≤ ∑ i ∈ I, (ψ i x + δ i) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_normed_convolution_smul_le (φ i) (hψ i).continuous (hψc i) (hψ0 i) hΦ x).trans
            (hφψ i x))
      _ ≤ 1 + ε := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hψ1 x) hδ
  rw [hint, sub_eq_add_neg]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal herr))
  rw [← setIntegral_inner_fieldDiv_eq_integral]
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
    (ofReal_abs_integral_inner_fieldDiv_le Ψ hΨ)

/-! ### The approximation theorem -/

/-- **Smooth approximation in variation**, quantitative form: for `u ∈ L¹(Ω; F)` and `ε > 0` there
is `g ∈ C^∞(Ω; F)` with `‖g - u‖_{L¹(Ω)} ≤ ε` and `|Dg|(Ω) ≤ (1 + ε) |Du|(Ω) + ε`. -/
theorem exists_contDiffOn_variation_le (hu : MemLp u 1 (μ.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ eLpNorm (g - u) 1 (μ.restrict Ω) ≤ ENNReal.ofReal ε ∧
      variation μ Ω g ≤ ENNReal.ofReal (1 + ε) * variation μ Ω u + ENNReal.ofReal ε := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  set U : E → F := (Ω : Set E).indicator u
  have hU : Integrable U μ := (integrable_indicator_iff hΩm).2 (memLp_one_iff_integrable.1 hu)
  have hUu : U =ᵐ[μ.restrict Ω] u := indicator_ae_eq_restrict hΩm.nullMeasurableSet
  obtain ⟨K, ψ, hKc, hKi, hKU, hψ, hψc, hψΩ, hψ0, hψle, hψ1, hψz⟩ := exists_exhaustion_partition Ω
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  have hKΩ : ∀ m, K m ⊆ Ω := fun m ↦ hKU ▸ subset_iUnion K m
  choose B hB using fun i ↦ ((hψc i).fderiv ℝ).exists_bound_of_continuous
    ((hψ i).continuous_fderiv (by simp))
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ (norm_nonneg _).trans (hB i 0)
  set δ : ℕ → ℝ := fun i ↦ ε / 2 * (1 / 2) ^ i
  have hδ0 : ∀ i, 0 < δ i := fun i ↦ by positivity
  have hδ : ∀ n, ∑ i ∈ Finset.range n, δ i ≤ ε := fun n ↦ by
    rw [← Finset.mul_sum]
    have := sum_geometric_two_le n
    nlinarith
  choose φ hφΩ hφψ hφU using fun i ↦ exists_bump (hψ i).continuous (hψc i) (hψΩ i) hU (hδ0 i)
    (div_pos (hδ0 i) (add_pos_of_nonneg_of_pos (hB0 i) one_pos))
  set v : ℕ → E → F := fun i ↦ ρ[φ i]⋆U
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun i ↦
    (φ i).hasCompactSupport_normed.contDiff_convolution_left _ (φ i).contDiff_normed
      hU.locallyIntegrable
  have hvi : ∀ i, Integrable (v i) μ := fun i ↦
    (φ i).integrable_normed.integrable_convolution _ hU
  have hφU' : ∀ i, (B i + 1) * ∫ x, ‖v i x - U x‖ ∂μ ≤ δ i := fun i ↦ by
    have := hφU i
    rwa [le_div_iff₀' (add_pos_of_nonneg_of_pos (hB0 i) one_pos)] at this
  have hI0 : ∀ i, 0 ≤ ∫ x, ‖v i x - U x‖ ∂μ := fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _
  set g : E → F := fun x ↦ ∑' i, ψ i x • v i x
  have hg : ∀ m, ∀ x ∈ K m, g x = ∑ i ∈ Finset.range (m + 1), ψ i x • v i x := fun m x hx ↦
    tsum_eq_sum fun i hi ↦ by rw [hψz m x hx i hi, zero_smul]
  have hgs : ContDiffOn ℝ ∞ g Ω := fun x hx ↦ by
    rw [← hKU] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    have hs : ContDiff ℝ ∞ fun x ↦ ∑ i ∈ Finset.range (m + 1 + 1), ψ i x • v i x :=
      ContDiff.sum fun i _ ↦ (hψ i).smul (hv i)
    refine (hs.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_interior.mem_nhds (hKi m hm)] with y hy
    exact hg (m + 1) y (interior_subset hy)
  refine ⟨g, hgs, ?_, ?_⟩
  · -- the `L¹` estimate
    rw [← hKU]
    refine eLpNorm_restrict_iUnion_le one_ne_zero ENNReal.one_ne_top
      (fun m ↦ (hKc m).measurableSet) hKmono fun m ↦ ?_
    have hsub : g - u =ᵐ[μ.restrict (K m)]
        fun x ↦ ∑ i ∈ Finset.range (m + 1), ψ i x • (v i x - U x) := by
      filter_upwards [ae_restrict_mem (hKc m).measurableSet,
        ae_restrict_of_ae_restrict_of_subset (hKΩ m) hUu] with x hx hux
      simp only [Pi.sub_apply, hg m x hx, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hψ1 m x hx, one_smul, hux]
    have hint : ∀ i, Integrable (fun x ↦ ψ i x • (v i x - U x)) μ := fun i ↦ by
      obtain ⟨C, hC⟩ := (hψc i).exists_bound_of_continuous (hψ i).continuous
      exact ((hvi i).sub hU).bdd_smul C (hψ i).continuous.aestronglyMeasurable (.of_forall hC)
    have hsum : Integrable (fun x ↦ ∑ i ∈ Finset.range (m + 1), ψ i x • (v i x - U x)) μ :=
      integrable_finsetSum _ fun i _ ↦ hint i
    rw [eLpNorm_congr_ae hsub]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hsum.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hsum]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hδ (m + 1)))
    calc ∫ x, ‖∑ i ∈ Finset.range (m + 1), ψ i x • (v i x - U x)‖ ∂μ
        ≤ ∫ x, ∑ i ∈ Finset.range (m + 1), ‖v i x - U x‖ ∂μ := by
          refine integral_mono hsum.norm
            (integrable_finsetSum _ fun i _ ↦ ((hvi i).sub hU).norm) fun x ↦ ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hψ0 i x)]
          refine mul_le_of_le_one_left (norm_nonneg _) (le_trans ?_ (hψle (i + 1) x))
          exact Finset.single_le_sum (f := fun j ↦ ψ j x) (fun j _ ↦ hψ0 j x)
            (Finset.self_mem_range_succ i)
      _ = ∑ i ∈ Finset.range (m + 1), ∫ x, ‖v i x - U x‖ ∂μ :=
          integral_finsetSum _ fun i _ ↦ ((hvi i).sub hU).norm
      _ ≤ ∑ i ∈ Finset.range (m + 1), δ i := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hφU' i, mul_nonneg (hB0 i) (hI0 i)]
  · -- the estimate of the variation
    refine variation_le_iff.2 fun Φ hΦ ↦ ?_
    obtain ⟨m, hm⟩ : ∃ m, tsupport Φ ⊆ K m := by
      obtain ⟨m, hm⟩ := Φ.hasCompactSupport.isCompact.elim_directed_cover
        (fun m ↦ interior (K (m + 1))) (fun _ ↦ isOpen_interior) (fun x hx ↦ by
          have := Φ.tsupport_subset hx
          rw [← hKU] at this
          obtain ⟨m, hm⟩ := mem_iUnion.1 this
          exact mem_iUnion.2 ⟨m, hKi m hm⟩)
        (Monotone.directed_le fun a b hab ↦
          interior_mono (hKmono (Nat.add_le_add_right hab 1)))
      exact ⟨m + 1, hm.trans interior_subset⟩
    have hgΦ : ∀ x, ⟪g x, fieldDiv Φ x⟫ =
        ⟪∑ i ∈ Finset.range (m + 1), ψ i x • v i x, fieldDiv Φ x⟫ := fun x ↦ by
      by_cases hx : x ∈ tsupport Φ
      · rw [hg m x (hm hx)]
      · have : fieldDiv Φ x = 0 := by
          rw [fieldDiv, fderiv_of_notMem_tsupport ℝ hx, map_zero]
        rw [this, inner_zero_right, inner_zero_right]
    rw [setIntegral_inner_fieldDiv_eq_integral, ← variation_congr_ae hUu]
    simp only [hgΦ]
    exact ofReal_integral_sum_le hU _ hψ hψc hψ0 (hψle _) hB hφΩ hφψ
      (fun i ↦ by nlinarith [hφU' i, hI0 i]) (hδ _) Φ hΦ fun x hx ↦ hψ1 m x (hm hx)

/-- **Smooth approximation in variation**: for an arbitrary open set `Ω` and `u ∈ L¹(Ω; F)` there
are `gₙ ∈ C^∞(Ω; F)` in `L¹(Ω)` with `gₙ → u` in `L¹(Ω)` and `|Dgₙ|(Ω) → |Du|(Ω)`. If `|Du|(Ω) < ⊤`,
all `|Dgₙ|(Ω)` are finite. -/
theorem exists_contDiffOn_tendsto_variation (hu : MemLp u 1 (μ.restrict Ω)) :
    ∃ g : ℕ → E → F, (∀ n, ContDiffOn ℝ ∞ (g n) Ω) ∧ (∀ n, MemLp (g n) 1 (μ.restrict Ω)) ∧
      (variation μ Ω u < ⊤ → ∀ n, variation μ Ω (g n) < ⊤) ∧
      Tendsto (fun n ↦ eLpNorm (g n - u) 1 (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variation μ Ω (g n)) atTop (𝓝 (variation μ Ω u)) := by
  set e : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, 0 < e n := fun n ↦ Nat.one_div_pos_of_nat
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hgs hg1 hgv using fun n ↦ exists_contDiffOn_variation_le hu (he0 n)
  have hgm : ∀ n, MemLp (g n) 1 (μ.restrict Ω) := fun n ↦ by
    have hm : AEStronglyMeasurable (g n) (μ.restrict Ω) :=
      (hgs n).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet
    have hd : MemLp (g n - u) 1 (μ.restrict Ω) :=
      (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ((hg1 n).trans_lt ENNReal.ofReal_lt_top)
    simpa using hd.add hu
  have hL1 : Tendsto (fun n ↦ eLpNorm (g n - u) 1 (μ.restrict Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hg1
    simpa [comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp he
  refine ⟨g, hgs, hgm, fun h n ↦ (hgv n).trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h, ENNReal.ofReal_lt_top⟩), hL1, ?_⟩
  have hloc : ∀ {w : E → F}, MemLp w 1 (μ.restrict Ω) → LocallyIntegrableOn w Ω μ := fun hw ↦
    IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hw)
  have hlow : variation μ Ω u ≤ liminf (fun n ↦ variation μ Ω (g n)) atTop :=
    variation_le_liminf (fun n ↦ hloc (hgm n)) (hloc hu) fun K hK _ ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ ↦ zero_le)
        fun n ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)
  have hup : Tendsto (fun n ↦ ENNReal.ofReal (1 + e n) * variation μ Ω u + ENNReal.ofReal (e n))
      atTop (𝓝 (variation μ Ω u)) := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (1 + e n)) atTop (𝓝 1) := by
      simpa [comp_def] using (ENNReal.continuous_ofReal.tendsto (1 + 0)).comp (he.const_add 1)
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (e n)) atTop (𝓝 0) := by
      simpa [comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp he
    simpa using (ENNReal.Tendsto.mul_const h1 (.inl one_ne_zero)).add h2
  refine tendsto_of_le_liminf_of_limsup_le hlow ?_
  exact (limsup_le_limsup (.of_forall hgv)).trans_eq hup.limsup_eq

/-- **Functions of bounded variation are limits of smooth `W^{1,1}` functions**: for `u ∈ BV(Ω; F)`
there are `gₙ ∈ C^∞(Ω; F) ∩ W^{1,1}(Ω; F)` with `gₙ → u` in `L¹(Ω)` and `|Dgₙ|(Ω) → |Du|(Ω)`. -/
theorem MemBV.exists_memWkp_tendsto_variation {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {u : E → F} (hu : MemBV μ Ω u) :
    ∃ g : ℕ → E → F, (∀ n, ContDiffOn ℝ ∞ (g n) Ω) ∧ (∀ n, MemWkp μ Ω 1 1 (g n)) ∧
      Tendsto (fun n ↦ eLpNorm (g n - u) 1 (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variation μ Ω (g n)) atTop (𝓝 (variation μ Ω u)) := by
  obtain ⟨g, hgs, hgm, hgv, h1, h2⟩ := exists_contDiffOn_tendsto_variation hu.1
  refine ⟨g, hgs, fun n ↦ ?_, h1, h2⟩
  have hD : HasWeakFDeriv μ Ω (g n) (fderiv ℝ (g n)) :=
    hasWeakFDeriv_of_contDiffOn ((hgs n).of_le (by simp))
  exact memWkp_one_iff.2 ⟨hgm n, _, hD, (hD.memBV_iff (hgm n)).1 ⟨hgm n, hgv hu.2 n⟩⟩

end PDEResLib
