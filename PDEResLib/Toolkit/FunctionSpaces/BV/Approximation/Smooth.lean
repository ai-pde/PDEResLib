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
support in `Ω`, moves `ψ` uniformly by at most `δ` and `U` in `L¹` by at most `δ / (B + 1)`. -/
private theorem exists_bump {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) {U : E → F} (hU : Integrable U μ) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) :
    ∃ φ : ContDiffBump (0 : E), cthickening φ.rOut (tsupport ψ) ⊆ Ω ∧
      (∀ x, (ρ[φ]⋆ψ) x ≤ ψ x + δ) ∧ (B + 1) * ∫ x, ‖(ρ[φ]⋆U) x - U x‖ ∂μ ≤ δ := by
  obtain ⟨r, hr, hrΩ⟩ := hψc.isCompact.exists_cthickening_subset_open Ω.isOpen hψΩ
  obtain ⟨s, hs, hsψ⟩ := Metric.uniformContinuous_iff.1
    (hψc.uniformContinuous_of_continuous hψ) δ hδ
  have hη : 0 < δ / (B + 1) := by positivity
  obtain ⟨ε, hε1, hε0, hεr⟩ := (((tendsto_eLpNorm_normed_convolution_sub (μ := μ)
    (tendsto_bumpOfRadius_rOut E) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hU)).eventually_lt_const (ENNReal.ofReal_pos.2 hη)).and
        (Ioo_mem_nhdsGT (lt_min hr hs))).exists
  refine ⟨bumpOfRadius E ε, ?_, fun x ↦ ?_, (le_div_iff₀' (by positivity)).1 ?_⟩
  · rw [bumpOfRadius_rOut hε0]
    exact (cthickening_mono (hεr.le.trans (min_le_left _ _)) _).trans hrΩ
  · have := (bumpOfRadius E ε).dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := δ)
      hψ.aestronglyMeasurable fun y hy ↦ (hsψ (by
        rw [mem_ball, bumpOfRadius_rOut hε0] at hy
        exact hy.trans_le (hεr.le.trans (min_le_right _ _)))).le
    linarith [(abs_le.1 this).2]
  · have hi : Integrable (ρ[bumpOfRadius E ε]⋆U) μ :=
      (bumpOfRadius E ε).integrable_normed.integrable_convolution _ hU
    rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub hU).1,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi.sub hU)] at hε1
    exact ((ENNReal.ofReal_lt_ofReal_iff hη).1 hε1).le

/-! ### The estimate against one test field -/

/-- The product of a smooth function with a test function, as a test function. -/
private def smulTest {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (Φ : 𝓓(Ω, G)) : 𝓓(Ω, G) :=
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

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- The divergence of a finite sum of test fields. -/
private theorem fieldDiv_sum (I : Finset ℕ) (Y : ℕ → 𝓓(Ω, HSHom E F)) (x : E) :
    fieldDiv (∑ i ∈ I, Y i : 𝓓(Ω, HSHom E F)) x = ∑ i ∈ I, fieldDiv (Y i) x := by
  simpa using congrArg (· x) (show divTest (∑ i ∈ I, Y i) = ∑ i ∈ I, divTest (Y i) by
    simp [divTest])

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- If `∑ i ∈ I, ψ i = 1` on the support of `Φ`, then `∑ i ∈ I, (div (ψ i Φ) - ψ i div Φ) = 0`. -/
private theorem sum_fieldDiv_smulTest_sub_eq_zero (I : Finset ℕ) {ψ : ℕ → E → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (Φ : 𝓓(Ω, HSHom E F))
    (hIΦ : ∀ x ∈ tsupport Φ, ∑ i ∈ I, ψ i x = 1) (x : E) :
    ∑ i ∈ I, (fieldDiv (smulTest (ψ i) (hψ i) Φ) x - ψ i x • fieldDiv Φ x) = 0 := by
  have hsum : ∑ i ∈ I, smulTest (ψ i) (hψ i) Φ = Φ := TestFunction.ext fun x ↦ by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine (Finset.sum_smul (f := fun i ↦ ψ i x) (x := Φ x)).symm.trans ?_
    by_cases hx : x ∈ tsupport Φ
    · rw [hIΦ x hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← fieldDiv_sum, hsum]
  by_cases hx : x ∈ tsupport Φ
  · rw [hIΦ x hx, one_smul, sub_self]
  · simp [fieldDiv, fderiv_of_notMem_tsupport ℝ hx]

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
  have hvU : ∀ i, Integrable (fun x ↦ v i x - U x) μ := fun i ↦
    ((φ i).integrable_normed.integrable_convolution _ hU).sub hU
  let Θ : ℕ → 𝓓(Ω, HSHom E F) := fun i ↦ smulTest (ψ i) (hψ i) Φ
  have hΘs : ∀ i, cthickening (φ i).rOut (tsupport (Θ i)) ⊆ Ω := fun i ↦
    (cthickening_subset_of_subset _ (tsupport_smul_subset_left (ψ i) Φ)).trans (hφΩ i)
  let Ψ : 𝓓(Ω, HSHom E F) := ∑ i ∈ I, mollifyTest (μ := μ) (φ i) (Θ i) (hΘs i)
  -- the error terms `Φ (∇ψ i)`
  set R : ℕ → 𝓓(Ω, F) := fun i ↦ divTest (Θ i) - smulTest (ψ i) (hψ i) (divTest Φ)
  have hR' : ∀ i x, R i x = fieldDiv (Θ i) x - ψ i x • fieldDiv Φ x := fun i x ↦ by
    simp [R, smulTest]
  have hR : ∀ i x, ‖⟪v i x - U x, R i x⟫‖ ≤ B i * ‖v i x - U x‖ := fun i x ↦ by
    rw [hR', mul_comm]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_fieldDiv_smul_sub_le ((hψ i).differentiable (by simp) x)
      (Φ.contDiff.differentiable (by simp) x)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hΦ x)).trans (hB i x))
  have hsumR : ∀ x, ∑ i ∈ I, R i x = 0 := fun x ↦ by
    simpa only [hR'] using sum_fieldDiv_smulTest_sub_eq_zero I hψ Φ hIΦ x
  -- the pointwise identity
  have hpt : ∀ x, ⟪∑ i ∈ I, ψ i x • v i x, fieldDiv Φ x⟫ =
      ∑ i ∈ I, ⟪v i x, fieldDiv (Θ i) x⟫ - ∑ i ∈ I, ⟪v i x - U x, R i x⟫ := fun x ↦ by
    have h0 : ∑ i ∈ I, ⟪U x, R i x⟫ = 0 := by rw [← inner_sum, hsumR, inner_zero_right]
    simp only [inner_sub_left, Finset.sum_sub_distrib, h0, sub_zero]
    simp [← Finset.sum_sub_distrib, sum_inner, ← inner_sub_right, hR', real_inner_smul_left,
      real_inner_smul_right]
  have hi1 : ∀ i, Integrable (fun x ↦ ⟪v i x, fieldDiv (Θ i) x⟫) μ := fun i ↦
    integrable_inner_fieldDiv (((φ i).integrable_normed.integrable_convolution _
      hU).locallyIntegrable.locallyIntegrableOn _) (Θ i)
  have hi2 : ∀ i, Integrable (fun x ↦ ⟪v i x - U x, R i x⟫) μ := fun i ↦
    integrable_inner_testFunction ((hvU i).locallyIntegrable.locallyIntegrableOn _) (R i)
  have hint : ∫ x, ⟪∑ i ∈ I, ψ i x • v i x, fieldDiv Φ x⟫ ∂μ =
      (∫ x, ⟪U x, fieldDiv Ψ x⟫ ∂μ) + -∑ i ∈ I, ∫ x, ⟪v i x - U x, R i x⟫ ∂μ := by
    simp only [hpt, Ψ, fieldDiv_sum, inner_sum]
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hi1 i)
      (integrable_finsetSum _ fun i _ ↦ hi2 i), integral_finsetSum _ fun i _ ↦ hi1 i,
      integral_finsetSum _ fun i _ ↦ hi2 i, ← sub_eq_add_neg, integral_finsetSum _ fun i _ ↦
        integrable_inner_fieldDiv (hU.locallyIntegrable.locallyIntegrableOn _) _]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦
      integral_inner_normed_convolution_fieldDiv (φ i) hU (Θ i) (hΘs i))
  have herr : -∑ i ∈ I, ∫ x, ⟪v i x - U x, R i x⟫ ∂μ ≤ ε := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun i _ ↦ (neg_le_abs _).trans ((norm_integral_le_of_norm_le
      ((hvU i).norm.const_mul (B i)) (.of_forall (hR i))).trans ?_)).trans hδ
    exact (integral_const_mul _ _).trans_le (hφU i)
  have hΨ : ∀ x, ‖Ψ x‖ ≤ 1 + ε := fun x ↦ by
    simp only [Ψ, FunLike.coe_sum, Finset.sum_apply]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_normed_convolution_smul_le
      (φ i) (hψ i).continuous (hψc i) (hψ0 i) hΦ x).trans (hφψ i x))).trans ?_
    exact Finset.sum_add_distrib.trans_le (add_le_add (hψ1 x) hδ)
  rw [hint, ← setIntegral_inner_fieldDiv_eq_integral]
  exact ENNReal.ofReal_add_le.trans (add_le_add ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
    (ofReal_abs_integral_inner_fieldDiv_le Ψ hΨ)) (ENNReal.ofReal_le_ofReal herr))

/-! ### The approximation theorem -/

omit [CompleteSpace F] in
/-- `|∑ ψ i v i - w| ≤ ∑ |v i - w|` for weights `ψ i ≥ 0` with `∑ ψ i = 1`. -/
private theorem eNorm_sum_smul_sub_le (I : Finset ℕ) {ψ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ ψ i)
    (h1 : ∑ i ∈ I, ψ i = 1) (v : ℕ → F) (w : F) :
    ‖∑ i ∈ I, ψ i • v i - w‖ₑ ≤ ∑ i ∈ I, ‖v i - w‖ₑ := by
  have e : ∑ i ∈ I, ψ i • v i - w = ∑ i ∈ I, ψ i • (v i - w) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
  rw [e]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [eNorm_smul, Real.eNorm_of_nonneg (h0 i)]
  exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2
    ((Finset.single_le_sum (fun j _ ↦ h0 j) hi).trans h1.le))

/-- **Smooth approximation in variation**, quantitative form: for `u ∈ L¹(Ω; F)` and `ε > 0` there
is `g ∈ C^∞(Ω; F)` with `‖g - u‖_{L¹(Ω)} ≤ ε` and `|Dg|(Ω) ≤ (1 + ε) |Du|(Ω) + ε`. -/
theorem exists_contDiffOn_variation_le (hu : MemLp u 1 (μ.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ eLpNorm (g - u) 1 (μ.restrict Ω) ≤ ENNReal.ofReal ε ∧
      variation μ Ω g ≤ ENNReal.ofReal (1 + ε) * variation μ Ω u + ENNReal.ofReal ε := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  set U : E → F := (Ω : Set E).indicator u
  have hU : Integrable U μ := (integrable_indicator_iff hΩm).2 (memLp_one_iff_integrable.1 hu)
  have hUu : U =ᵐ[μ.restrict Ω] u := indicator_ae_eq_restrict hΩm.nullMeasurableSet
  obtain ⟨K, ψ, -, hKi, hKU, hψ, hψc, hψΩ, hψ0, hψle, hψ1, hψz⟩ := exists_exhaustion_partition Ω
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  choose B hB using fun i ↦ ((hψc i).fderiv ℝ).exists_bound_of_continuous
    ((hψ i).continuous_fderiv (by simp))
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ (norm_nonneg _).trans (hB i 0)
  set δ : ℕ → ℝ := fun i ↦ ε / 2 * (1 / 2) ^ i
  have hδ0 : ∀ i, 0 < δ i := fun i ↦ by positivity
  have hδ : ∀ n, ∑ i ∈ Finset.range n, δ i ≤ ε := fun n ↦ by
    rw [← Finset.mul_sum]
    nlinarith [sum_geometric_two_le n]
  choose φ hφΩ hφψ hφU using fun i ↦
    exists_bump (hψ i).continuous (hψc i) (hψΩ i) hU (hδ0 i) (hB0 i)
  set v : ℕ → E → F := fun i ↦ ρ[φ i]⋆U
  have hI0 : ∀ i, 0 ≤ ∫ x, ‖v i x - U x‖ ∂μ := fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _
  set g : E → F := fun x ↦ ∑' i, ψ i x • v i x
  have hg : ∀ m, ∀ x ∈ K m, g x = ∑ i ∈ Finset.range (m + 1), ψ i x • v i x := fun m x hx ↦
    tsum_eq_sum fun i hi ↦ by rw [hψz m x hx i hi, zero_smul]
  have hgs : ContDiffOn ℝ ∞ g Ω := fun x hx ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hKU.symm ▸ hx : x ∈ ⋃ m, K m)
    have hs : ContDiff ℝ ∞ fun x ↦ ∑ i ∈ Finset.range (m + 1 + 1), ψ i x • v i x :=
      ContDiff.sum fun i _ ↦ (hψ i).smul ((φ i).hasCompactSupport_normed.contDiff_convolution_left
        _ (φ i).contDiff_normed hU.locallyIntegrable)
    refine (hs.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_interior.mem_nhds (hKi m hm)] with y hy
    exact hg (m + 1) y (interior_subset hy)
  refine ⟨g, hgs, ?_, variation_le_iff.2 fun Φ hΦ ↦ ?_⟩
  · -- the `L¹` estimate: `|g - u| ≤ ∑ i, |v i - u|`
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hgs.continuousOn.aestronglyMeasurable hΩm).sub hu.aestronglyMeasurable)]
    have hvU : ∀ i, Integrable (fun x ↦ v i x - U x) μ := fun i ↦
      ((φ i).integrable_normed.integrable_convolution _ hU).sub hU
    calc ∫⁻ x in Ω, ‖(g - u) x‖ₑ ∂μ ≤ ∫⁻ x in Ω, ∑' i, ‖v i x - U x‖ₑ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hΩm, hUu] with x hx hux
          obtain ⟨m, hm⟩ := mem_iUnion.1 (hKU.symm ▸ hx : x ∈ ⋃ m, K m)
          rw [Pi.sub_apply, hg m x hm, ← hux]
          exact (eNorm_sum_smul_sub_le _ (fun i ↦ hψ0 i x) (hψ1 m x hm) _ _).trans
            (sum_le_tsum (Finset.range (m + 1)))
      _ ≤ ∑' i, ∫⁻ x, ‖v i x - U x‖ₑ ∂μ := (setLIntegral_le_lintegral _ _).trans_eq
          (lintegral_tsum fun i ↦ (hvU i).aestronglyMeasurable.eNorm)
      _ ≤ ENNReal.ofReal ε := ENNReal.tsum_le_of_sum_range_le fun n ↦ by
          simp only [← ofReal_integral_norm_eq_lintegral_eNorm (hvU _)]
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hI0 i]
          exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun i _ ↦ by
            nlinarith [hφU i, mul_nonneg (hB0 i) (hI0 i)]).trans (hδ n))
  · -- the estimate of the variation
    obtain ⟨m, hm⟩ := Φ.hasCompactSupport.isCompact.elim_directed_cover
      (fun m ↦ interior (K (m + 1))) (fun _ ↦ isOpen_interior)
      (Φ.tsupport_subset.trans (hKU ▸ iUnion_mono hKi))
      (Monotone.directed_le fun a b hab ↦ interior_mono (hKmono (Nat.add_le_add_right hab 1)))
    replace hm := hm.trans interior_subset
    have hgΦ : ∀ x, ⟪g x, fieldDiv Φ x⟫ =
        ⟪∑ i ∈ Finset.range (m + 1 + 1), ψ i x • v i x, fieldDiv Φ x⟫ := fun x ↦ by
      by_cases hx : x ∈ tsupport Φ
      · rw [hg _ x (hm hx)]
      · simp [fieldDiv, fderiv_of_notMem_tsupport ℝ hx]
    rw [setIntegral_inner_fieldDiv_eq_integral, ← variation_congr_ae hUu]
    simp only [hgΦ]
    exact ofReal_integral_sum_le hU _ hψ hψc hψ0 (hψle _) hB hφΩ hφψ
      (fun i ↦ by nlinarith [hφU i, hI0 i]) (hδ _) Φ hΦ fun x hx ↦ hψ1 _ x (hm hx)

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
