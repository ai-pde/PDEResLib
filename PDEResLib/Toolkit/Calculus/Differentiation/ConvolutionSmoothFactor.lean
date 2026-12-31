import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Derivatives of a convolution fall on the smooth factor

For a locally integrable scalar function `f` and a smooth compactly supported `g`, all derivatives
(and the Laplacian) of `f ⋆ g` are obtained by differentiating `g`; moreover mollifications of a
smooth compactly supported function converge uniformly together with all derivatives.
-/

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution Laplacian

namespace ConvolutionSmoothFactor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

example : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsNegInvariant := inferInstance
example : (volume : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := inferInstance
example : (μ : Measure V).IsNegInvariant := inferInstance

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
/-- A continuous linear map passes through the convolution integral. -/
theorem clm_comp_convolution [CompleteSpace E] [CompleteSpace E'] (T : E →L[ℝ] E') {f : V → ℝ}
    (hf : LocallyIntegrable f μ) {g : V → E} (hg : Continuous g) (hgc : HasCompactSupport g)
    (x : V) :
    T ((f ⋆[lsmul ℝ ℝ, μ] g) x) = (f ⋆[lsmul ℝ ℝ, μ] (T ∘ g)) x := by
  have hint := hgc.convolutionExists_right (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hf hg x
  rw [convolution_def, convolution_def, ← ContinuousLinearMap.integral_comp_comm T hint]
  congr 1
  funext t
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- `precompR` of scalar multiplication is scalar multiplication. -/
private theorem precompR_lsmul [NormedSpace ℝ V] :
    (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompR V =
    (lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E)) := by
  ext u v
  simp [ContinuousLinearMap.precompR]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The derivative of a convolution falls on the `C¹` compactly supported factor. -/
private theorem fderiv_convolution_right' [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → ℝ} (hf : LocallyIntegrable f μ) {g : V → E}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] g) = f ⋆[lsmul ℝ ℝ, μ] fderiv ℝ g := by
  funext x
  rw [(hgc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg x).fderiv, precompR_lsmul]

/-- Iterated derivatives of a convolution fall on the smooth compactly supported factor. -/
theorem iteratedFDeriv_convolution_right [CompleteSpace E] {f : V → ℝ} (hf : LocallyIntegrable f μ)
    {g : V → E} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n : ℕ) :
    iteratedFDeriv ℝ n (f ⋆[lsmul ℝ ℝ, μ] g) = f ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ n g := by
  induction n with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    have := clm_comp_convolution
      (continuousMultilinearCurryFin0 ℝ V E).symm.toLinearIsometry.toContinuousLinearMap hf
      hg.continuous hgc x
    simpa using this
  | succ n ih =>
    funext x
    have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ n g) := hg.iteratedFDeriv_right (mod_cast le_top)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
      Function.comp_apply, fderiv_convolution_right' hf h1 (hgc.iteratedFDeriv n)]
    have := clm_comp_convolution
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ V)
      E).symm.toLinearIsometry.toContinuousLinearMap
      hf (h1.continuous_fderiv one_ne_zero) ((hgc.iteratedFDeriv (𝕜 := ℝ) n).fderiv ℝ) x
    simpa using this

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Sup bound: `‖(f ⋆ g)(x)‖ ≤ B ∫ ‖g‖` when `|f| ≤ B`. -/
theorem norm_convolution_le_of_bound [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → ℝ} {B : ℝ}
    (hfB : ∀ y, |f y| ≤ B) {g : V → E} (hg : Integrable g μ) (x : V) :
    ‖(f ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤ B * ∫ y, ‖g y‖ ∂μ := by
  rw [convolution_lsmul]
  calc ‖∫ y, f y • g (x - y) ∂μ‖ ≤ ∫ y, ‖f y • g (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * ‖g (x - y)‖ ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
          ((hg.comp_sub_left x).norm.const_mul B)
        refine ae_of_all _ fun y ↦ ?_
        change ‖f y • g (x - y)‖ ≤ B * ‖g (x - y)‖
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hfB y) (norm_nonneg _)
    _ = B * ∫ y, ‖g y‖ ∂μ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ ‖g y‖) μ x]

/-- The Laplacian of a convolution falls on the smooth compactly supported factor. -/
theorem laplacian_convolution_right {f : V → ℝ} (hf : LocallyIntegrable f μ) {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : V) :
    Δ (f ⋆[lsmul ℝ ℝ, μ] g) x = (f ⋆[lsmul ℝ ℝ, μ] Δ g) x := by
  set b := stdOrthonormalBasis ℝ V
  let T : (V [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ V) ℝ ![b i, b i]
  have hT : ∀ h : V → ℝ, ∀ y, Δ h y = T (iteratedFDeriv ℝ 2 h y) := by
    intro h y
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [T, b]
  have hΔg : Δ g = T ∘ iteratedFDeriv ℝ 2 g := funext fun y ↦ hT g y
  rw [hT, iteratedFDeriv_convolution_right hf hg hgc 2,
    clm_comp_convolution T hf (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
    (hgc.iteratedFDeriv 2), hΔg]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Commutativity of the scalar convolution. -/
theorem convolution_comm [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f g : V → ℝ) : f ⋆[lsmul ℝ ℝ, μ] g = g ⋆[lsmul ℝ ℝ, μ] f := by
  have h : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  conv_lhs => rw [← convolution_flip, h]

/-- All derivatives of a mollification converge uniformly: for a smooth compactly supported `g`
and every `n`, `ε`, there is `δ` such that every normalized bump of radius `≤ δ` gives
`‖Dⁿ(φ.normed ⋆ g)(x) − Dⁿg(x)‖ ≤ ε` for all `x`. -/
theorem exists_forall_norm_iteratedFDeriv_normed_convolution_sub_le {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : V), φ.rOut ≤ δ → ∀ x,
      ‖iteratedFDeriv ℝ n (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x - iteratedFDeriv ℝ n g x‖ ≤ ε := by
  have hGc : Continuous (iteratedFDeriv ℝ n g) := hg.continuous_iteratedFDeriv (mod_cast le_top)
  have hGs : HasCompactSupport (iteratedFDeriv ℝ n g) := hgc.iteratedFDeriv n
  have hGu : UniformContinuous (iteratedFDeriv ℝ n g) :=
    hGc.uniformContinuous_of_tendsto_cocompact hGs.is_zero_at_infty
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 hGu ε hε
  refine ⟨δ, hδ, fun φ hφ x ↦ ?_⟩
  rw [iteratedFDeriv_convolution_right φ.integrable_normed.locallyIntegrable hg hgc n,
    ← dist_eq_norm]
  apply φ.dist_normed_convolution_le hGc.aestronglyMeasurable
  intro y hy
  exact (hδ' (lt_of_lt_of_le (mem_ball.1 hy) hφ)).le

end ConvolutionSmoothFactor
