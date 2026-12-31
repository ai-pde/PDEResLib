import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.RadialSymmetryFourierInverse
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundConvolutionBridge
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Representative

/-!
# Real radial profiles after Fourier localization
-/

open MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

namespace PDEResLib

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform of a real-valued function is Hermitian symmetric. -/
theorem fourier_ofReal_neg_eq_conj (f : V → ℝ) (ξ : V) :
    𝓕 (fun v ↦ (f v : ℂ)) (-ξ) = star (𝓕 (fun v ↦ (f v : ℂ)) ξ) := by
  change 𝓕 (fun v ↦ (f v : ℂ)) (-ξ) = (starRingEnd ℂ) (𝓕 (fun v ↦ (f v : ℂ)) ξ)
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  congr 1
  funext v
  simp only [smul_eq_mul, inner_neg_right, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  apply congrArg (fun z : ℂ ↦ z * (f v : ℂ))
  apply congrArg Complex.exp
  push_cast
  simp only [Complex.conj_I]
  ring

/-- A real radial Schwartz multiplier on a real radial integrable input
is represented by a real radial integrable profile. Its Fourier transform
is the pointwise multiplier product. -/
theorem exists_real_profile_fourierInv_mul_fourier
    (u₀ : sphere (0 : V) 1) (m : 𝓢(V, ℂ)) (f : V → ℝ)
    (hm : ∀ ξ, (m ξ).im = 0)
    (hmr : ∀ (A : V ≃ₗᵢ[ℝ] V) ξ, m (A ξ) = m ξ)
    (hfr : ∀ (A : V ≃ₗᵢ[ℝ] V) v, f (A v) = f v)
    (hf : Integrable (fun v ↦ (f v : ℂ))) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Integrable (fun v : V ↦ (ψ ‖v‖ : ℂ)) ∧
      (∀ v : V, (ψ ‖v‖ : ℂ) = 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 (fun y ↦ (f y : ℂ)) ξ) v) ∧
      (∀ ξ, 𝓕 (fun v : V ↦ (ψ ‖v‖ : ℂ)) ξ = m ξ * 𝓕 (fun y ↦ (f y : ℂ)) ξ) := by
  let F : V → ℂ := fun v ↦ f v
  let G (ξ : V) := m ξ * 𝓕 F ξ
  let W : V → ℂ := 𝓕⁻ G
  have hfF : Integrable F := hf
  have hGm : Continuous G :=
    m.continuous.mul (FourierL2.continuous_fourier_of_integrable hfF)
  have hGi : Integrable G := m.integrable.mul_bdd
    (FourierL2.continuous_fourier_of_integrable hfF).aestronglyMeasurable
    (ae_of_all _ (Real.norm_fourier_le_integral_norm F))
  have hWm : Continuous W := FourierL2.continuous_fourierInv_of_integrable hGi
  have hWi : Integrable W := by
    let T : 𝓢(V, ℂ) := 𝓕⁻ m
    have hW : W = F ⋆[ContinuousLinearMap.mul ℂ ℂ] (T : V → ℂ) := by
      funext x
      change 𝓕⁻ (fun ξ ↦ m ξ * 𝓕 F ξ) x = _
      rw [← CZKernel.conv_fourierInv_eq m.integrable hfF, ← SchwartzMap.fourierInv_coe]
      simp only [ConvolutionL2.conv, convolution_def]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change T (x - y) * F y = F y * T (x - y)
      exact mul_comm _ _
    rw [hW]
    exact hfF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) T.integrable
  have hGr (A : V ≃ₗᵢ[ℝ] V) (ξ : V) : G (A ξ) = G ξ := by
    have hFA : F ∘ (A : V → V) = F := funext fun v ↦ congrArg Complex.ofReal (hfr A v)
    simp only [G, hmr, ← Real.fourier_comp_linearIsometry A, hFA]
  have hWr (A : V ≃ₗᵢ[ℝ] V) (x : V) : W (A x) = W x := by
    have hGA : G ∘ (A : V → V) = G := funext (hGr A)
    change 𝓕⁻ G (A x) = 𝓕⁻ G x
    rw [← Real.fourierInv_comp_linearIsometry A, hGA]
  have hreal (x : V) : (W x).im = 0 := by
    apply im_fourierInv_eq_zero_of_ae_conj
    refine ae_of_all _ fun ξ ↦ ?_
    have hneg : m (-ξ) = m ξ := RadialFourier.apply_eq_of_norm_eq m hmr (norm_neg _)
    have hmstar : star (m ξ) = m ξ := Complex.conj_eq_iff_im.2 (hm ξ)
    exact (show G (-ξ) = star (G ξ) by
      dsimp only [G]
      rw [hneg, fourier_ofReal_neg_eq_conj f ξ, star_mul', hmstar])
  let ψ (r : ℝ) : ℝ := (W (r • (u₀ : V))).re
  have hψ : Continuous ψ := by
    have hc : Continuous (fun r : ℝ ↦ r • (u₀ : V)) := by fun_prop
    exact Complex.continuous_re.comp (hWm.comp hc)
  have he (v : V) : (ψ ‖v‖ : ℂ) = W v := by
    have hn : ‖‖v‖ • (u₀ : V)‖ = ‖v‖ := by
      rw [RadialFourier.norm_smul_sphere, abs_of_nonneg (norm_nonneg _)]
    change ((W (‖v‖ • (u₀ : V))).re : ℂ) = W v
    rw [RadialFourier.apply_eq_of_norm_eq W hWr hn]
    exact Complex.ext (by simp) (by simp [hreal])
  have hψW : (fun v : V ↦ (ψ ‖v‖ : ℂ)) = W := funext he
  refine ⟨ψ, hψ, hψW.symm ▸ hWi, he, fun ξ ↦ ?_⟩
  rw [hψW]
  have hGf : Integrable (𝓕 G) := by
    simpa only [W, Real.fourierInv_eq_fourier_neg, neg_neg] using hWi.comp_neg
  exact congrFun (hGm.fourier_fourierInv_eq hGi hGf) ξ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- A complex Schwartz function with vanishing imaginary part is the complexification of its
real part. -/
theorem ofReal_postcompCLM_re_apply [NormedSpace ℝ V]
    {f : 𝓢(V, ℂ)} (hf : ∀ x, (f x).im = 0) (x : V) :
    ((f.postcompCLM Complex.reCLM x : ℝ) : ℂ) = f x :=
  Complex.ext rfl (by simpa using (hf x).symm)

omit [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- A complex Schwartz function with vanishing imaginary part has the `L^p` norms of its real
part. -/
theorem eLpNorm_postcompCLM_re_eq [NormedSpace ℝ V]
    {f : 𝓢(V, ℂ)} (hf : ∀ x, (f x).im = 0) (p : ℝ≥0∞)
    (μ : Measure V) : eLpNorm (f.postcompCLM Complex.reCLM) p μ = eLpNorm f p μ := by
  have he : (fun x ↦ (f.postcompCLM Complex.reCLM x : ℂ)) = (f : V → ℂ) :=
    funext (ofReal_postcompCLM_re_apply hf)
  by_cases hm : AEStronglyMeasurable (f : V → ℂ) μ
  · have hm' : AEStronglyMeasurable (f.postcompCLM Complex.reCLM : V → ℝ) μ :=
      Complex.continuous_re.comp_aestronglyMeasurable hm
    exact eLpNorm_congr_norm_ae hm' hm
      (ae_of_all _ fun x ↦ by rw [← ofReal_postcompCLM_re_apply hf x, Complex.norm_real])
  · have hm' : ¬ AEStronglyMeasurable (f.postcompCLM Complex.reCLM : V → ℝ) μ := fun h ↦
      hm (he ▸ Complex.continuous_ofReal.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hm', eLpNorm_of_not_aestronglyMeasurable hm]

/-- A multiplier with Hermitian symmetry preserves real-valued Schwartz functions. -/
theorem im_fourierMultiplierCLM_eq_zero_of_conj
    {m : V → ℂ} (hm : m.HasTemperateGrowth) (hm' : ∀ ξ, m (-ξ) = star (m ξ))
    (f : 𝓢(V, ℂ)) (hf : ∀ x, (f x).im = 0) (x : V) :
    (SchwartzMap.fourierMultiplierCLM ℂ m f x).im = 0 := by
  let G := SchwartzMap.smulLeftCLM ℂ m (𝓕 f)
  change ((𝓕⁻ G : 𝓢(V, ℂ)) x).im = 0
  rw [SchwartzMap.fourierInv_coe]
  apply im_fourierInv_eq_zero_of_ae_conj
  have hfr : (f : V → ℂ) = fun v ↦ ((f v).re : ℂ) :=
    funext fun v ↦ Complex.ext (by simp) (by simp [hf v])
  refine ae_of_all _ fun ξ ↦ ?_
  change G (-ξ) = star (G ξ)
  simp only [G, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul,
    SchwartzMap.fourier_coe, hm', star_mul']
  rw [hfr, fourier_ofReal_neg_eq_conj]

end PDEResLib
