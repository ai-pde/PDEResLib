import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.Harmonic
import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.Energy

/-!
# The harmonic extension and the singular integral of order one half

The harmonic extension `Θ` of `θ ∈ L² ∩ Ḣ^{1/2}` to the upper half-space realizes the energy form
of `(−Δ)^{1/2}` given by the singular integral.

## Main results

* `integral_inner_gradient_poissonExtension_eq_fracLaplacianForm`:
  `∫_{z > 0} ⟪∇Θ, ∇φ⟫ = C_{n,1/2} ∬ (θ(x) − θ(y)) (φ(x, 0) − φ(y, 0)) ‖x − y‖^{−n−1} dx dy` for
  `φ ∈ C¹_c(E ⊕ ℝ)`.
-/

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal RealInnerProductSpace SchwartzMap

open PDEResLib.Laplace (poissonExtension upperHalfSpace)

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The trace of a function in `C¹_c(E ⊕ ℝ)` has finite `Ḣ^{1/2}` seminorm. -/
theorem homogeneousSobolevENorm_trace_lt_top {φ : WithLp 2 (E × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφ0 : MemLp (fun x ↦ φ (WithLp.toLp 2 (x, 0))) 2 volume) :
    homogeneousSobolevENorm (1 / 2)
      (hφ0.ofReal.toLp (fun x ↦ (φ (WithLp.toLp 2 (x, 0)) : ℂ)) : 𝓢'(E, ℂ)) < ⊤ := by
  have h1 := homogeneousSobolevENorm_trace_sq_le hφ hφc hφ0
  have h2 : ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ φ p‖ₑ ^ 2 < ⊤ := by
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    have hc : Continuous fun p ↦ ‖fderiv ℝ φ p‖ ^ 2 :=
      (hφ.continuous_fderiv one_ne_zero).norm.pow 2
    have hs : HasCompactSupport fun p ↦ ‖fderiv ℝ φ p‖ ^ 2 :=
      (hφc.fderiv ℝ).comp_left (g := fun L ↦ ‖L‖ ^ 2)
        (by rw [ContinuousLinearMap.opNorm_zero]; norm_num)
    have h3 : Integrable fun p ↦ ‖fderiv ℝ φ p‖ ^ 2 := hc.integrable_of_hasCompactSupport hs
    refine lt_of_eq_of_lt (lintegral_congr fun p ↦ ?_)
      ((hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ sq_nonneg _)).1 h3.2)
    exact ((ENNReal.ofReal_pow (norm_nonneg _) 2).trans
      (congrArg (· ^ 2) (ofReal_norm (fderiv ℝ φ p)))).symm
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simp [Real.pi_pos])] at h1
  exact absurd h2 (not_lt.2 h1)

/-- The `L²` Fourier transform of `f ∈ L¹ ∩ L²` is the Fourier integral. -/
theorem coeFn_fourier_toLp_of_integrable {f : E → ℂ} (hf : MemLp f 2 volume)
    (hf1 : Integrable f) :
    ((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  have hc := hf.coeFn_toLp
  refine (FourierL2.coeFn_fourier_ae_eq _ (hf1.congr hc.symm)).trans (.of_forall fun ξ ↦ ?_)
  rw [Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (hc.mono fun x hx ↦ by simp only [hx])

/-- The Dirichlet-to-Neumann identity for the harmonic extension, with the trace of the test
function transformed in `L²`. -/
theorem integral_inner_gradient_poissonExtension_eq_re_integral {θ : E → ℝ}
    {Φ : Lp ℂ 2 (volume : Measure E)} (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ))
    (hΦ' : homogeneousSobolevENorm (1 / 2) (Φ : 𝓢'(E, ℂ)) < ⊤)
    {φ : WithLp 2 (E × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {Ψ : Lp ℂ 2 (volume : Measure E)} (hΨ : ((𝓕 Ψ : Lp ℂ 2 (volume : Measure E)) : E → ℂ)
      =ᵐ[volume] 𝓕 (fun x ↦ (φ (WithLp.toLp 2 (x, 0)) : ℂ))) :
    ∫ p in upperHalfSpace E, ⟪gradient (poissonExtension θ) p, gradient φ p⟫ =
      (∫ ξ, (2 * Real.pi * ‖ξ‖) ^ (2 * (1 / 2) : ℝ) •
        inner ℂ ((𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ)
          ((𝓕 Ψ : Lp ℂ 2 (volume : Measure E)) ξ)).re := by
  rw [integral_inner_gradient_poissonExtension hΦ hΦ' hφ hφc, ← Complex.conj_re, ← integral_conj]
  congr 1
  refine integral_congr_ae (hΨ.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, RCLike.inner_apply',
    Complex.real_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, mul_assoc]

/-- **The harmonic extension and the singular integral**: for `θ ∈ L² ∩ Ḣ^{1/2}` and
`φ ∈ C¹_c(E ⊕ ℝ)`, `∫_{z > 0} ⟪∇Θ, ∇φ⟫` is the energy form of `(−Δ)^{1/2}` at `θ` and the trace of
`φ`. -/
theorem integral_inner_gradient_poissonExtension_eq_fracLaplacianForm {θ : E → ℝ}
    (hθ : MemLp (fun x ↦ (θ x : ℂ)) 2 volume)
    (hθ' : homogeneousSobolevENorm (1 / 2) (hθ.toLp _ : 𝓢'(E, ℂ)) < ⊤)
    {φ : WithLp 2 (E × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ p in upperHalfSpace E, ⟪gradient (poissonExtension θ) p, gradient φ p⟫ =
      (fracLaplacianForm (1 / 2) (fun x ↦ (θ x : ℂ))
        fun x ↦ (φ (WithLp.toLp 2 (x, 0)) : ℂ)).re := by
  have hφ0 : MemLp (fun x : E ↦ φ (WithLp.toLp 2 (x, 0))) 2 volume :=
    memLp_slice hφ.continuous hφc 0 2
  have hφ1 : Integrable (fun x : E ↦ φ (WithLp.toLp 2 (x, 0))) volume :=
    memLp_one_iff_integrable.1 (memLp_slice hφ.continuous hφc 0 1)
  have hψ : MemLp (fun x : E ↦ (φ (WithLp.toLp 2 (x, 0)) : ℂ)) 2 volume := hφ0.ofReal
  have hψ1 : Integrable (fun x : E ↦ (φ (WithLp.toLp 2 (x, 0)) : ℂ)) volume := hφ1.ofReal
  have hfin : homogeneousSobolevENorm (1 / 2) (hψ.toLp _ : 𝓢'(E, ℂ)) < ⊤ :=
    homogeneousSobolevENorm_trace_lt_top hφ hφc hφ0
  rw [fracLaplacianForm_eq_integral_fourier (by norm_num) (by norm_num) hθ hψ hθ' hfin]
  exact integral_inner_gradient_poissonExtension_eq_re_integral hθ.coeFn_toLp hθ' hφ hφc
    (coeFn_fourier_toLp_of_integrable hψ hψ1)

end PDEResLib
