import Mathlib.Analysis.Calculus.Deriv.Star
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonIntegral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Extension.Slices
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Homogeneous.Basic


/-!
# The harmonic extension and `Ḣ^{1/2}`: Fourier representation, energy, traces, `(−Δ)^{1/2}`

Let `E` be a finite-dimensional real inner-product space with Lebesgue measure, `θ : E → ℝ`, and
`Θ = poissonExtension θ` its harmonic (Poisson) extension to the upper half-space
`upperHalfSpace E = {(x, z) : z > 0}` of `E ⊕ ℝ = WithLp 2 (E × ℝ)`
(`PDE/ClassicalPDE/Elliptic/Laplace/HalfSpace/PoissonIntegral.lean`). This is the case `s = 1/2` of
the Caffarelli–Silvestre extension. The homogeneous seminorm is Core's
`homogeneousSobolevENorm (1 / 2)` (`Sobolev/Bessel/Homogeneous/Basic.lean`), applied to the
complexification `hθ.ofReal.toLp (fun x => (θ x : ℂ))` of `θ ∈ L²`, or to any complex `L²`
representative `Φ` of `θ`.

## Main definitions

* `PDEResLib.dampedFourier Φ z ξ = e^{−2πz‖ξ‖} 𝓕Φ(ξ)`, the Fourier transform of `Θ(·, z)`.
* `PDEResLib.dirichletFormIntegrand Φ φ z ξ`: the Fourier-side integrand of
  `∫ ⟪∇Θ, ∇φ⟫(x, z) dx`.

## Main results

* `poissonExtension_eq_fourierInv` (**Fourier representation**): `Θ(x, z) = 𝓕⁻[e^{−2πz‖ξ‖} 𝓕Φ](x)`
  for `z > 0`, by Parseval and `𝓕P_z = e^{−2πz‖ξ‖}`.
* `fderiv_poissonExtension_apply`: `∂_v Θ(·, z) = 𝓕⁻[2πi⟪v_x, ξ⟫ ê − 2π‖ξ‖ v_z ê]`,
  `ê = e^{−2πz‖ξ‖} 𝓕Φ` (differentiation under the integral).
* `lintegral_enorm_fderiv_poissonExtension` (**energy identity**):
  `∫_{z > 0} ‖∇Θ‖² = 2π ‖θ‖²_{Ḣ^{1/2}}` for `θ ∈ L²` (both sides may be infinite); the Fourier
  form is `lintegral_enorm_fderiv_poissonExtension_eq_lintegral_fourier`.
* `homogeneousSobolevENorm_trace_sq_le` (**trace inequality**, Dirichlet principle):
  `2π ‖V(·, 0)‖²_{Ḣ^{1/2}} ≤ ∫_{z > 0} ‖∇V‖²` for `V ∈ C¹_c(E ⊕ ℝ)`. With the energy identity,
  `Θ` minimizes the Dirichlet energy among extensions of `θ`, and `Ḣ^{1/2}(E)` is the trace space
  of `Ḣ¹` of the half-space.
* `integral_inner_gradient_poissonExtension` (**Dirichlet-to-Neumann**): for `θ ∈ L² ∩ Ḣ^{1/2}`
  and `φ ∈ C¹_c(E ⊕ ℝ)`, `∫_{z > 0} ⟪∇Θ, ∇φ⟫ = Re ∫ 2π‖ξ‖ 𝓕Φ(ξ) conj 𝓕[φ(·, 0)](ξ) dξ`, i.e.
  `−∂_z Θ(·, 0) = (−Δ)^{1/2} θ` weakly.

## Implementation notes

* All statements are proved on the Fourier side in `x`, with `z > 0` a parameter: Plancherel on
  slices (`Extension/Slices.lean`), `∫₀^∞ 8π²‖ξ‖² e^{−4πz‖ξ‖} dz = 2π‖ξ‖`, the half-line trace
  inequality for the partial Fourier transform (`lintegral_mul_enorm_partialFourier_zero_le`),
  and, for Dirichlet-to-Neumann, Parseval on slices and
  `∫₀^∞ ∂_z(e^{−2πz‖ξ‖} conj φ̂(ξ, z)) dz = −conj φ̂(ξ, 0)`.
* The Fourier-side statements take a complex `Φ ∈ L²(E; ℂ)` with `Φ = θ` a.e., which is more
  general than fixing the complexification; the energy identity and the trace inequality are also
  stated for `θ ∈ L²` through `MemLp.ofReal`, as in
  `Sobolev/Bessel/Identification/IntegerOrder.lean`.
* Instance search does not find `NormSMulClass ℂ` and `ContinuousSMul ℂ` on the operator space
  `WithLp 2 (E × ℝ) →L[ℝ] ℂ` (the operator norm and the normed-space structure come through
  different paths); they are supplied by hand in `fderiv_poissonExtension_apply`.
* Not treated: `H¹` functions on the half-space (only `C¹_c` competitors in the trace inequality
  and test functions in Dirichlet-to-Neumann), and the extension for general `0 < s < 1`
  (weight `z^{1−2s}`).
-/

open MeasureTheory FourierTransform Complex TemperedDistribution
open scoped ENNReal RealInnerProductSpace SchwartzMap

open PDEResLib.Laplace (fourier_halfSpacePoissonKernel halfSpacePoissonKernel
  halfSpacePoissonKernel_sub_comm integrable_halfSpacePoissonKernel isOpen_lt_snd
  memLp_halfSpacePoissonKernel poissonExtension poissonExtension_toLp upperHalfSpace)

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The damped Fourier transform -/

/-! ### The symbol of the Poisson semigroup as a linear form -/

/-! ### The Fourier representation -/

variable {θ : E → ℝ} {Φ : Lp ℂ 2 (volume : Measure E)}

/-! ### The energy on the Fourier side -/

/-! ### `Ḣ^{1/2}`: energy identity and trace inequality -/

/-- `∫ 2π‖ξ‖ |𝓕u(ξ)|² dξ = 2π ‖u‖²_{Ḣ^{1/2}}` for `u ∈ L²(E; ℂ)`. -/
theorem lintegral_mul_enorm_fourier_sq_eq (u : Lp ℂ 2 (volume : Measure E)) :
    ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) * homogeneousSobolevENorm (1 / 2) (u : 𝓢'(E, ℂ)) ^ 2 := by
  rw [homogeneousSobolevENorm_lp_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
    ENNReal.ofReal_mul Real.two_pi_pos.le, ofReal_norm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The trace `x ↦ V(x, z)` of a continuous compactly supported `V` on `E ⊕ ℝ` is in every `Lᵖ`. -/
theorem memLp_slice {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {V : WithLp 2 (E × ℝ) → ℝ} (hV : Continuous V) (hVc : HasCompactSupport V) (z : ℝ)
    (q : ℝ≥0∞) : MemLp (fun x => V (WithLp.toLp 2 (x, z))) q μ :=
  (hV.comp (by fun_prop : Continuous fun x : E => (WithLp.toLp 2 (x, z) : WithLp 2 (E × ℝ))))
    |>.memLp_of_hasCompactSupport (hasCompactSupport_slice hVc z)

/-- **Trace inequality** (Dirichlet principle): for a compactly supported `C¹` function `V` on
`E ⊕ ℝ`, `2π ‖V(·, 0)‖²_{Ḣ^{1/2}} ≤ ∫_{z > 0} ‖∇V‖²`. With the energy identity, the harmonic
extension minimizes the Dirichlet energy among extensions of its trace. The hypothesis `hV0` always
holds (`memLp_slice`); it only names the `L²` element. -/
theorem homogeneousSobolevENorm_trace_sq_le {V : WithLp 2 (E × ℝ) → ℝ} (hV : ContDiff ℝ 1 V)
    (hVc : HasCompactSupport V) (hV0 : MemLp (fun x => V (WithLp.toLp 2 (x, 0))) 2 volume) :
    ENNReal.ofReal (2 * Real.pi) * homogeneousSobolevENorm (1 / 2)
        (hV0.ofReal.toLp (fun x => (V (WithLp.toLp 2 (x, 0)) : ℂ)) : 𝓢'(E, ℂ)) ^ 2 ≤
      ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ V p‖ₑ ^ 2 := by
  let f (x : E) : ℂ := V (WithLp.toLp 2 (x, 0))
  have hf : MemLp f 2 (volume : Measure E) := hV0.ofReal
  let u := hf.toLp f
  have hu : (u : E → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  change ENNReal.ofReal (2 * Real.pi) * homogeneousSobolevENorm (1 / 2)
    (u : 𝓢'(E, ℂ)) ^ 2 ≤ ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ V p‖ₑ ^ 2
  have hui : Integrable (u : E → ℂ) := (integrable_slice hV.continuous hVc 0).congr hu.symm
  have hFou : ((𝓕 u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ => partialFourier V ξ 0 :=
    (FourierL2.coeFn_fourier_ae_eq u hui).trans
      (Filter.EventuallyEq.of_eq (funext fun ξ => Real.fourier_congr_ae hu ξ))
  rw [← lintegral_mul_enorm_fourier_sq_eq]
  calc _ = ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) * ‖partialFourier V ξ 0‖ₑ ^ 2 :=
        lintegral_congr_ae (hFou.mono fun ξ h => by simp only [h])
    _ ≤ _ := lintegral_mul_enorm_partialFourier_zero_le hV hVc

/-! ### The Dirichlet-to-Neumann map -/

end PDEResLib
