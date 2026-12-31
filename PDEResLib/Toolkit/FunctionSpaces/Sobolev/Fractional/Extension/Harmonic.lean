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
complexification `hθ.ofReal.toLp (fun x ↦ (θ x : ℂ))` of `θ ∈ L²`, or to any complex `L²`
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

/-- The **damped Fourier transform** `e^{−2πz‖ξ‖} 𝓕Φ(ξ)` of `Φ ∈ L²(E; ℂ)` (with the Plancherel
transform `𝓕Φ`): for `z > 0` it is the Fourier transform of the harmonic extension at height `z`
(`poissonExtension_eq_fourierInv`). -/
def dampedFourier (Φ : Lp ℂ 2 (volume : Measure E)) (z : ℝ) (ξ : E) : ℂ :=
  (Real.exp (-(2 * Real.pi * z * ‖ξ‖)) : ℂ) * (𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ

/-- `‖ξ‖ᵏ e^{−a‖ξ‖} |𝓕Φ(ξ)|` is integrable for `Φ ∈ L²` and `a > 0` (Cauchy–Schwarz). -/
theorem integrable_pow_mul_exp_mul_norm_fourier (Φ : Lp ℂ 2 (volume : Measure E)) {a : ℝ}
    (ha : 0 < a) (k : ℕ) :
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ k * Real.exp (-(a * ‖ξ‖)) *
      ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖) := by
  have hf : MemLp (fun ξ : E ↦ ‖ξ‖ ^ k * Real.exp (-(a * ‖ξ‖))) 2 volume := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (integrable_norm_pow_mul_exp_neg volume (mul_pos two_pos ha) (2 * k)).congr
      (ae_of_all _ fun ξ ↦ ?_)
    simp only
    rw [mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add]
    ring_nf
  exact hf.integrable_mul (Lp.memLp _).norm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|⟪v_x, ξ⟫| ≤ ‖v‖ ‖ξ‖` for `v ∈ E ⊕ ℝ`. -/
private theorem abs_inner_fst_le (v : WithLp 2 (E × ℝ)) (ξ : E) :
    |⟪(WithLp.ofLp v).1, ξ⟫| ≤ ‖v‖ * ‖ξ‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (WithLp.norm_fst_le (β := ℝ) _ v) (norm_nonneg _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|v_z| ≤ ‖v‖` for `v ∈ E ⊕ ℝ`. -/
private theorem abs_snd_le (v : WithLp 2 (E × ℝ)) : |(WithLp.ofLp v).2| ≤ ‖v‖ :=
  WithLp.norm_snd_le (α := E) (β := ℝ) v

/-- The Fourier symbol `2πi⟪v_x, ξ⟫ ê − 2π‖ξ‖ v_z ê` of `∂_v Θ(·, z)`, `ê = e^{−2πz‖ξ‖} 𝓕Φ`, is
integrable for `z > 0`. -/
theorem integrable_dirDerivSymbol_dampedFourier (Φ : Lp ℂ 2 (volume : Measure E)) {z : ℝ}
    (hz : 0 < z) (v : WithLp 2 (E × ℝ)) :
    Integrable (fun ξ ↦ dirDerivSymbol ξ v (dampedFourier Φ z ξ)
      (-(2 * Real.pi * ‖ξ‖ : ℝ) * dampedFourier Φ z ξ)) := by
  have hi := (integrable_pow_mul_exp_mul_norm_fourier Φ (mul_pos Real.two_pi_pos hz) 1).const_mul
    (4 * Real.pi * ‖v‖)
  refine hi.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · have hm : AEStronglyMeasurable ((𝓕 Φ : Lp ℂ 2 (volume : Measure E)) : E → ℂ) volume :=
      (Lp.memLp _).aestronglyMeasurable
    unfold dirDerivSymbol dampedFourier
    fun_prop
  · have he : ‖dampedFourier Φ z ξ‖ = Real.exp (-(2 * Real.pi * z * ‖ξ‖)) *
        ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖ := by
      rw [dampedFourier, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold dirDerivSymbol
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, he, pow_one, mul_one, abs_two, abs_norm]
    have hEF : 0 ≤ Real.exp (-(2 * Real.pi * z * ‖ξ‖)) *
        ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖ := by positivity
    have key : 2 * Real.pi * |⟪(WithLp.ofLp v).1, ξ⟫| +
        |(WithLp.ofLp v).2| * (2 * Real.pi * ‖ξ‖) ≤ 4 * Real.pi * ‖v‖ * ‖ξ‖ := by
      have hp := Real.two_pi_pos
      have e1 := mul_le_mul_of_nonneg_left (abs_inner_fst_le v ξ) hp.le
      have e2 := mul_le_mul_of_nonneg_right (abs_snd_le v) (mul_nonneg hp.le (norm_nonneg ξ))
      linarith
    calc _ = (2 * Real.pi * |⟪(WithLp.ofLp v).1, ξ⟫| +
          |(WithLp.ofLp v).2| * (2 * Real.pi * ‖ξ‖)) * (Real.exp (-(2 * Real.pi * z * ‖ξ‖)) *
            ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖) := by ring
      _ ≤ 4 * Real.pi * ‖v‖ * ‖ξ‖ * (Real.exp (-(2 * Real.pi * z * ‖ξ‖)) *
            ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖) := mul_le_mul_of_nonneg_right key hEF
      _ = _ := by ring

/-- `𝓕[P_z(· − x)](ξ) = e^{−2πi⟪x, ξ⟫} e^{−2πz‖ξ‖}` for `z > 0`. -/
theorem fourier_halfSpacePoissonKernel_sub {z : ℝ} (hz : 0 < z) (x ξ : E) :
    𝓕 (fun y ↦ (halfSpacePoissonKernel E z (y - x) : ℂ)) ξ =
      (𝐞 (-⟪x, ξ⟫) : ℂ) * Real.exp (-(2 * Real.pi * z * ‖ξ‖)) := by
  rw [← fourier_halfSpacePoissonKernel hz ξ, Real.fourier_eq, Real.fourier_eq,
    ← integral_add_right_eq_self _ x, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [add_sub_cancel_right, Circle.smul_def, smul_eq_mul, inner_add_left, neg_add,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-! ### The symbol of the Poisson semigroup as a linear form -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `ℓ_ξ(v) = 2πi⟪v_x, ξ⟫ − 2π‖ξ‖ v_z`, so that `e^{ℓ_ξ(x, z)} = e^{2πi⟪x, ξ⟫} e^{−2πz‖ξ‖}`. -/
private def symb (ξ : E) : WithLp 2 (E × ℝ) →L[ℝ] ℂ :=
  (2 * Real.pi * I) • (ofRealCLM ∘L (innerSL ℝ ξ ∘L (ContinuousLinearMap.fst ℝ E ℝ ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap))) -
    (2 * Real.pi * ‖ξ‖) • (ofRealCLM ∘L (ContinuousLinearMap.snd ℝ E ℝ ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Formula for the exponent `symb ξ` of the harmonic extension. -/
private theorem symb_apply (ξ : E) (v : WithLp 2 (E × ℝ)) :
    symb ξ v = 2 * Real.pi * I * ⟪(WithLp.ofLp v).1, ξ⟫ -
      (2 * Real.pi * ‖ξ‖ : ℝ) * (WithLp.ofLp v).2 := by
  simp [symb, real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The exponent `symb ξ` depends continuously on `ξ`. -/
private theorem continuous_symb : Continuous (symb (E := E)) := by
  set P := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  have h1 : Continuous fun ξ : E ↦
      ofRealCLM ∘L (innerSL ℝ ξ ∘L (ContinuousLinearMap.fst ℝ E ℝ ∘L P)) :=
    continuous_const.clm_comp ((innerSL ℝ (E := E)).continuous.clm_comp continuous_const)
  have h2 : Continuous fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) •
      (ofRealCLM ∘L (ContinuousLinearMap.snd ℝ E ℝ ∘L P)) :=
    (continuous_const.mul continuous_norm).smul continuous_const
  exact (h1.const_smul (2 * Real.pi * I)).sub h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multiplying the exponent by `a` gives the symbol of the directional derivative. -/
private theorem symb_mul (ξ : E) (v : WithLp 2 (E × ℝ)) (a : ℂ) :
    symb ξ v * a = dirDerivSymbol ξ v a (-(2 * Real.pi * ‖ξ‖ : ℝ) * a) := by
  rw [symb_apply, dirDerivSymbol]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The exponential of `symb ξ` is the Fourier character times the Poisson factor `exp (-2π z ‖ξ‖)`.
-/
private theorem cexp_symb (ξ x : E) (z : ℝ) :
    cexp (symb ξ (WithLp.toLp 2 (x, z))) =
      (𝐞 ⟪x, ξ⟫ : ℂ) * (Real.exp (-(2 * Real.pi * z * ‖ξ‖)) : ℂ) := by
  rw [symb_apply, Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The modulus of the exponential of `symb ξ` is the Poisson factor. -/
private theorem norm_cexp_symb (ξ : E) (p : WithLp 2 (E × ℝ)) :
    ‖cexp (symb ξ p)‖ = Real.exp (-(2 * Real.pi * ‖ξ‖ * (WithLp.ofLp p).2)) := by
  rw [Complex.norm_exp, symb_apply]
  congr 1
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The exponent `symb ξ` has norm at most `4π ‖ξ‖`. -/
private theorem norm_symb_le (ξ : E) : ‖symb ξ‖ ≤ 4 * Real.pi * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [symb_apply]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, abs_two, abs_norm]
  have hp := Real.two_pi_pos
  have e1 := mul_le_mul_of_nonneg_left (abs_inner_fst_le v ξ) hp.le
  have e2 := mul_le_mul_of_nonneg_left (abs_snd_le v) (mul_nonneg hp.le (norm_nonneg ξ))
  nlinarith

/-! ### The Fourier representation -/

variable {θ : E → ℝ} {Φ : Lp ℂ 2 (volume : Measure E)}

/-- **Fourier representation of the harmonic extension**: if `Φ ∈ L²(E; ℂ)` agrees a.e. with
`θ`, then `Θ(x, z) = 𝓕⁻[e^{−2πz‖ξ‖} 𝓕Φ](x)` for `z > 0`. -/
theorem poissonExtension_eq_fourierInv (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ))
    {z : ℝ} (hz : 0 < z) (x : E) :
    (poissonExtension θ (WithLp.toLp 2 (x, z)) : ℂ) = 𝓕⁻ (dampedFourier Φ z) x := by
  set g : E → ℂ := fun y ↦ (halfSpacePoissonKernel E z (y - x) : ℂ)
  have hgi : Integrable g := ((integrable_halfSpacePoissonKernel hz).comp_sub_right x).ofReal
  have hg2 : MemLp g 2 volume :=
    ((memLp_halfSpacePoissonKernel hz one_le_two).comp_measurePreserving
      (measurePreserving_sub_right volume x)).ofReal
  set gL := hg2.toLp g
  have hgL : (gL : E → ℂ) =ᵐ[volume] g := hg2.coeFn_toLp
  have h1 : inner ℂ gL Φ = (poissonExtension θ (WithLp.toLp 2 (x, z)) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, poissonExtension_toLp hz, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hgL, hΦ] with y h1 h2
    rw [h1, h2, halfSpacePoissonKernel_sub_comm]
    simp [g, mul_comm]
  have h2 : inner ℂ gL Φ =
      ∫ ξ, starRingEnd ℂ (𝓕 g ξ) * (𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ := by
    rw [← Lp.inner_fourier_eq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [FourierL2.coeFn_fourier_ae_eq gL (hgi.congr hgL.symm)] with ξ hξ
    rw [hξ, Real.fourier_congr_ae hgL]
    simp [mul_comm]
  rw [← h1, h2, Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [g]
  rw [fourier_halfSpacePoissonKernel_sub hz, dampedFourier, Circle.smul_def, smul_eq_mul, map_mul,
    Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg,
    real_inner_comm]
  ring

/-- **Derivatives of the harmonic extension on the Fourier side**: if `Φ ∈ L²(E; ℂ)` agrees a.e.
with `θ`, then for `z > 0` and `v ∈ E ⊕ ℝ`,
`∂_v Θ(x, z) = 𝓕⁻[2πi⟪v_x, ξ⟫ ê − 2π‖ξ‖ v_z ê](x)` with `ê = e^{−2πz‖ξ‖} 𝓕Φ`. -/
theorem fderiv_poissonExtension_apply (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ))
    {z : ℝ} (hz : 0 < z) (x : E) (v : WithLp 2 (E × ℝ)) :
    (fderiv ℝ (poissonExtension θ) (WithLp.toLp 2 (x, z)) v : ℂ) =
      𝓕⁻ (fun ξ ↦ dirDerivSymbol ξ v (dampedFourier Φ z ξ)
        (-(2 * Real.pi * ‖ξ‖ : ℝ) * dampedFourier Φ z ξ)) x := by
  -- instance search does not find these for the operator space of `WithLp 2 (E × ℝ)`
  have : NormSMulClass ℂ (WithLp 2 (E × ℝ) →L[ℝ] ℂ) :=
    @NormedSpace.toNormSMulClass ℂ (WithLp 2 (E × ℝ) →L[ℝ] ℂ) _ _ _
  have : IsBoundedSMul ℂ (WithLp 2 (E × ℝ) →L[ℝ] ℂ) :=
    @NormSMulClass.toIsBoundedSMul ℂ (WithLp 2 (E × ℝ) →L[ℝ] ℂ) _ _ _ _
  have : ContinuousSMul ℂ (WithLp 2 (E × ℝ) →L[ℝ] ℂ) :=
    @IsBoundedSMul.continuousSMul ℂ (WithLp 2 (E × ℝ) →L[ℝ] ℂ) _ _ _ _ _ _
  set p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, z)
  set Φ' : E → ℂ := ((𝓕 Φ : Lp ℂ 2 (volume : Measure E)) : E → ℂ)
  set F : WithLp 2 (E × ℝ) → E → ℂ := fun p ξ ↦ Φ' ξ * cexp (symb ξ p)
  set F' : WithLp 2 (E × ℝ) → E → WithLp 2 (E × ℝ) →L[ℝ] ℂ :=
    fun p ξ ↦ Φ' ξ • (cexp (symb ξ p) • symb ξ)
  set s : Set (WithLp 2 (E × ℝ)) := {p | z / 2 < (WithLp.ofLp p).2}
  have hm : AEStronglyMeasurable Φ' volume := (Lp.memLp _).aestronglyMeasurable
  have hcs := continuous_symb (E := E)
  have hs : s ∈ nhds p₀ := (isOpen_lt_snd (z / 2)).mem_nhds (show z / 2 < z by linarith)
  have hbound : Integrable fun ξ ↦ 4 * Real.pi *
      (‖ξ‖ ^ 1 * Real.exp (-(Real.pi * z * ‖ξ‖)) * ‖Φ' ξ‖) :=
    (integrable_pow_mul_exp_mul_norm_fourier Φ (mul_pos Real.pi_pos hz) 1).const_mul _
  have hF'le : ∀ ξ, ∀ p ∈ s, ‖F' p ξ‖ ≤
      4 * Real.pi * (‖ξ‖ ^ 1 * Real.exp (-(Real.pi * z * ‖ξ‖)) * ‖Φ' ξ‖) := by
    intro ξ p hp
    simp only [F', norm_smul, norm_cexp_symb]
    have he : Real.exp (-(2 * Real.pi * ‖ξ‖ * (WithLp.ofLp p).2)) ≤
        Real.exp (-(Real.pi * z * ‖ξ‖)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (le_of_lt (show z / 2 < (WithLp.ofLp p).2 from hp))
        (mul_nonneg Real.two_pi_pos.le (norm_nonneg ξ))
      linarith
    calc ‖Φ' ξ‖ * (Real.exp (-(2 * Real.pi * ‖ξ‖ * (WithLp.ofLp p).2)) * ‖symb ξ‖)
        ≤ ‖Φ' ξ‖ * (Real.exp (-(Real.pi * z * ‖ξ‖)) * (4 * Real.pi * ‖ξ‖)) := by
          gcongr; exact norm_symb_le ξ
      _ = _ := by ring
  have hFi : Integrable (F p₀) :=
    (integrable_pow_mul_exp_mul_norm_fourier Φ (mul_pos Real.two_pi_pos hz) 0).mono'
      (by simp only [F]; fun_prop) (ae_of_all _ fun ξ ↦ by
        simp only [F, p₀, Φ', norm_mul, norm_cexp_symb, pow_zero, one_mul]
        exact le_of_eq (by ring_nf))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') hs
    (Filter.Eventually.of_forall fun p ↦ by simp only [F]; fun_prop) hFi
    (by simp only [F']; fun_prop) (ae_of_all _ hF'le) hbound
    (ae_of_all _ fun ξ p _ ↦ ((symb ξ).hasFDerivAt.cexp).const_mul (Φ' ξ))
  set L := ∫ ξ, F' p₀ ξ
  -- `∫ F p ξ dξ = Θ(p)` on the half-space
  have hU : (fun p ↦ ∫ ξ, F p ξ) =ᶠ[nhds p₀] fun p ↦ (poissonExtension θ p : ℂ) := by
    filter_upwards [(isOpen_lt_snd (E := E) 0).mem_nhds (show 0 < z from hz)] with p hp
    obtain ⟨⟨x', z'⟩⟩ := p
    rw [poissonExtension_eq_fourierInv hΦ hp, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [F]
    rw [cexp_symb, dampedFourier, Circle.smul_def, smul_eq_mul, real_inner_comm]
    ring
  have hC : HasFDerivAt (fun p ↦ (poissonExtension θ p : ℂ)) L p₀ :=
    hderiv.congr_of_eventuallyEq hU.symm
  have hR : HasFDerivAt (poissonExtension θ) (reCLM ∘L L) p₀ :=
    (reCLM.hasFDerivAt.comp p₀ hC).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp)
  have hL : L = ofRealCLM ∘L (reCLM ∘L L) := hC.unique (ofRealCLM.hasFDerivAt.comp p₀ hR)
  have hFi' := hbound.mono' (f := F' p₀) (by simp only [F']; fun_prop)
    (ae_of_all _ fun ξ ↦ hF'le ξ p₀ (show z / 2 < z by linarith))
  rw [hR.fderiv, Real.fourierInv_eq]
  calc ((reCLM ∘L L) v : ℂ) = L v := by
        conv_rhs => rw [hL]
        rfl
    _ = ∫ ξ, F' p₀ ξ v := ContinuousLinearMap.integral_apply hFi' v
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        simp only [F', p₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, cexp_symb,
          Circle.smul_def, ← symb_mul, dampedFourier, real_inner_comm, Φ']
        ring

/-! ### The energy on the Fourier side -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∫₀^∞ 8π²‖ξ‖² e^{−4πz‖ξ‖} dz = 2π‖ξ‖`. -/
theorem lintegral_Ioi_mul_exp_eq (ξ : E) :
    ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
      Real.exp (-(4 * Real.pi * z * ‖ξ‖))) = ENNReal.ofReal (2 * Real.pi * ‖ξ‖) := by
  rcases (norm_nonneg ξ).eq_or_lt with h | h
  · simp [← h]
  have ha : -(4 * Real.pi * ‖ξ‖) < 0 := by have := Real.pi_pos; nlinarith
  have he : (fun z : ℝ ↦ 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * z * ‖ξ‖))) =
      fun z ↦ 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * ‖ξ‖) * z) := by
    funext z; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal, he, integral_const_mul, integral_exp_mul_Ioi ha]
  · congr 1
    rw [mul_zero, Real.exp_zero]
    field_simp
    ring
  · rw [he]; exact (integrableOn_exp_mul_Ioi ha 0).const_mul _
  · exact ae_of_all _ fun z ↦ by positivity

/-- `4π²‖ξ‖² |ê|² + |2π‖ξ‖ ê|² = 8π²‖ξ‖² e^{−4πz‖ξ‖} |𝓕Φ|²` for `ê = e^{−2πz‖ξ‖} 𝓕Φ`. -/
theorem enorm_dampedFourier_sq (Φ : Lp ℂ 2 (volume : Measure E)) (z : ℝ) (ξ : E) :
    ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ‖dampedFourier Φ z ξ‖ₑ ^ 2 +
        ‖(-(2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * dampedFourier Φ z ξ‖ₑ ^ 2 =
      ENNReal.ofReal (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(4 * Real.pi * z * ‖ξ‖))) *
        ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by have := Real.exp_pos (-(4 * Real.pi * z * ‖ξ‖)); positivity)]
  congr 1
  have hx : Real.exp (-(4 * Real.pi * z * ‖ξ‖)) = Real.exp (-(2 * Real.pi * z * ‖ξ‖)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hx]
  simp only [dampedFourier, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_two, abs_of_pos Real.pi_pos, abs_norm]
  ring

/-- **Energy identity on the Fourier side**: if `Φ ∈ L²(E; ℂ)` agrees a.e. with `θ`, then
`∫_{z > 0} ‖∇Θ‖² = ∫ 2π‖ξ‖ |𝓕Φ(ξ)|² dξ` (both sides may be infinite). -/
theorem lintegral_enorm_fderiv_poissonExtension_eq_lintegral_fourier
    (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ)) :
    ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ (poissonExtension θ) p‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) *
        ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set b := stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ))
  have hslice : Set.EqOn
      (fun z ↦ ∫⁻ x, ‖fderiv ℝ (poissonExtension θ) (WithLp.toLp 2 (x, z))‖ₑ ^ 2)
      (fun z ↦ ∫⁻ ξ, ENNReal.ofReal (8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
        Real.exp (-(4 * Real.pi * z * ‖ξ‖))) *
          ‖(𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2) (Set.Ioi 0) := by
    intro z (hz : 0 < z)
    simp only [enorm_sq_eq_sum_enorm_apply_sq b]
    have hmeas : ∀ i, Measurable fun x : E ↦
        ‖fderiv ℝ (poissonExtension θ) (WithLp.toLp 2 (x, z)) (b i)‖ₑ ^ 2 := fun i ↦
      ((measurable_fderiv_apply_const ℝ (poissonExtension θ) (b i)).comp
        (by fun_prop : Continuous fun x : E ↦
          (WithLp.toLp 2 (x, z) : WithLp 2 (E × ℝ))).measurable).eNorm.pow_const 2
    rw [lintegral_finsetSum _ fun i _ ↦ hmeas i]
    have hi : ∀ i, ∫⁻ x, ‖fderiv ℝ (poissonExtension θ) (WithLp.toLp 2 (x, z)) (b i)‖ₑ ^ 2 =
        ∫⁻ ξ, ‖dirDerivSymbol ξ (b i) (dampedFourier Φ z ξ)
          (-(2 * Real.pi * ‖ξ‖ : ℝ) * dampedFourier Φ z ξ)‖ₑ ^ 2 := fun i ↦ by
      rw [← lintegral_enorm_fourierInv_sq_of_integrable
        (integrable_dirDerivSymbol_dampedFourier Φ hz (b i))]
      refine lintegral_congr fun x ↦ ?_
      rw [← fderiv_poissonExtension_apply hΦ hz, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    simp only [hi]
    rw [← lintegral_finsetSum' _ fun i _ ↦
      (integrable_dirDerivSymbol_dampedFourier Φ hz (b i)).aemeasurable.eNorm.pow_const 2]
    simp only [sum_enorm_dirDerivSymbol_sq, enorm_dampedFourier_sq]
  rw [upperHalfSpace, lintegral_upperHalfSpace
      ((measurable_fderiv ℝ _).eNorm.pow_const 2).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi hslice, lintegral_lintegral_swap]
  · refine lintegral_congr fun ξ ↦ ?_
    rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioi_mul_exp_eq]
  · exact (Measurable.aemeasurable (by fun_prop)).mul
      ((Lp.memLp _).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2).comp_snd

/-! ### `Ḣ^{1/2}`: energy identity and trace inequality -/

/-- `∫ 2π‖ξ‖ |𝓕u(ξ)|² dξ = 2π ‖u‖²_{Ḣ^{1/2}}` for `u ∈ L²(E; ℂ)`. -/
theorem lintegral_mul_enorm_fourier_sq_eq (u : Lp ℂ 2 (volume : Measure E)) :
    ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) * homogeneousSobolevENorm (1 / 2) (u : 𝓢'(E, ℂ)) ^ 2 := by
  rw [homogeneousSobolevENorm_lp_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ ↦ ?_
  rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
    ENNReal.ofReal_mul Real.two_pi_pos.le, ofReal_norm]

/-- **Energy identity**: for `θ ∈ L²(E)`, the harmonic extension `Θ` satisfies
`∫_{z > 0} ‖∇Θ‖² = 2π ‖θ‖²_{Ḣ^{1/2}}` (both sides may be infinite). -/
theorem lintegral_enorm_fderiv_poissonExtension (hθ : MemLp θ 2 volume) :
    ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ (poissonExtension θ) p‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi) *
        homogeneousSobolevENorm (1 / 2) (hθ.ofReal.toLp (fun x ↦ (θ x : ℂ)) : 𝓢'(E, ℂ)) ^ 2 := by
  rw [← lintegral_mul_enorm_fourier_sq_eq]
  have hc : MemLp (fun x ↦ (θ x : ℂ)) 2 volume := hθ.ofReal
  have h := hc.coeFn_toLp
  exact lintegral_enorm_fderiv_poissonExtension_eq_lintegral_fourier
    (Φ := hc.toLp (fun x ↦ (θ x : ℂ))) h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The trace `x ↦ V(x, z)` of a continuous compactly supported `V` on `E ⊕ ℝ` is in every `Lᵖ`. -/
theorem memLp_slice {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {V : WithLp 2 (E × ℝ) → ℝ} (hV : Continuous V) (hVc : HasCompactSupport V) (z : ℝ)
    (q : ℝ≥0∞) : MemLp (fun x ↦ V (WithLp.toLp 2 (x, z))) q μ :=
  (hV.comp (by fun_prop : Continuous fun x : E ↦ (WithLp.toLp 2 (x, z) : WithLp 2 (E × ℝ))))
    |>.memLp_of_hasCompactSupport (hasCompactSupport_slice hVc z)

/-- **Trace inequality** (Dirichlet principle): for a compactly supported `C¹` function `V` on
`E ⊕ ℝ`, `2π ‖V(·, 0)‖²_{Ḣ^{1/2}} ≤ ∫_{z > 0} ‖∇V‖²`. With the energy identity, the harmonic
extension minimizes the Dirichlet energy among extensions of its trace. The hypothesis `hV0` always
holds (`memLp_slice`); it only names the `L²` element. -/
theorem homogeneousSobolevENorm_trace_sq_le {V : WithLp 2 (E × ℝ) → ℝ} (hV : ContDiff ℝ 1 V)
    (hVc : HasCompactSupport V) (hV0 : MemLp (fun x ↦ V (WithLp.toLp 2 (x, 0))) 2 volume) :
    ENNReal.ofReal (2 * Real.pi) * homogeneousSobolevENorm (1 / 2)
        (hV0.ofReal.toLp (fun x ↦ (V (WithLp.toLp 2 (x, 0)) : ℂ)) : 𝓢'(E, ℂ)) ^ 2 ≤
      ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ V p‖ₑ ^ 2 := by
  let f (x : E) : ℂ := V (WithLp.toLp 2 (x, 0))
  have hf : MemLp f 2 (volume : Measure E) := hV0.ofReal
  let u := hf.toLp f
  have hu : (u : E → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  change ENNReal.ofReal (2 * Real.pi) * homogeneousSobolevENorm (1 / 2)
    (u : 𝓢'(E, ℂ)) ^ 2 ≤ ∫⁻ p in upperHalfSpace E, ‖fderiv ℝ V p‖ₑ ^ 2
  have hui : Integrable (u : E → ℂ) := (integrable_slice hV.continuous hVc 0).congr hu.symm
  have hFou : ((𝓕 u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ partialFourier V ξ 0 :=
    (FourierL2.coeFn_fourier_ae_eq u hui).trans
      (Filter.EventuallyEq.of_eq (funext fun ξ ↦ Real.fourier_congr_ae hu ξ))
  rw [← lintegral_mul_enorm_fourier_sq_eq]
  calc _ = ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) * ‖partialFourier V ξ 0‖ₑ ^ 2 :=
        lintegral_congr_ae (hFou.mono fun ξ h ↦ by simp only [h])
    _ ≤ _ := lintegral_mul_enorm_partialFourier_zero_le hV hVc

/-! ### The Dirichlet-to-Neumann map -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `f ∈ L²` iff `∫⁻ ‖f‖² < ∞`, for `f` a.e. strongly measurable. -/
theorem memLp_two_iff_lintegral_enorm_sq_lt_top {α G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup G] {f : α → G} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← eLpNorm_two_sq hf, ENNReal.pow_lt_top_iff,
    or_iff_left two_ne_zero]

/-- The gradient of any function on `E ⊕ ℝ` is measurable (as
`OptimalTransport.measurable_gradient`, which is not imported here). -/
private theorem measurable_gradient' (f : WithLp 2 (E × ℝ) → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

/-- `∇Θ · ∇φ` is integrable on the half-space when `θ ∈ L² ∩ Ḣ^{1/2}` (through any complex `L²`
representative `Φ` of `θ`) and `φ ∈ C¹_c`. -/
theorem integrableOn_inner_gradient_poissonExtension
    (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ))
    (hΦ' : homogeneousSobolevENorm (1 / 2) (Φ : 𝓢'(E, ℂ)) < ⊤) {φ : WithLp 2 (E × ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun p ↦ ⟪gradient (poissonExtension θ) p, gradient φ p⟫)
      (upperHalfSpace E) := by
  have hA : MemLp (gradient (poissonExtension θ)) 2 (volume.restrict (upperHalfSpace E)) := by
    rw [memLp_two_iff_lintegral_enorm_sq_lt_top (measurable_gradient' _).aestronglyMeasurable]
    simp_rw [gradient, LinearIsometryEquiv.eNorm_map]
    rw [lintegral_enorm_fderiv_poissonExtension_eq_lintegral_fourier hΦ,
      lintegral_mul_enorm_fourier_sq_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hΦ')
  have hB : MemLp (gradient φ) 2 (volume.restrict (upperHalfSpace E)) :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)).memLp_of_hasCompactSupport
      ((hφc.fderiv (𝕜 := ℝ)).comp_left (map_zero _))).restrict _
  refine (hA.norm.integrable_mul hB.norm).mono'
    ((measurable_gradient' _).aestronglyMeasurable.inner
      (measurable_gradient' φ).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- The Fourier-side integrand of the Dirichlet form `∫ ⟪∇Θ, ∇φ⟫(x, z) dx` at height `z`:
`4π²‖ξ‖² ê conj φ̂ + (−2π‖ξ‖ ê) conj (∂_z φ)^`, with `ê = e^{−2πz‖ξ‖} 𝓕Φ` and `φ̂` the partial
Fourier transform of `φ` in `x` (`integral_slice_inner_gradient_poissonExtension`). -/
def dirichletFormIntegrand (Φ : Lp ℂ 2 (volume : Measure E)) (φ : WithLp 2 (E × ℝ) → ℝ) (z : ℝ)
    (ξ : E) : ℂ :=
  ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * dampedFourier Φ z ξ *
      starRingEnd ℂ (partialFourier φ ξ z) +
    (-(2 * Real.pi * ‖ξ‖ : ℝ) * dampedFourier Φ z ξ) *
      starRingEnd ℂ (partialFourier (vertDeriv φ) ξ z)

/-- **Parseval on slices**: `∫ ⟪∇Θ, ∇φ⟫(x, z) dx = ∫ dirichletFormIntegrand Φ φ z ξ dξ` for
`z > 0`, `φ ∈ C¹_c` and `Φ ∈ L²` agreeing a.e. with `θ`. -/
theorem integral_slice_inner_gradient_poissonExtension
    (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ)) {φ : WithLp 2 (E × ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {z : ℝ} (hz : 0 < z) :
    ((∫ x, ⟪gradient (poissonExtension θ) (WithLp.toLp 2 (x, z)),
        gradient φ (WithLp.toLp 2 (x, z))⟫ : ℝ) : ℂ) =
      ∫ ξ, dirichletFormIntegrand Φ φ z ξ := by
  set b := stdOrthonormalBasis ℝ (WithLp 2 (E × ℝ))
  set H := fun i ξ ↦ dirDerivSymbol ξ (b i) (dampedFourier Φ z ξ)
    (-(2 * Real.pi * ‖ξ‖ : ℝ) * dampedFourier Φ z ξ) with hHdef
  set f := fun i (x : E) ↦ (fderiv ℝ φ (WithLp.toLp 2 (x, z)) (b i) : ℂ) with hfdef
  have hH : ∀ i, Integrable (H i) := fun i ↦ integrable_dirDerivSymbol_dampedFourier _ hz _
  have hf : ∀ i, Integrable (f i) := fun i ↦
    (by have := hφ.continuous_fderiv one_ne_zero; fun_prop : Continuous (f i))
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_slice
        (hφc.fderiv_apply (𝕜 := ℝ) (b i)) z).comp_left Complex.ofReal_zero)
  have hpt : ∀ x, ((⟪gradient (poissonExtension θ) (WithLp.toLp 2 (x, z)),
      gradient φ (WithLp.toLp 2 (x, z))⟫ : ℝ) : ℂ) =
      ∑ i, 𝓕⁻ (H i) x * starRingEnd ℂ (f i x) := fun x ↦ by
    rw [inner_gradient_eq_sum b]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfdef, hHdef, Complex.conj_ofReal, fderiv_poissonExtension_apply hΦ hz x (b i)]
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · simp_rw [integral_fourierInv_mul_conj (hH _) (hf _)]
    rw [← integral_finsetSum _ fun i _ ↦ ?_]
    · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      simp only [hfdef, fourier_fderiv_apply_slice hφ hφc, hHdef]
      rw [sum_dirDerivSymbol_mul_conj b, dirichletFormIntegrand]
    · refine (hH i).mul_bdd (c := ∫ x, ‖f i x‖)
        (FourierL2.continuous_fourier_of_integrable (hf i)).star.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [RCLike.norm_conj]
      exact Real.norm_fourier_le_integral_norm _ _
  · have hfc : Integrable (fun x ↦ starRingEnd ℂ (f i x)) := by
      have h := Complex.conjCLE.toContinuousLinearMap.integrable_comp (hf i)
      simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using h
    exact hfc.bdd_mul (c := ∫ ξ, ‖H i ξ‖)
      (FourierL2.continuous_fourierInv_of_integrable (hH i)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ FourierL2.norm_fourierInv_le _ _)

/-- **Integrability on `(0, ∞) × E`** of the Fourier-side Dirichlet-form integrand, for
`Φ ∈ L² ∩ Ḣ^{1/2}` and `φ ∈ C¹_c` (Cauchy–Schwarz: the `ê`-factor is in `L²` because
`Φ ∈ Ḣ^{1/2}`, the `φ̂`-factor by Plancherel on slices and `∇φ ∈ L²`). -/
theorem integrable_dirichletFormIntegrand
    (hΦ' : homogeneousSobolevENorm (1 / 2) (Φ : 𝓢'(E, ℂ)) < ⊤) {φ : WithLp 2 (E × ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Integrable (Function.uncurry (dirichletFormIntegrand Φ φ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  set Φ' : E → ℂ := ((𝓕 Φ : Lp ℂ 2 (volume : Measure E)) : E → ℂ)
  set μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)
  have hD : AEStronglyMeasurable (fun q : ℝ × E ↦ dampedFourier Φ q.1 q.2) μ :=
    (by fun_prop : Continuous fun q : ℝ × E ↦
      (Real.exp (-(2 * Real.pi * q.1 * ‖q.2‖)) : ℂ)).aestronglyMeasurable.mul
      (Lp.memLp (𝓕 Φ)).aestronglyMeasurable.comp_snd
  have hP : Continuous fun q : ℝ × E ↦ partialFourier φ q.2 q.1 :=
    (continuous_partialFourier hφ.continuous hφc).comp (f := Prod.swap) continuous_swap
  have hPd : Continuous fun q : ℝ × E ↦ partialFourier (vertDeriv φ) q.2 q.1 :=
    (continuous_partialFourier (continuous_vertDeriv hφ) (hasCompactSupport_vertDeriv hφc)).comp
      (f := Prod.swap) continuous_swap
  have hPm := hP.measurable
  have hPdm := hPd.measurable
  -- `∫∫ 4π²‖ξ‖² |φ̂|² + |(∂_z φ)^|² = ∫_{z > 0} ‖∇φ‖² < ∞`
  have hQ : ∫⁻ q, ENNReal.ofReal (4 * Real.pi ^ 2 * ‖q.2‖ ^ 2) *
      ‖partialFourier φ q.2 q.1‖ₑ ^ 2 + ‖partialFourier (vertDeriv φ) q.2 q.1‖ₑ ^ 2 ∂μ < ⊤ := by
    rw [lintegral_prod _ (by fun_prop : Measurable fun q : ℝ × E ↦
      ENNReal.ofReal (4 * Real.pi ^ 2 * ‖q.2‖ ^ 2) * ‖partialFourier φ q.2 q.1‖ₑ ^ 2 +
        ‖partialFourier (vertDeriv φ) q.2 q.1‖ₑ ^ 2).aemeasurable]
    simp_rw [← lintegral_enorm_fderiv_slice hφ hφc]
    rw [← lintegral_upperHalfSpace ((measurable_fderiv ℝ φ).eNorm.pow_const 2).aemeasurable]
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    exact (memLp_two_iff_lintegral_enorm_sq_lt_top
      (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable).1
      ((hφ.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hφc.fderiv (𝕜 := ℝ)))
  -- the three `L²` factors
  have hA : MemLp (fun q : ℝ × E ↦ (-(2 * Real.pi * ‖q.2‖ : ℝ) : ℂ) * dampedFourier Φ q.1 q.2)
      2 μ := by
    refine (memLp_two_iff_lintegral_enorm_sq_lt_top ((by fun_prop : Continuous fun q : ℝ × E ↦
      (-(2 * Real.pi * ‖q.2‖ : ℝ) : ℂ)).aestronglyMeasurable.mul hD)).2 ?_
    calc _ ≤ ∫⁻ q, ENNReal.ofReal (8 * Real.pi ^ 2 * ‖q.2‖ ^ 2 *
          Real.exp (-(4 * Real.pi * q.1 * ‖q.2‖))) * ‖Φ' q.2‖ₑ ^ 2 ∂μ :=
          lintegral_mono fun q ↦ by rw [← enorm_dampedFourier_sq]; exact le_add_self
      _ = ∫⁻ ξ, ENNReal.ofReal (2 * Real.pi * ‖ξ‖) * ‖Φ' ξ‖ₑ ^ 2 := by
          refine (lintegral_prod_symm _ ((by fun_prop : Measurable fun q : ℝ × E ↦
            ENNReal.ofReal (8 * Real.pi ^ 2 * ‖q.2‖ ^ 2 *
              Real.exp (-(4 * Real.pi * q.1 * ‖q.2‖)))).aemeasurable.mul
            ((Lp.memLp (𝓕 Φ)).aestronglyMeasurable.aemeasurable.comp_snd.eNorm.pow_const 2))).trans
            (lintegral_congr fun ξ ↦ ?_)
          simp only [Pi.mul_apply]
          rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioi_mul_exp_eq]
      _ < ⊤ := by
          rw [lintegral_mul_enorm_fourier_sq_eq]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hΦ')
  have hB₁ : MemLp (fun q : ℝ × E ↦ 2 * Real.pi * ‖q.2‖ * ‖partialFourier φ q.2 q.1‖) 2 μ := by
    rw [memLp_two_iff_lintegral_enorm_sq_lt_top (by fun_prop : Continuous fun q : ℝ × E ↦
      2 * Real.pi * ‖q.2‖ * ‖partialFourier φ q.2 q.1‖).aestronglyMeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) hQ
    refine le_trans (le_of_eq ?_) le_self_add
    rw [← ofReal_norm, ← ofReal_norm (partialFourier φ q.2 q.1),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), Real.norm_of_nonneg (by positivity)]
    ring_nf
  have hB₂ : MemLp (fun q : ℝ × E ↦ ‖partialFourier (vertDeriv φ) q.2 q.1‖) 2 μ := by
    rw [memLp_two_iff_lintegral_enorm_sq_lt_top hPd.norm.aestronglyMeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) hQ
    rw [eNorm_norm]
    exact le_add_self
  refine (hA.norm.integrable_mul (hB₁.add hB₂)).mono' ?_ (ae_of_all _ fun q ↦ ?_)
  · have e : Function.uncurry (dirichletFormIntegrand Φ φ) = fun q ↦
        ((4 * Real.pi ^ 2 * ‖q.2‖ ^ 2 : ℝ) : ℂ) * dampedFourier Φ q.1 q.2 *
          starRingEnd ℂ (partialFourier φ q.2 q.1) +
        (-(2 * Real.pi * ‖q.2‖ : ℝ) * dampedFourier Φ q.1 q.2) *
          starRingEnd ℂ (partialFourier (vertDeriv φ) q.2 q.1) := rfl
    rw [e]
    exact (((by fun_prop : Continuous fun q : ℝ × E ↦
      ((4 * Real.pi ^ 2 * ‖q.2‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable.mul hD).mul
        (hP.star.aestronglyMeasurable)).add
      ((((by fun_prop : Continuous fun q : ℝ × E ↦
        (-(2 * Real.pi * ‖q.2‖ : ℝ) : ℂ)).aestronglyMeasurable.mul hD)).mul
          hPd.star.aestronglyMeasurable)
  · simp only [Function.uncurry, dirichletFormIntegrand, Pi.mul_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_neg,
      abs_two, abs_pow, abs_norm, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring

/-- **Integration in `z`**: `∫₀^∞ dirichletFormIntegrand Φ φ z ξ dz = 2π‖ξ‖ 𝓕Φ(ξ) conj φ̂(ξ, 0)`
for `φ ∈ C¹_c` (the fundamental theorem of calculus for `z ↦ e^{−2πz‖ξ‖} conj φ̂(ξ, z)`). -/
theorem integral_Ioi_dirichletFormIntegrand (Φ : Lp ℂ 2 (volume : Measure E))
    {φ : WithLp 2 (E × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (ξ : E) :
    ∫ z in Set.Ioi 0, dirichletFormIntegrand Φ φ z ξ =
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * (𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ *
        starRingEnd ℂ (partialFourier φ ξ 0) := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_partialFourier_eq_zero hφc
  obtain ⟨R₂, -, h₂⟩ := exists_partialFourier_eq_zero (hasCompactSupport_vertDeriv hφc)
  set c : ℂ := ((-(2 * Real.pi * ‖ξ‖) : ℝ) : ℂ)
  set e : ℝ → ℂ := fun z ↦ (Real.exp (-(2 * Real.pi * z * ‖ξ‖)) : ℂ)
  -- `g = e · conj φ̂(ξ, ·)` and its derivative `g'`; the integrand is `𝓕Φ(ξ) c g'`
  set g : ℝ → ℂ := fun z ↦ e z * starRingEnd ℂ (partialFourier φ ξ z)
  set g' : ℝ → ℂ := fun z ↦ c * e z * starRingEnd ℂ (partialFourier φ ξ z) +
    e z * starRingEnd ℂ (partialFourier (vertDeriv φ) ξ z)
  have hg : ∀ z, HasDerivAt g (g' z) z := fun z ↦ by
    have he : HasDerivAt e (c * e z) z := by
      have h := ((hasDerivAt_id z).const_mul (-(2 * Real.pi * ‖ξ‖))).exp.ofReal_comp
      convert h using 1
      · funext t; simp only [e, id]; ring_nf
      · simp only [c, e, id]; push_cast; ring_nf
    have h := he.mul (hasDerivAt_partialFourier hφ hφc ξ z).star
    simp only [← starRingEnd_apply] at h
    exact h.congr_deriv (by simp only [g'])
  have hcont : Continuous g' := by
    have h1 := continuous_partialFourier_right hφ.continuous hφc ξ
    have h2 := continuous_partialFourier_right (continuous_vertDeriv hφ)
      (hasCompactSupport_vertDeriv hφc) ξ
    simp only [g', e]
    fun_prop
  have hg'0 : ∀ z, max R₁ R₂ ≤ |z| → g' z = 0 := fun z hz ↦ by
    simp only [g', h₁ ξ z ((le_max_left _ _).trans hz), h₂ ξ z ((le_max_right _ _).trans hz),
      map_zero, mul_zero, add_zero]
  have hint : IntegrableOn g' (Set.Ioi 0) := by
    refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := -max R₁ R₂) (b := max R₁ R₂)) fun z hz ↦ hg'0 z ?_)).integrableOn
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hz | hz
    · rw [abs_of_neg (by linarith [le_max_left R₁ R₂])]; linarith
    · rw [abs_of_pos (by linarith [le_max_left R₁ R₂])]; exact hz.le
  have hlim : Filter.Tendsto g Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop R₁).mono fun z hz ↦ by
      have hz' : R₁ ≤ |z| := by rwa [abs_of_pos (hR₁.trans_le hz)]
      simp only [g, h₁ ξ z hz', map_zero, mul_zero])
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ ↦ hg z) hint hlim
  have hpt : ∀ z, dirichletFormIntegrand Φ φ z ξ =
      (𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ * c * g' z := fun z ↦ by
    simp only [dirichletFormIntegrand, dampedFourier, g', c, e]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, hFTC]
  simp only [g, e, c, mul_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  push_cast
  ring

/-- **Dirichlet-to-Neumann**: for `θ ∈ L² ∩ Ḣ^{1/2}` (through any complex `L²` representative `Φ`
of `θ`) and `φ ∈ C¹_c(E ⊕ ℝ)`,
`∫_{z > 0} ⟪∇Θ, ∇φ⟫ = Re ∫ 2π‖ξ‖ 𝓕Φ(ξ) conj 𝓕[φ(·, 0)](ξ) dξ`, i.e. `−∂_z Θ(·, 0) = (−Δ)^{1/2} θ`
weakly. -/
theorem integral_inner_gradient_poissonExtension
    (hΦ : (Φ : E → ℂ) =ᵐ[volume] fun x ↦ (θ x : ℂ))
    (hΦ' : homogeneousSobolevENorm (1 / 2) (Φ : 𝓢'(E, ℂ)) < ⊤) {φ : WithLp 2 (E × ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ p in upperHalfSpace E, ⟪gradient (poissonExtension θ) p, gradient φ p⟫ =
      (∫ ξ, ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * (𝓕 Φ : Lp ℂ 2 (volume : Measure E)) ξ *
        starRingEnd ℂ (𝓕 (fun x ↦ (φ (WithLp.toLp 2 (x, 0)) : ℂ)) ξ)).re := by
  have hint := integrableOn_inner_gradient_poissonExtension hΦ hΦ' hφ hφc
  rw [upperHalfSpace] at hint ⊢
  rw [← Complex.ofReal_re (∫ p in _, _), integral_upperHalfSpace hint, ← integral_complex_ofReal,
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
      integral_slice_inner_gradient_poissonExtension hΦ hφ hφc hz,
    integral_integral_swap (integrable_dirichletFormIntegrand hΦ' hφ hφc)]
  exact congrArg Complex.re (integral_congr_ae (ae_of_all _ fun ξ ↦
    integral_Ioi_dirichletFormIntegrand _ hφ hφc ξ))

end PDEResLib
