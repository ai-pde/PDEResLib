import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

/-!
# Translation and modulation of Schwartz functions

For `a, b ∈ V` (a finite-dimensional real inner product space) and `φ ∈ 𝓢(V, E)` we define

* the **translate** `τ_a φ = φ(· − a)` (`FourierSchwartz.translate`), a continuous linear map on
  `𝓢(V, E)` (`translateCLM`), and
* the **modulation** `e^{2πi⟪x,b⟫} φ(x)` (`FourierSchwartz.modulate`), defined as
  `𝓕⁻ (τ_b (𝓕 φ))`, so that the Fourier modulation formula holds by construction and no
  temperate-growth argument for the character is needed.

## Main results (Mathlib's convention `𝓕φ(ξ) = ∫ e^{−2πi⟪x,ξ⟫} φ(x) dx`)

* `fourier_translate_apply`: `𝓕(τ_a φ)(ξ) = e^{−2πi⟪a,ξ⟫} 𝓕φ(ξ)` and
  `norm_fourier_translate_apply`: `|𝓕(τ_a φ)(ξ)| = |𝓕φ(ξ)|`;
* `fourier_modulate_apply`: `𝓕(e^{2πi⟪·,b⟫} φ)(ξ) = 𝓕φ(ξ − b)`;
* `modulate_apply`: `(modulate b φ)(x) = e^{2πi⟪x,b⟫} φ(x)`, `norm_modulate_apply`:
  `|(modulate b φ)(x)| = |φ(x)|`;
* `fourier_translate_mul_conj`: the "cross term" identity
  `𝓕(τ_a φ)(ξ) · conj(𝓕(τ_b φ)(ξ)) = e^{−2πi⟪a − b, ξ⟫} |𝓕φ(ξ)|²` used for `Hˢ` inner products of
  translates.
-/

open MeasureTheory SchwartzMap Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Translation -/

section Translation

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A translation does not decrease distances. -/
theorem antilipschitzWith_sub_right (a : V) : AntilipschitzWith 1 (fun x : V ↦ x - a) :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    rw [dist_sub_right]
    simp

/-- Translation `τ_a φ = φ(· − a)` as a continuous linear map on Schwartz space. -/
def translateCLM (a : V) : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  compCLMOfAntilipschitz ℂ (g := fun x : V ↦ x - a) (by fun_prop) (antilipschitzWith_sub_right a)

/-- The translate `τ_a φ = φ(· − a)` of a Schwartz function. -/
abbrev translate (a : V) (φ : 𝓢(V, E)) : 𝓢(V, E) := translateCLM a φ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `translate a φ x` equals `φ (x - a)`. -/
@[simp] theorem translate_apply (a : V) (φ : 𝓢(V, E)) (x : V) : translate a φ x = φ (x - a) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The translated Schwartz function is `x ↦ φ (x - a)`. -/
theorem coe_translate (a : V) (φ : 𝓢(V, E)) :
    ((translate a φ : 𝓢(V, E)) : V → E) = fun x ↦ φ (x + -a) := by
  funext x
  simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|τ_a φ (x)| = |φ(x − a)|`; in particular translation preserves every `L^p` norm. -/
theorem norm_translate_apply (a : V) (φ : 𝓢(V, E)) (x : V) : ‖translate a φ x‖ = ‖φ (x - a)‖ := rfl

/-- **Fourier translation formula**: `𝓕(τ_a φ)(ξ) = e^{−2πi⟪a,ξ⟫} 𝓕φ(ξ)`. -/
theorem fourier_translate_apply (a : V) (φ : 𝓢(V, E)) (ξ : V) :
    𝓕 (translate a φ) ξ = 𝐞 (-⟪a, ξ⟫) • 𝓕 φ ξ := by
  rw [fourier_coe, fourier_coe, coe_translate, fourier_comp_add_apply (φ : V → E) (-a) ξ,
    inner_neg_left]

/-- `|𝓕(τ_a φ)(ξ)| = |𝓕φ(ξ)|`. -/
theorem norm_fourier_translate_apply (a : V) (φ : 𝓢(V, E)) (ξ : V) :
    ‖𝓕 (translate a φ) ξ‖ = ‖𝓕 φ ξ‖ := by
  rw [fourier_translate_apply, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]

/-- The inverse transform of a translate: `𝓕⁻(τ_b ψ)(x) = e^{2πi⟪x,b⟫} 𝓕⁻ψ(x)`. -/
theorem fourierInv_translate_apply (b : V) (ψ : 𝓢(V, E)) (x : V) :
    𝓕⁻ (translate b ψ) x = 𝐞 ⟪x, b⟫ • 𝓕⁻ ψ x := by
  rw [fourierInv_coe, fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, coe_translate, fourier_comp_add_apply (ψ : V → E) (-b) (-x),
    inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]

/-- Cross term of two translates on the Fourier side:
`𝓕(τ_a φ)(ξ) · conj(𝓕(τ_b φ)(ξ)) = e^{−2πi⟪a − b, ξ⟫} |𝓕φ(ξ)|²`. -/
theorem fourier_translate_mul_conj (a b : V) (φ : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (translate a φ) ξ * conj (𝓕 (translate b φ) ξ) =
      (𝐞 (-⟪a - b, ξ⟫) : ℂ) * (‖𝓕 φ ξ‖ ^ 2 : ℝ) := by
  rw [fourier_translate_apply, fourier_translate_apply, Circle.smul_def, Circle.smul_def,
    smul_eq_mul, smul_eq_mul, map_mul]
  have hz : 𝓕 φ ξ * conj (𝓕 φ ξ) = ((‖𝓕 φ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h : (𝐞 (-⟪a - b, ξ⟫) : ℂ) = (𝐞 (-⟪a, ξ⟫) : ℂ) * conj (𝐞 (-⟪b, ξ⟫) : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
      ← AddChar.map_add_eq_mul, inner_sub_left]
    congr 2
    ring
  rw [h, ← hz]
  ring

end Translation

/-! ### Modulation -/

section Modulation

variable [CompleteSpace E]

/-- The modulation `e^{2πi⟪x,b⟫} φ(x)`, defined as `𝓕⁻ (τ_b (𝓕 φ))`. -/
def modulate (b : V) (φ : 𝓢(V, E)) : 𝓢(V, E) := 𝓕⁻ (translate b (𝓕 φ))

/-- **Fourier modulation formula**: `𝓕(e^{2πi⟪·,b⟫} φ) = τ_b (𝓕 φ)`. -/
theorem fourier_modulate (b : V) (φ : 𝓢(V, E)) : 𝓕 (modulate b φ) = translate b (𝓕 φ) :=
  FourierTransform.fourier_fourierInv_eq _

/-- **Fourier modulation formula**: `𝓕(e^{2πi⟪·,b⟫} φ)(ξ) = 𝓕φ(ξ − b)`. -/
theorem fourier_modulate_apply (b : V) (φ : 𝓢(V, E)) (ξ : V) :
    𝓕 (modulate b φ) ξ = 𝓕 φ (ξ - b) := by
  rw [fourier_modulate]
  rfl

/-- `(modulate b φ)(x) = e^{2πi⟪x,b⟫} φ(x)`. -/
theorem modulate_apply (b : V) (φ : 𝓢(V, E)) (x : V) : modulate b φ x = 𝐞 ⟪x, b⟫ • φ x := by
  rw [modulate, fourierInv_translate_apply, FourierTransform.fourierInv_fourier_eq]

/-- `|(modulate b φ)(x)| = |φ(x)|`. -/
theorem norm_modulate_apply (b : V) (φ : 𝓢(V, E)) (x : V) : ‖modulate b φ x‖ = ‖φ x‖ := by
  rw [modulate_apply, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]

/-- For complex-valued `φ`: `(modulate b φ)(x) = exp(2πi⟪x,b⟫) φ(x)`. -/
theorem modulate_apply_complex (b : V) (φ : 𝓢(V, ℂ)) (x : V) :
    modulate b φ x = Complex.exp (((2 * π * ⟪x, b⟫ : ℝ) : ℂ) * Complex.I) * φ x := by
  rw [modulate_apply, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]

end Modulation

end FourierSchwartz

end
