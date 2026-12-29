import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.Schwartz

/-!
# The right quantization

In the operator `Op(a) f(x) = ∬ e^{2πi (x−y)·ξ} a(x, ξ) f(y) dy dξ` the symbol depends on the
variable `x` of the result. This file defines the operators

`Op_R(c) f(x) = ∬ e^{2πi (x−y)·ξ} c(y, ξ) f(y) dy dξ`,

where the symbol depends on the variable `y` of the argument. The adjoint and the transpose of
`Op(a)` have this form.

## Main definitions

* `dualQuantize c f`: the function `∫ e^{−2πi y·ξ} c(y, ξ) f(y) dy`.
* `pseudodiffOpRight c`: the operator `Op_R(c)` as a continuous linear map `𝓢(E, F) → 𝓢(E, G)`. It
  is `0` if `c` is not a symbol of type `(1, 0)`.

## Main results

* `pseudodiffOpRight_apply`: the integral formula.
* `fourier_pseudodiffOpRight`: the Fourier transform of `Op_R(c) f` is `dualQuantize c f`.
-/

open MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {ι E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {m : ℝ} {c : E × E → F →L[ℂ] G}

/-- The functions `c(−y, ξ) fᵢ(−y)` of `(ξ, y)` decay rapidly in `y`. -/
theorem IsSymbol.hasRapidDecaySnd_swap (hc : IsSymbol 1 0 m c) {f : ι → E → F}
    (hf : IsSchwartzFamily f) :
    HasRapidDecaySnd |m| fun i z ↦ c (-z.2, z.1) (f i (-z.2)) := by
  intro N
  let L : E × E →L[ℝ] E × E :=
    (-ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  have h1 : HasSymbolBounds (fun z : E × E ↦ bracket z.1 ^ |m|) (fun _ ↦ normSeminorm ℝ (E × E))
      fun (_ : ι) z ↦ c (-z.2, z.1) := by
    refine ((isSymbol_iff_family.1 hc).reindex fun _ : ι ↦ ()).comp_clm
      (fun z ↦ bracket_rpow_nonneg _ _) (fun _ ↦ L) (A := 1) (B := 2)
      (fun _ z ↦ by rw [one_mul]; exact bracket_rpow_mono (le_abs_self m)) zero_le_two
      fun _ z v ↦ ?_
    rw [symbolSeminorm_one_zero]
    have h2 : (bracket (L z).2)⁻¹ * ‖(L v).2‖ ≤ ‖v.1‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_bracket _))
    have h3 : ‖(L v).1‖ = ‖v.2‖ := norm_neg v.2
    simp only [coe_normSeminorm]
    linarith [norm_fst_le v, norm_snd_le v]
  have h2 : HasSymbolBounds (fun z : E × E ↦ bracket z.2 ^ (-(N : ℝ)))
      (fun _ ↦ normSeminorm ℝ (E × E)) fun i z ↦ f i (-z.2) := by
    refine (hf.hasSymbolBounds (-(N : ℝ))).comp_clm (fun x ↦ bracket_rpow_nonneg _ _)
      (fun _ ↦ -ContinuousLinearMap.snd ℝ E E) (A := 1) (fun _ z ↦ ?_) zero_le_one fun _ z v ↦ ?_
    · change bracket (-z.2) ^ (-(N : ℝ)) ≤ 1 * bracket z.2 ^ (-(N : ℝ))
      rw [one_mul, bracket_rpow_eq, norm_neg, bracket_rpow_eq]
    · simpa using norm_snd_le v
  exact h1.bilinear (ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ) h2
    (fun z ↦ bracket_rpow_nonneg _ _) fun z ↦ bracket_rpow_nonneg _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The function `∫ e^{−2πi y·ξ} c(y, ξ) f(y) dy` of `ξ`. -/
def dualQuantize (c : E × E → F →L[ℂ] G) (f : E → F) (ξ : E) : G :=
  ∫ y, (𝐞 (-⟪y, ξ⟫) : ℂ) • c (y, ξ) (f y)

omit [FiniteDimensional ℝ E] in
/-- `dualQuantize` as an integral with the phase `e^{2πi ξ·y}`. -/
theorem dualQuantize_eq [FiniteDimensional ℝ E] (c : E × E → F →L[ℂ] G) (f : E → F) :
    dualQuantize c f = phaseIntegral fun z ↦ c (-z.2, z.1) (f (-z.2)) := by
  ext ξ
  rw [dualQuantize, phaseIntegral, ← integral_neg_eq_self]
  simp only [inner_neg_left, neg_neg, real_inner_comm]

/-- The integrand of `dualQuantize` is integrable. -/
theorem IsSymbol.integrable_dualQuantize (hc : IsSymbol 1 0 m c) (f : 𝓢(E, F)) (ξ : E) :
    Integrable fun y ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) • c (y, ξ) (f y) := by
  have h := ((hc.hasRapidDecaySnd_swap f.isSchwartzFamily).integrable_phase_smul () ξ).comp_neg
  simpa only [inner_neg_right, neg_neg, real_inner_comm] using h

variable [CompleteSpace G]

/-- `dualQuantize c` maps bounded families of Schwartz functions to bounded families. -/
theorem IsSymbol.isSchwartzFamily_dualQuantize (hc : IsSymbol 1 0 m c) {f : ι → E → F}
    (hf : IsSchwartzFamily f) : IsSchwartzFamily fun i ↦ dualQuantize c (f i) := by
  have h := hc.hasRapidDecaySnd_swap hf
  simp only [dualQuantize_eq]
  exact ⟨h.contDiff_phaseIntegral, h.exists_pow_mul_iteratedFDeriv_phaseIntegral_le⟩

open scoped Classical in
/-- The operator `f ↦ dualQuantize c f` as a continuous linear map between Schwartz spaces. It is
`0` if `c` is not a symbol of type `(1, 0)`. -/
def dualQuantizeCLM (c : E × E → F →L[ℂ] G) : 𝓢(E, F) →L[ℂ] 𝓢(E, G) :=
  if h : ∃ m : ℝ, IsSymbol 1 0 m c then
    schwartzCLMOfFamily (fun f ↦ dualQuantize c f)
      (fun f g ξ ↦ by
        obtain ⟨m, hc⟩ := h
        simp only [dualQuantize, add_apply, map_add, smul_add]
        exact integral_add (hc.integrable_dualQuantize f ξ) (hc.integrable_dualQuantize g ξ))
      (fun k f ξ ↦ by
        simp only [dualQuantize, smul_apply, map_smul, smul_comm _ k]
        exact integral_smul k _)
      (fun _ hs ↦ h.choose_spec.isSchwartzFamily_dualQuantize hs)
  else 0

/-- The formula for `dualQuantizeCLM`. -/
theorem dualQuantizeCLM_apply (hc : IsSymbol 1 0 m c) (f : 𝓢(E, F)) (ξ : E) :
    dualQuantizeCLM c f ξ = ∫ y, (𝐞 (-⟪y, ξ⟫) : ℂ) • c (y, ξ) (f y) := by
  rw [dualQuantizeCLM, dite_eq_left_of_eq_true (eq_true ⟨m, hc⟩)]
  rfl

/-- **The right quantization** `Op_R(c) f(x) = ∬ e^{2πi (x−y)·ξ} c(y, ξ) f(y) dy dξ`, as a
continuous linear map between Schwartz spaces. It is `0` if `c` is not a symbol of type `(1, 0)`. -/
def pseudodiffOpRight (c : E × E → F →L[ℂ] G) : 𝓢(E, F) →L[ℂ] 𝓢(E, G) :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(E, G)).comp (dualQuantizeCLM c)

/-- `Op_R(c) f` is an inverse Fourier transform. -/
theorem pseudodiffOpRight_eq_fourierInv (c : E × E → F →L[ℂ] G) (f : 𝓢(E, F)) :
    pseudodiffOpRight c f = (𝓕⁻ (dualQuantizeCLM c f) : 𝓢(E, G)) := rfl

/-- The Fourier transform of `Op_R(c) f`. -/
theorem fourier_pseudodiffOpRight (c : E × E → F →L[ℂ] G) (f : 𝓢(E, F)) :
    (𝓕 (pseudodiffOpRight c f) : 𝓢(E, G)) = dualQuantizeCLM c f := by
  rw [pseudodiffOpRight_eq_fourierInv]
  exact FourierTransform.fourier_fourierInv_eq (dualQuantizeCLM c f)

/-- The integral formula for `Op_R(c) f`. -/
theorem pseudodiffOpRight_apply (hc : IsSymbol 1 0 m c) (f : 𝓢(E, F)) (x : E) :
    pseudodiffOpRight c f x
      = ∫ ξ, (𝐞 ⟪x, ξ⟫ : ℂ) • ∫ y, (𝐞 (-⟪y, ξ⟫) : ℂ) • c (y, ξ) (f y) := by
  rw [pseudodiffOpRight_eq_fourierInv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp only [dualQuantizeCLM_apply hc]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [real_inner_comm ξ x]
  rfl

end PDEResLib
