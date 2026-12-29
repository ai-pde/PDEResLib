import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzTranslationModulation

/-!
# The homogeneous Besov norm `‖f‖_{Ḃ^{−σ}_{∞,∞}}` of negative index, via a fixed Schwartz kernel

For a Schwartz kernel `θ ∈ 𝓢(V, ℂ)` (in applications `θ̂ ∈ C_c^∞`, `θ̂ = 1` near `0`) and `σ > 0`,
the PDE sources define

  `‖f‖_{Ḃ^{−σ}_{∞,∞}} = sup_{A > 0} A^{d − σ} ‖θ(A·) ∗ f‖_{L^∞(ℝᵈ)}`

(`FourierSchwartz.besovNorm σ θ f`, valued in `ℝ≥0∞`), where `d = dim V` and `∗` is the
convolution of functions (Mathlib's `⋆[ContinuousLinearMap.mul ℂ ℂ]`).

We provide the dilation `θ(A·)` as a Schwartz function (`dilate`), its Fourier transform
`𝓕(θ(A·))(ξ) = A^{−d} 𝓕θ(ξ/A)` (`fourier_dilate_apply`), the scaling of its `L¹` norm
(`integral_norm_dilate`), the two elementary convolution bounds
`‖f ∗ g‖_∞ ≤ ‖f‖_{L¹} ‖g‖_∞` (`norm_convolution_le_integral_mul`) and
`‖f ∗ g‖_∞ ≤ ‖f‖_∞ ‖g‖_{L¹}` (`norm_convolution_le_mul_integral`), the vanishing of the convolution
of two Schwartz functions with disjoint Fourier supports (`convolution_eq_zero_of_fourier_disjoint`,
from Mathlib's convolution theorem `SchwartzMap.fourier_convolution`), and the estimate
`besovNorm_le_of_forall` for bounding the supremum.
-/

open MeasureTheory SchwartzMap Real
open scoped FourierTransform Convolution ENNReal

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Dilations -/

/-- The dilation `θ(A·)` of a Schwartz function, `A ≠ 0`. -/
def dilate (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (scaleEquiv A hA) θ

omit [MeasurableSpace V] [BorelSpace V] in
/-- If `A ≠ 0`, then `dilate A hA θ x` equals `θ (A • x)`. -/
@[simp] theorem dilate_apply (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) (x : V) :
    dilate A hA θ x = θ (A • x) := by
  simp [dilate]

omit [MeasurableSpace V] [BorelSpace V] in
/-- The dilated Schwartz function is `x ↦ θ (A x)`. -/
theorem coe_dilate (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) :
    ((dilate A hA θ : 𝓢(V, ℂ)) : V → ℂ) = fun x ↦ θ (A • x) :=
  funext (dilate_apply A hA θ)

/-- `𝓕(θ(A·))(ξ) = |A|^{−d} 𝓕θ(ξ/A)`. -/
theorem fourier_dilate_apply (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (dilate A hA θ) ξ = |(A ^ Module.finrank ℝ V)⁻¹| • 𝓕 θ (A⁻¹ • ξ) := by
  rw [fourier_coe, coe_dilate]
  exact fourier_comp_smul_apply (θ : V → ℂ) hA ξ

/-- `∫ |θ(Ax)| dx = |A|^{−d} ∫ |θ|`. -/
theorem integral_norm_dilate (A : ℝ) (hA : A ≠ 0) (θ : 𝓢(V, ℂ)) :
    ∫ x, ‖dilate A hA θ x‖ = |(A ^ Module.finrank ℝ V)⁻¹| * ∫ x, ‖θ x‖ := by
  simp_rw [dilate_apply]
  rw [Measure.integral_comp_smul volume (fun x ↦ ‖θ x‖) A, smul_eq_mul]

/-! ### Elementary convolution bounds -/

/-- `‖(f ∗ g)(x)‖ ≤ ‖f‖_{L¹} · sup |g|`. -/
theorem norm_convolution_le_integral_mul {f g : V → ℂ} (hf : Integrable f) {M : ℝ}
    (hg : ∀ y, ‖g y‖ ≤ M) (x : V) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ≤ (∫ t, ‖f t‖) * M := by
  rw [convolution_def, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const M) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [ContinuousLinearMap.mul_apply', norm_mul]
  exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)

/-- `‖(f ∗ g)(x)‖ ≤ sup |f| · ‖g‖_{L¹}`. -/
theorem norm_convolution_le_mul_integral {f g : V → ℂ} {M : ℝ} (hf : ∀ y, ‖f y‖ ≤ M)
    (hg : Integrable g) (x : V) :
    ‖(f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) x‖ ≤ M * ∫ t, ‖g t‖ := by
  rw [convolution_def, ← integral_sub_left_eq_self (fun t ↦ ‖g t‖) volume x,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.norm.comp_sub_left x).const_mul M)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [ContinuousLinearMap.mul_apply', norm_mul]
  exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)

/-! ### Disjoint Fourier supports -/

/-- If the Fourier transforms of two Schwartz functions have disjoint supports, their convolution
vanishes identically (convolution theorem + Fourier inversion). -/
theorem convolution_eq_zero_of_fourier_disjoint (f g : 𝓢(V, ℂ))
    (h : ∀ ξ, 𝓕 f ξ = 0 ∨ 𝓕 g ξ = 0) (x : V) :
    ((f : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : V → ℂ)) x = 0 := by
  have hF : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) = 0 := by
    rw [SchwartzMap.fourier_convolution]
    ext ξ
    rw [pairing_apply_apply, ContinuousLinearMap.mul_apply', zero_apply]
    rcases h ξ with h0 | h0 <;> rw [h0] <;> simp
  have hinv : (𝓕⁻ (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) : 𝓢(V, ℂ)) :
      𝓢(V, ℂ)) = SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g :=
    FourierTransform.fourierInv_fourier_eq _
  have hc : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g = 0 := by
    rw [← hinv, hF, FourierTransform.fourierInv_zero]
  rw [← SchwartzMap.convolution_apply, hc, zero_apply]

/-! ### The Besov norm -/

/-- The homogeneous Besov norm of negative index `−σ` with respect to the kernel `θ`:
`‖f‖_{Ḃ^{−σ}_{∞,∞}} = sup_{A>0} A^{d−σ} ‖θ(A·) ∗ f‖_{L^∞}`. -/
def besovNorm (σ : ℝ) (θ : 𝓢(V, ℂ)) (f : V → ℂ) : ℝ≥0∞ :=
  ⨆ (A : ℝ) (hA : 0 < A), ENNReal.ofReal (A ^ ((Module.finrank ℝ V : ℝ) - σ)) *
    eLpNorm (((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) ∞ volume

/-- A uniform bound for the scaled convolutions bounds the Besov norm of negative index. -/
theorem besovNorm_le_of_forall {σ : ℝ} {θ : 𝓢(V, ℂ)} {f : V → ℂ} {M : ℝ≥0∞}
    (h : ∀ A : ℝ, ∀ hA : 0 < A, ENNReal.ofReal (A ^ ((Module.finrank ℝ V : ℝ) - σ)) *
      eLpNorm (((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) ∞ volume
        ≤ M) :
    besovNorm σ θ f ≤ M :=
  iSup₂_le h

/-- If `‖(θ(A·) ∗ f)(x)‖ ≤ K` for all `x`, the `A`-term of the Besov norm is at most
`A^{d−σ} K`. -/
theorem term_le_of_bound (σ : ℝ) (θ : 𝓢(V, ℂ)) {f : V → ℂ}
    (hf : AEStronglyMeasurable f volume) {A : ℝ} (hA : 0 < A) {K : ℝ}
    (hK : ∀ x, ‖(((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x‖ ≤ K) :
    ENNReal.ofReal (A ^ ((Module.finrank ℝ V : ℝ) - σ)) *
      eLpNorm (((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) ∞ volume
        ≤ ENNReal.ofReal (A ^ ((Module.finrank ℝ V : ℝ) - σ) * K) := by
  rw [ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top
    ((dilate A hA.ne' θ : 𝓢(V, ℂ)).continuous.aestronglyMeasurable.convolution _ hf)]
  exact mul_le_mul' le_rfl (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hK))

/-- If `θ(A·) ∗ f` vanishes identically, the `A`-term of the Besov norm is `0`. -/
theorem term_eq_zero_of_eq_zero (σ : ℝ) (θ : 𝓢(V, ℂ)) (f : V → ℂ) {A : ℝ} (hA : 0 < A)
    (h0 : ∀ x, (((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x = 0) :
    ENNReal.ofReal (A ^ ((Module.finrank ℝ V : ℝ) - σ)) *
      eLpNorm (((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) ∞ volume
        = 0 := by
  have : (((dilate A hA.ne' θ : 𝓢(V, ℂ)) : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) = 0 :=
    funext h0
  rw [this, eLpNorm_zero, mul_zero]

end FourierSchwartz

end
