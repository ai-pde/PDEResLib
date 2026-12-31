import Mathlib.Analysis.Fourier.LpSpace

/-!
# The `L²` Fourier transform of an `L¹ ∩ L²` function is the Fourier integral

Mathlib's Fourier transform on `L²(V)` (`MeasureTheory.Lp.fourierTransformₗᵢ`, obtained by
extending Plancherel from the Schwartz space) is defined abstractly. This module shows that for
`F ∈ L²(V)` which is also integrable, the `L²` (inverse) Fourier transform is represented almost
everywhere by the classical Fourier integral `𝓕⁻ F (x) = ∫ e^{2πi⟪ξ,x⟫} F(ξ) dξ`
(`FourierL2.coeFn_fourierInv_ae_eq`, `FourierL2.coeFn_fourier_ae_eq`).

The proof pairs both sides with Schwartz test functions: the `L²` transform agrees with the
distributional transform (`MeasureTheory.Lp.fourierInv_toTemperedDistribution_eq`), the
distributional transform of an integrable function is computed by Fubini
(`VectorFourier.integral_fourierIntegral_smul_eq_flip`), and two locally integrable functions
with the same integrals against all `C_c^∞` functions agree a.e.
(`ae_eq_of_integral_contDiff_smul_eq`).

This is the bridge needed to turn Fourier-side (Sobolev) information about an `L²` function into
pointwise information (continuous / smooth representatives).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The real inner product, as a bilinear map, is symmetric. -/
lemma innerₗ_flip : (innerₗ V).flip = innerₗ V := by
  ext v w
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The negative of the real inner product is symmetric. -/
lemma neg_innerₗ_flip : (-(innerₗ V)).flip = -(innerₗ V) := by
  ext v w
  simp [real_inner_comm]

/-- `𝓕⁻ f w` is the vector Fourier integral with the bilinear form `-⟪·,·⟫`. -/
lemma fourierInv_eq_vectorFourier (f : V → ℂ) (w : V) :
    𝓕⁻ f w = VectorFourier.fourierIntegral 𝐞 volume (-(innerₗ V)) f w := rfl

/-- `𝓕 f w` is the vector Fourier integral with the bilinear form `⟪·,·⟫`. -/
lemma fourier_eq_vectorFourier (f : V → ℂ) (w : V) :
    𝓕 f w = VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) f w := rfl

/-- Fubini for the inverse Fourier integral: `∫ (𝓕⁻φ) F = ∫ φ (𝓕⁻F)` for integrable `φ, F`. -/
theorem integral_fourierInv_mul_eq {φ F : V → ℂ} (hφ : Integrable φ) (hF : Integrable F) :
    ∫ x, 𝓕⁻ φ x * F x = ∫ ξ, φ ξ * 𝓕⁻ F ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume)
    (ν := volume) (L := -(innerₗ V)) Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop)
    hφ hF
  rw [neg_innerₗ_flip] at h
  simpa only [smul_eq_mul, fourierInv_eq_vectorFourier] using h

/-- Fubini for the Fourier integral: `∫ (𝓕φ) F = ∫ φ (𝓕F)` for integrable `φ, F`. -/
theorem integral_fourier_mul_eq {φ F : V → ℂ} (hφ : Integrable φ) (hF : Integrable F) :
    ∫ x, 𝓕 φ x * F x = ∫ ξ, φ ξ * 𝓕 F ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume)
    (ν := volume) (L := innerₗ V) Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) hφ hF
  rw [innerₗ_flip] at h
  simpa only [smul_eq_mul, fourier_eq_vectorFourier] using h

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {F : V → E} (hF : Integrable F) : Continuous (𝓕 F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) hF

/-- The inverse Fourier integral of an integrable function is continuous. -/
theorem continuous_fourierInv_of_integrable {F : V → E} (hF : Integrable F) :
    Continuous (𝓕⁻ F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) hF

/-- `‖𝓕 F x‖ ≤ ∫ ‖F‖`. -/
theorem norm_fourier_le (F : V → E) (x : V) : ‖𝓕 F x‖ ≤ ∫ ξ, ‖F ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- `‖𝓕⁻ F x‖ ≤ ∫ ‖F‖`. -/
theorem norm_fourierInv_le (F : V → E) (x : V) : ‖𝓕⁻ F x‖ ≤ ∫ ξ, ‖F ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

end Bounds

/-- Two locally integrable functions with the same integrals against all complex Schwartz
functions agree a.e. -/
theorem ae_eq_of_integral_schwartz_mul_eq {f g : V → ℂ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (h : ∀ φ : 𝓢(V, ℂ), ∫ x, φ x * f x = ∫ x, φ x * g x) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg fun ψ hψ hψs ↦ ?_
  have hψC : HasCompactSupport (fun x ↦ (ψ x : ℂ)) :=
    hψs.comp_left (map_zero Complex.ofRealCLM)
  have hψD : ContDiff ℝ ∞ (fun x ↦ (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have := h (hψC.toSchwartzMap hψD)
  simp only [Complex.real_smul]
  exact this

/-- **The `L²` inverse Fourier transform of an integrable `L²` function is the Fourier
integral**, almost everywhere. -/
theorem coeFn_fourierInv_ae_eq (F : Lp ℂ 2 (volume : Measure V)) (hF : Integrable (F : V → ℂ)) :
    ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕⁻ (F : V → ℂ) := by
  refine ae_eq_of_integral_schwartz_mul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourierInv_of_integrable hF).locallyIntegrable fun φ ↦ ?_
  have h1 : ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) φ =
      ∫ x, φ x • ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ φ
  have h2 : ((𝓕⁻ F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) = 𝓕⁻ (F : 𝓢'(V, ℂ)) :=
    (Lp.fourierInv_toTemperedDistribution_eq F).symm
  have h3 : (𝓕⁻ (F : 𝓢'(V, ℂ))) φ = (F : 𝓢'(V, ℂ)) (𝓕⁻ φ) := rfl
  have h4 : (F : 𝓢'(V, ℂ)) (𝓕⁻ φ) = ∫ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x • (F : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  simp only [smul_eq_mul] at h1 h4
  rw [← h1, h2, h3, h4, fourierInv_coe]
  exact integral_fourierInv_mul_eq φ.integrable hF

/-- **The `L²` Fourier transform of an integrable `L²` function is the Fourier integral**,
almost everywhere. -/
theorem coeFn_fourier_ae_eq (F : Lp ℂ 2 (volume : Measure V)) (hF : Integrable (F : V → ℂ)) :
    ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 (F : V → ℂ) := by
  refine ae_eq_of_integral_schwartz_mul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourier_of_integrable hF).locallyIntegrable fun φ ↦ ?_
  have h1 : ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) φ =
      ∫ x, φ x • ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ φ
  have h2 : ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) = 𝓕 (F : 𝓢'(V, ℂ)) :=
    (Lp.fourier_toTemperedDistribution_eq F).symm
  have h3 : (𝓕 (F : 𝓢'(V, ℂ))) φ = (F : 𝓢'(V, ℂ)) (𝓕 φ) := rfl
  have h4 : (F : 𝓢'(V, ℂ)) (𝓕 φ) = ∫ x, (𝓕 φ : 𝓢(V, ℂ)) x • (F : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  simp only [smul_eq_mul] at h1 h4
  rw [← h1, h2, h3, h4, fourier_coe]
  exact integral_fourier_mul_eq φ.integrable hF

/-- An `L²` function whose `L²` Fourier transform is integrable agrees a.e. with the continuous
function `𝓕⁻ (𝓕 f)` (Fourier inversion for `L²` functions with integrable transform). -/
theorem ae_eq_fourierInv_fourier (f : Lp ℂ 2 (volume : Measure V))
    (hF : Integrable ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ)) :
    (f : V → ℂ) =ᵐ[volume] 𝓕⁻ ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) := by
  have h := coeFn_fourierInv_ae_eq (𝓕 f) hF
  rw [FourierTransform.fourierInv_fourier_eq] at h
  exact h

end FourierL2

end
