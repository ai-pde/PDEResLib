import Mathlib
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CriticalSobolevEmbedding
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.BesselPotentialSpaces

/-! ## L587: Apparatus for Riesz-potential inversion: annular cutoffs, uniqueness of `Lᵖ` functions whose Fourier transforms agree off the origin, Schwartz modulations, measurability and `L^q` membership of `rieszPot`, the inverse symbol `|ξ|^{−s}` on annuli -/

/-!
# Inversion of `|∇|^s` by the Riesz potential on `Lᵖ` data, Mathlib's symbol (port)

Ported from `PDE/Background/HarmonicAnalysis/RieszPotentialInversion.lean` and
`FourierSupportOriginLp.lean` (with the needed pieces of `RieszPotentialLpLq.lean`,
`SchwartzTranslationModulation.lean`, `AnnularCutoffMultiplier.lean`, `RieszDerivativeLp.lean`),
with the symbol `‖2πξ‖^{−s}` replaced by Mathlib's `‖ξ‖^{−s}` and the inversion constant
`c_{d,s} = rieszConst d (d − s)⁻¹ = Γ((d−s)/2)/(π^{d/2−s} Γ(s/2))`.
-/

set_option linter.unusedSectionVars false

noncomputable section

/-! ### From `PDE/Background/HarmonicAnalysis/AnnularCutoffMultiplier.lean` -/
namespace Library
open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform SchwartzMap ENNReal
namespace AnnularCutoff
variable {V : Type*} [NormedAddCommGroup V]
variable {η : ℝ → ℝ}
variable [InnerProductSpace ℝ V]
/-- Ported support declaration (see the module docstring). -/
theorem hasCompactSupport_cutoff [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (cutoff η ε : V → ℝ) := by
  have := hasCompactSupport_cutoff_mul hη hε (fun _ : V => (1 : ℝ))
  simpa using this
end AnnularCutoff
namespace QuarticSymbol
variable {n : ℕ}
end QuarticSymbol
namespace FourierMultiplierL2ND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierMultiplierL2ND
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierSupportOriginLp.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real Filter Topology AnnularCutoff
open scoped FourierTransform ENNReal SchwartzMap ContDiff
namespace FourierSupportOriginLp
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
section Cutoff
variable {η : ℝ → ℝ} (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) (θ : 𝓢(V, ℂ))
/-- The approximation `θ_ε = 𝓕⁻(Ψ_ε 𝓕θ)` (defined for every `ε`). -/
def approx (η : ℝ → ℝ) (ε : ℝ) (θ : 𝓢(V, ℂ)) : V → ℂ :=
  𝓕⁻ (fun w => ((cutoff η ε w : ℝ) : ℂ) * 𝓕 (θ : V → ℂ) w)
end Cutoff
end FourierSupportOriginLp
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/RieszPotentialLpLq.lean` -/
namespace Library
open MeasureTheory Set
open scoped ENNReal
namespace RieszPotentialLpLq
open HardyLittlewoodSobolevND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end RieszPotentialLpLq
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzTranslationModulation.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
section Translation
/-- The inverse transform of a translate: `𝓕⁻(τ_b ψ)(x) = e^{2πi⟪x,b⟫} 𝓕⁻ψ(x)`. -/
theorem fourierInv_translate_apply (b : V) (ψ : 𝓢(V, E)) (x : V) :
    𝓕⁻ (translate b ψ) x = 𝐞 ⟪x, b⟫ • 𝓕⁻ ψ x := by
  rw [fourierInv_coe, fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, coe_translate, fourier_comp_add_apply (ψ : V → E) (-b) (-x),
    inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
end Translation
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
end Modulation
end FourierSchwartz
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/RieszDerivativeLp.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform ENNReal SchwartzMap
namespace RieszDerivativeLpRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end RieszDerivativeLpRef
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/RieszPotentialInversion.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real Filter Topology RieszPotentialLpLq HardyLittlewoodSobolevND
  RieszPotentialFT FourierSchwartz RieszDerivativeLpRef
open scoped FourierTransform ENNReal SchwartzMap ContDiff RealInnerProductSpace
namespace RieszPotentialInversion
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The symbol `‖2πξ‖^{−s}` (as a complex number). -/
def symbolInv (s : ℝ) (ξ : V) : ℂ := ((‖ξ‖ ^ (-s) : ℝ) : ℂ)
section Schwartz
variable (s : ℝ) {r : ℝ} (hr : 0 < r) (ψ : 𝓢(V, ℂ)) (hψc : HasCompactSupport (ψ : V → ℂ))
  (hψ0 : ∀ ξ : V, ‖ξ‖ < r → ψ ξ = 0)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hr hψ0 in
/-- Ported support declaration (see the module docstring). -/
theorem contDiff_symbolInv_mul : ContDiff ℝ ∞ (fun ξ => symbolInv s ξ * ψ ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases lt_or_ge ‖ξ‖ r with h | h
  · have hev : (fun ξ' => symbolInv s ξ' * ψ ξ') =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
      have : ∀ᶠ ξ' in 𝓝 ξ, ‖ξ'‖ < r := continuous_norm.continuousAt.eventually (gt_mem_nhds h)
      filter_upwards [this] with ξ' hξ'
      rw [hψ0 ξ' hξ', mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hξ : ξ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      linarith
    have h1 : ContDiffAt ℝ ∞ (fun ξ : V => ‖ξ‖ ^ (-s)) ξ :=
      (contDiffAt_id.norm ℝ hξ).rpow_const_of_ne (norm_ne_zero_iff.mpr hξ)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h1).mul (ψ.smooth ⊤).contDiffAt
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hψc in
/-- Ported support declaration (see the module docstring). -/
theorem hasCompactSupport_symbolInv_mul :
    HasCompactSupport (fun ξ => symbolInv s ξ * ψ ξ) := hψc.mul_left
/-- The Schwartz function `φ = ‖2πξ‖^{−s} ψ` for `ψ` smooth, compactly supported and vanishing on
`‖ξ‖ < r`. -/
def symbolInvS : 𝓢(V, ℂ) :=
  (hasCompactSupport_symbolInv_mul s ψ hψc).toSchwartzMap (contDiff_symbolInv_mul s hr ψ hψ0)
end Schwartz
end RieszPotentialInversion
end Library

end

/-! ## L588: Riesz-potential inversion of `|∇|^s`: an `Lᵖ` distribution with `|∇|^s f = g ∈ Lᵖ` is represented by `c_{d,s} |·|^{s−d} ⋆ g` -/

/-!
Inversion of `|∇|^s` on `Lᵖ` data by the Riesz potential `c_{d,s} |x|^{s−d} ∗ g` (Mathlib convolution),
with `c_{d,s} = Γ((d−s)/2)/(π^{d/2−s} Γ(s/2))`.

Reference: `PDE/Background/HarmonicAnalysis/RieszPotentialInversion.lean`.
-/

namespace Library

open MeasureTheory SchwartzMap TemperedDistribution Real
open scoped ENNReal FourierTransform Convolution

noncomputable section
namespace BesselPotentialLp

open RieszDerivativeLp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end BesselPotentialLp
end

end Library
