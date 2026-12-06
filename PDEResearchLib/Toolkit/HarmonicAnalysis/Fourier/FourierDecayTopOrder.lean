import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

/-!
# Top-order Fourier decay: `(2π‖w‖)^N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖`

For a `C^N` function `f : V → E` on a finite-dimensional real inner product space whose
derivatives of order `≤ N` are integrable, Mathlib identifies `𝓕 (D^N f)` with the multilinear map
`w ↦ (−2πi)^N ⟪w,·⟫^N 𝓕 f w` (`Real.fourier_iteratedFDeriv`). Evaluating this multilinear map on
`(w, …, w)` and using `‖𝓕 g‖_∞ ≤ ‖g‖₁` gives the classical **top-order** decay estimate

  `(2π ‖w‖)^N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖`   (`pow_mul_norm_fourier_le`),

in which — unlike `Real.pow_mul_norm_iteratedFDeriv_fourier_le` — only the derivative of order
exactly `N` appears. This is the form needed for symbols of order `0` supported in large annuli
(Calderón–Zygmund kernels `𝓕⁻(Ψ_ε m)`), where the `L¹` norms of the *lower* derivatives are not
uniformly bounded. The same bounds hold for the inverse transform `𝓕⁻` (`𝓕⁻ f w = 𝓕 f (−w)`).
-/

open MeasureTheory Real
open scoped FourierTransform ContDiff

noncomputable section

namespace FourierDecayTopOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Top-order Fourier decay**: `(2π)^N ‖w‖^N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖` for `f ∈ C^N` with integrable
derivatives of order `≤ N`. -/
theorem pow_mul_norm_fourier_le {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖𝓕 f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ :=
  _root_.Library.FourierDecayTopOrder.pow_mul_norm_fourier_le hf h'f w

/-- `‖w‖^N ‖𝓕⁻ f w‖ ≤ ∫ ‖D^N f‖` (the factor `(2π)^N ≥ 1` dropped). -/
theorem pow_mul_norm_fourierInv_le' {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    ‖w‖ ^ N * ‖𝓕⁻ f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ :=
  _root_.Library.FourierDecayTopOrder.pow_mul_norm_fourierInv_le' hf h'f w

/-- An intermediate real power weight on an inverse Fourier transform is
controlled by the unweighted and top-order derivative integrals. -/
theorem rpow_mul_norm_fourierInv_le {f : V → E} {N : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (haN : a ≤ N) (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    ‖w‖ ^ a * ‖𝓕⁻ f w‖ ≤ (∫ v, ‖f v‖) + ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · have h := VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerSL ℝ).toLinearMap₁₂ f (-w)
    rw [Real.fourierInv_eq_fourier_neg]
    exact (mul_le_of_le_one_left (norm_nonneg (𝓕 f (-w)))
      (Real.rpow_le_one (norm_nonneg _) hw ha)).trans
        (h.trans (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)))
  · have h : ‖w‖ ^ a ≤ ‖w‖ ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hw.le haN
    exact ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      (pow_mul_norm_fourierInv_le' hf h'f w)).trans
        (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _))

end FourierDecayTopOrder

end
