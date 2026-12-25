import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The diagonal value
`fourierPowSMulRight (−innerSL ℝ) g w N (w, …, w) = (−2πi)^N (−‖w‖²)^N g w`. -/
theorem fourierPowSMulRight_neg_innerSL_apply_diag (g : V → E) (w : V) (N : ℕ) :
    VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N (fun _ => w) =
      (-(2 * π * Complex.I)) ^ N • ((-(‖w‖ ^ 2 : ℝ)) ^ N • g w) := by
  rw [VectorFourier.fourierPowSMulRight_apply]
  congr 2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  show -(innerSL ℝ w w) = _
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(2π)^N ‖w‖^N ‖g w‖ ≤ ‖fourierPowSMulRight (−innerSL ℝ) g w N‖`. -/
theorem pow_mul_norm_le_norm_fourierPowSMulRight (g : V → E) (w : V) (N : ℕ) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖g w‖ ≤
      ‖VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N‖ := by
  have h := ContinuousMultilinearMap.le_opNorm
    (VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N) (fun _ => w)
  rw [fourierPowSMulRight_neg_innerSL_apply_diag, norm_smul, norm_smul, norm_pow, norm_pow,
    norm_neg, norm_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h2pi : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2pi, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2)] at h
  rcases eq_or_ne w 0 with rfl | hw
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using h
    · rw [norm_zero, zero_pow hN.ne', mul_zero, zero_mul]
      exact norm_nonneg _
  · have hpos : 0 < ‖w‖ ^ N := pow_pos (norm_pos_iff.mpr hw) N
    have h' : (2 * π) ^ N * ‖w‖ ^ N * ‖g w‖ * ‖w‖ ^ N ≤
        ‖VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N‖ * ‖w‖ ^ N := by
      calc (2 * π) ^ N * ‖w‖ ^ N * ‖g w‖ * ‖w‖ ^ N
          = (2 * π) ^ N * ((‖w‖ ^ 2) ^ N * ‖g w‖) := by ring
        _ ≤ _ := h
    exact le_of_mul_le_mul_right h' hpos

/-- **Top-order Fourier decay**: `(2π)^N ‖w‖^N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖` for `f ∈ C^N` with integrable
derivatives of order `≤ N`. -/
theorem pow_mul_norm_fourier_le {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖𝓕 f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  have h1 := Real.fourier_iteratedFDeriv (N := (N : ℕ∞)) (by exact_mod_cast hf)
    (fun n hn => h'f n (by exact_mod_cast hn)) (n := N) le_rfl
  have h2 : ‖𝓕 (iteratedFDeriv ℝ N f) w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h1] at h2
  exact (pow_mul_norm_le_norm_fourierPowSMulRight (𝓕 f) w N).trans h2

/-- Top-order decay for the inverse transform. -/
theorem pow_mul_norm_fourierInv_le {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖𝓕⁻ f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  have := pow_mul_norm_fourier_le hf h'f (-w)
  rwa [norm_neg] at this

/-- `‖w‖^N ‖𝓕⁻ f w‖ ≤ ∫ ‖D^N f‖` (the factor `(2π)^N ≥ 1` dropped). -/
theorem pow_mul_norm_fourierInv_le' {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    ‖w‖ ^ N * ‖𝓕⁻ f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  refine le_trans ?_ (pow_mul_norm_fourierInv_le hf h'f w)
  have h1 : (1 : ℝ) ≤ (2 * π) ^ N := one_le_pow₀ (by linarith [Real.two_le_pi])
  have h0 : 0 ≤ ‖w‖ ^ N * ‖𝓕⁻ f w‖ := by positivity
  rw [mul_assoc]
  exact le_mul_of_one_le_left h0 h1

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
