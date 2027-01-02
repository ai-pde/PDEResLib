import PDEResLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.WaveCausalFundamentalSolution

/-!
# Self-adjointness of the unitary Fourier transform against integrable functions

`∫ f · ℱg = ∫ ℱf · g` for integrable `f : V → ℂ` and Schwartz `g` (`integral_mul_unitaryFT_eq`),
in the unitary convention `ℱg(ξ) = (2π)^{-d/2} ∫ e^{-i⟪x,ξ⟫} g(x) dx`. This is the tool for the
explicit low-dimensional causal fundamental solutions `E_1`, `E_2` (USTC PDE2 Problem 5.2.9, (2)):
`⟨E_d(t), ψ⟩ = ∫ symbol · ℱ⁻¹ψ = ∫ K · ψ` whenever `K ∈ L¹` has `ℱK = symbol`.
-/

open Real MeasureTheory SchwartzMap FourierSchwartz FourierTransform
open scoped SchwartzMap FourierTransform RealInnerProductSpace

noncomputable section

namespace Wave.CausalFS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Mathlib's transform is self-adjoint: `∫ 𝓕f · g = ∫ f · 𝓕g` for integrable `f, g`. -/
theorem integral_fourier_mul_eq_flip {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ ξ, 𝓕 f ξ * g ξ = ∫ x, f x * 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume) (ν := volume)
    (L := innerₗ V) (f := f) (g := g) continuous_fourierChar
    (by exact continuous_inner) hf hg
  simp only [smul_eq_mul, flip_innerₗ] at h
  exact h

/-- **Self-adjointness of the unitary transform**: `∫ f · ℱg = ∫ ℱf · g` for integrable `f` and
Schwartz `g`. -/
theorem integral_mul_unitaryFT_eq {f : V → ℂ} (hf : Integrable f) (g : 𝓢(V, ℂ)) :
    ∫ x, f x * unitaryFT (g : V → ℂ) x = ∫ ξ, unitaryFT f ξ * g ξ := by
  -- up to the constant, `unitaryFT` is the transform for the pairing `(2π)⁻¹⟪x, ξ⟫`
  have e (h : V → ℂ) (ξ : V) : unitaryFT h ξ = (unitaryConst V : ℂ) •
      VectorFourier.fourierIntegral 𝐞 volume ((2 * π)⁻¹ • innerₗ V) h ξ := by
    rw [unitaryFT_eq, ← Complex.coe_smul, fourier_eq]
    simp [VectorFourier.fourierIntegral, inner_smul_right]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := (2 * π)⁻¹ • innerₗ V) continuous_fourierChar (by exact continuous_inner.const_smul _) hf
    g.integrable
  rw [show ((2 * π)⁻¹ • innerₗ V).flip = (2 * π)⁻¹ • innerₗ V by ext; simp [real_inner_comm]] at h
  simp_rw [e, smul_eq_mul, mul_left_comm (f _), mul_assoc, integral_const_mul]
  exact congrArg _ h.symm

end Wave.CausalFS
