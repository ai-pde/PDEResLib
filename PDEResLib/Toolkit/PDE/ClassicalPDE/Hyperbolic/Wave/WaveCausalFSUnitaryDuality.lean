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
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  set c : ℝ := unitaryConst V with hc
  set n : ℕ := Module.finrank ℝ V with hn
  -- scale `f`
  set f₂ : V → ℂ := fun y ↦ f ((2 * π) • y) with hf₂
  have hf₂int : Integrable f₂ := hf.comp_smul h2π
  -- left-hand side
  have hL : ∫ x, f x * unitaryFT (g : V → ℂ) x =
      (c : ℂ) * ((2 * π) ^ n : ℝ) * ∫ y, f₂ y * 𝓕 (g : V → ℂ) y := by
    have h1 : ∀ x, f x * unitaryFT (g : V → ℂ) x =
        (c : ℂ) * (f x * 𝓕 (g : V → ℂ) ((2 * π)⁻¹ • x)) := by
      intro x
      rw [unitaryFT_eq, Complex.real_smul]
      ring
    simp_rw [h1]
    rw [integral_const_mul]
    have h2 := Measure.integral_comp_smul (volume : Measure V)
      (fun x ↦ f x * 𝓕 (g : V → ℂ) ((2 * π)⁻¹ • x)) (2 * π)
    simp only [smul_smul, inv_mul_cancel₀ h2π, one_smul] at h2
    have h3 : |((2 * π) ^ n)⁻¹| = ((2 * π) ^ n)⁻¹ := abs_of_pos (by positivity)
    rw [h3, Complex.real_smul] at h2
    have h4 : ∫ x, f x * 𝓕 (g : V → ℂ) ((2 * π)⁻¹ • x) =
        (((2 * π) ^ n : ℝ) : ℂ) * ∫ y, f₂ y * 𝓕 (g : V → ℂ) y := by
      rw [h2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one,
        one_mul]
    rw [h4]
    ring
  -- right-hand side
  have hR : ∫ ξ, unitaryFT f ξ * g ξ =
      (c : ℂ) * ((2 * π) ^ n : ℝ) * ∫ ξ, 𝓕 f₂ ξ * g ξ := by
    have h1 : ∀ ξ, 𝓕 f₂ ξ = (((2 * π) ^ n : ℝ)⁻¹ : ℝ) • 𝓕 f ((2 * π)⁻¹ • ξ) := by
      intro ξ
      rw [hf₂, fourier_comp_smul_apply f h2π, abs_of_pos (by positivity)]
    have h5 : ∀ ξ, unitaryFT f ξ * g ξ =
        (c : ℂ) * ((2 * π) ^ n : ℝ) * (𝓕 f₂ ξ * g ξ) := by
      intro ξ
      rw [h1, unitaryFT_eq, Complex.real_smul, Complex.real_smul]
      push_cast
      field_simp
      rw [hc]
      ring
    simp_rw [h5]
    rw [integral_const_mul]
  rw [hL, hR, integral_fourier_mul_eq_flip hf₂int g.integrable]

end Wave.CausalFS
