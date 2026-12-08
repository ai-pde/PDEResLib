import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Moment

/-!
# Real parts of the weak collision term

The weak collision term `weakCollision K F G χ` is a nested Bochner integral. For a complex test
`χ` whose three nested integrands are integrable, the weak collision term of the real test
`Re χ` is the real part of the weak collision term of `χ`
(`weakCollision_re_of_integrable`); a constant factor passes through the complex term
unconditionally (`weakCollision_const_mul`). Together they give the collision term of the real
product tests: `⟨Q(F, G), Re(c φ)⟩ = Re(c ⟨Q(F, G), φ⟩)`.
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- The inner integrand of the weak collision term at `(v, v⋆)`. -/
def collisionKernelIntegrand (K : CollisionKernel d) (χ : Vel d → ℂ) (v vs : Vel d) : ℂ :=
  (∫ σ, angularRemainder K χ v vs σ ∂(sphereMeasure d)) +
    fderiv ℝ χ v (momentumTransfer K (v - vs))

private theorem integral_complex_re' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : Integrable g μ) : ∫ x, (g x).re ∂μ = (∫ x, g x ∂μ).re :=
  integral_re hg

private theorem fderiv_re_comp {χ : Vel d → ℂ} (hχ : Differentiable ℝ χ) (v w : Vel d) :
    fderiv ℝ (fun u => (χ u).re) v w = (fderiv ℝ χ v w).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp v (hχ v).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.reCLM ∘ χ) v w = _
  rw [h]
  rfl

private theorem angularRemainder_re (K : CollisionKernel d) {χ : Vel d → ℂ}
    (hχ : Differentiable ℝ χ) (v vs : Vel d) (σ : Metric.sphere (0 : Vel d) 1) :
    angularRemainder K (fun u => (χ u).re) v vs σ = (angularRemainder K χ v vs σ).re := by
  unfold angularRemainder
  rw [fderiv_re_comp hχ]
  split_ifs <;> simp

/-- **L3.** The weak collision term of `Re χ` is the real part of that of `χ`, when the nested
integrands of `χ` are integrable. -/
theorem weakCollision_re_of_integrable (K : CollisionKernel d) (F G : Vel d → ℝ)
    {χ : Vel d → ℂ} (hχ : Differentiable ℝ χ)
    (hσ : ∀ v vs, Integrable (fun σ => angularRemainder K χ v vs σ) (sphereMeasure d))
    (hvs : ∀ v, Integrable fun vs => (F vs * G v) • collisionKernelIntegrand K χ v vs)
    (hv : Integrable fun v => ∫ vs, (F vs * G v) • collisionKernelIntegrand K χ v vs) :
    weakCollision K F G (fun u => (χ u).re) = (weakCollision K F G χ).re := by
  have hin (v vs : Vel d) :
      ((∫ σ, angularRemainder K (fun u => (χ u).re) v vs σ ∂(sphereMeasure d)) +
        fderiv ℝ (fun u => (χ u).re) v (momentumTransfer K (v - vs))) =
      (collisionKernelIntegrand K χ v vs).re := by
    simp_rw [angularRemainder_re K hχ]
    rw [integral_complex_re' (hσ v vs), fderiv_re_comp hχ, collisionKernelIntegrand,
      Complex.add_re]
  have hvs' (v : Vel d) : (∫ vs, (F vs * G v) • ((∫ σ, angularRemainder K
      (fun u => (χ u).re) v vs σ ∂(sphereMeasure d)) +
        fderiv ℝ (fun u => (χ u).re) v (momentumTransfer K (v - vs)))) =
      (∫ vs, (F vs * G v) • collisionKernelIntegrand K χ v vs).re := by
    simp_rw [hin, smul_eq_mul]
    rw [← integral_complex_re' (hvs v)]
    congr 1
    funext vs
    rw [Complex.smul_re, smul_eq_mul]
  unfold weakCollision
  simp_rw [hvs']
  rw [integral_complex_re' hv]
  rfl

/-- A constant factor passes through the complex weak collision term. -/
theorem weakCollision_const_mul (K : CollisionKernel d) (F G : Vel d → ℝ) (c : ℂ)
    {χ : Vel d → ℂ} (hχ : Differentiable ℝ χ) :
    weakCollision K F G (fun u => c * χ u) = c * weakCollision K F G χ := by
  have hd (v : Vel d) : fderiv ℝ (fun u => c * χ u) v = c • fderiv ℝ χ v :=
    ((hχ v).hasFDerivAt.const_mul c).fderiv
  have ha (v vs : Vel d) (σ : Metric.sphere (0 : Vel d) 1) :
      angularRemainder K (fun u => c * χ u) v vs σ = c * angularRemainder K χ v vs σ := by
    unfold angularRemainder
    rw [hd]
    split_ifs <;> simp [smul_eq_mul, Complex.real_smul] <;> ring
  unfold weakCollision
  simp_rw [ha, hd, integral_const_mul, smul_apply, smul_eq_mul,
    ← mul_add]
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [← integral_const_mul]
  congr 1
  funext vs
  simp only [Complex.real_smul]
  ring

end KineticTheory.Boltzmann.AMSY
