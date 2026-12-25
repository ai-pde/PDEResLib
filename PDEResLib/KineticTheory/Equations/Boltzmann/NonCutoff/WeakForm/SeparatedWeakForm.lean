import PDEResLib.KineticTheory.Equations.Boltzmann.CollisionGeometry.FirstOrderTerms
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.WeakForm.SignedForm
import PDEResLib.Toolkit.Calculus.Differentiation.TaylorSegment

/-!
# Splitting the weak form for separated input frequencies

The first term keeps the difference on one input. The second term puts
the post-collisional difference on the product, so the cancellation lemma
applies. This is the splitting of W₁ in He, Lemma 2.1.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The cutoff weak form is the sum of the input-difference term and the
product-difference term, whenever the two resulting integrals converge. -/
theorem Cutoff.signedWeakCollision_eq_add_inputDifference_productDifference
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : CollisionKernel d) (Φ : ℝ → ℝ) (g h : Vel d → ℝ) (f : Vel d → E) :
    let μ := (volume : Measure (Vel d)).prod (volume.prod (sphereMeasure d))
    let weight := fun x : Vel d × Vel d × sphere (0 : Vel d) 1 =>
      Φ ‖x.1 - x.2.1‖ * K.angularKernel.B (x.1 - x.2.1) x.2.2 * g x.2.1
    let vPost := fun x : Vel d × Vel d × sphere (0 : Vel d) 1 => postVel x.1 x.2.1 x.2.2
    let D₁ := fun x => weight x • ((h x.1 - h (vPost x)) • f (vPost x))
    let D₂ := fun x => weight x • (h (vPost x) • f (vPost x) - h x.1 • f x.1)
    Integrable D₁ μ → Integrable D₂ μ →
      Cutoff.signedWeakCollision K Φ g h f = (∫ x, D₁ x ∂μ) + ∫ x, D₂ x ∂μ := by
  dsimp only
  intro h₁ h₂
  have hprod := integral_prod _ (h₁.add h₂)
  simp only [Pi.add_apply] at hprod
  rw [← integral_add h₁ h₂, hprod]
  unfold Cutoff.signedWeakCollision
  apply integral_congr_ae
  filter_upwards [(h₁.add h₂).prod_right_ae] with v hv
  have hprod_v := integral_prod _ hv
  simp only [Pi.add_apply] at hprod_v
  rw [hprod_v]
  refine integral_congr_ae (ae_of_all _ fun vs => integral_congr_ae (ae_of_all _ fun σ => ?_))
  simp only [mul_smul, sub_smul, smul_sub, sub_add_sub_cancel]

/-- At fixed partner velocity the first-order Taylor term of the
input difference vanishes against any radial displacement cutoff.
The remaining term is the Hessian integrated along the collision segment. -/
theorem integral_inputDifference_eq_integral_taylor
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (vs : Vel d) (Φ b ψ : ℝ → ℝ) {h : Vel d → ℝ} (hh : ContDiff ℝ 2 h)
    (f : Vel d → E) :
    let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
    let vPost := fun x : Vel d × sphere (0 : Vel d) 1 => postVel x.1 vs x.2
    let W := fun x : Vel d × sphere (0 : Vel d) 1 =>
      Φ ‖x.1 - vs‖ * b (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖) * ψ ‖vPost x - x.1‖
    let D := fun x => (W x * (h x.1 - h (vPost x))) • f (vPost x)
    let L := fun x => (W x * fderiv ℝ h (vPost x) (x.1 - vPost x)) • f (vPost x)
    Integrable D μ → Integrable L μ →
      (∫ x, D x ∂μ) = ∫ x, (W x * (∫ t in (0 : ℝ)..1,
        (1 - t) * fderiv ℝ (fderiv ℝ h) (vPost x + t • (x.1 - vPost x))
          (x.1 - vPost x) (x.1 - vPost x))) • f (vPost x) ∂μ := by
  intro μ vPost W D L hD hL
  have hzero : ∫ x, L x ∂μ = 0 := by
    rw [integral_prod_symm _ hL]
    have hLin := integral_integral_sub_postVel_eq_zero_of_clm vs Φ b ψ
      (fun v => (fderiv ℝ h v).smulRight (f v))
      (by simpa only [μ, L, W, vPost, ContinuousLinearMap.smulRight_apply, mul_smul] using hL)
    simpa only [L, W, vPost, ContinuousLinearMap.smulRight_apply, mul_smul] using hLin
  calc
    _ = ∫ x, D x - L x ∂μ := by rw [integral_sub hD hL, hzero, sub_zero]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hTaylor := sub_sub_fderiv_eq_integral_fderiv_fderiv hh (vPost x) (x.1 - vPost x)
      rw [add_sub_cancel] at hTaylor
      simp only [D, L, ← sub_smul, ← mul_sub]
      rw [hTaylor]
      rfl

end KineticTheory.Boltzmann.NonCutoff
