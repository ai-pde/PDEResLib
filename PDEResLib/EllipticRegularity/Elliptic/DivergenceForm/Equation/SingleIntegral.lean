import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction

/-!
# The weak formulation with one integral

For integrable flux and data the weak formulation of `−∇·(A ∇u) + b·∇u = f − ∇·F` is the identity
`∫ Dφ(A ∇u − F) + (b·∇u − f) φ = 0` for all test functions. It is linear in the solution and the
data.

## Main results

* `isWeakSolution_iff_integral_eq_zero`: the weak formulation with one integral.
* `IsWeakSolution.sub`: the equation for the difference of two solutions.
-/

open MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- Pairings of integrable functions with smooth functions with compact support are integrable. -/
theorem integrableOn_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {S : Set E}
    {P : E → E} {q : E → ℝ} (hP : IntegrableOn P S μ) (hq : IntegrableOn q S μ) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun x ↦ fderiv ℝ φ x (P x) + q x * φ x) S μ := by
  have hc := hφ.continuous_fderiv (by simp)
  obtain ⟨M₀, hM₀⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨M₁, hM₁⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hc
  refine Integrable.add ?_ (hq.mul_bdd hφ.continuous.aestronglyMeasurable (.of_forall hM₀))
  refine (hP.norm.const_mul M₁).mono'
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hc.aestronglyMeasurable
      hP.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hM₁ x) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Opens E} {A : E → E →L[ℝ] E} {b F G : E → E}
  {f g u v : E → ℝ}

/-- The weak formulation with one integral. -/
theorem isWeakSolution_iff_integral_eq_zero (hu : MemWkp volume U 2 1 u)
    (hP : IntegrableOn (fun x ↦ A x (weakGrad U u x)) U) (hF : IntegrableOn F U)
    (hb : IntegrableOn (fun x ↦ weakFDeriv volume U u x (b x)) U) (hf : IntegrableOn f U) :
    IsWeakSolution U A b f F u ↔ ∀ φ : 𝓓(U, ℝ),
      ∫ x in U, (fderiv ℝ φ x (A x (weakGrad U u x) - F x) +
        (weakFDeriv volume U u x (b x) - f x) * φ x) = 0 := by
  refine (and_iff_right hu).trans (forall_congr' fun φ ↦ ?_)
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have i1 := integrableOn_pairing hP hb hφ φ.hasCompactSupport
  have i2 := integrableOn_pairing hF hf hφ φ.hasCompactSupport
  have h1 : dataForm U f F φ = ∫ x in U, (fderiv ℝ φ x (F x) + f x * φ x) := by
    simp only [dataForm, add_comm]
  rw [h1, weakForm, ← sub_eq_zero, ← integral_sub i1 i2]
  refine Eq.congr_left (integral_congr_ae (.of_forall fun x ↦ ?_))
  simp only [map_sub]
  ring

/-- **The difference of two weak solutions** of the equation with the same coefficients. -/
theorem IsWeakSolution.sub (hu : IsWeakSolution U A b f F u) (hv : IsWeakSolution U A b g G v)
    (hPu : IntegrableOn (fun x ↦ A x (weakGrad U u x)) U)
    (hPv : IntegrableOn (fun x ↦ A x (weakGrad U v x)) U)
    (hF : IntegrableOn F U) (hG : IntegrableOn G U)
    (hbu : IntegrableOn (fun x ↦ weakFDeriv volume U u x (b x)) U)
    (hbv : IntegrableOn (fun x ↦ weakFDeriv volume U v x (b x)) U)
    (hf : IntegrableOn f U) (hg : IntegrableOn g U) :
    IsWeakSolution U A b (f - g) (F - G) (u - v) := by
  have hD : weakFDeriv volume U (u - v) =ᵐ[volume.restrict (U : Set E)]
      weakFDeriv volume U u - weakFDeriv volume U v :=
    ((hu.1.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hv.1.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq
  have e1 : (fun x ↦ A x (weakGrad U (u - v) x)) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ A x (weakGrad U u x) - A x (weakGrad U v x) := by
    filter_upwards [hD] with x hx
    rw [weakGrad, hx, Pi.sub_apply, map_sub, map_sub]
    rfl
  have e2 : (fun x ↦ weakFDeriv volume U (u - v) x (b x)) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ weakFDeriv volume U u x (b x) - weakFDeriv volume U v x (b x) := by
    filter_upwards [hD] with x hx
    rw [hx, Pi.sub_apply, sub_apply]
  refine (isWeakSolution_iff_integral_eq_zero (hu.1.sub hv.1)
    (Integrable.congr (Integrable.sub hPu hPv) e1.symm) (Integrable.sub hF hG)
    (Integrable.congr (Integrable.sub hbu hbv) e2.symm) (Integrable.sub hf hg)).2 fun φ ↦ ?_
  have h1 := (isWeakSolution_iff_integral_eq_zero hu.1 hPu hF hbu hf).1 hu φ
  have h2 := (isWeakSolution_iff_integral_eq_zero hv.1 hPv hG hbv hg).1 hv φ
  have i1 := integrableOn_pairing (Integrable.sub hPu hF) (Integrable.sub hbu hf) φ.contDiff
    φ.hasCompactSupport
  have i2 := integrableOn_pairing (Integrable.sub hPv hG) (Integrable.sub hbv hg) φ.contDiff
    φ.hasCompactSupport
  rw [← sub_zero (0 : ℝ)]
  nth_rewrite 1 [← h1]
  rw [← h2]
  refine Eq.trans (integral_congr_ae ?_) (integral_sub i1 i2)
  filter_upwards [e1, e2] with x hx1 hx2
  rw [hx1, hx2]
  simp only [Pi.sub_apply, map_sub]
  ring

end EllipticRegularity
