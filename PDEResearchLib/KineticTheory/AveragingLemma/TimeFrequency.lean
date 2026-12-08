import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.ProductRule

/-!
# The time-frequency term in kinetic transport

At nonzero spatial frequency, a unit complex phase removes the imaginary
zeroth-order term produced by the time Fourier transform. This preserves
the velocity moment and both unweighted energies at the mode.
-/

open MeasureTheory PDEResLib
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The unit complex phase with argument $-c⟨k,η⟩/‖k‖^2$. -/
private def transportPhase (c : ℝ) (k : Vel d) (η : Vel d) : ℂ :=
  Complex.exp (((-c / ‖k‖ ^ 2 * ⟪k, η⟫ : ℝ) : ℂ) * Complex.I)

/-- The norm of `transportPhase c k η` equals one. -/
private theorem transportPhase_norm (c : ℝ) (k η : Vel d) :
    ‖transportPhase c k η‖ = 1 := by
  rw [transportPhase, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self,
    Real.exp_zero]

/-- `transportPhase c k` is smooth. -/
private theorem transportPhase_contDiff (c : ℝ) (k : Vel d) :
    ContDiff ℝ ∞ (transportPhase c k) := by
  apply Complex.contDiff_exp.comp
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (innerSL ℝ k).contDiff)).mul contDiff_const

/-- If `k ≠ 0`, then `fderiv ℝ (transportPhase c k) η k` equals `-(c : ℂ) * Complex.I *
transportPhase c k η`. -/
private theorem transportPhase_fderiv (c : ℝ) {k : Vel d} (hk : k ≠ 0) (η : Vel d) :
    fderiv ℝ (transportPhase c k) η k = -(c : ℂ) * Complex.I * transportPhase c k η := by
  let L : Vel d →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      (Complex.ofRealCLM.comp ((-c / ‖k‖ ^ 2) • innerSL ℝ k))
  have hphase : transportPhase c k = Complex.exp ∘ L := by
    ext x
    simp [transportPhase, L, innerSL_apply_apply, mul_comm Complex.I, mul_assoc]
  rw [hphase]
  have hderiv := ((Complex.hasDerivAt_exp (L η)).hasFDerivAt.restrictScalars ℝ).comp η
    L.hasFDerivAt
  rw [hderiv.fderiv]
  change L k * Complex.exp (L η) = _
  have hL : L k = -(c : ℂ) * Complex.I := by
    simp only [L, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
    change Complex.I * ((-c : ℝ) : ℂ) = _
    push_cast
    ring
  rw [hL]
  rfl

/-- The time-frequency term `icF` can be removed from the weak mode
equation by a phase of norm one, leaving a weak derivative with source of
the same pointwise norm. -/
theorem exists_hasWeakLineDeriv_of_imaginary_transport
    {c : ℝ} {k : Vel d} (hk : k ≠ 0) {F G : Vel d → ℂ} (hF : Measurable F)
    (h : HasWeakLineDeriv volume ⊤ F k (fun η => (c : ℂ) * Complex.I * F η - G η)) :
    ∃ F' G' : Vel d → ℂ, Measurable F' ∧ HasWeakLineDeriv volume ⊤ F' k G' ∧
      (∀ η, ‖F' η‖ₑ = ‖F η‖ₑ) ∧ (∀ η, ‖G' η‖ₑ = ‖G η‖ₑ) := by
  let a := transportPhase c k
  have ha : ContDiff ℝ ∞ a := transportPhase_contDiff c k
  refine ⟨fun η => a η * F η, fun η => a η * -G η, ha.continuous.measurable.mul hF,
    ?_, ?_, ?_⟩
  · refine (h.bilin_of_contDiffOn (ContinuousLinearMap.mul ℝ ℂ)
      (ha.of_le (by simp)).contDiffOn).congr_ae Filter.EventuallyEq.rfl
      (Filter.Eventually.of_forall fun η => ?_)
    simp only [ContinuousLinearMap.mul_apply', a, transportPhase_fderiv c hk]
    ring
  · intro η
    simp [← ofReal_norm, transportPhase_norm, a]
  · intro η
    simp [← ofReal_norm, transportPhase_norm, a]

end KineticTheory.AveragingLemma
