import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.GuoModeTransportBound

/-! # The microscopic velocity weight for the Guo mode -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

/-- The weighted microscopic seminorm in the abstract mode estimate. -/
def modeMicroscopicSeminorm (p : ℝ) (hp : p ≤ 0) : Seminorm ℝ VelocityMode :=
  (normSeminorm ℝ VelocityMode).comp
    ((modePairWeight p hp).comp (ContinuousLinearMap.id ℝ _ -
      modeMacroSpace.starProjection)).toLinearMap

/-- The microscopic seminorm is the weighted norm of the microscopic part. -/
theorem modeMicroscopicSeminorm_apply (p : ℝ) (hp : p ≤ 0) (f : VelocityMode) :
    modeMicroscopicSeminorm p hp f =
      ‖modePairWeight p hp (f - modeMacroSpace.starProjection f)‖ := rfl

/-- The Guo interaction factored through the weighted velocity mode. -/
def weightedGuoModeInteraction (ξ : Vel 3) (δ p : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  modeRotatePair (guoVelocityInteractionOf (fun i ↦ weightedModeMoment p (macroMomentDual i)) ξ δ)

/-- The weighted interaction operator applied to a weighted mode is the interaction operator. -/
theorem weightedGuoModeInteraction_comp_weight (ξ : Vel 3) (δ p : ℝ) (hp : p ≤ 0)
    (f : VelocityMode) :
    weightedGuoModeInteraction ξ δ p (modePairWeight p hp f) = guoModeInteraction ξ δ f := by
  have he (g : ModeVelocity) (i : MacroMomentIdx) :
      weightedModeMoment p (macroMomentDual i) (modeVelocityWeight p hp g) = modeDualMoment i g :=
    inner_weightedSchwartz_modeWeight p hp (macroMomentDual i) g
  have h (g : ModeVelocity) :
      guoVelocityInteractionOf (fun i ↦ weightedModeMoment p (macroMomentDual i)) ξ δ
        (modeVelocityWeight p hp g) = guoVelocityInteraction ξ δ g := by
    exact guoVelocityInteractionOf_apply_eq (he g) ξ δ
  change WithLp.toLp 2 (_, -_) = _
  rw [guoModeInteraction_apply]
  exact congrArg (WithLp.toLp 2) (Prod.ext (h f.snd) (congrArg Neg.neg (h f.fst)))

/-- The microscopic part of the Guo interaction is controlled by the weighted microscopic norm. -/
theorem norm_guoModeMicro_le (ξ : Vel 3) (δ p : ℝ) (hp : p ≤ 0) (f : VelocityMode) :
    ‖guoModeMicro ξ δ f‖ ≤ ‖weightedGuoModeInteraction ξ δ p‖ * modeMicroscopicSeminorm p hp f := by
  rw [modeMicroscopicSeminorm_apply]
  change ‖guoModeInteraction ξ δ (f - modeMacroSpace.starProjection f)‖ ≤ _
  rw [← weightedGuoModeInteraction_comp_weight ξ δ p hp]
  exact ContinuousLinearMap.le_opNorm _ _

/-- The weight of exponent `0` is the identity. -/
private theorem modePairWeight_zero (f : VelocityMode) : modePairWeight 0 le_rfl f = f := by
  have he (g : ModeVelocity) : modeVelocityWeight 0 le_rfl g = g := by
    apply Lp.ext
    exact (coeFn_modeVelocityWeight 0 le_rfl g).mono fun v h ↦ by
      exact h.trans (by simp only [Real.rpow_zero, one_mul])
  change WithLp.toLp 2 (modeVelocityWeight 0 le_rfl f.fst, modeVelocityWeight 0 le_rfl f.snd) = f
  rw [he, he]
  rfl

/-- The transport of a macroscopic output pairs continuously with the weighted microscopic
part and the ordinary macroscopic part of the second argument. -/
theorem inner_modeMacroTransport_le (ξ : Vel 3) (p : ℝ) (hp : p ≤ 0)
    (f : (modeTransport ξ).domain) (hf : (f : VelocityMode) ∈ modeMacroSpace) (g : VelocityMode) :
    ⟪modeTransport ξ f, g⟫ ≤
      (‖weightedModeMacroTransport ξ (-p)‖ * ‖(f : VelocityMode)‖) *
        modeMicroscopicSeminorm p hp g +
      (‖weightedModeMacroTransport ξ 0‖ * ‖(f : VelocityMode)‖) *
        ‖modeMacroSpace.starProjection g‖ := by
  let P := modeMacroSpace.starProjection
  have hμ : ⟪modeTransport ξ f, g - P g⟫ ≤
      (‖weightedModeMacroTransport ξ (-p)‖ * ‖(f : VelocityMode)‖) *
        modeMicroscopicSeminorm p hp g := by
    rw [← inner_weightedModeMacroTransport ξ p hp f hf, modeMicroscopicSeminorm_apply]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((weightedModeMacroTransport ξ (-p)).le_opNorm _) (norm_nonneg _))
  have hP : ⟪modeTransport ξ f, P g⟫ ≤
      (‖weightedModeMacroTransport ξ 0‖ * ‖(f : VelocityMode)‖) * ‖P g‖ := by
    rw [← inner_weightedModeMacroTransport ξ 0 le_rfl f hf, modePairWeight_zero, neg_zero]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((weightedModeMacroTransport ξ 0).le_opNorm _) (norm_nonneg _))
  have he : ⟪modeTransport ξ f, g⟫ =
      ⟪modeTransport ξ f, g - P g⟫ + ⟪modeTransport ξ f, P g⟫ := by
    rw [← inner_add_right, sub_add_cancel]
  rw [he]
  exact add_le_add hμ hP

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity
