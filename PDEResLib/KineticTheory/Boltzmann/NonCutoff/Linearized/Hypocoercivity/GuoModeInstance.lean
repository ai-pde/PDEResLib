import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.GuoModeCoercivity
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.ModeMicroscopicWeight

/-! # The Guo interaction as a hypocoercive compensator for the Boltzmann mode -/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

/-- The seven compensator conditions for the Guo interaction of JFA (6.8), on each Boltzmann
transport mode with a nonpositive microscopic velocity exponent. -/
theorem guoMode_isHypocoerciveCompensator (ξ : Vel 3) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ) (hp : p ≤ 0) :
    (modeTransport ξ).IsHypocoerciveCompensator modeMacroSpace (modeMicroscopicSeminorm p hp)
      (guoModeMicro ξ δ) (guoModeMacro ξ δ) ‖guoModeInteraction ξ δ‖
      (‖weightedModeMacroTransport ξ (-p)‖ * ‖weightedGuoModeInteraction ξ δ p‖)
      (‖weightedModeMacroTransport ξ 0‖ * ‖weightedGuoModeInteraction ξ δ p‖)
      (guoModeRate ξ δ) := by
  let A := guoModeMicro ξ δ
  let C := guoModeMacro ξ δ
  let m := modeMicroscopicSeminorm p hp
  have hAM (f : VelocityMode) : A f ∈ modeMacroSpace := guoModeInteraction_mem ξ δ _
  have hAD (f : VelocityMode) : A f ∈ (modeTransport ξ).domain :=
    modeMacroSpace_le_transportDomain ξ (hAM f)
  refine ⟨hAM, hAD, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [RCLike.re_to_real, RCLike.re_to_real, ← inner_add_left, ← add_apply,
      guoModeMicro_add_macro, ← Real.norm_eq_abs]
    simpa only [mul_assoc, ← pow_two] using
      (norm_inner_le_norm (guoModeInteraction ξ δ f) f).trans
        (mul_le_mul_of_nonneg_right ((guoModeInteraction ξ δ).le_opNorm f) (norm_nonneg _))
  · intro f
    rw [RCLike.re_to_real]
    have h := inner_modeMacroTransport_le ξ p hp ⟨A f, hAD f⟩ (hAM f) f
    have hA := norm_guoModeMicro_le ξ δ p hp f
    have hμ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (norm_nonneg (weightedModeMacroTransport ξ (-p))))
      (apply_nonneg m f)
    have hP := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (norm_nonneg (weightedModeMacroTransport ξ 0)))
      (norm_nonneg (modeMacroSpace.starProjection f))
    exact h.trans ((add_le_add hμ hP).trans_eq (by ring))
  · intro f
    let P := modeMacroSpace.starProjection
    change guoModeInteraction ξ δ (P (P f)) = guoModeInteraction ξ δ (P f)
    rw [Submodule.starProjection_eq_self_iff.mpr (modeMacroSpace.starProjection_apply_mem f)]
  · intro f
    change guoModeInteraction ξ δ (modeMacroSpace.starProjection f) ∈ modeMacroSpace
    exact guoModeInteraction_mem ξ δ (modeMacroSpace.starProjection f)
  · simpa only [RCLike.re_to_real] using guoMode_macro_coercive ξ hδ

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity
