import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.ModeCoercivity
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.ModeMicroscopicWeight

/-! # The Guo interaction as a hypocoercive compensator for the Boltzmann mode -/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

/-- The seven compensator conditions for the Guo interaction of JFA (6.8), on each Boltzmann
transport mode with a nonpositive microscopic velocity exponent. -/
theorem mode_isHypocoerciveCompensator (ξ : Vel 3) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ) (hp : p ≤ 0) :
    (modeTransport ξ).IsHypocoerciveCompensator modeMacroSpace (modeMicroscopicSeminorm p hp)
      (modeMicro ξ δ) (modeMacro ξ δ) ‖modeInteraction ξ δ‖
      (‖weightedModeMacroTransport ξ (-p)‖ * ‖weightedModeInteraction ξ δ p‖)
      (‖weightedModeMacroTransport ξ 0‖ * ‖weightedModeInteraction ξ δ p‖)
      (modeRate ξ δ) := by
  let A := modeMicro ξ δ
  let C := modeMacro ξ δ
  let m := modeMicroscopicSeminorm p hp
  have hAM (f : VelocityMode) : A f ∈ modeMacroSpace := modeInteraction_mem ξ δ _
  have hAD (f : VelocityMode) : A f ∈ (modeTransport ξ).domain :=
    modeMacroSpace_le_transportDomain ξ (hAM f)
  refine ⟨hAM, hAD, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [RCLike.re_to_real, RCLike.re_to_real, ← inner_add_left, ← add_apply,
      modeMicro_add_macro, ← Real.norm_eq_abs]
    simpa only [mul_assoc, ← pow_two] using
      (norm_inner_le_norm (modeInteraction ξ δ f) f).trans
        (mul_le_mul_of_nonneg_right ((modeInteraction ξ δ).le_opNorm f) (norm_nonneg _))
  · intro f
    rw [RCLike.re_to_real]
    have h := inner_modeMacroTransport_le ξ p hp ⟨A f, hAD f⟩ (hAM f) f
    have hA := norm_modeMicro_le ξ δ p hp f
    have hμ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (norm_nonneg (weightedModeMacroTransport ξ (-p))))
      (apply_nonneg m f)
    have hP := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (norm_nonneg (weightedModeMacroTransport ξ 0)))
      (norm_nonneg (modeMacroSpace.starProjection f))
    exact h.trans ((add_le_add hμ hP).trans_eq (by ring))
  · intro f
    let P := modeMacroSpace.starProjection
    change modeInteraction ξ δ (P (P f)) = modeInteraction ξ δ (P f)
    rw [Submodule.starProjection_eq_self_iff.mpr (modeMacroSpace.starProjection_apply_mem f)]
  · intro f
    change modeInteraction ξ δ (modeMacroSpace.starProjection f) ∈ modeMacroSpace
    exact modeInteraction_mem ξ δ (modeMacroSpace.starProjection f)
  · simpa only [RCLike.re_to_real] using mode_macro_coercive ξ hδ

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity
