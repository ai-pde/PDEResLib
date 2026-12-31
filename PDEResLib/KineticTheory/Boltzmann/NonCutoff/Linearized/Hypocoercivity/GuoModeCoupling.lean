import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.Hypocoercivity.GuoModeInstance

/-! # Bounds on the Guo correction of microscopic transport -/

open MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff.Hypocoercivity

open KineticTheory.Boltzmann.Hypocoercivity

/-- Move transport onto a Gaussian test when the input is microscopic. -/
theorem weightedModeMoment_speed (ξ : Vel 3) (p : ℝ) (hp : p ≤ 0)
    (ψ : 𝓢(Vel 3, ℝ)) (f : (modeSpeedOp ξ).domain) :
    weightedModeMoment p (modeSpeedSchwartz ξ ψ) (modeVelocityWeight p hp f) =
      ⟪ψ.toLp 2 volume, modeSpeedOp ξ f⟫ := by
  rw [weightedModeMoment, innerSL_apply_apply, inner_weightedSchwartz_modeWeight,
    ← modeSpeedOp_schwartz]
  exact inner_modeSpeedOp_eq ξ ⟨ψ.toLp 2 volume, schwartz_mem_modeSpeedDomain ξ ψ⟩ f

/-- The Guo correction of transport, with the test-side multiplier and inverse weight
included in the Gaussian moments. -/
def guoWeightedTransportRows (ξ : Vel 3) (δ p : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  let V := guoVelocityInteractionOf
    (fun i ↦ weightedModeMoment p (modeSpeedSchwartz ξ (macroMomentDual i))) ξ δ
  (WithLp.prodContinuousLinearEquiv 2 ℝ ModeVelocity ModeVelocity).symm.toContinuousLinearMap.comp
    ((V.comp (WithLp.fstL 2 ℝ ModeVelocity ModeVelocity)).prod
      (V.comp (WithLp.sndL 2 ℝ ModeVelocity ModeVelocity)))

/-- The weighted transport rows applied to a weighted mode give the interaction with the transport
term. -/
theorem guoWeightedTransportRows_apply (ξ : Vel 3) (δ p : ℝ) (hp : p ≤ 0)
    (f : (modeTransport ξ).domain) :
    guoWeightedTransportRows ξ δ p (modePairWeight p hp f) =
      guoModeInteraction ξ δ (modeTransport ξ f) := by
  let x : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).fst, f.property.1⟩
  let y : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).snd, f.property.2⟩
  let V := guoVelocityInteractionOf
    (fun i ↦ weightedModeMoment p (modeSpeedSchwartz ξ (macroMomentDual i))) ξ δ
  have h (g : (modeSpeedOp ξ).domain) :
      V (modeVelocityWeight p hp g) = guoVelocityInteraction ξ δ (modeSpeedOp ξ g) :=
    guoVelocityInteractionOf_apply_eq
      (fun i ↦ weightedModeMoment_speed ξ p hp (macroMomentDual i) g) ξ δ
  rw [guoModeInteraction_apply]
  change WithLp.toLp 2 (V (modeVelocityWeight p hp x), V (modeVelocityWeight p hp y)) =
    WithLp.toLp 2 (guoVelocityInteraction ξ δ (modeSpeedOp ξ x),
      -guoVelocityInteraction ξ δ (-modeSpeedOp ξ y))
  rw [h x, h y, map_neg, neg_neg]

/-- The macroscopic projection of transport, similarly factored through the weighted input. -/
def weightedMacroProjectionTransport (ξ : Vel 3) (p : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  -modeRotatePair (∑ i : HydroIdx 3,
    (weightedModeMoment p (modeSpeedSchwartz ξ (macroBasisSchwartz i))).smulRight (macroBasisL2 i))

/-- The weighted macroscopic transport applied to a weighted mode is the projection of the transport
term. -/
theorem weightedMacroProjectionTransport_apply (ξ : Vel 3) (p : ℝ) (hp : p ≤ 0)
    (f : (modeTransport ξ).domain) :
    weightedMacroProjectionTransport ξ p (modePairWeight p hp f) =
      modeMacroSpace.starProjection (modeTransport ξ f) := by
  let x : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).fst, f.property.1⟩
  let y : (modeSpeedOp ξ).domain := ⟨(f : VelocityMode).snd, f.property.2⟩
  let V := ∑ i : HydroIdx 3, (weightedModeMoment p
    (modeSpeedSchwartz ξ (macroBasisSchwartz i))).smulRight (macroBasisL2 i)
  have h (g : (modeSpeedOp ξ).domain) :
      V (modeVelocityWeight p hp g) = modeMacroVelocity.starProjection (modeSpeedOp ξ g) := by
    rw [modeMacroVelocity_starProjection, velocityMacroProjection_apply]
    simp only [V, sum_apply, ContinuousLinearMap.smulRight_apply, weightedModeMoment_speed,
      macroBasisL2]
  simp only [weightedMacroProjectionTransport, neg_apply, modeRotatePair_apply,
    modeMacroSpace_starProjection, ← WithLp.toLp_neg, modePairWeight_apply, Prod.neg_mk, neg_neg]
  change WithLp.toLp 2 (-V (modeVelocityWeight p hp y), V (modeVelocityWeight p hp x)) =
    WithLp.toLp 2 (modeMacroVelocity.starProjection (-modeSpeedOp ξ y),
      modeMacroVelocity.starProjection (modeSpeedOp ξ x))
  rw [h y, h x, map_neg]

/-- The adjoint of the macroscopic operator only sees the macroscopic part. -/
private theorem adjoint_guoModeMacro_comp_proj (ξ : Vel 3) (δ : ℝ) (g : VelocityMode) :
    ContinuousLinearMap.adjoint (guoModeMacro ξ δ) (modeMacroSpace.starProjection g) =
      ContinuousLinearMap.adjoint (guoModeMacro ξ δ) g := by
  apply ext_inner_right ℝ
  intro f
  simp only [ContinuousLinearMap.adjoint_inner_left]
  let y := guoModeMacro ξ δ f
  change ⟪modeMacroSpace.starProjection g, y⟫ = ⟪g, y⟫
  calc
    _ = ⟪y, modeMacroSpace.starProjection g⟫ := real_inner_comm _ _
    _ = ⟪y, g⟫ :=
      modeMacroSpace.inner_starProjection_eq_of_mem_left (guoModeInteraction_mem ξ δ _) g
    _ = _ := real_inner_comm _ _

/-- The full microscopic transport remainder in the abstract dissipation bound. -/
theorem exists_guoModeTransportCoupling_le (ξ : Vel 3) (δ p : ℝ) (hp : p ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (modeTransport ξ).domain,
      let P := modeMacroSpace.starProjection
      let g := modeTransport ξ f -
        modeTransport ξ ⟨P f, modeMacroSpace_le_transportDomain ξ
          (modeMacroSpace.starProjection_apply_mem f)⟩
      ‖guoModeMicro ξ δ g‖ + ‖(guoModeMacro ξ δ + (guoModeMacro ξ δ).adjoint) g‖ ≤
        C * modeMicroscopicSeminorm p hp f := by
  let C := guoModeInteraction ξ δ
  let B := guoModeMacro ξ δ + (guoModeMacro ξ δ).adjoint
  let P := modeMacroSpace.starProjection
  let R := guoWeightedTransportRows ξ δ p
  let S := weightedMacroProjectionTransport ξ p
  refine ⟨‖R‖ + (‖C‖ + ‖B‖) * ‖S‖, by positivity, fun f ↦ ?_⟩
  dsimp only
  let z : (modeTransport ξ).domain :=
    f - ⟨P f, modeMacroSpace_le_transportDomain ξ (modeMacroSpace.starProjection_apply_mem f)⟩
  let g := modeTransport ξ z
  let h := modeMicroscopicSeminorm p hp (f : VelocityMode)
  have hT : modeTransport ξ f - modeTransport ξ
      ⟨P f, modeMacroSpace_le_transportDomain ξ (modeMacroSpace.starProjection_apply_mem f)⟩ = g :=
    (map_sub (modeTransport ξ).toFun _ _).symm
  rw [hT]
  have hC : ‖C g‖ ≤ ‖R‖ * h := by
    change ‖guoModeInteraction ξ δ (modeTransport ξ z)‖ ≤ _
    rw [← guoWeightedTransportRows_apply ξ δ p hp z]
    exact R.le_opNorm _
  have hS : ‖P g‖ ≤ ‖S‖ * h := by
    change ‖modeMacroSpace.starProjection (modeTransport ξ z)‖ ≤ _
    rw [← weightedMacroProjectionTransport_apply ξ p hp z]
    exact S.le_opNorm _
  have hm : ‖guoModeMicro ξ δ g‖ ≤ ‖C g‖ + ‖C (P g)‖ := by
    change ‖C (g - P g)‖ ≤ _
    rw [map_sub]
    exact norm_sub_le _ _
  have hb : B (P g) = B g := by
    change guoModeMacro ξ δ (P g) + (guoModeMacro ξ δ).adjoint (P g) =
      guoModeMacro ξ δ g + (guoModeMacro ξ δ).adjoint g
    rw [show guoModeMacro ξ δ (P g) = guoModeMacro ξ δ g by
      change C (P (P g)) = C (P g)
      rw [show P (P g) = P g from
        Submodule.starProjection_eq_self_iff.mpr (modeMacroSpace.starProjection_apply_mem g)]]
    rw [show (guoModeMacro ξ δ).adjoint (P g) = (guoModeMacro ξ δ).adjoint g from
      adjoint_guoModeMacro_comp_proj ξ δ g]
  have hB : ‖B g‖ ≤ ‖B‖ * (‖S‖ * h) := (hb ▸ B.le_opNorm (P g)).trans
    (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  have hC' := (C.le_opNorm (P g)).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  calc
    _ ≤ (‖R‖ * h + ‖C‖ * (‖S‖ * h)) + ‖B‖ * (‖S‖ * h) :=
      add_le_add (hm.trans (add_le_add hC hC')) hB
    _ = _ := by ring

end KineticTheory.Boltzmann.NonCutoff.Hypocoercivity
