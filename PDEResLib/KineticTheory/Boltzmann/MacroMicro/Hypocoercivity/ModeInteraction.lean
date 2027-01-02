import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Hypocoercivity.ModeMacroscopic
import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.DualTests
import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Stress.MomentumStress

/-! # The mode of the Guo interaction functional in JFA (6.8) -/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.Hypocoercivity

/-- The dual basis moments of the thirteen Gaussian transport polynomials. -/
def modeDualMoment (i : MacroMomentIdx) : ModeVelocity →L[ℝ] ℝ :=
  innerSL ℝ ((macroMomentDual i).toLp 2 volume)

/-- The combination of moments that gives the `(i, j)` entry of the momentum stress. -/
private def modeStress {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : MacroMomentIdx → E →L[ℝ] ℝ) (i j : Fin 3) : E →L[ℝ] ℝ :=
  if j = i then 3 • r (macroDiagonalIdx i) -
    ∑ k, r (macroDiagonalIdx k)
  else if j = i + 1 then r (macroCyclicIdx i) else r (macroCyclicIdx j)

/-- The stress functional has the values of `macroMomentumStress`. -/
private theorem modeStress_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : MacroMomentIdx → E →L[ℝ] ℝ) (i j : Fin 3) (f : E) :
    modeStress r i j f = macroMomentumStress (fun k ↦ r k f) i j := by
  unfold modeStress macroMomentumStress
  split_ifs <;> simp [nsmul_eq_mul]

/-- The common first-order interaction multiplier after normalization of the mode energy. -/
def modeWeight (ξ : Vel 3) : ℝ := (1 + ‖ξ‖ ^ 2)⁻¹

/-- The weight of the mode at frequency `ξ` is positive. -/
theorem modeWeight_pos (ξ : Vel 3) : 0 < modeWeight ξ := by
  unfold modeWeight
  positivity

/-- The density, momentum stress and energy rows of the interaction, before the real-pair
rotation. The derivative in each row contributes its respective component of `ξ`. -/
def modeVelocityInteractionOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : MacroMomentIdx → E →L[ℝ] ℝ) (ξ : Vel 3) (δ : ℝ) : E →L[ℝ] ModeVelocity :=
  modeWeight ξ • (δ •
    (∑ j : Fin 3, ξ j • r (.linear j)).smulRight (modeMacroCoefficientVector .mass) +
    (∑ i : Fin 3, (∑ j, ξ j • modeStress r i j).smulRight (modeMacroCoefficientVector (.mom i))) +
    (∑ j : Fin 3, ξ j • r (.cubic j)).smulRight (modeMacroCoefficientVector .energy))

/-- The interaction depends only on the thirteen values of the input moments. -/
theorem modeVelocityInteractionOf_apply_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : MacroMomentIdx → E →L[ℝ] ℝ} {s : MacroMomentIdx → F →L[ℝ] ℝ}
    {f : E} {g : F} (h : ∀ i, r i f = s i g) (ξ : Vel 3) (δ : ℝ) :
    modeVelocityInteractionOf r ξ δ f = modeVelocityInteractionOf s ξ δ g := by
  simp only [modeVelocityInteractionOf, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, modeStress_apply, h]

/-- The scalar Guo interaction uses the dual Gaussian basis as its moment tests. -/
def modeVelocityInteraction (ξ : Vel 3) (δ : ℝ) : ModeVelocity →L[ℝ] ModeVelocity :=
  modeVelocityInteractionOf modeDualMoment ξ δ

/-- The scalar interaction takes values in the macroscopic space. -/
theorem modeVelocityInteraction_mem (ξ : Vel 3) (δ : ℝ) (f : ModeVelocity) :
    modeVelocityInteraction ξ δ f ∈ modeMacroVelocity := by
  simp only [modeVelocityInteraction, modeVelocityInteractionOf, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply]
  apply modeMacroVelocity.smul_mem
  apply modeMacroVelocity.add_mem
  · apply modeMacroVelocity.add_mem
    · exact modeMacroVelocity.smul_mem _ (modeMacroVelocity.smul_mem _
        (modeMacroCoefficientVector_mem .mass))
    · exact Submodule.sum_mem _ fun i _ ↦ modeMacroVelocity.smul_mem _
        (modeMacroCoefficientVector_mem (.mom i))
  · exact modeMacroVelocity.smul_mem _ (modeMacroCoefficientVector_mem .energy)

/-- The bilinear interaction on a scalar component is the three Gaussian moment rows. -/
theorem inner_modeVelocityInteraction (ξ : Vel 3) (δ : ℝ) (f g : ModeVelocity) :
    ⟪modeVelocityInteraction ξ δ f, g⟫ = modeWeight ξ * (
      δ * (∑ j, ξ j * modeDualMoment (.linear j) f) * modeMacroCoefficientCLM .mass g +
      (∑ i, (∑ j, ξ j * macroMomentumStress (fun k ↦ modeDualMoment k f) i j) *
        modeMacroCoefficientCLM (.mom i) g) +
      (∑ j, ξ j * modeDualMoment (.cubic j) f) * modeMacroCoefficientCLM .energy g) := by
  simp only [modeVelocityInteraction, modeVelocityInteractionOf, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, real_inner_smul_left, inner_add_left, sum_inner,
    modeMacroCoefficientCLM, innerSL_apply_apply, smul_eq_mul, modeStress_apply, mul_assoc]

/-- The rotation of a componentwise operator induced by the Fourier derivative. -/
def modeRotatePair (C : ModeVelocity →L[ℝ] ModeVelocity) : VelocityMode →L[ℝ] VelocityMode :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ModeVelocity ModeVelocity).symm.toContinuousLinearMap.comp
    ((C.comp (WithLp.sndL 2 ℝ ModeVelocity ModeVelocity)).prod
      (-(C.comp (WithLp.fstL 2 ℝ ModeVelocity ModeVelocity))))

/-- The rotated pair operator sends `(f₁, f₂)` to `(C f₂, -C f₁)`. -/
theorem modeRotatePair_apply (C : ModeVelocity →L[ℝ] ModeVelocity) (f : VelocityMode) :
    modeRotatePair C f = WithLp.toLp 2 (C f.snd, -C f.fst) := rfl

/-- The normalized Fourier mode of the spatial interaction bilinear form.
The real-pair rotation puts the Fourier derivative in the second argument of each row. -/
def modeInteraction (ξ : Vel 3) (δ : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  modeRotatePair (modeVelocityInteraction ξ δ)

/-- The interaction operator of a mode in terms of its velocity part. -/
theorem modeInteraction_apply (ξ : Vel 3) (δ : ℝ) (f : VelocityMode) :
    modeInteraction ξ δ f =
      WithLp.toLp 2 (modeVelocityInteraction ξ δ f.snd, -modeVelocityInteraction ξ δ f.fst) := rfl

/-- The normalized spatial rows pair the real moments with the negated imaginary
coefficient gradient and the imaginary moments with the real gradient. -/
theorem inner_modeInteraction (ξ : Vel 3) (δ : ℝ) (f g : VelocityMode) :
    ⟪modeInteraction ξ δ f, g⟫ =
      ⟪modeVelocityInteraction ξ δ f.snd, g.fst⟫ -
        ⟪modeVelocityInteraction ξ δ f.fst, g.snd⟫ := by
  rw [modeInteraction_apply, WithLp.prod_inner_apply]
  change ⟪modeVelocityInteraction ξ δ f.snd, g.fst⟫ +
    ⟪-modeVelocityInteraction ξ δ f.fst, g.snd⟫ = _
  rw [inner_neg_left, sub_eq_add_neg]

/-- The interaction operator takes values in the macroscopic space. -/
theorem modeInteraction_mem (ξ : Vel 3) (δ : ℝ) (f : VelocityMode) :
    modeInteraction ξ δ f ∈ modeMacroSpace := by
  rw [modeInteraction_apply]
  exact ⟨modeVelocityInteraction_mem ξ δ _, modeMacroVelocity.neg_mem
    (modeVelocityInteraction_mem ξ δ _)⟩

/-- The microscopic-input part of the Guo compensator. -/
def modeMicro (ξ : Vel 3) (δ : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  (modeInteraction ξ δ).comp (ContinuousLinearMap.id ℝ _ - modeMacroSpace.starProjection)

/-- The macroscopic-input part of the Guo compensator. -/
def modeMacro (ξ : Vel 3) (δ : ℝ) : VelocityMode →L[ℝ] VelocityMode :=
  (modeInteraction ξ δ).comp modeMacroSpace.starProjection

/-- The microscopic and macroscopic pieces recover the same interaction operator. -/
theorem modeMicro_add_macro (ξ : Vel 3) (δ : ℝ) :
    modeMicro ξ δ + modeMacro ξ δ = modeInteraction ξ δ := by
  ext f
  simp only [modeMicro, modeMacro, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, sub_add_cancel]

end KineticTheory.Boltzmann.Hypocoercivity
