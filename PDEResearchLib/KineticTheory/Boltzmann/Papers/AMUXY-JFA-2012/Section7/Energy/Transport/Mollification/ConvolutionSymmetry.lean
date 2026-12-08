import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.MollifierPairing

/-! # Adjoints and commutation for position convolution on phase L²

This file proves algebraic properties of `positionConvolutionL2` on the phase pivot. Convolution
commutes with translations, with any operator that commutes with translations (such as velocity
multipliers), and with other convolutions. Its adjoint is convolution with the reflected kernel.
Even kernels give self-adjoint operators. Their derivatives are odd and give skew-adjoint operators,
which is why the regularized transport has zero diagonal.

## Main results

* `map_positionConvolutionL2`, `positionConvolutionL2_shift`, `positionConvolutionL2_comm`.
* `inner_positionConvolutionL2`, `inner_positionConvolutionL2_even`,
  `inner_positionConvolutionL2_odd`, `fderiv_positionKernel_neg`.

## Implementation notes

The convolution is the Bochner integral `η * u = ∫ η(y) τ_y u dy`. The statements are derived from
this formula and from the translation identities `τ_y τ_z = τ_{y+z}` and `τ_y* = τ_{-y}`
(`positionShiftLp_add`, `inner_positionShiftLp`).
-/

open Filter MeasureTheory MeasureTheory.Measure PDEResLib
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "τ" => positionShiftLp (volume : Measure V)

/-! ### Commutation with translations and with other convolutions -/

/-- A bounded map commuting with each position translation also commutes with the position
convolution. -/
theorem map_positionConvolutionL2 {η : V → ℝ} (hη : Integrable η volume)
    (M : H →L[ℝ] H) (hM : ∀ y u, M (τ y u) = τ y (M u)) (u : H) :
    M (positionConvolutionL2 η hη u) = positionConvolutionL2 η hη (M u) := by
  rw [positionConvolutionL2_apply, positionConvolutionL2_apply,
    ← M.integral_comp_comm (integrable_positionConvolutionL2 hη u)]
  simp only [map_smul, hM]

/-- Position convolution commutes with position translation. -/
theorem positionConvolutionL2_shift {η : V → ℝ} (hη : Integrable η volume)
    (y : V) (u : H) :
    positionConvolutionL2 η hη (τ y u) = τ y (positionConvolutionL2 η hη u) := by
  symm
  apply map_positionConvolutionL2 hη (τ y).toContinuousLinearMap
  intro x u
  change τ y (τ x u) = τ x (τ y u)
  rw [← positionShiftLp_add volume y x, ← positionShiftLp_add volume x y, add_comm y x]

/-- Position convolutions commute, as a consequence of translation commutation and the Bochner
integral formula. -/
theorem positionConvolutionL2_comm {η κ : V → ℝ}
    (hη : Integrable η volume) (hκ : Integrable κ volume) (u : H) :
    positionConvolutionL2 η hη (positionConvolutionL2 κ hκ u) =
      positionConvolutionL2 κ hκ (positionConvolutionL2 η hη u) :=
  map_positionConvolutionL2 hκ _ (positionConvolutionL2_shift hη) u

/-! ### Adjoints -/

/-- The adjoint of a convolution is the convolution with its reflected kernel. -/
theorem inner_positionConvolutionL2 {η : V → ℝ}
    (hη : Integrable η volume) (hη' : Integrable (fun y => η (-y)) volume) (u v : H) :
    ⟪positionConvolutionL2 η hη u, v⟫ = ⟪u, positionConvolutionL2 _ hη' v⟫ := by
  let L := (innerSL ℝ).flip v
  let R := innerSL ℝ u
  change L (positionConvolutionL2 η hη u) = R (positionConvolutionL2 _ hη' v)
  rw [positionConvolutionL2_apply, positionConvolutionL2_apply,
    ← L.integral_comp_comm (integrable_positionConvolutionL2 hη u),
    ← R.integral_comp_comm (integrable_positionConvolutionL2 hη' v)]
  have hp := (measurePreserving_neg (volume : Measure V)).integral_comp'
    (f := MeasurableEquiv.neg V) (g := fun y => η (-y) * ⟪u, τ y v⟫)
  simp only [map_smul, smul_eq_mul, L, R, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  calc
    _ = ∫ y : V, η y * ⟪u, τ (-y) v⟫ :=
      integral_congr_ae (ae_of_all _ fun y =>
        congrArg (η y * ·) (inner_positionShiftLp y u v))
    _ = _ := by simpa only [MeasurableEquiv.neg_apply, neg_neg] using hp

/-- Convolution with an even kernel is self-adjoint. -/
theorem inner_positionConvolutionL2_even {η : V → ℝ} (hη : Integrable η volume)
    (he : ∀ y, η (-y) = η y) (u v : H) :
    ⟪positionConvolutionL2 η hη u, v⟫ = ⟪u, positionConvolutionL2 η hη v⟫ := by
  have hη' : Integrable (fun y => η (-y)) volume :=
    (measurePreserving_neg (volume : Measure V)).integrable_comp_of_integrable hη
  rw [inner_positionConvolutionL2 hη hη', positionConvolutionL2_apply hη' v,
    positionConvolutionL2_apply hη v]
  simp only [he]

/-- Convolution with an odd kernel is skew-adjoint. -/
theorem inner_positionConvolutionL2_odd {η : V → ℝ} (hη : Integrable η volume)
    (he : ∀ y, η (-y) = -η y) (u v : H) :
    ⟪positionConvolutionL2 η hη u, v⟫ = -⟪u, positionConvolutionL2 η hη v⟫ := by
  have hη' : Integrable (fun y => η (-y)) volume :=
    (measurePreserving_neg (volume : Measure V)).integrable_comp_of_integrable hη
  rw [inner_positionConvolutionL2 hη hη', positionConvolutionL2_apply hη' v,
    positionConvolutionL2_apply hη v]
  simp only [he, neg_smul, integral_neg, inner_neg_right]

/-- The directional derivative of an even smooth kernel is odd. -/
theorem fderiv_positionKernel_neg {η : V → ℝ} (hη : Differentiable ℝ η)
    (he : ∀ y, η (-y) = η y) (y e : V) :
    fderiv ℝ η (-y) e = -fderiv ℝ η y e := by
  have hd := ((hη (-y)).hasFDerivAt.comp y (ContinuousLinearMap.id ℝ V).hasFDerivAt.neg)
  have hfun : η ∘ (Neg.neg : V → V) = η := funext he
  rw [hfun] at hd
  have h := congrArg (fun L : V →L[ℝ] ℝ => L e) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h
  rw [h, neg_neg]

end KineticTheory.Boltzmann.AMUXY.JFA
