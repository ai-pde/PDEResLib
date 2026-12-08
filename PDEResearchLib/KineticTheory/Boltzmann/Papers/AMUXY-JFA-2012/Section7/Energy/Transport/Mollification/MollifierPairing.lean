import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.SpatialMollifier
import PDEResearchLib.Toolkit.MeasureTheory.Convolution.Mollifier

/-! # Testing spatial convolutions on the collision graph

This file proves the differentiability of mollified fields in position. For `η` a compactly
supported `C¹` kernel, the translation orbit `x ↦ τ_x (η * u)` of a convolution is differentiable in
`B⁰`. Its derivative at zero is minus the convolution with `∂_e η`. So after mollification the
transport `v·∇ₓ` falls on the kernel, which is the mechanism behind the regularized transport of
`TransportRegularization.lean`. Translations are also unitary on the pivot.

## Main results

* `inner_positionShiftLp`, `inner_plainPositionShift`: `τ_h* = τ_{-h}`.
* `plainPositionShift_positionConvolution`: the orbit is a Bochner convolution with the reflected
  kernel.
* `fderiv_plainPositionShift_positionConvolution_zero`: the derivative of the orbit at zero.

## Implementation notes

`plainPositionShift_positionConvolution` writes the orbit of `η * u` as the Bochner convolution of
the reflected kernel with the continuous orbit `y ↦ τ_y u`. Differentiating a convolution only
differentiates the kernel, which is why one derivative of the compactly supported kernel suffices.
-/

open Filter MeasureTheory MeasureTheory.Measure PDEResLib
open scoped ContDiff Convolution RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2

/-- Position translation and its inverse are adjoints on the phase pivot. It is the change of
variables `x ↦ x + h`. -/
theorem inner_positionShiftLp (h : V) (u v : H) :
    ⟪positionShiftLp (volume : Measure V) h u, v⟫ =
      ⟪u, positionShiftLp (volume : Measure V) (-h) v⟫ := by
  have hforward := shiftPosition_measurePreserving (volume : Measure V) h
  have hbackward := shiftPosition_measurePreserving (volume : Measure V) (-h)
  have he : MeasurableEmbedding (shiftPosition (-h) : Phase → Phase) := by
    rw [show (shiftPosition (-h) : Phase → Phase) = (fun z => z + (h, 0)) from
      funext fun z => by
        rcases z with ⟨a, b⟩
        simp [shiftPosition, Prod.mk_add_mk]]
    exact (MeasurableEquiv.addRight (h, 0)).measurableEmbedding
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z : Phase, u (shiftPosition h z) * v z := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving u hforward] with z hz
      have he := hz
      change ((positionShiftLp (volume : Measure V) h u : H) : Phase → ℝ) z =
        u (shiftPosition h z) at he
      rw [Real.inner_apply, he]
    _ = ∫ z : Phase, u z * v (shiftPosition (-h) z) := by
      have ha := hbackward.integral_comp he (fun z : Phase => u (shiftPosition h z) * v z)
      refine ha.symm.trans ?_
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        simp only [shiftPosition, sub_neg_eq_add, add_sub_cancel_right]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving v hbackward] with z hz
      rw [Real.inner_apply]
      change ((positionShiftLp (volume : Measure V) (-h) v : H) : Phase → ℝ) z =
        v (shiftPosition (-h) z) at hz
      rw [hz]

/-- Graph translations by `h` and `-h` are adjoint for the `L²` pairing. -/
theorem inner_plainPositionShift {K : CollisionKernel 3} (h : V) (u v : W K) :
    ⟪J K (plainPositionShift K h u), J K v⟫ = ⟪J K u, J K (plainPositionShift K (-h) v)⟫ := by
  rw [plainFieldL2_plainPositionShift, plainFieldL2_plainPositionShift, inner_positionShiftLp]

/-- A position convolution commutes with the shift group. Its orbit is a Bochner convolution with
the reflected kernel. -/
theorem plainPositionShift_positionConvolution {K : CollisionKernel 3} {η : V → ℝ}
    (hη : Integrable η volume) (u : W K) (x : V) :
    plainPositionShift K x (positionConvolution K η hη u) =
      ((fun y => η (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => plainPositionShift K y u)) x := by
  rw [positionConvolution_apply]
  change (plainPositionShift K x).toContinuousLinearMap (∫ h, η h • plainPositionShift K h u) = _
  rw [← (plainPositionShift K x).toContinuousLinearMap.integral_comp_comm
    (integrable_positionConvolution hη u), MeasureTheory.convolution_lsmul]
  simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, ← plainPositionShift_add]
  have h := (measurePreserving_neg (volume : Measure V)).integral_comp'
    (f := MeasurableEquiv.neg V) (g := fun y => η (-y) • plainPositionShift K (x - y) u)
  simpa only [MeasurableEquiv.neg_apply, neg_neg, sub_neg_eq_add] using h

/-- Bochner averaging of translations gives the spatial derivatives by differentiating only the
compactly supported kernel. The orbit is the Bochner convolution of the reflected `C¹` kernel with
the continuous orbit `y ↦ τ_y u` (`plainPositionShift_positionConvolution`), and such a convolution
is differentiable. -/
theorem differentiable_plainPositionShift_positionConvolution {K : CollisionKernel 3}
    {η : V → ℝ} (hη : Integrable η volume) (hη₁ : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (u : W K) :
    Differentiable ℝ (fun x => plainPositionShift K x (positionConvolution K η hη u)) := by
  simp_rw [plainPositionShift_positionConvolution hη u]
  have hc : HasCompactSupport (fun y : V => η (-y)) :=
    hηc.comp_homeomorph (Homeomorph.neg V)
  have hd := hη₁.comp (contDiff_neg : ContDiff ℝ 1 (fun y : V => -y))
  intro x
  exact (hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hd
    (continuous_plainPositionShift u).locallyIntegrable x).differentiableAt

/-- Each spatial derivative of a compactly supported `C¹` kernel is integrable, so its convolution
acts on the same collision graph. -/
theorem integrable_positionKernelDeriv {η : V → ℝ} (hη₁ : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (e : V) :
    Integrable (fun y => fderiv ℝ η y e) volume := by
  have h := (hη₁.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))
  exact h.integrable_of_hasCompactSupport
    ((hηc.fderiv (𝕜 := ℝ)).comp_left (g := fun A : V →L[ℝ] ℝ => A e) rfl)

/-- Differentiate the translation orbit of a spatial convolution at zero. The sign is negative
because a positive shift acts by `x - h`. -/
theorem fderiv_plainPositionShift_positionConvolution_zero {K : CollisionKernel 3}
    {η : V → ℝ} (hη : Integrable η volume) (hη₁ : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (u : W K) (e : V) :
    fderiv ℝ (fun x => plainPositionShift K x (positionConvolution K η hη u)) 0 e =
      -positionConvolution K (fun y => fderiv ℝ η y e)
        (integrable_positionKernelDeriv hη₁ hηc e) u := by
  simp_rw [plainPositionShift_positionConvolution hη u]
  have hc : HasCompactSupport (fun y : V => η (-y)) := hηc.comp_homeomorph (Homeomorph.neg V)
  have hd : ContDiff ℝ 1 (fun y : V => η (-y)) := hη₁.comp contDiff_neg
  change fderiv ℝ ((fun y : V => η (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun y => plainPositionShift K y u)) 0 e = _
  rw [fderiv_convolution_lsmul_apply_of_hasCompactSupport (μ := volume) hd hc
    (continuous_plainPositionShift u).locallyIntegrable 0 e, convolution_lsmul,
    positionConvolution_apply]
  have hE (y : V) : fderiv ℝ (fun y : V => η (-y)) y e = -fderiv ℝ η (-y) e := by
    have h := ((hη₁.differentiable one_ne_zero (-y)).hasFDerivAt.comp y
      (ContinuousLinearMap.id ℝ V).hasFDerivAt.neg)
    change HasFDerivAt (fun y => η (-y)) _ y at h
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  simp_rw [hE, zero_sub, neg_smul, integral_neg]
  congr 1
  have he := (measurePreserving_neg (volume : Measure V)).integral_comp'
    (f := MeasurableEquiv.neg V) (g := fun y => fderiv ℝ η y e • plainPositionShift K y u)
  exact he

end KineticTheory.Boltzmann.AMUXY.JFA
