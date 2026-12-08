import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.CompactConvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.TransportDerivative

/-! # Transport differentiates the spatial convolution kernel

On compact tests, `v·∇ₓ (η * φ) = ∑ᵢ vᵢ (∂ᵢ η) * φ`: the position derivative of the convolution
falls on the kernel. This identifies the bounded regularized transport of
`TransportRegularization.lean` with the transport of the regularized test.

## Main result

* `phaseTransportCore_compactPositionConvolution`.

## Implementation notes

On each velocity slice this is Mathlib's formula for the derivative of a convolution with a
compactly supported `C¹` kernel (`fderiv_convolution_lsmul_apply_of_hasCompactSupport`). The
transport coefficient `vᵢ` is untouched.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff Convolution

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "X" => smoothCollisionCore

/-- The derivative of a compact test in a spatial direction, computed on a position slice, is the
corresponding phase partial derivative. -/
private theorem fderiv_positionSlice (φ : X) (z : Phase) (i : Fin 3) :
    fderiv ℝ (fun x : V => φ.val (x, z.2)) z.1 (EuclideanSpace.single i 1) =
      smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z := by
  let L : V →L[ℝ] Phase := (ContinuousLinearMap.id ℝ V).prod 0
  have hL : HasFDerivAt (fun x : V => (x, z.2)) L z.1 := by
    exact (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hd := ((φ.property.1.differentiable (by simp) z).hasFDerivAt.comp z.1 hL)
  change HasFDerivAt (fun x => φ.val (x, z.2)) _ z.1 at hd
  rw [hd.fderiv]
  have h := fderiv_smoothPhaseDerivatives φ.property.1 0 (.inl i) z
  rw [smoothPhaseDerivatives_zero, zero_add] at h
  exact h

/-- On compact tests, the position derivative of the convolution falls on the kernel. This is the
transport derivative used in energy testing. -/
theorem phaseTransportCore_compactPositionConvolution (η : V → ℝ)
    (hη : Integrable η volume) (hη₁ : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (φ : X) (z : Phase) :
    (phaseTransportCore (compactPositionConvolution η hη hηc φ) : Phase → ℝ) z =
      ∑ i : Fin 3, z.2 i * ∫ y, fderiv ℝ η y (EuclideanSpace.single i 1) *
        φ.val (shiftPosition y z) := by
  rw [phaseTransportCore_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (z.2 i * ·) ?_
  rw [← fderiv_positionSlice]
  let f (x : V) := φ.val (x, z.2)
  have hfc : Continuous f := φ.property.1.continuous.comp (continuous_id.prodMk continuous_const)
  change fderiv ℝ (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z.1
    (EuclideanSpace.single i 1) = _
  rw [fderiv_convolution_lsmul_apply_of_hasCompactSupport hη₁ hηc hfc.locallyIntegrable]
  rfl

end KineticTheory.Boltzmann.AMUXY.JFA
