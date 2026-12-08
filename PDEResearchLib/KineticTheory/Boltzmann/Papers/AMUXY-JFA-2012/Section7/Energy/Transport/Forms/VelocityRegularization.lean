import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Mollification.ConvolutionSymmetry
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.VelocityMultiplier

/-! # Bounded velocity multipliers for the regularized transport

After a velocity cutoff, the transport coefficient `vᵢ χ_n(v)` is a bounded multiplier. Velocity
multipliers commute with position translations, hence with spatial mollification. They are
self-adjoint on `L²(ℝ⁶)`. These are the algebraic facts used to show that the regularized transport
has zero diagonal (`TransportRegularization.lean`).

## Main definitions and results

* `phaseVelocityCutoffL2_shift`, `inner_phaseVelocityCutoffL2`: the cutoff commutes with
  translations and is self-adjoint.
* `phaseVelocityTransportL2`: multiplication by `vᵢ χ_n(v)`, with the same properties.
* `compactVelocityCutoff`, `plainVelocityCutoff_smoothGraphLinear`: the cutoff on compact tests.

## Implementation notes

The cutoff and the truncated coefficient are multipliers by functions of `v` alone. All the
identities here are pointwise identities of multipliers on `L²(ℝ⁶)`. Commutation with position
translation follows from `mulL2_positionShift`.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "X" => smoothCollisionCore
local notation "J" => plainFieldL2
local notation "τ" => positionShiftLp (E := ℝ) (volume : Measure V)

/-! ### The velocity cutoff on the pivot -/

/-- A multiplier that does not depend on position commutes with position translation on `L²`. -/
private theorem mulL2_positionShift {m : Phase → ℝ} (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : ∀ z, ‖m z‖ ≤ C) (hShift : ∀ y z, m (shiftPosition y z) = m z)
    (y : V) (u : H) :
    C0Semigroup.mulL2 m hm C hC (τ y u) = τ y (C0Semigroup.mulL2 m hm C hC u) := by
  apply Lp.ext
  let M := C0Semigroup.mulL2 m hm C hC
  let hp := shiftPosition_measurePreserving (volume : Measure V) y
  have h₁ := C0Semigroup.coeFn_mulL2 m hm C hC (τ y u)
  have h₂ := Lp.coeFn_compMeasurePreserving u hp
  have h₃ := Lp.coeFn_compMeasurePreserving (M u) hp
  have h₄ := hp.quasiMeasurePreserving.ae_eq_comp (C0Semigroup.coeFn_mulL2 m hm C hC u)
  filter_upwards [h₁, h₂, h₃, h₄] with z hz₁ hz₂ hz₃ hz₄
  change M (τ y u) z = m z * τ y u z at hz₁
  change τ y u z = u (shiftPosition y z) at hz₂
  change τ y (M u) z = M u (shiftPosition y z) at hz₃
  change M u (shiftPosition y z) = m (shiftPosition y z) * u (shiftPosition y z) at hz₄
  rw [hz₁, hz₂, hz₃, hz₄, hShift]

/-- The expanding velocity cutoff commutes with position translation. -/
theorem phaseVelocityCutoffL2_shift (n : ℕ) (y : V) (u : H) :
    phaseVelocityCutoffL2 n (τ y u) = τ y (phaseVelocityCutoffL2 n u) :=
  mulL2_positionShift _ _ _ (fun _ _ => rfl) y u

/-- The velocity cutoff is self-adjoint on `L²(ℝ⁶)`. -/
theorem inner_phaseVelocityCutoffL2 (n : ℕ) (u v : H) :
    ⟪phaseVelocityCutoffL2 n u, v⟫ = ⟪u, phaseVelocityCutoffL2 n v⟫ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_mulL2 _ _ _ _) u v

/-! ### The truncated transport coefficient `vᵢ χ_n(v)` -/

/-- `vᵢ χ_n(v)` is bounded for each fixed `n`. -/
private theorem exists_velocityCutoffCoordinate_bound (n : ℕ) (i : Fin 3) :
    ∃ C : ℝ, ∀ z : Phase, ‖z.2 i * velocityCutoff n z‖ ≤ C := by
  obtain ⟨S, hS, hZero⟩ := velocityCutoff_eq_zero_of_notMem n
  let f (v : V) := v i * velocityCutoff n (0, v)
  have hf : Continuous f := (EuclideanSpace.proj i).continuous.mul
    ((contDiff_velocityCutoff n).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨C, hBound⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : z.2 ∈ S
  · exact (hBound z.2 hz).trans (le_max_left ..)
  · rw [hZero z hz, mul_zero, norm_zero]
    exact le_max_right ..

/-- Multiplication by one velocity coordinate times the cutoff, `vᵢ χ_n(v)`, is bounded on the
ordinary phase pivot. -/
def phaseVelocityTransportL2 (n : ℕ) (i : Fin 3) : H →L[ℝ] H :=
  C0Semigroup.mulL2 (fun z : Phase => z.2 i * velocityCutoff n z)
    (((EuclideanSpace.proj i).continuous.comp continuous_snd).mul
      (contDiff_velocityCutoff n).continuous).aestronglyMeasurable
    (exists_velocityCutoffCoordinate_bound n i).choose
    (exists_velocityCutoffCoordinate_bound n i).choose_spec

/-- Pointwise a.e. formula for `phaseVelocityTransportL2`. -/
theorem phaseVelocityTransportL2_ae (n : ℕ) (i : Fin 3) (u : H) :
    (phaseVelocityTransportL2 n i u : Phase → ℝ) =ᵐ[volume]
      fun z => z.2 i * velocityCutoff n z * u z :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ u

/-- The truncated transport coefficient commutes with position translation. -/
theorem phaseVelocityTransportL2_shift (n : ℕ) (i : Fin 3) (y : V) (u : H) :
    phaseVelocityTransportL2 n i (τ y u) = τ y (phaseVelocityTransportL2 n i u) :=
  mulL2_positionShift _ _ _ (fun _ _ => rfl) y u

/-- The truncated transport coefficient is self-adjoint on `L²(ℝ⁶)`. -/
theorem inner_phaseVelocityTransportL2 (n : ℕ) (i : Fin 3) (u v : H) :
    ⟪phaseVelocityTransportL2 n i u, v⟫ = ⟪u, phaseVelocityTransportL2 n i v⟫ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_mulL2 _ _ _ _) u v

/-- The truncated transport coefficient commutes with the velocity cutoff. -/
theorem phaseVelocityTransportL2_cutoff_comm (n : ℕ) (i : Fin 3) (u : H) :
    phaseVelocityTransportL2 n i (phaseVelocityCutoffL2 n u) =
      phaseVelocityCutoffL2 n (phaseVelocityTransportL2 n i u) := by
  apply Lp.ext
  filter_upwards [phaseVelocityTransportL2_ae n i (phaseVelocityCutoffL2 n u),
    phaseVelocityCutoffL2_apply_ae n (phaseVelocityTransportL2 n i u),
    phaseVelocityTransportL2_ae n i u, phaseVelocityCutoffL2_apply_ae n u] with z h₁ h₂ h₃ h₄
  simp only [Pi.mul_apply] at h₂ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

/-! ### Action on compact tests -/

/-- Multiplication by the velocity cutoff preserves compact smooth tests. -/
def compactVelocityCutoff (n : ℕ) (φ : X) : X :=
  ⟨velocityCutoff n * φ.val, (contDiff_velocityCutoff n).mul φ.property.1,
    φ.property.2.mul_left⟩

/-- The velocity cutoff has the same action on functions and on the compact smooth tests embedded in
the collision graph. -/
theorem plainVelocityCutoff_smoothGraphLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (n : ℕ) (φ : X) :
    plainVelocityCutoff hK n (hK.smoothGraphLinear 0 0 0 φ) =
      hK.smoothGraphLinear 0 0 0 (compactVelocityCutoff n φ) := by
  apply plainFieldL2_injective K
  apply Lp.ext
  simp only [plainFieldL2_representative]
  exact ((plainVelocityCutoff_representative hK n (hK.smoothGraphLinear 0 0 0 φ)).trans
    (EventuallyEq.rfl.mul (hK.smoothGraphLinear_spec 0 0 0 φ).1)).trans
    (hK.smoothGraphLinear_spec 0 0 0 (compactVelocityCutoff n φ)).1.symm

end KineticTheory.Boltzmann.AMUXY.JFA
