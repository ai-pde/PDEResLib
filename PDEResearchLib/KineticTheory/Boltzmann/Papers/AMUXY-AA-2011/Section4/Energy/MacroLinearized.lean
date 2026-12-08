import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedMomentSplit
/-! # Linearized cancellation on the fixed-weight macroscopic projection -/
open Filter MeasureTheory PDEResLib
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
/-- The two differentiated linearized forms cancel on the Gaussian macroscopic input, at
either test weight in (4.7) and (4.8). -/
theorem fixedLinearizedDerivative_macro_eq_zero {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (hℓ : 0 ≤ ℓ)
    (a : PhaseDerivativeIndex (derivativeOrders n n))
    (B : FixedCollisionInput → W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ i, ∀ f g : smoothCollisionCore, B i (fixedDissipationCore hK n ℓ f)
      (hK.smoothGraphLinear 0 0 0 g) = i.derivativeComponentCore hK a.val r f g)
    (u : W K n ℓ) (z : P K) :
    let q : W K n ℓ := weightedMacroPart hK (fun _ _ => hℓ) u
    B .first q z + B .second q z = 0 := by
  intro q
  refine (denseRange_plainCollisionCore hK).induction_on
    (p := fun z => B .first q z + B .second q z = 0) z
    (isClosed_eq ((B .first q).continuous.add (B .second q).continuous) continuous_const) ?_
  intro φ
  let x := spatialDissipationRestriction hK (fun _ _ => hℓ) u
  let f := x.toEnergy.representative
  let p := phaseMacroProjection f
  let ψ := weightedDerivativePhysicalCore a r φ
  have hf : Measurable f := by
    simpa only [f, rawSpatialField_eq_representative] using rawSpatialField_measurable x
  have hp : q.toEnergy.representative =ᵐ[volume] p :=
    (dissipationRestriction_representative hK _ _ q).symm.trans
      ((congrArg (fun v => v.toEnergy.representative)
        (spatialDissipationRestriction_weightedMacroPart hK (fun _ _ => hℓ) u)).eventuallyEq.trans
          (hK.exists_spatialMacroProjection_graph x).choose_spec.1)
  have hm := measurable_phaseMacroProjection hf
  have h (i : FixedCollisionInput) := fixedLinearizedDerivative_eq_physical hK hγ hℓ
    a i (B i) (hB i) q φ hm hp
  dsimp only at h
  rw [h .first, h .second, ← mul_add]
  let j := hK.smoothGraphLinear 0 0 0 ψ
  have hj := (hK.smoothGraphLinear_spec 0 0 0 ψ).1
  have hInt (i : FixedCollisionInput) := integrable_spatialPhysicalFixedPairing hK hγ i
    (fixedToPlain hK hℓ q) j hm ψ.property.1.continuous.measurable
    ((fixedToPlain_representative hK hℓ q).trans hp) hj
  have hZero : linearizedPhysicalSlot K .first p ψ + linearizedPhysicalSlot K .second p ψ = 0 := by
    unfold linearizedPhysicalSlot physicalPhaseCollision
    rw [← integral_add (hInt .first) (hInt .second), ← integral_zero]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      let H := smoothVelocitySlice ψ ψ.property.1 ψ.property.2 x
      have hH : (H : Vel 3 → ℝ) = fun v => ψ.val (x, v) :=
        funext (smoothVelocitySlice_apply ψ ψ.property.1 ψ.property.2 x)
      simpa only [hH, p, phaseMacroProjection, ← macroProjectionSchwartz_apply] using
        hK.collisionForm_linearized_macro_eq_zero (macroProjectionSchwartz (fun v => f (x, v))) H
          (macroProjectionSchwartz_apply _)
  rw [hZero, mul_zero]
end KineticTheory.Boltzmann.AMUXY.AA
