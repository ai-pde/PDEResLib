import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.CollisionAgreement
/-! # Physical interpretation of the differentiated quadratic collision form -/
open Filter MeasureTheory PDEResLib
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => FixedDissipation
local notation "G" => fixedDissipationCore
local notation "Ix" => PhaseDerivativeIndex
/-- The undifferentiated field of the fixed-weight graph in the plain collision graph. -/
def fixedToPlain {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : W K n ℓ →L[ℝ] P K :=
  (spatialOrderZeroCLM n).comp
    (spatialDissipationRestriction hK (M := n) (p := fun _ => ℓ) (fun _ _ => hℓ))
/-- Forgetting fixed weights and higher derivatives preserves the physical field. -/
theorem fixedToPlain_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u : W K n ℓ) :
    (fixedToPlain hK hℓ u).toEnergy.representative =ᵐ[volume] u.toEnergy.representative := by
  simp only [fixedToPlain, ContinuousLinearMap.comp_apply, spatialOrderZeroCLM_representative]
  exact dissipationRestriction_representative hK _ _ u
/-- The independently tested differentiated collision form agrees with the phase pairing in the
physical equation, after moving the derivative and weight onto the compact test. -/
theorem fixedDerivativeCollision_eq_physical {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {n : ℕ} {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (a : Ix (derivativeOrders n n))
    (F : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hF : ∀ f g h : X, F (G hK n ℓ f) (G hK n ℓ g) (hK.smoothGraphLinear 0 0 0 h) =
      fixedDerivativeCollisionCore hK a r f g h)
    (u v : W K n ℓ) (φ : X) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hu : u.toEnergy.representative =ᵐ[volume] f) (hv : v.toEnergy.representative =ᵐ[volume] g) :
    F u v (hK.smoothGraphLinear 0 0 0 φ) = (-1 : ℝ) ^ (∑ i, a.val i) *
      physicalPhaseCollision K f g (weightedDerivativePhysicalCore a r φ) := by
  let R := fixedToPlain (n := n) hK hℓ
  let φ' := weightedDerivativePhysicalCore a r φ
  let j := hK.smoothGraphLinear 0 0 0 φ
  let c := (-1 : ℝ) ^ (∑ i, a.val i)
  let B (u v : W K n ℓ) := c * spatialCollisionPairing hK hγ (R u).toEnergy.representative
    (R v).toEnergy.representative φ'
  have hP (u v : W K n ℓ) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hu : u.toEnergy.representative =ᵐ[volume] f)
      (hv : v.toEnergy.representative =ᵐ[volume] g) :
      B u v = c * physicalPhaseCollision K f g φ' :=
    congrArg (c * ·) (plain_pair_eq_physical hK hγ (R u) (R v) φ' hf hg
      ((fixedToPlain_representative hK hℓ u).trans hu)
      ((fixedToPlain_representative hK hℓ v).trans hv))
  have hCore (f g : X) : F (G hK n ℓ f) (G hK n ℓ g) j = B (G hK n ℓ f) (G hK n ℓ g) := by
    rw [hF, hP _ _ f.property.1.continuous.measurable g.property.1.continuous.measurable
      (by rw [hK.smoothDissipationLinear_toEnergy]; exact (smoothEnergyLinear_spec _ _ f).1)
      (by rw [hK.smoothDissipationLinear_toEnergy]; exact (smoothEnergyLinear_spec _ _ g).1),
      hK.physicalPhaseCollision_eq_core]
    rfl
  have hc₁ (v : W K n ℓ) : Continuous (fun u => B u v) :=
    (((continuous_plainPhysicalCollision_slot hK hγ φ' (R v)).1).comp R.continuous).const_mul _
  have hc₂ (u : W K n ℓ) : Continuous (B u) :=
    (((continuous_plainPhysicalCollision_slot hK hγ φ' (R u)).2).comp R.continuous).const_mul _
  have hd := denseRange_fixedDissipationCore hK n ℓ
  have he (f : X) : F (G hK n ℓ f) v j = B (G hK n ℓ f) v :=
    congrFun (hd.equalizer ((F (G hK n ℓ f)).flip j).continuous (hc₂ _) (funext (hCore f))) v
  have h := congrFun (hd.equalizer
    ((F.continuous.clm_apply continuous_const).clm_apply continuous_const)
    (hc₁ v) (funext he)) u
  exact h.trans (hP u v hf hg hu hv)
end KineticTheory.Boltzmann.AMUXY.AA
