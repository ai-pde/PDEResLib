import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.MixedLinearizedForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedRepresentative

/-! # Physical interpretation of the independent differentiated tests

The differentiated forms of `LinearizedCore.lean`, `MixedLinearizedForm.lean` and of the weighted
trilinear bound are defined on the smooth core by moving `W̃^{ℓ-|β|} ∂^α_β` onto the test. This file
shows that their continuous extensions are still the physical pairings of (1.3), tested against the
compact function `∂^α_β(⟨v⟩^p φ)`.

## Main results

* `weightedDerivativePhysicalCore`: the test `φ ↦ ∂^a(⟨v⟩^r φ)`.
* `IsPowerLawNonCutoff.modifiedCollisionDerivative_eq_physical`: the differentiated trilinear form
  equals `(-1)^{|a|} (Γ(f, g), ∂^a(⟨v⟩^p φ))` on representatives.
* `IsPowerLawNonCutoff.modifiedLinearizedDerivative_eq_physical`: the two differentiated linearized
  forms equal the corresponding pairings with `√μ` in the fixed input.

These are used in `TestEquation.lean` to write the equation satisfied by one weighted derivative of
the solution.

## Proof outline

Both sides are continuous in the graph inputs: the left side as a continuous form, the right side by
the physical collision bounds. They agree on the smooth core by definition of the forms. The
identity on the whole graph follows by density of the core, with the measurable representatives
taken from the energy part.
-/

open Filter MeasureTheory PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "Ix" => PhaseDerivativeIndex
local notation "pw" => modifiedWeightExponent

/-- The compact physical test `∂^a(⟨v⟩^r φ)` of the equation for one weighted derivative. Pairing
the solution with it gives the weak form of `(⟨v⟩^r ∂^a g, φ)` up to the sign `(-1)^{|a|}`. -/
def AMUXY.JFA.weightedDerivativePhysicalCore
    {n : ℕ} (a : Ix (derivativeOrders n n)) (r : ℝ) : X →ₗ[ℝ] X :=
  (smoothCollisionCoreDerivative a.val).comp (smoothCollisionCoreWeight r)

/-- The differentiated collision form on a compact independent test equals the original physical
pairing `(Γ(f, g), ∂^a(⟨v⟩^p φ))`, with the sign `(-1)^{|a|}`, on the representatives of `u` and
`v`. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedCollisionDerivative_eq_physical
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n))
    (Γ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ (L f) (L g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (weightedDerivativePhysicalCore a (pw s γ ℓ a.val) h))
    (u v : W K n |2 * s + γ| ℓ) (φ : X) :
    Γ u v (hK.smoothGraphLinear 0 0 0 φ) = (-1 : ℝ) ^ (∑ i, a.val i) *
      physicalPhaseCollision K u.toEnergy.representative v.toEnergy.representative
        (weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ) := by
  let ρ := |2 * s + γ|
  let L := hK.smoothGraphLinear n ρ ℓ
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  let R := spatialDissipationRestriction hK hp (M := n)
  let ψ := weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ
  let j := R (L ψ)
  let c := (-1 : ℝ) ^ (∑ i, a.val i)
  let B (u v : W K n ρ ℓ) := c * spatialPhysicalGraphPairing hK hγ ![R u, R v, j]
  have hR (w : W K n ρ ℓ) : (R w).toEnergy.representative =ᵐ[volume] w.toEnergy.representative :=
    dissipationRestriction_representative hK _ hp w
  have hJ := (hR (L ψ)).trans (hK.smoothGraphLinear_spec n ρ ℓ ψ).1
  have hB (u v : W K n ρ ℓ) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hu : u.toEnergy.representative =ᵐ[volume] f)
      (hv : v.toEnergy.representative =ᵐ[volume] g) :
      B u v = c * physicalPhaseCollision K f g ψ := by
    apply congrArg (c * ·)
    refine spatialPhysicalGraphPairing_eq_physical hK hγ ![R u, R v, j] ![f, g, ψ] ?_ ?_
    · intro i
      fin_cases i
      · exact hf
      · exact hg
      · exact ψ.property.1.continuous.measurable
    · intro i
      fin_cases i
      · exact (hR u).trans hu
      · exact (hR v).trans hv
      · exact hJ
  have hCore (f g : X) : Γ (L f) (L g) (hK.smoothGraphLinear 0 0 0 φ) = B (L f) (L g) := by
    rw [hΓ, hB (L f) (L g) f.property.1.continuous.measurable g.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec n ρ ℓ f).1 (hK.smoothGraphLinear_spec n ρ ℓ g).1,
      hK.physicalPhaseCollision_eq_core]
  have h₀ (v : W K n ρ ℓ) : Continuous (fun u => B u v) := by
    have he (u : W K n ρ ℓ) : Function.update ![0, R v, j] 0 (R u) = ![R u, R v, j] := by
      funext i
      fin_cases i <;> rfl
    have hc := (continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hn ![0, R v, j] 0).comp
      R.continuous
    change Continuous (fun u : W K n ρ ℓ =>
      spatialPhysicalGraphPairing hK hγ (Function.update ![0, R v, j] 0 (R u))) at hc
    simpa only [B, he] using hc.const_mul c
  have h₁ (u : W K n ρ ℓ) : Continuous (B u) := by
    have he (v : W K n ρ ℓ) : Function.update ![R u, 0, j] 1 (R v) = ![R u, R v, j] := by
      funext i
      fin_cases i <;> rfl
    have hc := (continuous_spatialPhysicalGraphPairing_slot hK hsoft hγ hn ![R u, 0, j] 1).comp
      R.continuous
    change Continuous (fun v : W K n ρ ℓ =>
      spatialPhysicalGraphPairing hK hγ (Function.update ![R u, 0, j] 1 (R v))) at hc
    simpa only [B, he] using hc.const_mul c
  have hd := hK.denseRange_smoothGraphLinear hsoft n (ρ := ρ) (abs_nonneg _) ℓ
  let j₀ := hK.smoothGraphLinear 0 0 0 φ
  have hE (f : X) : Γ (L f) v j₀ = B (L f) v :=
    congrFun (hd.equalizer ((Γ (L f)).flip j₀).continuous (h₁ (L f)) (funext (hCore f))) v
  have e := congrFun (hd.equalizer
    ((Γ.continuous.clm_apply continuous_const).clm_apply continuous_const) (h₀ v) (funext hE)) u
  exact e.trans (hB u v (measurable_modifiedEnergyRepresentative u.toEnergy)
    (measurable_modifiedEnergyRepresentative v.toEnergy) EventuallyEq.rfl EventuallyEq.rfl)

/-- The two differentiated linearized forms agree with the physical linearized pairings on the same
tests. The fixed input is `√μ` in the first slot for `L₁` and in the second slot for `L₂`. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedLinearizedDerivative_eq_physical
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) (side : FixedCollisionInput)
    (B : W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ f h : X, B (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        side.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (u : W K n |2 * s + γ| ℓ) (φ : X) :
    let ψ := weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ
    let f := u.toEnergy.representative
    let m (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
    B u (hK.smoothGraphLinear 0 0 0 φ) = -((-1 : ℝ) ^ (∑ i, a.val i)) *
      match side with
      | .first => physicalPhaseCollision K m f ψ
      | .second => physicalPhaseCollision K f m ψ := by
  intro ψ f m
  let ρ := |2 * s + γ|
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  let R := spatialDissipationRestriction hK hp (M := n)
  let J := (spatialOrderZeroCLM n).comp R
  let c := (-1 : ℝ) ^ (∑ i, a.val i)
  let Ψ := L₀ ψ
  let S := ((spatialFixedInputCLM hK hγ side).flip Ψ).comp J
  have hJ (u : W K n ρ ℓ) : (J u).toEnergy.representative =ᵐ[volume] u.toEnergy.representative := by
    change (spatialOrderZeroCLM n (R u)).toEnergy.representative =ᵐ[volume] _
    rw [spatialOrderZeroCLM_representative]
    exact dissipationRestriction_representative hK _ hp u
  have hΨ := (hK.smoothGraphLinear_spec 0 0 0 ψ).1
  have hCore (g : X) : B (L g) (L₀ φ) = c * S (L g) := by
    rw [hB, FixedCollisionInput.derivativeComponentCore_apply]
    change -(c * side.pairing K [] [] g ψ) = c * spatialFixedInputCLM hK hγ side (J (L g)) Ψ
    rw [spatialFixedInputCLM_apply, spatialFixedInputForm_eq_physical hK hγ side (J (L g)) Ψ
      g.property.1.continuous.measurable ψ.property.1.continuous.measurable
      ((hJ (L g)).trans (hK.smoothGraphLinear_spec n ρ ℓ g).1) hΨ]
    have he := hK.physicalFixedPairing_eq_core side g ψ
    dsimp only at he
    exact (mul_neg c _).symm.trans (congrArg (fun r : ℝ => c * (-r)) he.symm)
  have hd := hK.denseRange_smoothGraphLinear hsoft n (ρ := ρ) (abs_nonneg _) ℓ
  have he := congrFun (hd.equalizer (B.flip (L₀ φ)).continuous
    (continuous_const.mul S.continuous) (funext hCore)) u
  change B u (L₀ φ) = c * spatialFixedInputCLM hK hγ side (J u) Ψ at he
  change B u (L₀ φ) = _
  rw [he, spatialFixedInputCLM_apply, spatialFixedInputForm_eq_physical hK hγ side (J u) Ψ
    (measurable_modifiedEnergyRepresentative u.toEnergy) ψ.property.1.continuous.measurable
    (hJ u) hΨ,
    mul_neg, neg_mul]
  cases side <;> rfl

end KineticTheory.Boltzmann
