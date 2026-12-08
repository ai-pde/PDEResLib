import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.PhysicalDerivativeForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedMomentSplit

/-! # Cancellation of the differentiated linearized operator on the macroscopic field

`L` vanishes on the null space `𝒩 = span{√μ, vᵢ√μ, |v|²√μ}` (p. 920). The macroscopic part `P g`
takes values in `𝒩` at each position, so `L(P g) = 0`. Spatial derivatives commute with `L` and keep
the values in `𝒩`. This file proves the corresponding identity for the differentiated forms: the two
linearized parts tested with `W̃^{2(ℓ-|β|)} ∂^α_β h` cancel on the weighted macroscopic part. Only
their sum vanishes, not each part. This is why the full linearized operator can be applied to `g₂`
instead of `g` in the energy identity for the selected components.

## Main result

* `IsPowerLawNonCutoff.modifiedLinearizedDerivative_macro_eq_zero`:
  `L₁-part(P u, z) + L₂-part(P u, z) = 0`.

## Proof outline

By `modifiedLinearizedDerivative_eq_physical`, the sum of the two forms at `(P u, φ)` is
`-(-1)^{|a|}` times `(L(P u), ∂^a(⟨v⟩^p φ))`. At each position, `P u(x, ·)` lies in `𝒩`, so the
velocity pairing `(L(P u)(x, ·), ψ)` vanishes. This is `physicalLinearizedPairing_macro_eq_zero`,
applied to the order-zero spatial restriction of `P u`. The identity holds on the dense core of
tests `z` and extends by continuity.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "X" => smoothCollisionCore
local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph
local notation "I" => PhaseDerivativeIndex
local notation "pw" => modifiedWeightExponent

/-- An undifferentiated linearized pairing with a macroscopic input is zero for any compact phase
test, since `L` vanishes on the null space `𝒩`. -/
private theorem NonCutoff.IsPowerLawNonCutoff.physicalLinearizedPairing_macro_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (u : P K) {f : Phase → ℝ} (hf : Measurable f)
    (hu : u.toEnergy.representative =ᵐ[volume] phaseMacroProjection f) (φ : X) :
    physicalLinearizedPairing K (phaseMacroProjection f) φ = 0 := by
  let j := hK.smoothGraphLinear 0 0 0 φ
  have hj : j.toEnergy.representative =ᵐ[volume] φ := (hK.smoothGraphLinear_spec 0 0 0 φ).1
  have hI (side : FixedCollisionInput) :=
    integrable_spatialPhysicalFixedPairing hK hγ side u j (measurable_phaseMacroProjection hf)
      φ.property.1.continuous.measurable hu hj
  let m (v : V) := Real.sqrt (stdMaxwellian 3 v)
  let F (x : V) :=
    collisionForm K m (fun v => phaseMacroProjection f (x, v)) (fun v => φ.val (x, v))
  let G (x : V) :=
    collisionForm K (fun v => phaseMacroProjection f (x, v)) m (fun v => φ.val (x, v))
  have hF : Integrable F volume := hI .first
  have hG : Integrable G volume := hI .second
  change -((∫ x, F x) + ∫ x, G x) = 0
  rw [← integral_add hF hG, ← neg_zero]
  apply congrArg Neg.neg
  rw [← integral_zero (α := V) (μ := volume) (G := ℝ)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    let Q (v : V) := f (x, v)
    let H := smoothVelocitySlice φ φ.property.1 φ.property.2 x
    have hQ := macroProjectionSchwartz_apply Q
    have hH : (H : V → ℝ) = fun v => φ.val (x, v) :=
      funext (smoothVelocitySlice_apply _ _ _ _)
    simpa only [F, G, m, hH, hQ, phaseMacroProjection, Q] using
      hK.collisionForm_linearized_macro_eq_zero (macroProjectionSchwartz Q) H hQ

/-- Differentiating the full linearized operator preserves its macroscopic null space, including
after testing with the weight: the two differentiated linearized forms cancel on the weighted
macroscopic part. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedLinearizedDerivative_macro_eq_zero
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ)
    (a : I (derivativeOrders n n))
    (B : FixedCollisionInput → W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hB : ∀ side, ∀ f h : X, B side (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) = side.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (u : W K n |2 * s + γ| ℓ) (z : P K) :
    let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
    let q : W K n |2 * s + γ| ℓ := weightedMacroPart hK hp u
    B .first q z + B .second q z = 0 := by
  intro hp q
  have hd := hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0
  refine hd.induction_on (p := fun z => B .first q z + B .second q z = 0) z
    (isClosed_eq ((B .first q).continuous.add (B .second q).continuous) continuous_const) ?_
  intro φ
  rw [hK.modifiedLinearizedDerivative_eq_physical hsoft hγ hℓ a .first _ (hB .first),
    hK.modifiedLinearizedDerivative_eq_physical hsoft hγ hℓ a .second _ (hB .second)]
  let R := spatialDissipationRestriction hK hp (M := n)
  let q₀ := spatialOrderZeroCLM n (R q)
  let φ' := weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ
  let m (z : Phase) := Real.sqrt (stdMaxwellian 3 z.2)
  have hq₀ : q₀.toEnergy.representative =ᵐ[volume] q.toEnergy.representative := by
    rw [spatialOrderZeroCLM_representative]
    exact dissipationRestriction_representative hK _ hp q
  have hq : q₀.toEnergy.representative =ᵐ[volume]
      phaseMacroProjection (R u).toEnergy.representative := by
    have e : R q = spatialMacroPart hK (R u) :=
      spatialDissipationRestriction_weightedMacroPart hK hp u
    have e' := congrArg (fun v => v.toEnergy.representative) e
    exact (spatialOrderZeroCLM_representative (R q)).eventuallyEq.trans
      (e'.eventuallyEq.trans (hK.exists_spatialMacroProjection_graph (R u)).choose_spec.1)
  have hMeas : Measurable (R u).toEnergy.representative :=
    (spatialOrderZeroCLM_representative (R u)) ▸ measurable_plainRepresentative
      (spatialOrderZeroCLM n (R u))
  have hM := measurable_phaseMacroProjection hMeas
  let j := hK.smoothGraphLinear 0 0 0 φ'
  have hj := (hK.smoothGraphLinear_spec 0 0 0 φ').1
  have he (side : FixedCollisionInput) :=
    (spatialFixedInputForm_eq_physical hK hγ side q₀ j
      (measurable_modifiedEnergyRepresentative q.toEnergy) φ'.property.1.continuous.measurable
      hq₀ hj).symm.trans (spatialFixedInputForm_eq_physical hK hγ side q₀ j hM
        φ'.property.1.continuous.measurable hq hj)
  have h₁ : physicalPhaseCollision K m q.toEnergy.representative φ' =
      physicalPhaseCollision K m (phaseMacroProjection (R u).toEnergy.representative) φ' :=
    neg_injective (he .first)
  have h₂ : physicalPhaseCollision K q.toEnergy.representative m φ' =
      physicalPhaseCollision K (phaseMacroProjection (R u).toEnergy.representative) m φ' :=
    neg_injective (he .second)
  change -((-1 : ℝ) ^ (∑ i, a.val i)) * physicalPhaseCollision K m q.toEnergy.representative φ' +
    -((-1 : ℝ) ^ (∑ i, a.val i)) * physicalPhaseCollision K q.toEnergy.representative m φ' = 0
  rw [h₁, h₂, ← mul_add, neg_mul, ← mul_neg]
  change (-1 : ℝ) ^ (∑ i, a.val i) *
    physicalLinearizedPairing K (phaseMacroProjection (R u).toEnergy.representative) φ' = 0
  rw [hK.physicalLinearizedPairing_macro_eq_zero hγ q₀
    hMeas hq φ', mul_zero]

end KineticTheory.Boltzmann
