import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroCorePairing

/-! # The weighted differentiated pairing for two compact tensor inputs

This file bounds the differentiated form `Γ_a` of one weighted component, evaluated on two compact
tensors `c ⊗ ψ` and `d ⊗ φ`, expanded by the Leibniz formula (4.4). Each Leibniz term splits into a
spatial factor `‖∂^{α₁} c ∂^{α₂} d‖_{L²}` and a fixed velocity factor depending only on the
profiles.

## Main definitions and results

* `macroVelocityPairFactor`: the velocity factor
  `‖∂^{β₁} ψ‖ |||⟨v⟩^p ∂^{β₂} φ||| + |||∂^{β₁} ψ||| ‖⟨v⟩^p ∂^{β₂} φ‖` of one Leibniz term.
* `IsPowerLawNonCutoff.exists_weightedTensorDerivative_le`: the bound by the sum over Leibniz terms.
-/

open Filter MeasureTheory MultiIndex PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "A" => PhaseMultiIndex 3 3
local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "L" => fun f : V → ℝ => eLpNorm f 2 volume
local notation "Z" => fun (K : CollisionKernel 3) (ψ : V → ℝ) =>
  nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ)
local notation "∂" => schwartzVelocityDerivative

/-- The velocity profile factors carried by one Leibniz term of (6.13):
`‖∂^{β₁} ψ‖ |||⟨v⟩^p ∂^{β₂} φ||| + |||∂^{β₁} ψ||| ‖⟨v⟩^p ∂^{β₂} φ‖`. -/
def macroVelocityPairFactor (K : CollisionKernel 3) (p : ℝ)
    (q : PhaseLeibnizTerm) (ψ φ : S) : ℝ≥0∞ :=
  let F := ∂ (velocityPartIndex q.first) ψ
  let G := weightedSchwartzCLM p (∂ (velocityPartIndex q.second) φ)
  L F * Z K G + Z K F * L G

/-- For compact tensor inputs, the weighted nonlinear term is bounded by a finite sum, over the
Leibniz terms, of spatial coefficient products and fixed velocity factors. Each Leibniz term pairs
`∂^{a₁}(c ⊗ ψ)` with `∂^{a₂}(d ⊗ φ)`. By `smoothPhaseDerivatives_schwartzTensor` these are again
tensors, to which `exists_weightedTensorPairing_le` applies. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_weightedTensorDerivative_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ρ ℓ p : ℝ} (hp : 0 ≤ p)
    (w : List (Fin 3 ⊕ Fin 3))
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X, let lift := hK.smoothGraphLinear n ρ ℓ
      Γ (lift f) (lift g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ w.length *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul p h) (phaseWordIndex w))) :
    let q := phaseLeibnizTerms w ⟨0, 0, []⟩
    ∃ C : Fin q.length → ℝ≥0∞, (∀ j, C j ≠ ⊤) ∧
      ∀ (c d ψ φ : S) (hc : HasCompactSupport c) (hd : HasCompactSupport d)
        (hψ : HasCompactSupport ψ) (hφ : HasCompactSupport φ) (z : X),
        let u := hK.smoothGraphLinear n ρ ℓ (compactPhaseTensor c ψ hc hψ)
        let v := hK.smoothGraphLinear n ρ ℓ (compactPhaseTensor d φ hd hφ)
        let test := hK.smoothGraphLinear 0 0 0 z
        ‖Γ u v test‖ₑ ≤
          (∑ j : Fin q.length, C j * macroVelocityPairFactor K p (q.get j) ψ φ *
            L (fun x => (∂ (spatialPartIndex (q.get j).first) c) x *
              (∂ (spatialPartIndex (q.get j).second) d) x)) * ‖test.coordinates.snd‖ₑ := by
  intro q
  choose C hC hPair using fun j : Fin q.length =>
    hK.exists_weightedTensorPairing_le hsoft hβ hp (q.get j).maxwellian
  refine ⟨C, hC, fun c d ψ φ hc hd hψ hφ z => ?_⟩
  let f := compactPhaseTensor c ψ hc hψ
  let g := compactPhaseTensor d φ hd hφ
  let h := smoothCollisionCoreWeight p z
  let test := hK.smoothGraphLinear 0 0 0 z
  have he := hK.phaseLeibnizTerms_eq_tested w f.property.1 g.property.1 h.property.1
    f.property.2 g.property.2 h.property.2
  have hΓ' := hΓ f g z
  change Γ (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g) test =
    (-1 : ℝ) ^ w.length * phaseBackgroundPairing K (maxwellianDerivative []) f g
      (smoothPhaseDerivatives h (phaseWordIndex w)) at hΓ'
  dsimp only
  have hEq := hΓ'.trans he.symm
  rw [hEq, ← Fin.sum_univ_fun_getElem (l := q), Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  let r := q.get j
  have hf : smoothPhaseDerivatives f r.first =
      schwartzTensor (∂ (spatialPartIndex r.first) c) (∂ (velocityPartIndex r.first) ψ) :=
    funext (smoothPhaseDerivatives_schwartzTensor c ψ r.first)
  have hg : smoothPhaseDerivatives g r.second =
      schwartzTensor (∂ (spatialPartIndex r.second) d) (∂ (velocityPartIndex r.second) φ) :=
    funext (smoothPhaseDerivatives_schwartzTensor d φ r.second)
  change ‖phaseBackgroundPairing K (maxwellianDerivative r.maxwellian)
    (smoothPhaseDerivatives f r.first) (smoothPhaseDerivatives g r.second)
    (phaseBracketMul p z)‖ₑ ≤ _
  rw [hf, hg]
  exact hPair j _ _ _ _ z

end KineticTheory.Boltzmann.AMUXY.JFA
