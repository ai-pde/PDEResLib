import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Nonlinear.TensorPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Nonlinear.MacroApproximation
/-! # Differentiated tensor pairing for hard potentials -/
open Filter MeasureTheory MultiIndex PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "A" => PhaseMultiIndex 3 3
local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => FixedDissipation
local notation "D" => phaseCollisionNorm
local notation "L" => fun f : V → ℝ => eLpNorm f 2 volume
local notation "Z" => fun (K : CollisionKernel 3) (ψ : V → ℝ) =>
  nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ)
local notation "∂" => schwartzVelocityDerivative
/-- The velocity profile factors carried by one Leibniz term of (6.13):
`(‖∂^{β₁} ψ‖ + |||∂^{β₁} ψ|||) |||⟨v⟩^p ∂^{β₂} φ|||`. -/
def hardMacroVelocityPairFactor (K : CollisionKernel 3) (p : ℝ)
    (q : PhaseLeibnizTerm) (ψ φ : S) : ℝ≥0∞ :=
  let F := ∂ (velocityPartIndex q.first) ψ
  let G := weightedSchwartzCLM p (∂ (velocityPartIndex q.second) φ)
  (L F + Z K F) * Z K G
/-- For compact tensor inputs, the weighted nonlinear term is bounded by a finite sum, over the
Leibniz terms, of spatial coefficient products and fixed velocity factors. Each Leibniz term pairs
`∂^{a₁}(c ⊗ ψ)` with `∂^{a₂}(d ⊗ φ)`. By `smoothPhaseDerivatives_schwartzTensor` these are again
tensors, to which `exists_weightedTensorPairing_le` applies. -/
theorem exists_hardWeightedTensorDerivative_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ℓ p : ℝ} (hp : 0 ≤ p)
    (w : List (Fin 3 ⊕ Fin 3))
    (Γ : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X, let lift := fixedDissipationCore hK n ℓ
      Γ (lift f) (lift g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ w.length *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul p h) (phaseWordIndex w))) :
    let q := phaseLeibnizTerms w ⟨0, 0, []⟩
    ∃ C : Fin q.length → ℝ≥0∞, (∀ j, C j ≠ ⊤) ∧
      ∀ (c d ψ φ : S) (hc : HasCompactSupport c) (hd : HasCompactSupport d)
        (hψ : HasCompactSupport ψ) (hφ : HasCompactSupport φ) (z : X),
        let u := fixedDissipationCore hK n ℓ (compactPhaseTensor c ψ hc hψ)
        let v := fixedDissipationCore hK n ℓ (compactPhaseTensor d φ hd hφ)
        let test := hK.smoothGraphLinear 0 0 0 z
        ‖Γ u v test‖ₑ ≤
          (∑ j : Fin q.length, C j * hardMacroVelocityPairFactor K p (q.get j) ψ φ *
            L (fun x => (∂ (spatialPartIndex (q.get j).first) c) x *
              (∂ (spatialPartIndex (q.get j).second) d) x)) * ‖test.coordinates.snd‖ₑ := by
  intro q
  choose C hC hPair using fun j : Fin q.length =>
    exists_hardWeightedTensorPairing_le hK hβ hp (q.get j).maxwellian
  refine ⟨C, hC, fun c d ψ φ hc hd hψ hφ z => ?_⟩
  let f := compactPhaseTensor c ψ hc hψ
  let g := compactPhaseTensor d φ hd hφ
  let h := smoothCollisionCoreWeight p z
  let test := hK.smoothGraphLinear 0 0 0 z
  have he := hK.phaseLeibnizTerms_eq_tested w f.property.1 g.property.1 h.property.1
    f.property.2 g.property.2 h.property.2
  have hΓ' := hΓ f g z
  change Γ (fixedDissipationCore hK n ℓ f) (fixedDissipationCore hK n ℓ g) test =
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
  exact (hPair j _ _ _ _ z).trans_eq (by
    simp only [hardMacroVelocityPairFactor]; rw [mul_assoc])
end KineticTheory.Boltzmann.AMUXY.AA
