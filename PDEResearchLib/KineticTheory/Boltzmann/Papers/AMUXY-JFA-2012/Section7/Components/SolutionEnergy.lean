import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.TestEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.TimeSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.ComponentEnergy

/-! # The energy identity on one weighted derivative of the local solution

For each index `a = (α, β)` with `|α| + |β| ≤ N`, the component `W̃^{ℓ-|β|} ∂^α_β g` of the modified
local solution satisfies the integrated energy identity `‖g_a(t)‖² = ‖g_a(0)‖² + 2 ∫₀ᵗ F_a`. The
source `F_a` collects the differentiated nonlinear term, the two differentiated linearized terms and
the transport commutator. This is the integrated form of the identity behind (6.12) on p. 1001, with
the full solution `g` in place of `g₂ = (I - P) g`.

## Main result

* `IsPowerLawNonCutoff.modifiedSolution_componentEnergy`.

The proof feeds the tested component equation of `TestEquation.lean` and the time integrability of
`TimeSource.lean` into the abstract component energy identity of
`Energy/Transport/Forms/ComponentEnergy.lean`.

## Implementation notes

The identity is stated for each index `a` separately, with the component forms `Aₐ`, `Bₐ`, `Γₐ` as
parameters. The forms for all indices are constructed together in
`IsPowerLawNonCutoff.nonempty_modifiedComponentForms`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "pw" => modifiedWeightExponent
local notation "H" => fun n p =>
  PhaseSobolevSpace (derivativeOrders n n) (ContinuousWeight.bracketRpow (Vel 3) ∘ p)

/-- The weak modified local solution satisfies the integrated energy identity on each full weighted
component: for a.e. `t`, `‖g_a(t)‖² = ‖g_a(0)‖² + 2 ∫₀ᵗ (Γₐ - Aₐ - Bₐ - K₂)(g_a)`. This applies in
particular at the top pure spatial order, where the macroscopic and microscopic energies are kept
together. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.modifiedSolution_componentEnergy
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (Q : LinearEvolutionData (RegularizedTestSpace n n (pw s γ ℓ)) (W K n |2 * s + γ| ℓ)
      (H n (pw s γ ℓ))) {T c R : ℝ}
    (A B : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (Γ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ]
      W K n |2 * s + γ| ℓ →L[ℝ] ℝ)
    (hQ : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c R A Γ 0 Q)
    (hA : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      A (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.first.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hB : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      B (L f) (L h) = ∑ a : Ix (derivativeOrders n n),
        FixedCollisionInput.second.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hΓ : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h))
    (a : Ix (derivativeOrders n n))
    (Aₐ Bₐ : W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (Γₐ : W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hAₐ : ∀ f h : X, Aₐ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.first.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hBₐ : ∀ f h : X, Bₐ (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hΓₐ : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γₐ (L f) (L g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (weightedDerivativePhysicalCore a (pw s γ ℓ a.val) h))
    {u₀ : H n (pw s γ ℓ)} {u : ℝ → W K n |2 * s + γ| ℓ}
    (hu : MemLp u 2 Q.μ) (hF : MemLp (fun t => Γ (u t) (u t) - B (u t)) 2 Q.μ)
    (hSol : Q.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - B (u t)) u)
    (hΓt : MemLp (fun t => Γₐ (u t) (u t)) 2 Q.μ) :
    let F (t : ℝ) := Γₐ (u t) (u t) - Aₐ (u t) - Bₐ (u t) -
      componentTransportCommutator hK a (u t)
    ∀ᵐ t ∂Q.μ, ‖(u t).toEnergy.components a‖ ^ 2 =
      ‖u₀.components a‖ ^ 2 + 2 * ∫ r in 0..t, F r ((u r).plainComponent a) := by
  intro F
  have hFt : MemLp F 2 Q.μ :=
    ((hΓt.sub (Aₐ.comp_memLp' hu)).sub (Bₐ.comp_memLp' hu)).sub
      ((componentTransportCommutator hK a).comp_memLp' hu)
  let U (t : ℝ) := (u t).plainComponent a
  have hU : MemLp U 2 Q.μ := (PhaseDissipationSpace.plainComponentCLM a).comp_memLp' hu
  have h := componentEnergy_eq hK hsoft Q.T_pos (u₀.components a) hU hFt
    (fun φ η hη hEnd =>
      hK.modifiedSolution_componentTest hsoft hγ hn hℓ Q A B Γ hQ hA hB hΓ
        a Aₐ Bₐ Γₐ hAₐ hBₐ hΓₐ hu hF hSol φ (hη.of_le (by simp)) hEnd)
  exact h

end KineticTheory.Boltzmann.AMUXY.JFA
