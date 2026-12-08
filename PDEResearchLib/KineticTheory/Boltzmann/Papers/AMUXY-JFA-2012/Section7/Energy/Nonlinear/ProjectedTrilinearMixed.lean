import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroGraphLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.MixedDerivativeBound

/-! # The three nonlinear terms with a microscopic input in (6.13)

This file bounds the terms `K₁₁₂`, `K₁₂₁` and `K₁₂₂` of (6.13) (pp. 1002–1003), with at least one
microscopic input. Writing `u = P u + (I - P) u`, the difference `Γ(u, u) - Γ(P u, P u)` consists of
these three terms. By the mixed form of Proposition 4.7 (`Background/MixedDerivativeBound.lean`)
each has a microscopic collision factor `|||(I - P) u|||` and an energy factor `‖u‖_{H̃}`.

## Main result

* `IsPowerLawNonCutoff.exists_projectedTrilinearMixed_le`:
  `‖Γ(u, u, z) - Γ(P u, P u, z)‖ ≤ B ‖u‖_{H̃} ‖(I - P) u‖_{B̃} ‖z‖_{B⁰}`.
-/

open PDEResLib
open scoped ContDiff

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex

/-- After subtracting the macroscopic–macroscopic contribution, the weighted derivative of the
nonlinear term has a microscopic collision factor and the full weighted energy factor. With
`m = (I - P) u`, bilinearity gives `Γ(u, u) - Γ(P u, P u) = Γ(P u, m) + Γ(m, P u) + Γ(m, m)`. Each
term has a factor `‖m‖_{B̃}`, and the energy and collision norms of `P u` are controlled by
`‖u‖_{H̃}` (`exists_weightedMacroPart_norm_le`). -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_projectedTrilinearMixed_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ρ ℓ : ℝ}
    (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (hp : ∀ a ∈ (derivativeOrders n 0).indices, 0 ≤ ρ * polynomialWeightExponent ℓ a)
    (a : Ix (derivativeOrders n n))
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ u v z, ‖Γ u v z‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D z)
    (hΓ : ∀ f g h : S, let L := hK.smoothGraphLinear n ρ ℓ
      Γ (L f) (L g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)
            a.val)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : W K n ρ ℓ) (z : P K),
      let m := weightedMicroPart hK hp u
      let p := weightedMacroPart hK hp u
      ‖Γ u u z - Γ p p z‖ ≤ B * ‖u.toEnergy‖ * D m * D z := by
  obtain ⟨A, hA, hMix⟩ := hK.exists_mixedDerivativeBound hsoft hβ hn hρ hℓ a Γ hΓ
  obtain ⟨R, hR, hProj⟩ := exists_weightedMacroPart_norm_le hK hp (M := n)
  refine ⟨2 * A * R + 2 * C * (1 + R), by positivity, fun u z => ?_⟩
  intro m p
  have he : u = p + m := by
    change u = p + (u - p)
    abel
  have hm : ‖m.toEnergy‖ ≤ (1 + R) * ‖u.toEnergy‖ := by
    change ‖PhaseDissipationSpace.toEnergy (u - p)‖ ≤ _
    rw [map_sub, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      ((le_add_of_nonneg_right (norm_nonneg p.coordinates.snd)).trans (hProj u)))
  have h1 := ((hMix p m z).1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hProj u) (norm_nonneg _)) hA)
    (norm_nonneg _))
  have h2 := ((hMix m p z).2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hProj u) (norm_nonneg _)) hA)
    (norm_nonneg _))
  have h3 := (hBound m m z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _))) hC) (norm_nonneg _))
  have hEq : Γ u u z - Γ p p z = Γ p m z + Γ m p z + Γ m m z := by
    conv_lhs => rw [he]
    simp only [map_add, add_apply]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    |>.trans_eq ?_
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
