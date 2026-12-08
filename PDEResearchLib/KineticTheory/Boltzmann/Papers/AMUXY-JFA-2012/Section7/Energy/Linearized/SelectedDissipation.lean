import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedEnergyComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentCollisionNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.NonlinearEnergy

/-! # Collision norms of the microscopic and selected weighted components

This file compares collision norms between the full, microscopic and selected components, modulo the
spatial macro–micro dissipation of Section 6.1. The macroscopic part `P g = (a + b·v + c|v|²) √μ`
has collision norms controlled by `‖∇ₓ A‖_{H^{N-1}}`, as long as at least one spatial derivative
falls on it. That quantity is part of `D_N` (p. 1000).

## Main definitions and results

* `spatialDissipationSum`: the sum of the two spatial dissipation roots of (6.10), macroscopic and
  microscopic.
* `IsPowerLawNonCutoff.exists_spatialComponentCollisionNorm_le`: a spatial component of positive
  order is controlled by `spatialDissipationSum`.
* `IsPowerLawNonCutoff.exists_microComponentCollisionNorm_le_selected` and
  `exists_fullComponentCollisionNorm_le_selected`: microscopic and full components are controlled by
  the selected component plus `spatialDissipationSum`.

## Implementation notes

All comparisons are modulo `spatialDissipationSum`, which the unweighted energy inequality of
Section 6.1 controls. This is how the formalization uses the paper's `D_N` in (6.16).
-/

open Filter PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "wt" => ContinuousWeight.bracketRpow (Vel 3)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)
local notation "D" => phaseCollisionNorm

/-! ### The spatial dissipation sum -/

/-- The sum of the two spatial dissipation roots in (6.10): the macroscopic gradient norm and the
microscopic collision norm of the unweighted spatial graph. -/
def AMUXY.JFA.spatialDissipationSum
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (u : W K N 0 (fun _ => 0)) : ℝ :=
  (spatialMacroCoefficientGradient u).toReal + D (spatialMicroPart hK u)

/-- `spatialDissipationSum` is nonnegative. -/
theorem AMUXY.JFA.spatialDissipationSum_nonneg
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (u : W K N 0 (fun _ => 0)) : 0 ≤ spatialDissipationSum hK u :=
  add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)

/-- `spatialDissipationSum² ≤ 2 D_N`, where `D_N` is the spatial macro–micro dissipation. -/
theorem AMUXY.JFA.spatialDissipationSum_sq_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} (u : W K N 0 (fun _ => 0)) :
    spatialDissipationSum hK u ^ 2 ≤ 2 * spatialMacroMicroDissipation u := by
  have he : D (spatialMicroPart hK u) ^ 2 = spatialMicroscopicDissipation u := by
    rw [← phaseDissipation_spatialMicroPart_toReal hK u]
    let v := spatialMicroPart hK u
    have h₁ : ‖v‖ ^ 2 = ‖v.toEnergy‖ ^ 2 + D v ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 v.coordinates
    exact add_left_cancel (h₁.symm.trans v.norm_sq)
  unfold spatialDissipationSum spatialMacroMicroDissipation
  rw [← he]
  nlinarith only [sq_nonneg
    ((spatialMacroCoefficientGradient u).toReal - D (spatialMicroPart hK u))]

/-- On the unweighted spatial graph, the spatial macroscopic part coincides with the weighted
macroscopic part for the zero exponent. -/
private theorem AMUXY.JFA.spatialMacroPart_eq_weightedMacroPart {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N 0 (fun _ => 0)) :
    spatialMacroPart hK u =
      weightedMacroPart (p := fun _ => 0) hK (fun _ _ => le_rfl) u := by
  let R := spatialDissipationRestriction (N := N) (M := 0) (p := fun _ => 0) hK
    (fun _ _ => le_rfl)
  have hR (v : W K N 0 (fun _ => 0)) : R v = v :=
    PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae
      (dissipationRestriction_representative hK _ _ v))
  have h := spatialDissipationRestriction_weightedMacroPart hK (fun _ _ => le_rfl) (p := fun _ => 0)
    u
  change R _ = spatialMacroPart hK (R u) at h
  rw [hR, hR] at h
  exact h.symm

/-! ### Comparison of component norms -/

/-- A positive-order spatial coordinate is controlled by the full unweighted macro–micro
dissipation. The coordinate is the sum of its microscopic part, bounded by the microscopic
dissipation, and its macroscopic part. The latter has at least one spatial derivative and is bounded
by the macroscopic gradient. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialComponentCollisionNorm_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N : ℕ}
    (a : Ix (derivativeOrders N 0)) (ha : spatialPartIndex a.val ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K N 0 (fun _ => 0),
      D (u.plainComponent a) ≤ C * spatialDissipationSum hK u := by
  let hp : ∀ a' ∈ (derivativeOrders N 0).indices, (0 : ℝ) ≤ 0 := fun _ _ => le_rfl
  let R := spatialDissipationRestriction (p := fun _ => 0) (M := 0) hK hp
  obtain ⟨C, hC, hD⟩ := hK.exists_macroComponentCollisionNorm_le_gradient
    (p := fun _ => 0) hp a ha
  refine ⟨1 + C, by positivity, fun u => ?_⟩
  have hu : R u = u := PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae
    (dissipationRestriction_representative hK _ _ u))
  have hq := hD u
  change _ ≤ C * (spatialMacroCoefficientGradient (R u)).toReal at hq
  rw [hu, ← spatialMacroPart_eq_weightedMacroPart hK u] at hq
  let q := spatialMacroPart hK u
  let m := spatialMicroPart hK u
  have he : u = m + q := (sub_add_cancel u q).symm
  have hsub : u.plainComponent a = m.plainComponent a + q.plainComponent a := by
    change (PhaseDissipationSpace.plainComponentCLM a) u = _
    conv_lhs => rw [he, map_add]
    rfl
  have hm : D (m.plainComponent a) ≤ D m :=
    (phaseCollisionNorm_plainComponent m a).le.trans (PiLp.norm_apply_le m.coordinates.snd a)
  rw [hsub]
  refine (phaseCollisionNorm_add_le _ _).trans ((add_le_add hm hq).trans ?_)
  change D m + C * (spatialMacroCoefficientGradient u).toReal ≤
    (1 + C) * ((spatialMacroCoefficientGradient u).toReal + D m)
  have hm₀ : 0 ≤ D m := norm_nonneg _
  nlinarith only [mul_nonneg hC hm₀,
    ENNReal.toReal_nonneg (a := spatialMacroCoefficientGradient u)]

/-- For any component, the norm of the microscopic coordinate is controlled by the selected diagonal
and the spatial dissipation. Below the top spatial order the two components coincide. At the top
spatial order the difference is the macroscopic part, which has `|α| = N ≥ 1` and is bounded by
`exists_macroComponentCollisionNorm_le_gradient`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_microComponentCollisionNorm_le_selected
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} (hN : 0 < N)
    {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K N M p,
      D ((weightedMicroPart hK hp u).plainComponent a) ≤
        D (weightedCollisionComponent hK hp a u) +
          C * spatialDissipationSum hK (spatialDissipationRestriction hK hp u) := by
  by_cases ha : (∑ i, spatialPartIndex a.val i) < N
  · refine ⟨0, le_rfl, fun u => ?_⟩
    rw [weightedCollisionComponent, if_pos ha, zero_mul, add_zero]
    exact le_rfl
  have hpos : spatialPartIndex a.val ≠ 0 := by
    intro h
    exact ha (by simpa only [h, Pi.zero_apply, Finset.sum_const_zero] using hN)
  obtain ⟨C, hC, hD⟩ := hK.exists_macroComponentCollisionNorm_le_gradient hp a hpos
  refine ⟨C, hC, fun u => ?_⟩
  have he : (weightedMicroPart hK hp u).plainComponent a =
      u.plainComponent a - (weightedMacroPart hK hp u).plainComponent a := by
    exact (PhaseDissipationSpace.plainComponentCLM a).map_sub u (weightedMacroPart hK hp u)
  rw [he, weightedCollisionComponent, if_neg ha]
  refine (phaseCollisionNorm_sub_le _ _).trans (add_le_add le_rfl ((hD u).trans ?_))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC

/-- A full component of positive spatial order differs from the selected component by a macroscopic
term controlled by the spatial dissipation. Below the top spatial order the difference is the
macroscopic component, which `exists_macroComponentCollisionNorm_le_gradient` bounds. At the top
order the two coincide. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_fullComponentCollisionNorm_le_selected
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ}
    {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) (hpos : spatialPartIndex a.val ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K N M p,
      D (u.plainComponent a) ≤ D (weightedCollisionComponent hK hp a u) +
        C * spatialDissipationSum hK (spatialDissipationRestriction hK hp u) := by
  by_cases ha : (∑ i, spatialPartIndex a.val i) < N
  · obtain ⟨C, hC, hD⟩ := hK.exists_macroComponentCollisionNorm_le_gradient hp a hpos
    refine ⟨C, hC, fun u => ?_⟩
    let m := weightedMicroPart hK hp u
    let q := weightedMacroPart hK hp u
    have he : u = m + q := (sub_add_cancel u q).symm
    have hsub : u.plainComponent a = m.plainComponent a + q.plainComponent a := by
      change (PhaseDissipationSpace.plainComponentCLM a) u = _
      conv_lhs => rw [he, map_add]
      rfl
    rw [hsub, weightedCollisionComponent, if_pos ha]
    refine (phaseCollisionNorm_add_le _ _).trans (add_le_add le_rfl ((hD u).trans ?_))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC
  · refine ⟨0, le_rfl, fun u => ?_⟩
    rw [weightedCollisionComponent, if_neg ha, zero_mul, add_zero]
    exact le_rfl

end KineticTheory.Boltzmann
