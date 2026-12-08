import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.MacroGradientNorm
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.InteractionFunctional
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.ScalarInteraction

/-!
# The interaction functional and its energy bound

This file defines the interaction functional of Lemma 6.3 on the spatial energy space,
`I(g) = ∑_{|α|≤N−1} [(∂^α r, ∇_x ∂^α(a, −b, c)) + (∂^α b, ∇_x ∂^α a)]`, as a bounded quadratic form
assembled from the three hydrodynamic rows, and proves the bound `|I(g)| ≲ E_N` that makes the
modified energy `E_N + θ I` equivalent to `E_N` (p. 999).

## Main results

* `spatialMacroGradientCLM`: a first derivative of the coefficient map.
* `spatialScalarInteractionBilin`, `spatialMomentumInteractionBilin`: the rows.
* `spatialMacroInteractionBilin`, `spatialMacroInteraction`: the full functional.
* `abs_spatialMacroInteraction_le`: the bound by the energy.
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Ix" => PhaseDerivativeIndex
local notation "I" => HydroIdx 3
local notation "A" => Fin 3 → ℕ
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "J" => Fin 3 × Fin 3

/-- A first derivative of the coefficient map on the energy space. -/
def spatialMacroGradientCLM {N : ℕ} {a : A} (ha : order a < N)
    (i : I) (j : Fin 3) : H N →L[ℝ] Z :=
  spatialMacroPolynomialCLM
    ⟨momentSpatialIndex (a + Pi.single j 1), momentSpatialIndex_mem (spatialOrder_add_single_le
      ha j)⟩ i

/-- The bounded bilinear interaction of a scalar moment row. -/
def spatialScalarInteractionBilin {N : ℕ} {a : A} (ha : order a < N)
    (i : I) (m : Fin 3 → MacroMomentIdx) : H N →L[ℝ] H N →L[ℝ] ℝ :=
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  momentInteractionBilin (fun _ : Fin 3 => 1)
    (fun j => spatialEnergyMomentCLM (macroMomentDual (m j)) k) (spatialMacroGradientCLM ha i)

/-- Evaluation of the scalar row as the pairing of a tested moment with a coefficient gradient. -/
theorem spatialScalarInteractionBilin_apply {N : ℕ} {a : A} (ha : order a < N)
    (i : I) (m : Fin 3 → MacroMomentIdx) (u : H N) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    spatialScalarInteractionBilin ha i m u u =
      ∑ j, ⟪spatialEnergyMomentCLM (macroMomentDual (m j)) k u,
        spatialMacroPolynomialGradient ha u i j⟫ := by
  intro k
  simp only [spatialScalarInteractionBilin, momentInteractionBilin_apply, one_mul]
  rfl

/-- The bounded bilinear interaction of the momentum stress row. -/
def spatialMomentumInteractionBilin {N : ℕ} {a : A} (ha : order a < N) :
    H N →L[ℝ] H N →L[ℝ] ℝ :=
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  momentInteractionBilin (fun _ : J => 1)
    (fun j => macroMomentumStressCLM (fun i => spatialEnergyMomentCLM (macroMomentDual i) k)
      j.1 j.2)
    (fun j => spatialMacroGradientCLM ha (.mom j.1) j.2)

/-- Evaluation of the momentum row as the pairing of the stress combination with the momentum
gradient. -/
theorem spatialMomentumInteractionBilin_apply {N : ℕ} {a : A} (ha : order a < N) (u : H N) :
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    spatialMomentumInteractionBilin ha u u = ∑ j : J,
      ⟪macroMomentumStressL2 (fun i => spatialEnergyMomentCLM (macroMomentDual i) k u) j.1 j.2,
        spatialMacroPolynomialGradient ha u (.mom j.1) j.2⟫ := by
  intro k
  simp only [spatialMomentumInteractionBilin, momentInteractionBilin_apply,
    macroMomentumStressCLM_apply, one_mul]
  rfl

/-- The spatial interaction bilinear form sums the three macroscopic
rows over all spatial derivative orders below N. -/
def spatialMacroInteractionBilin {N : ℕ} (hN : 0 < N) (δ : ℝ) :
    H N →L[ℝ] H N →L[ℝ] ℝ :=
  ∑ a : InteractionIndex N,
    (δ • spatialScalarInteractionBilin (interactionIndex_lt hN a) .mass MacroMomentIdx.linear +
      spatialMomentumInteractionBilin (interactionIndex_lt hN a) +
      spatialScalarInteractionBilin (interactionIndex_lt hN a) .energy MacroMomentIdx.cubic)

/-- The interaction term in the modified spatial energy. -/
def spatialMacroInteraction {N : ℕ} (hN : 0 < N) (δ : ℝ) (u : H N) : ℝ :=
  spatialMacroInteractionBilin hN δ u u

/-- `|I(u)| ≤ ‖B‖ ‖u‖²`, where `B` is the bilinear interaction form. -/
theorem abs_spatialMacroInteraction_le {N : ℕ} (hN : 0 < N) (δ : ℝ) (u : H N) :
    |spatialMacroInteraction hN δ u| ≤ ‖spatialMacroInteractionBilin hN δ‖ * ‖u‖ ^ 2 := by
  rw [spatialMacroInteraction, ← Real.norm_eq_abs, pow_two, ← mul_assoc]
  exact (spatialMacroInteractionBilin hN δ).le_opNorm₂ u u

end KineticTheory.Boltzmann.AMUXY.JFA
