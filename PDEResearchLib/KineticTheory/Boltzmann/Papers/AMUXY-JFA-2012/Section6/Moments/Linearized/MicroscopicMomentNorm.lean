import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroPolynomial

/-!
# The microscopic derivative and transport bounds used in (6.5)

The bound (6.5) (p. 991): `‖∂ᵢ ∂^α r‖ + ‖∂^α l‖ ≲ ‖∇_x g₂‖_{X^{N−1}}`, where `r = (g₂, e*)`. This
file bounds a single microscopic moment and the differentiated microscopic flux divergence (three
Schwartz velocity moments) by the microscopic collision norm, and defines the forcing `l + h` of the
macroscopic equations.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_spatialMomentCLM_micro_le`: the moment bound.
* `IsPowerLawNonCutoff.exists_enorm_spatialFluxDivergenceCLM_micro_le`: the flux bound.
* `IsPowerLawNonCutoff.macroInteractionForcing`: the forcing `l + h`.
* `IsPowerLawNonCutoff.macroInteractionForcing_sub_source`: the splitting of the differentiated
  moment equation into the macroscopic flux and the forcing.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "A" => Fin 3 → ℕ
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- One microscopic moment is controlled by the microscopic collision
norm. The constant is independent of the spatial derivative index. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_spatialMomentCLM_micro_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : Ix (derivativeOrders N 0)) (u : W K N),
      ‖spatialMomentCLM ψ a (spatialMicroPart hK u)‖ₑ ≤
        C * ‖(spatialMicroPart hK u).coordinates.snd‖ₑ := by
  obtain ⟨C, hC, h⟩ := hK.exists_eLpNorm_velocityMoment_le_phaseDissipation ψ
  refine ⟨C, hC, fun a u => ?_⟩
  let m := spatialMicroPart hK u
  have hm := finite_spatialGraphComponent m a
  change ‖spatialEnergyMomentCLM ψ a m.toEnergy‖ₑ ≤ C * ‖m.coordinates.snd‖ₑ
  rw [Lp.enorm_def, eLpNorm_congr_ae (spatialEnergyMomentCLM_apply_ae a ψ m.toEnergy),
    ← phaseDissipation_root_eq_coordinates]
  refine (h hm.1 hm.2.1 hm.2.2).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  exact Finset.single_le_sum (f := fun b => sliceDissipation K (m.toEnergy.components b))
    (fun _ _ => bot_le) (Finset.mem_univ a)

/-- The differentiated microscopic flux divergence has the same
collision bound, since it consists of three Schwartz velocity moments. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_spatialFluxDivergenceCLM_micro_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ψ : 𝓢(V, ℝ)) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : (∑ j, a j) < N),
      ‖spatialFluxDivergenceCLM ψ ha (spatialMicroPart hK u)‖ₑ ≤
        C * ‖(spatialMicroPart hK u).coordinates.snd‖ₑ := by
  choose C hC hBound using fun i : Fin 3 =>
    hK.exists_enorm_spatialMomentCLM_micro_le (velocityCoordinateTest i ψ) (N := N)
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.mpr (fun i _ => hC i), fun u a ha => ?_⟩
  unfold spatialFluxDivergenceCLM
  simp only [sum_apply, Finset.sum_mul]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hBound i _ u)

/-- The forcing part of the macroscopic equation is the microscopic
transport and linearized collision together with the quadratic source. -/
def NonCutoff.IsPowerLawNonCutoff.macroInteractionForcing
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) (u : W K N) : Z :=
  let ψ := macroMomentDual i
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  (-(spatialFluxDivergenceCLM ψ ha (spatialMicroPart hK u))) +
    hK.linearizedSpatialMomentCLM hγ ψ k u +
    hK.quadraticDualMomentCLM hsoft hγ hN k i u u

section

attribute [local irreducible] IsPowerLawNonCutoff.quadraticDualMomentCLM
  IsPowerLawNonCutoff.linearizedSpatialMomentCLM spatialFluxDivergenceCLM

/-- The differentiated total moment equation separates into the
macroscopic flux and the forcing of the interaction estimate. -/
theorem NonCutoff.IsPowerLawNonCutoff.macroInteractionForcing_sub_source
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    {a : A} (ha : (∑ j, a j) < N) (i : MacroMomentIdx) (u : W K N) :
    hK.macroInteractionForcing hsoft hγ hN ha i u - hK.spatialMomentSource hsoft hγ hN ha i u =
      spatialFluxDivergenceCLM (macroMomentDual i) ha (spatialMacroPart hK u) := by
  let F := spatialFluxDivergenceCLM (K := K) (macroMomentDual i) ha
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let L := hK.linearizedSpatialMomentCLM hγ (macroMomentDual i) k u
  let Q := hK.quadraticDualMomentCLM hsoft hγ hN k i u u
  change (-F (u - spatialMacroPart hK u) + L + Q) - (-F u + L + Q) = F (spatialMacroPart hK u)
  rw [map_sub]
  abel

end

end KineticTheory.Boltzmann
