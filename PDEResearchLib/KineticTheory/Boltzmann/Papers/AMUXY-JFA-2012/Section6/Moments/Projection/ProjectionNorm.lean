import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Pairings.DerivativePairing
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.MacroProjection

/-!
# A continuous macroscopic projection on the spatial solution graph

The projection `P` acts slice by slice and commutes with spatial derivatives. This file shows that
it is a bounded linear map on the spatial dissipation graph: the image `P g` has collision norm
bounded by the ordinary energy, since `P g` is a Gaussian synthesis. This is the graph form of the
equivalence `‖g‖_{X^N} ∼ ‖A‖_{H^N} + ‖g₂‖_{X^N}` (p. 989).

## Main results

* `spatialMacroPart_component_eq_clm`: agreement of the graph and `L²` projections.
* `IsPowerLawNonCutoff.exists_norm_spatialMacroPart_le`: the bound.
* `spatialMacroPartCLM`: the bounded projection.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow V ∘ (fun _ => 0))
local notation "I" => PhaseDerivativeIndex
local notation "P" => phaseMacroProjectionCLM (volume : Measure V) 3

/-- The graph and phase L² projections agree on every spatial coordinate. -/
theorem spatialMacroPart_component_eq_clm {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) (a : I (derivativeOrders N 0)) :
    (spatialMacroPart hK u).toEnergy.components a = P (u.toEnergy.components a) :=
  Lp.ext ((spatialMacroPart_component hK u a).trans
    (phaseMacroProjectionCLM_apply_ae volume (u.toEnergy.components a)).symm)

/-- The macroscopic projection on the graph as a linear map. -/
private def spatialMacroPartLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (N : ℕ) : W K N →ₗ[ℝ] W K N where
  toFun := spatialMacroPart hK
  map_add' u v := by
    apply PhaseDissipationSpace.toEnergy_injective
    apply PhaseSobolevSpace.components_injective
    apply PiLp.ext
    intro a
    change (spatialMacroPart hK (u + v)).toEnergy.components a =
      (spatialMacroPart hK u).toEnergy.components a + (spatialMacroPart hK v).toEnergy.components a
    simp only [spatialMacroPart_component_eq_clm]
    exact (P).map_add _ _
  map_smul' c u := by
    apply PhaseDissipationSpace.toEnergy_injective
    apply PhaseSobolevSpace.components_injective
    apply PiLp.ext
    intro a
    change (spatialMacroPart hK (c • u)).toEnergy.components a =
      c • (spatialMacroPart hK u).toEnergy.components a
    simp only [spatialMacroPart_component_eq_clm]
    exact (P).map_smul _ _

/-- The ordinary spatial energy bounds the macroscopic graph norm,
including the collision part. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_norm_spatialMacroPart_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K N, ‖spatialMacroPart hK u‖ ≤ C * ‖u.toEnergy‖ := by
  obtain ⟨A, hA, hB⟩ := hK.exists_sliceDissipation_phaseMacroProjection_le
  refine ⟨‖P‖ + A.toReal + 1, by positivity, fun u => ?_⟩
  let v := spatialMacroPart hK u
  have hE : ‖v.toEnergy‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖u.toEnergy‖ ^ 2 := by
    rw [v.toEnergy.norm_sq, u.toEnergy.norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) ((P).le_opNorm (u.toEnergy.components a)) 2
    rwa [mul_pow, ← spatialMacroPart_component_eq_clm hK] at h
  have hD : (phaseDissipation K v.toEnergy).toReal ≤ A.toReal * ‖u.toEnergy‖ ^ 2 := by
    rw [phaseDissipation, ENNReal.toReal_sum]
    · rw [u.toEnergy.norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      let f := (u.toEnergy.components a : Phase → ℝ)
      have hf : Measurable f := (Lp.stronglyMeasurable _).measurable
      have hP := measurable_phaseMacroProjection hf
      have hh := hB hf
      rw [← Lp.enorm_def] at hh
      have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (ENNReal.pow_ne_top enorm_ne_top)) hh
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] at hb
      rw [sliceDissipation_eq_eLpNorm_sq K (Lp.stronglyMeasurable _).measurable,
        eLpNorm_congr_ae (phaseCollisionVector_congr_ae K (spatialMacroPart_component hK u a)),
        ← sliceDissipation_eq_eLpNorm_sq K hP]
      exact hb
    · intro a ha
      exact (ENNReal.lt_top_of_sum_ne_top v.finite_dissipation ha).ne
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  change ‖v‖ ^ 2 ≤ _
  rw [v.norm_sq, mul_pow]
  have hS : ‖P‖ ^ 2 + A.toReal ≤ (‖P‖ + A.toReal + 1) ^ 2 := by
    nlinarith [sq_nonneg A.toReal, norm_nonneg P, ENNReal.toReal_nonneg (a := A),
      mul_nonneg (norm_nonneg P) (ENNReal.toReal_nonneg (a := A))]
  exact (add_le_add hE hD).trans ((by rw [add_mul] :
    ‖P‖ ^ 2 * ‖u.toEnergy‖ ^ 2 + A.toReal * ‖u.toEnergy‖ ^ 2 =
        (‖P‖ ^ 2 + A.toReal) * ‖u.toEnergy‖ ^ 2).trans_le
    (mul_le_mul_of_nonneg_right hS (sq_nonneg _)))

/-- The projection on the spatial solution graph is bounded and linear. -/
def spatialMacroPartCLM {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (N : ℕ) :
    W K N →L[ℝ] W K N := by
  let C := (hK.exists_norm_spatialMacroPart_le (N := N)).choose
  have hC := (hK.exists_norm_spatialMacroPart_le (N := N)).choose_spec
  exact (spatialMacroPartLinear hK N).mkContinuous C fun u =>
    (hC.2 u).trans (mul_le_mul_of_nonneg_left u.norm_toEnergy_le hC.1)

@[simp] theorem spatialMacroPartCLM_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) :
    spatialMacroPartCLM hK N u = spatialMacroPart hK u := rfl

end KineticTheory.Boltzmann.AMUXY.JFA
