import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.MacroMomentBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Interaction.ScalarInteraction

/-!
# Bounds on the two sources in the macroscopic interaction

Lemma 6.3 (p. 994) uses the macroscopic equations (6.3) to replace time derivatives of the
coefficients `A = (a, b, c)` by spatial derivatives and the terms `l` and `h` of (6.4). This file
bounds the two sources that appear: the time derivative of the macroscopic polynomial, controlled
through conservation by the differentiated flux and the microscopic dissipation (step (d) of the
proof of Lemma 6.3, p. 995), and the forcing `l + h`, controlled by (6.5) and (6.6).

## Main results

* `IsPowerLawNonCutoff.exists_enorm_spatialMacroPolynomialSource_le`: the bound on the time
  derivative of the macroscopic polynomial.
* `IsPowerLawNonCutoff.exists_enorm_macroInteractionForcing_le`: the bound on the forcing: the
  transport and linearized terms by the microscopic dissipation `A₁`, the quadratic term by (6.6).
-/

open Filter MeasureTheory PDEResLib MultiIndex
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "I" => HydroIdx 3
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => Fin 3 → ℕ
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)

/-- Conservation bounds the time derivative of the macroscopic polynomial
by the differentiated macroscopic flux and microscopic collision norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_spatialMacroPolynomialSource_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : order a < N) (i : I),
      ‖spatialMacroPolynomialSource ha i u‖ₑ ≤
        C * (spatialMacroCoefficientGradient u + ‖(spatialMicroPart hK u).coordinates.snd‖ₑ) := by
  choose C hC hFlux using fun i : I =>
    hK.exists_enorm_spatialFluxDivergenceCLM_le_gradient_micro (macroBasisSchwartz i) (N := N)
  let B := ∑ i, C i
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hC i
  let c : ℝ := 3 / Real.sqrt 6
  let d : ℝ := (Real.sqrt 6)⁻¹
  refine ⟨B + ‖c‖ₑ * B + ‖d‖ₑ * B, by finiteness, fun u a ha i => ?_⟩
  let f (i : I) := -(spatialFluxDivergenceCLM (macroBasisSchwartz i) ha u)
  let D := spatialMacroCoefficientGradient u + ‖(spatialMicroPart hK u).coordinates.snd‖ₑ
  have hf (i : I) : ‖f i‖ₑ ≤ B * D := by
    rw [show f i = -spatialFluxDivergenceCLM (macroBasisSchwartz i) ha u from rfl, enorm_neg]
    exact (hFlux i u a ha).trans (mul_le_mul' (Finset.single_le_sum
      (f := C) (fun _ _ => bot_le) (Finset.mem_univ i)) le_rfl)
  cases i with
  | mass =>
    change ‖f .mass - c • f .energy‖ₑ ≤ (B + ‖c‖ₑ * B + ‖d‖ₑ * B) * D
    simp only [add_mul]
    rw [sub_eq_add_neg]
    have h : ‖-(c • f .energy)‖ₑ ≤ ‖c‖ₑ * (B * D) := by
      rw [enorm_neg]
      exact enorm_smul_le.trans (mul_le_mul' le_rfl (hf .energy))
    exact (enorm_add_le_of_le (hf .mass) h).trans
      (le_add_of_le_left (by rw [mul_assoc]))
  | mom j =>
    change ‖f (.mom j)‖ₑ ≤ _
    exact (hf _).trans (mul_le_mul' (le_self_add.trans le_self_add) le_rfl)
  | energy =>
    change ‖d • f .energy‖ₑ ≤ (B + ‖c‖ₑ * B + ‖d‖ₑ * B) * D
    exact (enorm_smul_le.trans (mul_le_mul' le_rfl (hf .energy))).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul' le_add_self le_rfl))

section

attribute [local irreducible] IsPowerLawNonCutoff.quadraticDualMomentCLM
  IsPowerLawNonCutoff.linearizedSpatialMomentCLM spatialFluxDivergenceCLM

/-- The microscopic transport and linearized terms contribute the
microscopic dissipation, and the quadratic term contributes (6.6). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_macroInteractionForcing_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : W K N) (a : A) (ha : order a < N) (i : MacroMomentIdx),
      let D := ‖(spatialMicroPart hK u).coordinates.snd‖ₑ
      let X := spatialMacroCoefficientGradient u
      ‖hK.macroInteractionForcing hsoft hγ hN ha i u‖ₑ ≤ C * (D + ‖u.toEnergy‖ₑ * (X + D)) := by
  choose C hC hT using fun i : MacroMomentIdx =>
    hK.exists_enorm_spatialFluxDivergenceCLM_micro_le (macroMomentDual i) (N := N)
  choose B hB hL using fun i : MacroMomentIdx =>
    hK.exists_enorm_linearizedSpatialMomentCLM_le hγ (macroMomentDual i) (N := N)
  choose A' hA hQ using fun i : MacroMomentIdx =>
    hK.exists_enorm_quadraticDualMomentCLM_self_le hsoft hγ hN i
  let M := ∑ i : MacroMomentIdx, (C i + B i + A' i)
  have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hC i, hB i⟩, hA i⟩
  refine ⟨M, hM, fun u a ha i => ?_⟩
  intro D X
  let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
  let E := ‖u.toEnergy‖ₑ
  unfold IsPowerLawNonCutoff.macroInteractionForcing
  have h₁ := hT i u a ha
  have h₂ := hL i k u
  have h₃ := hQ i u k
  have hM₁ : C i + B i ≤ M := le_self_add.trans (Finset.single_le_sum
    (f := fun j => C j + B j + A' j) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hM₂ : A' i ≤ M := le_add_self.trans (Finset.single_le_sum
    (f := fun j => C j + B j + A' j) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hT' : ‖-spatialFluxDivergenceCLM (macroMomentDual i) ha (spatialMicroPart hK u)‖ₑ ≤ C i *
    D := by
    rw [enorm_neg]
    exact h₁
  calc
    _ ≤ C i * D + B i * D + A' i * (E * (X + D)) :=
      enorm_add_le_of_le (enorm_add_le_of_le hT' h₂) h₃
    _ ≤ _ := by
      rw [← add_mul (C i) (B i) D, mul_add M]
      exact add_le_add (mul_le_mul' hM₁ le_rfl) (mul_le_mul' hM₂ le_rfl)

end

end KineticTheory.Boltzmann
