import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.FrozenCorrection

/-!
# Controlling the corrections in time energy and dissipation

This file defines the time-energy size used throughout the Section 5 iteration,
`phaseTimeEnergySize μ f = max(ess sup_t ‖f(t)‖_H, ‖f‖_{L²_t W})`, and bounds it by the framework's
energy inequality. For a zero-data correction it gives the linear bound `size(u) ≤ C ‖F‖_{L²_t W*}`
in the source, which is the contraction estimate of the iteration (the analogue of (5.5) and (5.8)
with `g₀ = 0`).

## Main results

* `phaseTimeEnergySize`: the time-energy size.
* `phaseTimeEnergySize_add_le`: the triangle inequality.
* `phaseTimeEnergySize_le_of_energyBound`: the framework energy bound controls both parts.
* `exists_zeroData_timeEnergy_le`: the linear bound for zero-data corrections.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => PhaseDissipationSpace
local notation "H" => PhaseSobolevSpace

/-- The larger of the uniform-in-time energy norm and the square-integrable
time norm of the phase graph. -/
def phaseTimeEnergySize {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {weight : PhaseWeight 3 3} (μ : Measure ℝ) (f : ℝ → W K I weight) : ℝ≥0∞ :=
  max (eLpNorm (fun t => (f t).toEnergy) ∞ μ) (eLpNorm f 2 μ)

/-- A bound on the time-energy size is a bound on the essential supremum of the energy norm together
with a bound on the time `L²` norm of the graph. -/
theorem phaseTimeEnergySize_eq_le {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {weight : PhaseWeight 3 3} (μ : Measure ℝ) (f : ℝ → W K I weight) (r : ℝ≥0∞) :
    phaseTimeEnergySize μ f ≤ r ↔
      (∀ᵐ t ∂μ, ‖(f t).toEnergy‖ₑ ≤ r) ∧ eLpNorm f 2 μ ≤ r := by
  simp only [phaseTimeEnergySize, max_le_iff, eLpNorm_exponent_top]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨ae_le_eLpNormEssSup.mono fun _ ht => ht.trans h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨eLpNormEssSup_le_of_ae_enorm_bound h₁, h₂⟩

/-- The time energy size satisfies the triangle inequality for square-integrable
graph fields. -/
theorem phaseTimeEnergySize_add_le {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {weight : PhaseWeight 3 3} {μ : Measure ℝ} {f g : ℝ → W K I weight}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    phaseTimeEnergySize μ (f + g) ≤ phaseTimeEnergySize μ f + phaseTimeEnergySize μ g := by
  let L : W K I weight →L[ℝ] H I weight := PhaseDissipationSpace.toEnergy
  have h₁ := (phaseTimeEnergySize_eq_le μ f _).mp le_rfl
  have h₂ := (phaseTimeEnergySize_eq_le μ g _).mp le_rfl
  apply (phaseTimeEnergySize_eq_le μ _ _).mpr
  refine ⟨?_, (eLpNorm_add_le hf.1 hg.1 (by norm_num)).trans (add_le_add h₁.2 h₂.2)⟩
  filter_upwards [h₁.1, h₂.1] with t ht hs
  change ‖L (f t + g t)‖ₑ ≤ _
  rw [map_add]
  exact (enorm_add_le _ _).trans (add_le_add ht hs)

/-- The squared time norm is the integral of the squared real norm for an
actual square-integrable field. -/
theorem eLpNorm_two_sq_eq_ofReal_integral {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure ℝ} {f : ℝ → Y} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) := by
  rw [eLpNorm_two_sq, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) ((memLp_two_iff_integrable_sq_norm hf.1).1 hf).1]
  have hEq : (fun t => ENNReal.ofReal (‖f t‖ ^ 2)) = fun t => ‖f t‖ₑ ^ 2 := by
    funext t
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hEq, ← eLpNorm_two_sq]
  exact (ENNReal.ofReal_toReal (ENNReal.pow_ne_top hf.eLpNorm_ne_top)).symm

/-- The framework energy bound controls both terms of the time-energy norm. -/
theorem phaseTimeEnergySize_le_of_energyBound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3}
    (P : LinearEvolutionData V (W K I weight) (H I weight))
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy)
    {u₀ : H I weight} {F : ℝ → StrongDual ℝ (W K I weight)}
    (u : Lp (W K I weight) 2 P.μ)
    (h₁ : ∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 ≤ P.energyBound u₀ F)
    (h₂ : P.gardingConst * (∫ t in Ioo 0 P.T, ‖u t‖ ^ 2) ≤ P.energyBound u₀ F) :
    phaseTimeEnergySize P.μ u ≤
      ENNReal.ofReal (√(P.energyBound u₀ F / min 1 P.gardingConst)) := by
  let c := min 1 P.gardingConst
  let E := P.energyBound u₀ F
  have hc : 0 < c := lt_min zero_lt_one P.gardingConst_pos
  have hE : 0 ≤ E := by
    apply (mul_nonneg P.gardingConst_pos.le ?_).trans h₂
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hEc : 0 ≤ E / c := div_nonneg hE hc.le
  apply (phaseTimeEnergySize_eq_le P.μ u _).mpr
  refine ⟨?_, ?_⟩
  · rw [hPWH] at h₁
    filter_upwards [h₁] with t ht
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (Real.le_sqrt (norm_nonneg _) hEc).mpr
    exact ht.trans (by simpa only [div_one] using
      (div_le_div_of_nonneg_left hE hc (min_le_left (1 : ℝ) P.gardingConst)))
  · apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast]
    rw [eLpNorm_two_sq_eq_ofReal_integral (Lp.memLp u),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hEc]
    apply ENNReal.ofReal_le_ofReal
    exact ((le_div_iff₀ P.gardingConst_pos).mpr (by simpa only [mul_comm] using h₂)).trans
      (div_le_div_of_nonneg_left hE hc (min_le_right (1 : ℝ) P.gardingConst))

/-- A zero-data correction has time-energy norm bounded linearly by the
square-integrable dual source. Only the common bound on the frozen exponent
enters the constant. -/
theorem exists_zeroData_timeEnergy_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {weight : PhaseWeight 3 3}
    (P : LinearEvolutionData V (W K I weight) (H I weight))
    (hPWH : P.incWH = PhaseDissipationSpace.toEnergy) {R : ℝ} (hR : P.backwardRate 0 0 ≤ R)
    {F : ℝ → StrongDual ℝ (W K I weight)} (hF : MemLp F 2 P.μ) :
    ∃ u : Lp (W K I weight) 2 P.μ, P.IsWeakSolution 0 F u ∧
      phaseTimeEnergySize P.μ u ≤
        ENNReal.ofReal (√(Real.exp (2 * R) / (P.gardingConst * min 1 P.gardingConst))) *
          eLpNorm F 2 P.μ := by
  obtain ⟨u, hu, h₁, h₂⟩ := P.exists_weak_solution 0 hF
  refine ⟨u, hu, (phaseTimeEnergySize_le_of_energyBound P hPWH u h₁ h₂).trans ?_⟩
  let c := P.gardingConst
  let k := min 1 c
  let n := (eLpNorm F 2 P.μ).toReal
  let a := Real.exp (2 * R) / (c * k)
  have hc : 0 < c := P.gardingConst_pos
  have hk : 0 < k := lt_min zero_lt_one hc
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hI : (∫ t in Ioo 0 P.T, ‖F t‖ ^ 2) = n ^ 2 := by
    have h := congrArg ENNReal.toReal (eLpNorm_two_sq_eq_ofReal_integral hF)
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at h
    exact h.symm
  have hE : P.energyBound 0 F / k ≤ a * n ^ 2 := by
    unfold LinearEvolutionData.energyBound
    rw [norm_zero, zero_pow two_ne_zero, zero_add, hI]
    have hExp : Real.exp (2 * P.backwardRate 0 0) ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.2 (by linarith only [hR])
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (div_nonneg (sq_nonneg _) hc.le)) hk.le |>.trans_eq ?_
    dsimp [a]
    ring
  rw [← ENNReal.ofReal_toReal hF.eLpNorm_ne_top, ← ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.sqrt_le_sqrt hE
  rwa [Real.sqrt_mul ha, Real.sqrt_sq ENNReal.toReal_nonneg] at he

end KineticTheory.Boltzmann.AMUXY.JFA
