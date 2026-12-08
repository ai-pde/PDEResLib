import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.FrozenIterationStep
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.WeakEquationLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Bounds.GeometricTimeLimit

/-!
# Passage to the nonlinear term in the frozen iteration

The iterate `g^{n+1}` solves the linear problem (5.1) with source `Γ(g^n, g^{n+1}) − L₂ g^n`. To
identify the limit as a solution of the nonlinear problem (1.3), the source must converge in time
`L²` of the dual of the dissipation graph. This file proves this on bounded time-energy balls, using
the bilinear bound `|Γ(f, g, z)| ≤ C (‖f‖_H D(g) + D(f) ‖g‖_H) D(z)` from Propositions 4.3 and 4.6.

## Main results

* `collisionSource_memLp`: the nonlinear source is square integrable in time.
* `collisionSource_tendsto_of_timeEnergy`: it is continuous in the time-energy norm on bounded
  balls.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "D" => phaseCollisionNorm
local notation "W" => PhaseDissipationSpace

/-- For two fields in a time-energy ball of radius `r`, the source `Γ(f, g) − L₂ f` lies in time
`L²` with values in the dual of the dissipation graph. -/
theorem collisionSource_memLp
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {μ : Measure ℝ} {f g : ℝ → W K I wt} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {r C₂ C₃ : ℝ} (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hfR : phaseTimeEnergySize μ f ≤ ENNReal.ofReal r)
    (hgR : phaseTimeEnergySize μ g ≤ ENNReal.ofReal r)
    (L₂ : W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ)
    (Γ : W K I wt →L[ℝ] W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ)
    (hL₂ : ∀ f z, ‖L₂ f z‖ ≤ C₃ * ‖f.toEnergy‖ * ‖z.toEnergy‖)
    (hΓ : ∀ f g z, ‖Γ f g z‖ ≤ C₂ * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D z) :
    MemLp (fun t => Γ (f t) (g t) - L₂ (f t)) 2 μ :=
  (collisionCorrectionSource_memLp_le hf hg
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfR) hr hC₂ hC₃ hgR L₂ Γ hL₂ hΓ).1

/-- On bounded time-energy balls, the nonlinear collision source is
continuous into time (L²) with values in the graph dual. -/
theorem collisionSource_tendsto_of_timeEnergy
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℕ → ℝ → W K I wt} {u : ℝ → W K I wt}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ) (hu : MemLp u 2 μ)
    {r C₂ C₃ : ℝ} (hr : 0 ≤ r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hfR : ∀ n, phaseTimeEnergySize μ (f n) ≤ ENNReal.ofReal r)
    (hgR : ∀ n, phaseTimeEnergySize μ (g n) ≤ ENNReal.ofReal r)
    (huR : phaseTimeEnergySize μ u ≤ ENNReal.ofReal r)
    (hft : Tendsto (fun n => phaseTimeEnergySize μ (f n - u)) atTop (𝓝 0))
    (hgt : Tendsto (fun n => phaseTimeEnergySize μ (g n - u)) atTop (𝓝 0))
    (L₂ : W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ)
    (Γ : W K I wt →L[ℝ] W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ)
    (hL₂ : ∀ f z, ‖L₂ f z‖ ≤ C₃ * ‖f.toEnergy‖ * ‖z.toEnergy‖)
    (hΓ : ∀ f g z, ‖Γ f g z‖ ≤ C₂ * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D z) :
    Tendsto (fun n => eLpNorm (fun t =>
      (Γ (f n t) (g n t) - L₂ (f n t)) - (Γ (u t) (u t) - L₂ (u t))) 2 μ) atTop (𝓝 0) := by
  let A := 2 * ENNReal.ofReal C₂ * ENNReal.ofReal r
  let B := ENNReal.ofReal C₃ * (μ Set.univ) ^ (1 / 2 : ℝ)
  have hA : A ≠ ⊤ := by dsimp [A]; finiteness
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  have hd {v : ℝ → W K I wt} (hv : MemLp v 2 μ)
      (hvR : phaseTimeEnergySize μ v ≤ ENNReal.ofReal r) :
      phaseTimeEnergySize μ (v - u) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      ((phaseTimeEnergySize_sub_le hv hu).trans (add_le_add hvR huR))
  have hΓ' (v z x : W K I wt) : ‖Γ.flip v z x‖ ≤
      C₂ * (‖v.toEnergy‖ * D z + D v * ‖z.toEnergy‖) * D x :=
    (hΓ z v x).trans_eq (by simp only [mul_comm, add_comm])
  have hBound (n : ℕ) :
      eLpNorm (fun t => (Γ (f n t) (g n t) - L₂ (f n t)) -
        (Γ (u t) (u t) - L₂ (u t))) 2 μ ≤
      (A + B) * phaseTimeEnergySize μ (f n - u) + A * phaseTimeEnergySize μ (g n - u) := by
    obtain ⟨h₁, h₁b⟩ := collisionCorrectionSource_memLp_le ((hf n).sub hu) (hg n)
      (hd (hf n) (hfR n)) hr hC₂ hC₃ (hgR n) L₂ Γ hL₂ hΓ
    obtain ⟨h₂, h₂b⟩ := collisionCorrectionSource_memLp_le (C₃ := 0) ((hg n).sub hu) hu
      (hd (hg n) (hgR n)) hr hC₂ (by norm_num) huR 0 Γ.flip
      (fun _ _ => by simp) hΓ'
    let X (t : ℝ) := Γ ((f n - u) t) (g n t) - L₂ ((f n - u) t)
    let Y (t : ℝ) := Γ.flip ((g n - u) t) (u t) -
      (0 : W K I wt →L[ℝ] W K I wt →L[ℝ] ℝ) ((g n - u) t)
    have he : (fun t => (Γ (f n t) (g n t) - L₂ (f n t)) -
        (Γ (u t) (u t) - L₂ (u t))) = X + Y := by
      funext t
      simp only [X, Y, Pi.add_apply, Pi.sub_apply, map_sub, sub_apply,
        ContinuousLinearMap.flip_apply, zero_apply, sub_zero]
      abel
    rw [he]
    exact (eLpNorm_add_le (p := 2) h₁.1 h₂.1 (by norm_num)).trans
      (add_le_add h₁b (by simpa only [ENNReal.ofReal_zero, zero_mul, add_zero, A] using h₂b))
  have ht := (ENNReal.Tendsto.const_mul (a := A + B) hft
    (Or.inr (ENNReal.add_ne_top.mpr ⟨hA, hB⟩))).add
      (ENNReal.Tendsto.const_mul (a := A) hgt (Or.inr hA))
  simp only [mul_zero, add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hBound

end KineticTheory.Boltzmann.AMUXY.JFA
