import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings

/-! # Time integrability of the differentiated collision sources

The component energy identity needs the source `t ↦ Γₐ(u(t), u(t))` to be square integrable in time
with values in the dual of the collision graph. The trilinear bound of Proposition 4.7, in the form
`‖Γₐ(f, g, v)‖ ≤ C (‖f‖_{H̃} ‖g‖_{B̃} + ‖f‖_{B̃} ‖g‖_{H̃}) ‖v‖_{B⁰}`, gives this whenever the energy
norm of `u` is essentially bounded.

## Main result

* `memLp_componentCollisionSource`.
-/

open Filter MeasureTheory PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph
local notation "D" => phaseCollisionNorm

/-- The local time energy bound `‖u(t)‖_{H̃} ≤ R` and the bilinear bound of Proposition 4.7 put the
differentiated nonlinear source `t ↦ Γₐ(u(t), u(t))` in `L²` in time, with values in the collision
graph dual. On `{‖u(t)‖_{H̃} ≤ R}` the bound gives `‖Γₐ(u(t), u(t))‖ ≤ 2 C R ‖u(t)‖`, and the right
side is in `L²`. -/
theorem memLp_componentCollisionSource {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    {μ : Measure ℝ} {u : ℝ → W K n ρ ℓ} (hu : MemLp u 2 μ)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hEnergy : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ R)
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hΓ : ∀ f g v, ‖Γ f g v‖ ≤ C * (‖f.toEnergy‖ * D g + D f * ‖g.toEnergy‖) * D v) :
    MemLp (fun t => Γ (u t) (u t)) 2 μ := by
  have hBound (t : ℝ) (ht : ‖(u t).toEnergy‖ ≤ R) : ‖Γ (u t) (u t)‖ ≤ (2 * C * R) * ‖u t‖ := by
    have hD {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
        (v : PhaseDissipationSpace K I wt) : D v ≤ ‖v‖ :=
      WithLp.norm_snd_le _ v.coordinates
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hE : ‖(u t).toEnergy‖ * D (u t) ≤ R * ‖u t‖ :=
      mul_le_mul ht (hD (u t)) (norm_nonneg _) hR
    apply (hΓ (u t) (u t) v).trans
    rw [mul_comm (D (u t))]
    calc
      _ ≤ C * (R * ‖u t‖ + R * ‖u t‖) * ‖v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hE hE) hC)
          (hD v) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hMajor := hu.norm.const_mul (2 * C * R)
  apply hMajor.of_le (Γ.aestronglyMeasurable_comp₂ hu.1 hu.1)
  filter_upwards [hEnergy] with t ht
  exact (hBound t ht).trans (le_abs_self _)

end KineticTheory.Boltzmann.AMUXY.JFA
