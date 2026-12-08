import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.FrozenEnergyBound

/-!
# Time-integrable sources for the frozen iteration

The difference of two consecutive frozen iterates solves (5.1) with zero data and a source of the
form `Γ(e, u) − L₂ e`, where `e` is the difference of the two frozen inputs. This file shows that
`Γ(e, u)` is in time `L²` with values in the graph dual, with an explicit bound: in each of the two
products of the bilinear estimate, the uniform energy bound of one field is paired with the
time-integrated dissipation of the other.

## Main results

* `memLp_collisionSource_and_eLpNorm_le`: membership and the norm bound.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "D" => phaseCollisionNorm

/-- The difference source of the frozen iteration is in time (L²) of the
graph dual. The two terms pair the uniform energy bound of one field with
the time-integrated graph norm of the other. -/
theorem memLp_collisionSource_and_eLpNorm_le
    {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    {μ : Measure ℝ} {f g : ℝ → PhaseDissipationSpace K I wt}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {r₁ r₂ C : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hC : 0 ≤ C)
    (h₁ : ∀ᵐ t ∂μ, ‖(f t).toEnergy‖ ≤ r₁) (h₂ : ∀ᵐ t ∂μ, ‖(g t).toEnergy‖ ≤ r₂)
    (Γ : PhaseDissipationSpace K I wt →L[ℝ] PhaseDissipationSpace K I wt →L[ℝ]
      PhaseDissipationSpace K I wt →L[ℝ] ℝ)
    (hΓ : ∀ u v z, ‖Γ u v z‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D z) :
    MemLp (fun t => Γ (f t) (g t)) 2 μ ∧
      eLpNorm (fun t => Γ (f t) (g t)) 2 μ ≤
        ENNReal.ofReal C * (ENNReal.ofReal r₁ * eLpNorm g 2 μ +
          ENNReal.ofReal r₂ * eLpNorm f 2 μ) := by
  let Y := PhaseDissipationSpace K I wt
  let a (t : ℝ) := r₁ * ‖g t‖
  let b (t : ℝ) := r₂ * ‖f t‖
  let q (t : ℝ) := C * (a t + b t)
  have ha : MemLp a 2 μ := hg.norm.const_mul _
  have hb : MemLp b 2 μ := hf.norm.const_mul _
  have hq : MemLp q 2 μ := (ha.add hb).const_mul _
  have hm : AEStronglyMeasurable (fun t => Γ (f t) (g t)) μ :=
    Γ.aestronglyMeasurable_comp₂ hf.1 hg.1
  have hpt : ∀ᵐ t ∂μ, ‖Γ (f t) (g t)‖ ≤ ‖q t‖ := by
    filter_upwards [h₁, h₂] with t hFt hGt
    have hD (z : Y) : D z ≤ ‖z‖ := WithLp.norm_snd_le _ z.coordinates
    have hq₀ : 0 ≤ q t := by dsimp [q, a, b]; positivity
    rw [Real.norm_of_nonneg hq₀]
    apply ContinuousLinearMap.opNorm_le_bound _ hq₀
    intro z
    refine (hΓ _ _ z).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
      (hD z) (norm_nonneg _) hq₀
    · exact mul_le_mul hFt (hD _) (norm_nonneg _) hr₁
    · dsimp [b]
      rw [mul_comm r₂]
      exact mul_le_mul (hD _) hGt (norm_nonneg _) (norm_nonneg _)
  refine ⟨hq.of_le hm hpt, (eLpNorm_mono_ae hpt).trans ?_⟩
  change eLpNorm (C • (a + b)) 2 μ ≤ _
  rw [eLpNorm_const_smul]
  have hA : eLpNorm a 2 μ = ENNReal.ofReal r₁ * eLpNorm g 2 μ := by
    change eLpNorm (r₁ • fun t => ‖g t‖) 2 μ = _
    rw [eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg hr₁]
  have hB : eLpNorm b 2 μ = ENNReal.ofReal r₂ * eLpNorm f 2 μ := by
    change eLpNorm (r₂ • fun t => ‖f t‖) 2 μ = _
    rw [eLpNorm_const_smul, eLpNorm_norm, Real.enorm_of_nonneg hr₂]
  rw [Real.enorm_of_nonneg hC, ← hA, ← hB]
  exact mul_le_mul' le_rfl (eLpNorm_add_le ha.1 hb.1 (by norm_num))

end KineticTheory.Boltzmann.AMUXY.JFA
