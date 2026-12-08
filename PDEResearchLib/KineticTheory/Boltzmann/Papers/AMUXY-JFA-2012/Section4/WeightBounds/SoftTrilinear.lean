import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.ContinuousForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace

/-! # The velocity estimate used in Proposition 4.3

In the soft range `γ + 2s ≤ 0` the proof of Proposition 4.3 in [AMUXY12] uses Theorem 1.2 without
the minimum term, via the inequalities (4.5)

  `‖f‖_{L²_{s+γ/2}} ≤ ‖f‖_{L²}`,  `‖f‖_{L²_{s+γ/2}} ≲ |||f|||`.

This file proves both inequalities and the resulting unweighted form of Theorem 1.2 for the
continuous trilinear form on the velocity dissipation space:

  `|(Γ(f, g), h)| ≤ C (‖f‖_{L²} |||g||| + |||f||| ‖g‖_{L²}) |||h|||`.

## Main results

* `AMUXY.JFA.weightedVelocityNorm_le_unweighted`: the first inequality of (4.5).
* `IsPowerLawNonCutoff.exists_weightedVelocityNorm_le_collisionRoot`: the second inequality.
* `IsPowerLawNonCutoff.exists_enorm_globalCollisionForm_le_unweighted`: the unweighted
  Theorem 1.2 bound, for `γ > max(-3, -3/2 - 2s)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace

/-- The first inequality of (4.5). The soft-potential velocity weight is at most one:
`‖⟨v⟩^{s+γ/2} f‖_{L²} ≤ ‖f‖_{L²}`. -/
theorem AMUXY.JFA.weightedVelocityNorm_le_unweighted {s γ : ℝ} (hsoft : SoftPotential s γ)
    (f : V → ℝ) : eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume ≤
      eLpNorm f 2 volume := by
  have h : s + γ / 2 ≤ 0 := by
    have hs : γ + 2 * s ≤ 0 := hsoft
    linarith
  apply eLpNorm_mono_ae
  exact Eventually.of_forall fun v => by
    rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) h) (norm_nonneg (f v))

/-- The second inequality of (4.5), including the comparison constant of Proposition 2.2:
`‖⟨v⟩^{s+γ/2} f‖_{L²} ≤ B |||f|||` for measurable `f`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedVelocityNorm_le_collisionRoot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume ≤
        B * nonIsotropicEnergy K f ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, h⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨B ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB,
    fun {f} hf => ?_⟩
  have h' := ENNReal.rpow_le_rpow (h hf) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (γ + 2 * s) / 2 = s + γ / 2 by ring] at h'
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h'
  exact h'

/-- The unweighted form of Theorem 1.2 used in Proposition 4.3.
The minimum term is absorbed using the dissipation bound in (4.5). For `u : Fin 3 → D K` in the
velocity dissipation space, `‖(u i).toL2‖` is the `L²` norm and `‖(u i).val.snd‖` is `|||u i|||`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_globalCollisionForm_le_unweighted
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Fin 3 → D K,
      ‖hK.globalCollisionForm hγ u‖ₑ ≤ C *
        (‖(u 0).toL2‖ₑ * ‖(u 1).val.snd‖ₑ + ‖(u 0).val.snd‖ₑ * ‖(u 1).toL2‖ₑ) *
        ‖(u 2).val.snd‖ₑ := by
  obtain ⟨A, hA, h⟩ := hK.exists_collisionForm_le hγ
  obtain ⟨B, hB, hW⟩ := hK.exists_weightedVelocityNorm_le_collisionRoot
  refine ⟨A * (1 + B), ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr ⟨by norm_num, hB⟩),
    fun u => ?_⟩
  let f := (u 0).toL2
  let g := (u 1).toL2
  let N (a : V → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * a v) 2 volume
  have hgW : N g ≠ ⊤ := ne_top_of_le_ne_top (Lp.eLpNorm_ne_top g)
    (weightedVelocityNorm_le_unweighted hsoft g)
  have hm : min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hgW) (min_le_left _ _)
  rw [hK.globalCollisionForm_apply]
  have hbound := (h (u 0).measurable_toL2 (u 1).measurable_toL2 (u 2).measurable_toL2
    (u 0).finite_dissipation (u 1).finite_dissipation (u 2).finite_dissipation hm).2
  dsimp only at hbound
  rw [(u 0).collisionRoot_eq, (u 1).collisionRoot_eq, (u 2).collisionRoot_eq] at hbound
  have hNf : N f ≤ B * ‖(u 0).val.snd‖ₑ :=
    (hW (u 0).measurable_toL2).trans_eq (congrArg (B * ·) (u 0).collisionRoot_eq)
  have hf₂ : N f ≤ ‖f‖ₑ := by
    rw [Lp.enorm_def]
    exact weightedVelocityNorm_le_unweighted hsoft f
  have hg₂ : N g ≤ ‖g‖ₑ := by
    rw [Lp.enorm_def]
    exact weightedVelocityNorm_le_unweighted hsoft g
  let U := ‖f‖ₑ * ‖(u 1).val.snd‖ₑ
  let W := ‖(u 0).val.snd‖ₑ * ‖g‖ₑ
  have hb : N f * ‖(u 1).val.snd‖ₑ + N g * ‖(u 0).val.snd‖ₑ +
      min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≤ (1 + B) * (U + W) := calc
    _ ≤ U + W + B * W := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_left hf₂ _)
          ((mul_comm (N g) _).le.trans (mul_le_mul_right hg₂ _))
      · refine (min_le_right _ _).trans ?_
        rw [← Lp.enorm_def g, ← mul_assoc]
        exact mul_le_mul_left hNf _
    _ ≤ (1 + B) * (U + W) := by
      rw [add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_right (show W ≤ U + W from le_add_self) B) _
  exact hbound.trans
    ((mul_le_mul_left (mul_le_mul_right hb A) _).trans_eq (by
      dsimp only [U, W, f, g]
      ac_rfl))

end KineticTheory.Boltzmann
