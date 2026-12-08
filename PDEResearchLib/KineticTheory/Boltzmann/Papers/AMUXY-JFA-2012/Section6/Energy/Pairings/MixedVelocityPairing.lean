import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightBounds.SoftTrilinear

/-!
# The mixed macroscopic and microscopic velocity terms in (6.11)

In `J¹²` and `J²¹` (p. 997) one input of `Γ` is a macroscopic profile, a polynomial times `μ^{1/2}`.
Its non-isotropic norm is bounded by its ordinary `L²_v` norm (it is a Schwartz function), so the
minimum term of Theorem 1.2 costs only dissipation on the other input and the test. This file proves
that velocity estimate.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_globalCollisionForm_le_mixed`: the mixed velocity bound.
-/

open MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
/-- The ordinary `L²_v` norm of an element of the velocity graph. -/
private abbrev AMUXY.JFA.velocityOrdinaryNorm {K : CollisionKernel 3} (f : D K) := ‖f.toL2‖ₑ
/-- The collision (non-isotropic) norm of an element of the velocity graph. -/
private abbrev AMUXY.JFA.velocityGraphCollisionNorm
    {K : CollisionKernel 3} (f : D K) := ‖f.val.snd‖ₑ
local notation "L" => velocityOrdinaryNorm
local notation "J" => velocityGraphCollisionNorm

/-- In each mixed term of (6.11), the dissipation norm of the
macroscopic factor is bounded by its ordinary velocity norm. The
minimum in Theorem 1.2 then costs only dissipation on the other input. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_globalCollisionForm_le_mixed
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Fin 3 → D K,
      (J (u 0) ≤ M * L (u 0) →
        ‖hK.globalCollisionForm hγ u‖ₑ ≤ C * (L (u 0) * J (u 1)) * J (u 2)) ∧
      (J (u 1) ≤ M * L (u 1) →
        ‖hK.globalCollisionForm hγ u‖ₑ ≤ C * (J (u 0) * L (u 1)) * J (u 2)) := by
  obtain ⟨A, hA, hBound⟩ := hK.exists_collisionForm_le hγ
  obtain ⟨B, hB, hW⟩ := hK.exists_weightedVelocityNorm_le_collisionRoot
  let C := A * (1 + B * M + B)
  have hC : C ≠ ⊤ := by unfold C; finiteness
  refine ⟨C, hC, fun u => ?_⟩
  let N (j : Fin 3) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * (u j).toL2 v) 2 volume
  have hL (j : Fin 3) : N j ≤ L (u j) := by
    change _ ≤ ‖(u j).toL2‖ₑ
    rw [Lp.enorm_def]
    exact weightedVelocityNorm_le_unweighted hsoft _
  have hJ (j : Fin 3) : N j ≤ B * J (u j) := by
    have h := hW (u j).measurable_toL2
    rwa [(u j).collisionRoot_eq] at h
  have hN₂ := ne_top_of_le_ne_top enorm_ne_top (hL 1)
  have hmin : min (eLpNorm (u 0).toL2 2 volume * N 1)
      (N 0 * eLpNorm (u 1).toL2 2 volume) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hN₂) (min_le_left _ _)
  have h := (hBound (u 0).measurable_toL2 (u 1).measurable_toL2 (u 2).measurable_toL2
    (u 0).finite_dissipation (u 1).finite_dissipation (u 2).finite_dissipation hmin).2
  dsimp only at h
  rw [(u 0).collisionRoot_eq, (u 1).collisionRoot_eq, (u 2).collisionRoot_eq,
    ← Lp.enorm_def, ← Lp.enorm_def, ← hK.globalCollisionForm_apply hγ u] at h
  change ‖hK.globalCollisionForm hγ u‖ₑ ≤ A * (N 0 * J (u 1) + N 1 * J (u 0) +
    min (L (u 0) * N 1) (N 0 * L (u 1))) * J (u 2) at h
  constructor
  · intro h₀
    let U := L (u 0) * J (u 1)
    have h₁ : N 1 * J (u 0) ≤ (B * M) * U := by
      exact (mul_le_mul' (hJ 1) h₀).trans_eq (by unfold U; ac_rfl)
    have h₂ : min (L (u 0) * N 1) (N 0 * L (u 1)) ≤ B * U :=
      (min_le_left _ _).trans ((mul_le_mul' le_rfl (hJ 1)).trans_eq (by unfold U; ac_rfl))
    have hh := add_le_add (add_le_add (mul_le_mul' (hL 0) (le_rfl (a := J (u 1)))) h₁) h₂
    refine h.trans ((mul_le_mul' (mul_le_mul' le_rfl hh) le_rfl).trans_eq ?_)
    change A * (U + (B * M) * U + B * U) * J (u 2) = C * U * J (u 2)
    have he : U + (B * M) * U + B * U = (1 + B * M + B) * U := by
      rw [add_mul, add_mul, one_mul]
    rw [he]
    unfold C
    ac_rfl
  · intro h₁
    let U := J (u 0) * L (u 1)
    have h₀ : N 0 * J (u 1) ≤ (B * M) * U :=
      (mul_le_mul' (hJ 0) h₁).trans_eq (by unfold U; ac_rfl)
    have h₂ : min (L (u 0) * N 1) (N 0 * L (u 1)) ≤ B * U :=
      (min_le_right _ _).trans ((mul_le_mul' (hJ 0) le_rfl).trans_eq (by unfold U; ac_rfl))
    have hh := add_le_add (add_le_add h₀
      ((mul_le_mul' (hL 1) (le_rfl (a := J (u 0)))).trans_eq (mul_comm _ _))) h₂
    refine h.trans ((mul_le_mul' (mul_le_mul' le_rfl hh) le_rfl).trans_eq ?_)
    change A * ((B * M) * U + U + B * U) * J (u 2) = C * U * J (u 2)
    have he : (B * M) * U + U + B * U = (1 + B * M + B) * U := by
      rw [add_mul, add_mul, one_mul, add_comm U]
    rw [he]
    unfold C
    ac_rfl

end KineticTheory.Boltzmann
