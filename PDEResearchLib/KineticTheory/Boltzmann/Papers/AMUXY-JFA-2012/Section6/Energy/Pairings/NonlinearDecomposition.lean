import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.ProjectionNorm

/-!
# The four contributions to the microscopic energy in (6.11)

The proof of (6.11) (p. 996) writes `(∂^α_x Γ(g, g), ∂^α_x g) = (∂^α_x Γ(g, g), ∂^α_x g₂)` and, with
`g = g₁ + g₂`, splits it into `J¹¹ + J¹² + J²¹ + J²²`. This file performs the splitting on the graph
and estimates the microscopic–microscopic term `J²²` (pp. 998–999) by Theorem 1.2 through
Proposition 4.3.

## Main results

* `phaseCollisionNorm_spatialMicroPart_sq`: the collision norm of `g₂` is the microscopic
  dissipation.
* `spatialNonlinearEnergy_macroMicro`: the four-term decomposition.
* `IsPowerLawNonCutoff.exists_spatialMicroscopicSelfEnergy_le`: the bound on `J²²`.
-/

open MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))
local notation "I" => PhaseDerivativeIndex
local notation "X" => smoothCollisionCore

/-- The collision norm of the microscopic graph field squared is the
microscopic dissipation in the forward energy inequality. -/
theorem AMUXY.JFA.phaseCollisionNorm_spatialMicroPart_sq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) :
    phaseCollisionNorm (spatialMicroPart hK u) ^ 2 = spatialMicroscopicDissipation u := by
  rw [← phaseDissipation_spatialMicroPart_toReal hK]
  let z := spatialMicroPart hK u
  have he := z.norm_sq
  change ‖z.coordinates‖ ^ 2 = ‖z.toEnergy‖ ^ 2 + (phaseDissipation K z.toEnergy).toReal at he
  rw [WithLp.prod_norm_sq_eq_of_L2] at he
  change ‖z.toEnergy‖ ^ 2 + ‖z.coordinates.snd‖ ^ 2 = _ at he
  change ‖z.coordinates.snd‖ ^ 2 = (phaseDissipation K z.toEnergy).toReal
  linarith only [he]

/-- The energy test sees only the microscopic part of a self-collision.
Expanding the two input slots gives the four terms of (6.11). -/
theorem AMUXY.JFA.spatialNonlinearEnergy_macroMicro {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : I (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    (u : W K N) :
    let a := spatialMacroPart hK u
    let m := spatialMicroPart hK u
    Γ u u u = Γ a a m + Γ a m m + Γ m a m + Γ m m m := by
  intro a m
  have hP : Γ u u a = 0 := by
    rw [spatialEnergyCollisionForm_eq_graphPairing hK hsoft hγ hN Γ hΓ]
    exact spatialEnergyGraphPairing_macro_eq_zero hK hγ u u
  have he : a + m = u := by
    change a + (u - a) = u
    abel
  calc
    Γ u u u = Γ u u (a + m) := congrArg (Γ u u) he.symm
    _ = Γ u u m := by rw [map_add, hP, zero_add]
    _ = Γ (a + m) (a + m) m := by rw [he]
    _ = _ := by simp only [map_add, add_apply]; ring

/-- The microscopic--microscopic contribution in (6.11) uses the
existing trilinear estimate of Proposition 4.3. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_spatialMicroscopicSelfEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ}
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ u v w, ‖Γ u v w‖ ≤
      C * (‖u.toEnergy‖ * phaseCollisionNorm v + phaseCollisionNorm u * ‖v.toEnergy‖) *
        phaseCollisionNorm w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : W K N,
      let m := spatialMicroPart hK u
      ‖Γ m m m‖ ≤ D * ‖u.toEnergy‖ * spatialMicroscopicDissipation u := by
  obtain ⟨A, hA, hP⟩ := hK.exists_norm_spatialMacroPart_le (N := N)
  refine ⟨2 * C * (1 + A), by positivity, ?_⟩
  intro u m
  have hM : ‖m.toEnergy‖ ≤ (1 + A) * ‖u.toEnergy‖ := by
    change ‖PhaseDissipationSpace.toEnergy (u - spatialMacroPart hK u)‖ ≤ _
    rw [map_sub, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right
      ((spatialMacroPart hK u).norm_toEnergy_le.trans (hP u)) _)
  calc
    _ ≤ C * (‖m.toEnergy‖ * phaseCollisionNorm m + phaseCollisionNorm m * ‖m.toEnergy‖) *
        phaseCollisionNorm m := hBound m m m
    _ = 2 * C * ‖m.toEnergy‖ * phaseCollisionNorm m ^ 2 := by ring
    _ ≤ _ := by
      rw [phaseCollisionNorm_spatialMicroPart_sq hK u, mul_assoc (2 * C) _ ‖u.toEnergy‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (by positivity)) (by
          rw [← phaseCollisionNorm_spatialMicroPart_sq hK u]
          positivity)

end KineticTheory.Boltzmann
