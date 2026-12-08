import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinearDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothPhaseCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.SmoothEnergyCore

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.PhysicalEquation

/-!
# Agreement of the spatial graph and smooth phase collision pairings

Proposition 4.3 (spatial derivatives, Section 5.2) and Proposition 4.6 (weighted mixed derivatives,
Section 5.1) are formalized through two different extensions of the collision form to phase space.
This file checks that both agree with the same symmetric weak collision pairing on smooth compactly
supported fields, and that the spatial graph pairing uses the physical velocity representatives.
This is needed to identify the solution of Theorem 5.5 as a physical weak solution.

## Main results

* `spatialCollisionPairing_congr_ae`: the spatial pairing depends only on the almost everywhere
  class of the inputs.
* `IsPowerLawNonCutoff.spatialCollisionPairing_eq_physical`: agreement with the physical velocity
  pairing.
* `IsPowerLawNonCutoff.spatialCollisionPairing_eq_core`: agreement with the smooth phase collision
  pairing on the core.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "Vel₃" => Vel 3
local notation "S" => smoothCollisionCore

/-- The global spatial pairing is unchanged on equal almost everywhere
phase representatives with finite energy and dissipation. -/
theorem spatialCollisionPairing_congr_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f g : Fin 3 → Phase → ℝ} (hf : ∀ i, Measurable (f i))
    (hg : ∀ i, Measurable (g i)) (hf₂ : ∀ i, MemLp (f i) 2 volume)
    (hfD : ∀ i, sliceDissipation K (f i) ≠ ⊤) (he : ∀ i, f i =ᵐ[volume] g i) :
    spatialCollisionPairing hK hγ (f 0) (f 1) (f 2) =
      spatialCollisionPairing hK hγ (g 0) (g 1) (g 2) := by
  have h₂ (i : Fin 3) := (hf₂ i).ae_eq (he i)
  have hD (i : Fin 3) : sliceDissipation K (g i) ≠ ⊤ := by
    rw [sliceDissipation_eq_eLpNorm_sq K (hg i), ← eLpNorm_congr_ae
      (phaseCollisionVector_congr_ae K (he i)), ← sliceDissipation_eq_eLpNorm_sq K (hf i)]
    exact hfD i
  have h (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Vel₃),
      (velocitySlice K (f i) x).toL2 = (velocitySlice K (g i) x).toL2 := by
    have hfg : ∀ᵐ x ∂(volume : Measure Vel₃),
        (fun v => f i (x, v)) =ᵐ[volume] fun v => g i (x, v) :=
      Measure.ae_ae_of_ae_prod (he i)
    filter_upwards [ae_velocitySlice_toL2_ae_eq (hf₂ i)
      (memLp_sliceCollisionVector_of_sliceDissipation (hf i) (hfD i)),
      ae_velocitySlice_toL2_ae_eq (h₂ i)
        (memLp_sliceCollisionVector_of_sliceDissipation (hg i) (hD i)),
      hfg] with x h₁ h₂' h3
    exact Lp.ext (h₁.trans (h3.trans h₂'.symm))
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [spatialCollisionIntegrand, hK.globalCollisionForm_apply]
  change collisionForm K (velocitySlice K (f 0) x).toL2
    (velocitySlice K (f 1) x).toL2 (velocitySlice K (f 2) x).toL2 =
      collisionForm K (velocitySlice K (g 0) x).toL2
        (velocitySlice K (g 1) x).toL2 (velocitySlice K (g 2) x).toL2
  rw [hx 0, hx 1, hx 2]

/-- The graph pairing uses the physical velocity representatives for
ordinary phase fields with finite dissipation. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.spatialCollisionPairing_eq_physical
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (f : Fin 3 → Phase → ℝ) (hf : ∀ i, Measurable (f i))
    (hf₂ : ∀ i, MemLp (f i) 2 volume) (hfD : ∀ i, sliceDissipation K (f i) ≠ ⊤) :
    spatialCollisionPairing hK hγ (f 0) (f 1) (f 2) =
      physicalPhaseCollision K (f 0) (f 1) (f 2) := by
  have he (i : Fin 3) := ae_velocitySlice_toL2_ae_eq
    (μ := (volume : Measure Vel₃)) (hf₂ i)
    (memLp_sliceCollisionVector_of_sliceDissipation (hf i) (hfD i))
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact hK.globalCollisionForm_eq_of_ae hγ ![velocitySlice K (f 0) x, velocitySlice K (f 1) x,
    velocitySlice K (f 2) x] (fun i => (hf i).comp (by fun_prop))
    (fun i => by fin_cases i <;> exact hx _)

/-- On smooth compact phase fields, Proposition 4.3 uses the same
symmetric weak collision pairing as Proposition 4.6. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.spatialCollisionPairing_eq_core
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) (f g h : S) :
    spatialCollisionPairing hK hγ f g h =
      phaseBackgroundPairing K (maxwellianDerivative []) f g h := by
  let F := smoothVelocitySlice f f.property.1 f.property.2
  let G := smoothVelocitySlice g g.property.1 g.property.2
  let H := smoothVelocitySlice h h.property.1 h.property.2
  have hLp (q : S) : MemLp (q : Phase → ℝ) 2 volume :=
    q.property.1.continuous.memLp_of_hasCompactSupport q.property.2
  have hD (q : S) : sliceDissipation K q ≠ ⊤ :=
    (hK.exists_smoothSliceEnergy_le (q.property.1.of_le (by simp)) q.property.2).1
  apply integral_congr_ae
  filter_upwards [ae_spatialCollisionIntegrand_eq_smooth hK hγ
    f.property.1.continuous.measurable g.property.1.continuous.measurable
    h.property.1.continuous.measurable (hLp f) (hLp g) (hLp h)
    (hD f) (hD g) (hD h) F G H (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)] with x hx
  rw [hx]
  change smoothCollisionPairing K (F x) (G x) (H x) =
    backgroundCollisionPairing K (maxwellianDerivative []) (F x) (G x) (H x)
  rw [hK.backgroundCollisionPairing_nil_eq_collisionForm]
  exact (hK.collisionForm_eq_smoothCollisionPairing _ _ _
    (hK.tendsto_symmetricPairing_schwartz _ _ _)).symm

end KineticTheory.Boltzmann.AMUXY.JFA
