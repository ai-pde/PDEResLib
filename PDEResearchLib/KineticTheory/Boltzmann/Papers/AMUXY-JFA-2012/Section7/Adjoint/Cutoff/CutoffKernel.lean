import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.CutoffRelativeMeasure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundAngularLimit

/-! # The velocity pairing restricted in relative speed

To identify the weighted collision form on the Riesz lift of a compact test with the physical
pairing of (1.3), the collision operator is approximated by kernels with an angular cutoff `ε` and a
relative-speed bound `|v - v_*| < R`. At finite `ε` and `R` the collision output of smooth inputs is
an honest phase function (`CutoffOutput.lean`). This file introduces the relative-speed restriction
and shows that removing it recovers the full pairing.

## Main results

* `relativeSpeedRestriction`: the kernel `1_{|v - v_*| < R} B(v - v_*, σ)`.
* `relativeSpeedRestriction_collisionMeasure`: its collision measure is the restriction of the
  original one to `{|v - v_*| < R}`.
* `tendsto_backgroundCollisionPairing_relativeSpeedRestriction`: as `R → ∞` the restricted velocity
  pairing converges to the full one, by dominated convergence.

## Implementation notes

The restriction only changes the kinetic factor, so all angular properties of the kernel are
kept.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "Y" => V × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-- The kernel restricted to relative speeds `|v - v_*| < R`: its kinetic part is `1_{r < R} Φ(r)`
and its angular part is unchanged. Used in testing the cutoff operator. -/
def relativeSpeedRestriction (K : CollisionKernel 3) (R : ℝ) : CollisionKernel 3 where
  kin := (Iio R).indicator K.kin
  ang := K.ang
  kin_nonneg _r := indicator_nonneg (fun r _ => K.kin_nonneg r) _
  ang_nonneg := K.ang_nonneg

/-- The restricted kinetic factor is measurable when the original one is. -/
theorem measurable_relativeSpeedRestriction_kin {K : CollisionKernel 3} (hk : Measurable K.kin)
    (R : ℝ) : Measurable (relativeSpeedRestriction K R).kin := hk.indicator measurableSet_Iio

/-- Pointwise form of the restricted kernel: `B(z, σ)` if `|z| < R`, and `0` otherwise. -/
theorem relativeSpeedRestriction_B (K : CollisionKernel 3) (R : ℝ) (z σ : V) :
    (relativeSpeedRestriction K R).B z σ = if ‖z‖ < R then K.B z σ else 0 := by
  by_cases h : ‖z‖ < R <;> simp [relativeSpeedRestriction, CollisionKernel.B, h]

/-- Relative-speed restriction is restriction of the collision measure to the same inequality
`|v - v_*| < R` on the two incoming velocities. -/
theorem relativeSpeedRestriction_collisionMeasure (K : CollisionKernel 3) (R : ℝ) :
    (relativeSpeedRestriction K R).collisionMeasure =
      K.collisionMeasure.restrict {z : Z | ‖z.1.1 - z.1.2‖ < R} := by
  let A : Set Z := {z : Z | ‖z.1.1 - z.1.2‖ < R}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  unfold CollisionKernel.collisionMeasure
  change _ = (_ : Measure Z).restrict A
  rw [restrict_withDensity hA, ← withDensity_indicator hA]
  congr 1
  funext z
  by_cases h : ‖z.1.1 - z.1.2‖ < R
  · simp [A, relativeSpeedRestriction_B, h]
  · simp [A, relativeSpeedRestriction_B, h]

/-- As `R → ∞`, the restricted background pairing converges to the full cutoff pairing, provided the
symmetric integrand is integrable. The proof is dominated convergence: the indicators
`1_{|v - v_*| < R}` increase to one. -/
theorem tendsto_backgroundCollisionPairing_relativeSpeedRestriction {K : CollisionKernel 3}
    (m f g h : V → ℝ) (hInt : Integrable (backgroundCollisionIntegrand m f g h)
      K.collisionMeasure) :
    Tendsto (fun R => backgroundCollisionPairing (relativeSpeedRestriction K R) m f g h)
      atTop (𝓝 (backgroundCollisionPairing K m f g h)) := by
  let F := backgroundCollisionIntegrand m f g h
  let A (R : ℝ) : Set Z := {z | ‖z.1.1 - z.1.2‖ < R}
  have hA (R : ℝ) : MeasurableSet (A R) := measurableSet_lt (by fun_prop) measurable_const
  let G (R : ℝ) := (A R).indicator F
  have hIntG : ∀ R : ℝ, AEStronglyMeasurable (G R) K.collisionMeasure :=
    fun R => hInt.aestronglyMeasurable.indicator (hA R)
  have hNorm : ∀ R : ℝ, ∀ x : Z, ‖G R x‖ ≤ ‖F x‖ := by
    intro R x
    by_cases h : x ∈ A R <;> simp [G, h]
  have hPoint (z : Z) : Tendsto (fun R => G R z) atTop (𝓝 (F z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖z.1.1 - z.1.2‖] with R hR
    exact (indicator_of_mem (show z ∈ A R from hR) F).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z : Z => ‖F z‖) (Eventually.of_forall hIntG)
    (Eventually.of_forall fun R => ae_of_all _ (hNorm R)) hInt.norm (ae_of_all _ hPoint)
  have he (R : ℝ) :
      backgroundCollisionPairing (relativeSpeedRestriction K R) m f g h =
        (1 / 2 : ℝ) * ∫ z, G R z ∂K.collisionMeasure := by
    unfold backgroundCollisionPairing G
    rw [integral_indicator (hA R), relativeSpeedRestriction_collisionMeasure]
  simp_rw [he]
  exact ht.const_mul (1 / 2 : ℝ)

end KineticTheory.Boltzmann.AMUXY.JFA
