import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Cutoff.UniformCutoff
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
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

/-! # Transferring fixed input Gaussian decay to the cutoff test

Suppose the two fixed inputs of a collision pairing share a Gaussian factor `G_a(v)`. Since
`G_a(v') G_a(v'_*) = G_a(v) G_a(v_*)` by conservation of energy, the factor can be moved from the
inputs to the background and to the test in both collision configurations. This lets an extra
polynomial weight on the test be absorbed. It is used to prove the uniform bounds of
`CutoffWeightedBound.lean`.

## Main results

* `cutoffGaussianSchwartz`: the Gaussian `G_a` as a Schwartz function.
* `exists_cutoffGaussianBackground_bounds`: `G_a ∂^E μ^{1/2}` and its derivative are dominated by
  `G_{3/16}`.
* `backgroundGaussian_collisionPair`: the collision invariance of `G_a(v) G_a(v_*)`.
* `phaseBackgroundIntegrand_gaussian_transfer`: the transfer identity for the integrand.

## Implementation notes

`exists_cutoffGaussianBackground_bounds` writes `∂^E μ^{1/2}` as a polynomial times a Gaussian
(`maxwellianDerivative_gaussianProfile`). It then bounds the product with `G_a` and its gradient by
`exists_gaussianProfile_bounds`. The transfer identity is algebraic: the energy conservation
`|v'|² + |v'_*|² = |v|² + |v_*|²` makes `G_a(v) G_a(v_*)` collision invariant.
-/

open MeasureTheory Metric PDEResLib
open scoped ContDiff ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "G" => backgroundGaussian

/-- The Gaussian `G_a` with positive exponent, as an element of the Schwartz space. -/
def cutoffGaussianSchwartz (a : ℝ) (ha : 0 < a) : S :=
  (((2 : ℝ) * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (-(2 * a)) •
    stdMaxwellianPowerRealSchwartz 3 (2 * a) (by positivity)

/-- Pointwise value of `cutoffGaussianSchwartz`. -/
@[simp]
theorem cutoffGaussianSchwartz_apply {a : ℝ} (ha : 0 < a) (v : V) :
    cutoffGaussianSchwartz a ha v = G a v := by
  let c := ((2 : ℝ) * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  rw [cutoffGaussianSchwartz, smul_apply, smul_eq_mul, stdMaxwellianPowerRealSchwartz_apply,
    maxwellian_power_gaussian, neg_mul, ← backgroundGaussian]
  change c ^ (-(2 * a)) * (c ^ (2 * a) * G ((2 * a) / 2) v) = _
  rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul,
    show (2 * a) / 2 = a by ring]

/-- Multiplication by a Gaussian modifies the fixed Maxwellian derivative within the same Gaussian
bounds used for the tested integrand: `G_a ∂^E μ^{1/2}` and its derivative are at most `A G_{3/16}`.
-/
theorem exists_cutoffGaussianBackground_bounds {a : ℝ} (ha : 0 < a) (E : List V) :
    ∃ (m : S) (A : ℝ), 0 ≤ A ∧
      (∀ v : V, m v = G a v * maxwellianDerivative E v) ∧
      (∀ v : V, ‖m v‖ ≤ A * G (3 / 16) v) ∧
      (∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16) v) := by
  let q := cutoffGaussianSchwartz a ha
  let m := SchwartzMap.smulLeftCLM ℝ (q : V → ℝ) (maxwellianDerivative E)
  obtain ⟨r, hr⟩ := maxwellianDerivative_gaussianProfile E
  let r' := SchwartzMap.smulLeftCLM ℝ (q : V → ℝ) r
  have hm (v : V) : m v = G a v * maxwellianDerivative E v := by
    dsimp only [m]
    rw [SchwartzMap.smulLeftCLM_apply_apply q.hasTemperateGrowth, smul_eq_mul]
    simp [q]
  have hEq : (m : V → ℝ) = fun v => G (3 / 16) v * r' v := by
    funext v
    rw [hm, hr]
    dsimp only [r']
    rw [SchwartzMap.smulLeftCLM_apply_apply q.hasTemperateGrowth, smul_eq_mul]
    simp only [q, cutoffGaussianSchwartz_apply]
    ac_rfl
  obtain ⟨C, hC, h⟩ := exists_gaussianProfile_bounds (3 / 16) (by norm_num) r'
  refine ⟨m, C, hC, hm, fun v => ?_, ?_⟩
  · rw [show m v = G (3 / 16) v * r' v from congrFun hEq v]
    exact (h v).1
  · rw [hEq]
    exact fun v => (h v).2

/-- The product of identical Gaussian factors is invariant under collisions:
`G_a(v') G_a(v'_*) = G_a(v) G_a(v_*)`. -/
theorem backgroundGaussian_collisionPair (a : ℝ) (z : Z) :
    G a (collisionPair z).2.1 * G a (collisionPair z).2.2 = G a z.1.1 * G a z.1.2 := by
  dsimp only [backgroundGaussian, collisionPair]
  rw [← Real.exp_add, ← Real.exp_add, ← neg_add, ← neg_add, ← mul_add, ← mul_add,
    norm_sq_postVel_add (norm_eq_of_mem_sphere z.2)]

/-- A common Gaussian factor in the two inputs can pass through both collision configurations and be
split between the test and background. The proof uses `backgroundGaussian_collisionPair` to move the
product `G_a(v) G_a(v_*)` from the inputs to the background (at `v_*`) and the test (at `v`), in
both the gain and the loss term. -/
theorem phaseBackgroundIntegrand_gaussian_transfer (a : ℝ)
    (m : V → ℝ) (f g h : Phase → ℝ) (z : V × Z) :
    phaseBackgroundIntegrand m (fun y => G a y.2 * f y) (fun y => G a y.2 * g y) h z =
      phaseBackgroundIntegrand (fun v => G a v * m v) f g (fun y => G a y.2 * h y) z := by
  let p := collisionPair z.2
  let A := G a p.1.1 * G a p.1.2
  have hA : G a p.2.1 * G a p.2.2 = A := backgroundGaussian_collisionPair a z.2
  unfold phaseBackgroundIntegrand backgroundCollisionIntegrand perturbationInputDifference
    backgroundTestDifference
  change
    ((G a p.2.2 * f (z.1, p.2.2)) * (G a p.2.1 * g (z.1, p.2.1)) -
      (G a p.1.2 * f (z.1, p.1.2)) * (G a p.1.1 * g (z.1, p.1.1))) *
        (m p.1.2 * h (z.1, p.1.1) - m p.2.2 * h (z.1, p.2.1)) =
    (f (z.1, p.2.2) * g (z.1, p.2.1) - f (z.1, p.1.2) * g (z.1, p.1.1)) *
      ((G a p.1.2 * m p.1.2) * (G a p.1.1 * h (z.1, p.1.1)) -
        (G a p.2.2 * m p.2.2) * (G a p.2.1 * h (z.1, p.2.1)))
  have hPre (c d : ℝ) : (G a p.1.2 * c) * (G a p.1.1 * d) = A * (c * d) := by
    dsimp only [A]
    ring
  have hPost (c d : ℝ) : (G a p.2.2 * c) * (G a p.2.1 * d) = A * (c * d) := by
    rw [mul_mul_mul_comm, mul_comm (G a p.2.2), hA]
  rw [hPost, hPre, hPre, hPost]
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
