import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.FrozenParticleDiagonal

/-! # The frozen perturbative collision terms of (5.2) -/

open MeasureTheory Metric PDEResLib Set
open scoped SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

/-- The stationary part of the frozen affine collision form is zero. -/
theorem collisionForm_frozenMaxwellian_self_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (h : S) :
    collisionForm K q q h = 0 := by
  rw [hK.collisionForm_eq_symmetricPairing, symmetricPerturbationPairing]
  have hq (v : V) : q v = frozenMaxwellianScale * muKappa (1 / 4) 0 0 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, ← Real.sqrt_eq_rpow,
      sqrt_maxwellian_eq_scaled_frozenGauge]
  have he : (fun x : (V × V) × sphere (0 : V) 1 =>
      perturbationInputDifference q q (collisionPair x) *
        (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)) = 0 := by
    funext x
    have hprod := muKappa_postVel_mul (1 / 4) 0 0 x.1.1 x.1.2 x.2
      (norm_eq_of_mem_sphere x.2)
    have hDiff : perturbationInputDifference q q (collisionPair x) = 0 := by
      change q (postVelStar x.1.1 x.1.2 x.2) * q (postVel x.1.1 x.1.2 x.2) -
        q x.1.2 * q x.1.1 = 0
      simp only [hq, mul_mul_mul_comm frozenMaxwellianScale _ frozenMaxwellianScale]
      rw [show muKappa (1 / 4) 0 0 (postVelStar x.1.1 x.1.2 x.2) *
          muKappa (1 / 4) 0 0 (postVel x.1.1 x.1.2 x.2) =
          muKappa (1 / 4) 0 0 x.1.2 * muKappa (1 / 4) 0 0 x.1.1 from by
        rw [mul_comm, hprod, mul_comm], sub_self]
    simp only [hDiff, zero_mul, Pi.zero_apply]
  rw [he]
  simp

/-- On the smooth core the collision source in (5.2) expands into the
quadratic frozen term and the two linear terms in the JFA scheme. -/
theorem frozen_collision_expansion_on_velocity_tests
    {K : CollisionKernel 3} {s γ T t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (f g h : S) :
    modifiedWeakCollision K (1 / 4) 0 t (frozenMaxwellianScale • (q + f)) (q + g) h =
      collisionForm K f g h - (-collisionForm K q g h) - (-collisionForm K f q h) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨B, hB⟩ := exists_modifiedWeakCollision_schwartz_trilinear
    hK hβ (κ := 0) (ρ := 1 / 4) le_rfl hT (by norm_num) t ht
  have hId (f g h : S) : B (frozenMaxwellianScale • f) g h = collisionForm K f g h :=
    (hB _ _ _).trans (modifiedWeakCollision_frozen_eq_collisionForm hK hγ hT ht f g h)
  rw [← hB]
  simp only [smul_add, map_add, LinearMap.add_apply, hId,
    collisionForm_frozenMaxwellian_self_eq_zero hK, zero_add]
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA
