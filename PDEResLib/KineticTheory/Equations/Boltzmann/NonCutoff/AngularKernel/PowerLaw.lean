import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.RegularizedNonIsotropicEnergy

/-! # Non-cutoff power-law collision kernels in dimension three -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KineticTheory.Boltzmann.NonCutoff

/-- The power kernel and grazing asymptotic in AMUXY JFA 2012, (1.2). Measurability of the
angular factor and its integrability away from grazing are implicit in
the paper. The kinetic law is imposed at positive relative speeds. -/
structure IsPowerLawNonCutoff (K : CollisionKernel 3) (s γ : ℝ) : Prop where
  /-- The grazing exponent is positive. -/
  s_pos : 0 < s
  /-- The angular second moment is locally integrable. -/
  s_lt_one : s < 1
  /-- The kinetic power is locally integrable in three velocity dimensions. -/
  neg_three_lt_gamma : -3 < γ
  /-- The angular kernel is supported in the forward hemisphere. -/
  forward_supported : IsForwardSupported K
  /-- The angular factor is measurable. -/
  measurable_angular : Measurable K.ang
  /-- Every region bounded away from grazing has finite angular mass. -/
  angular_mass_finite : ∀ ε > 0,
    (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤
  /-- The kinetic factor coincides with the power law at positive relative speed. -/
  kinetic_power : ∀ r > 0, K.kin r = r ^ γ
  /-- The renormalized angular factor converges to a strictly positive constant. -/
  grazing_asymptotic : ∃ b₀ > (0 : ℝ),
    Tendsto (fun θ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ)) (𝓝[>] 0) (𝓝 b₀)

/-- The grazing asymptotic and off-grazing integrability give the angular
tail bound used in the library's collision estimates. -/
theorem IsPowerLawNonCutoff.exists_angular_tail_bound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : ∃ C : ℝ≥0, HasAngularTailBound K s C := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, _⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
    K hK.s_pos hb₀ hK.measurable_angular hK.angular_mass_finite hb
  exact ⟨C, hC⟩

/-- The two-sided bound on a grazing interval, derived from (1.2). -/
theorem IsPowerLawNonCutoff.exists_angular_power_bounds {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ θ₀ ∈ Ioc (0 : ℝ) (Real.pi / 2), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
        K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  exact exists_angular_power_bounds_of_tendsto K s b₀ hb₀ hb

/-- The grazing asymptotic gives the sine-weighted upper bound near zero. -/
theorem IsPowerLawNonCutoff.isAngularUpperBoundNearZero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : IsAngularUpperBoundNearZero K s := by
  obtain ⟨θ₀, hθ₀, c, C, _, _, h⟩ := hK.exists_angular_power_bounds
  have hπ : θ₀ ≤ Real.pi := hθ₀.2.trans (by linarith [Real.pi_pos])
  refine ⟨hK.measurable_angular, θ₀, ⟨hθ₀.1, hπ⟩, C, ?_, ?_⟩
  · intro θ hθ
    simp only [show 3 - 2 = 1 by decide, pow_one]
    calc
      _ ≤ θ * (C * θ ^ (-2 - 2 * s)) :=
        mul_le_mul (Real.sin_lt hθ.1).le (h θ hθ).2 (K.ang_nonneg _) hθ.1.le
      _ = _ := by
        rw [mul_left_comm, show -1 - 2 * s = 1 + (-2 - 2 * s) by ring,
          Real.rpow_add hθ.1, Real.rpow_one]
  · simpa only [show 3 - 2 = 1 by decide, pow_one] using hK.angular_mass_finite θ₀ hθ₀.1

/-- The positive-speed power law has a measurable representative at all
speeds. The collision measure is unchanged by the choice at zero. -/
theorem IsPowerLawNonCutoff.exists_measurable_kinetic_representative
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ J : CollisionKernel 3, IsPowerLawNonCutoff J s γ ∧ Measurable J.kin ∧
      (∀ r ≥ 0, J.kin r = r ^ γ) ∧ K.collisionMeasure = J.collisionMeasure := by
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ, kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hJ (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by simp [J, abs_of_nonneg hr]
  have hJm : Measurable J.kin := continuous_abs.measurable.pow_const _
  have hCollision := collisionMeasure_congr_kin_of_pos
    (fun r hr => (hK.kinetic_power r hr).trans (hJ r hr.le).symm) (show K.ang = J.ang from rfl)
  exact ⟨J, ⟨hK.s_pos, hK.s_lt_one, hK.neg_three_lt_gamma, hK.forward_supported,
    hK.measurable_angular, hK.angular_mass_finite, fun r hr => hJ r hr.le, hK.grazing_asymptotic⟩,
    hJm, hJ, hCollision⟩

end KineticTheory.Boltzmann.NonCutoff
