import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy

/-! # Kernel hypotheses for AMUXY JFA (2012) -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- The power kernel and grazing asymptotic in (1.2). The angular factor is
measurable and integrable away from grazing. The kinetic law is imposed
at positive relative speeds. -/
structure JFAKernel (K : CollisionKernel 3) (s γ : ℝ) : Prop where
  /-- `s` is positive. -/
  s_pos : 0 < s
  /-- `s` is strictly less than `1`. -/
  s_lt_one : s < 1
  /-- `-3` is strictly less than `γ`. -/
  neg_three_lt_gamma : -3 < γ
  /-- `K` is forward supported. -/
  forward_supported : IsForwardSupported K
  /-- `K.ang` is measurable. -/
  measurable_angular : Measurable K.ang
  /-- For every `ε > 0`, `(∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * K.ang (Real.cos
  θ)))` is finite. -/
  angular_mass_finite : ∀ ε > 0,
    (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤
  /-- For every `r > 0`, `K.kin r` equals `r ^ γ`. -/
  kinetic_power : ∀ r > 0, K.kin r = r ^ γ
  /-- There exists `b₀ > (0 : ℝ)` such that the map `fun θ => θ ^ (2 + 2 * s) * K.ang (Real.cos
  θ)` converges to `b₀` along `𝓝[>] 0`. -/
  grazing_asymptotic : ∃ b₀ > (0 : ℝ),
    Tendsto (fun θ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ)) (𝓝[>] 0) (𝓝 b₀)

/-- The soft-potential range used in Theorems 1.3–1.5. -/
def SoftPotential (s γ : ℝ) : Prop := γ + 2 * s ≤ 0

/-- The parameter range of the global existence theorems within the soft range. -/
def AdmissibleSoft (s γ : ℝ) : Prop :=
  SoftPotential s γ ∧ max (-3) (-3 / 2 - 2 * s) < γ

/-- The strict lower bound in Theorem 1.2, expressed using the combined exponent. -/
theorem trilinear_range_iff {s γ : ℝ} :
    max (-3) (-3 / 2 - 2 * s) < γ ↔ -3 < γ ∧ -(3 / 2 : ℝ) < γ + 2 * s := by
  rw [max_lt_iff]
  constructor <;> rintro ⟨hγ, h⟩ <;> exact ⟨hγ, by linarith⟩

/-- The grazing asymptotic and off-grazing integrability give the angular
tail bound used in the library's collision estimates. -/
theorem JFAKernel.exists_angular_tail_bound {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) : ∃ C : ℝ≥0, HasAngularTailBound K s C := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨C, hC, _⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
    K hK.s_pos hb₀ hK.measurable_angular hK.angular_mass_finite hb
  exact ⟨C, hC⟩

/-- The two-sided bound on a grazing interval, derived from (1.2). -/
theorem JFAKernel.exists_angular_power_bounds {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) :
    ∃ θ₀ ∈ Ioc (0 : ℝ) (Real.pi / 2), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
        K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s) := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  exact exists_angular_power_bounds_of_tendsto K s b₀ hb₀ hb

/-- The positive-speed power law has a measurable representative at all
speeds. The collision measure is unchanged by the choice at zero. -/
theorem JFAKernel.exists_measurable_kinetic_representative {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) :
    ∃ J : CollisionKernel 3, JFAKernel J s γ ∧ Measurable J.kin ∧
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

end KineticTheory.Boltzmann.AMUXY.JFA
