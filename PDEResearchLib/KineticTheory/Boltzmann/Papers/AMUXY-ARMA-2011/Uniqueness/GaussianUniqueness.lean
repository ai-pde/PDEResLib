import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CutoffEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.ContinuousRepresentative

/-! # From the weighted energy estimate to distributional uniqueness -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "H" => PhaseL2 3 3
local notation "W" => PlainCollisionGraph

private theorem ae_eq_of_weightedGaussian_zero {K : CollisionKernel 3} {ρ κ α ℓ T : ℝ}
    {F G : ℝ → Phase → ℝ} {u : ℝ → W K}
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] fun z =>
        phaseVelocityWeight α ℓ z * gaussianProfile ρ κ (F - G) t z)
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo 0 T), plainFieldL2 K (u t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t := by
  filter_upwards [hU, hzero] with t ht hz
  rw [hz] at ht
  filter_upwards [ht, Lp.coeFn_zero ℝ 2 (volume : Measure Phase)] with z hz₁ hz₀
  have he : phaseVelocityWeight α ℓ z * gaussianProfile ρ κ (F - G) t z = 0 :=
    hz₁.symm.trans hz₀
  have hD := (mul_eq_zero.mp he).resolve_left (phaseVelocityWeight_pos α ℓ z).ne'
  unfold gaussianProfile at hD
  have hpos : 0 < gaussianGauge ρ κ (t, z) := Real.exp_pos _
  exact sub_eq_zero.mp ((mul_eq_zero.mp hD).resolve_left hpos.ne')

/-- The weighted Gaussian energy inequality gives almost-everywhere equality. -/
theorem ae_eq_of_weightedGaussian_energyWork_le {K : CollisionKernel 3} {ρ κ α ℓ T : ℝ}
    (hT : 0 < T) {F G : ℝ → Phase → ℝ} {u : ℝ → W K} {k work : ℝ → ℝ}
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] fun z =>
        phaseVelocityWeight α ℓ z * gaussianProfile ρ κ (F - G) t z)
    (hE : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖plainFieldL2 K (u t)‖ ^ 2 = 2 * ∫ s in 0..t, work s)
    (hk : IntegrableOn k (Ioo 0 T)) (hw : IntegrableOn work (Ioo 0 T))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hwork : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      2 * work t ≤ k t * ‖plainFieldL2 K (u t)‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t :=
  ae_eq_of_weightedGaussian_zero hU (ae_eq_zero_of_ae_energy_eq hT hE hk hw hk₀ hwork)

/-- An integrable upper coefficient in the weighted energy estimate gives equality
of the distributionally continuous time slices, including both endpoints. -/
theorem eq_of_weightedGaussian_energyWork_le {K : CollisionKernel 3} {ρ κ α ℓ T : ℝ}
    (hT : 0 < T) {F G : ℝ → Phase → ℝ} (hF : DistributionContinuous T F)
    (hG : DistributionContinuous T G) {u : ℝ → W K} {k work : ℝ → ℝ}
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (plainFieldL2 K (u t) : Phase → ℝ) =ᵐ[volume] fun z =>
        phaseVelocityWeight α ℓ z * gaussianProfile ρ κ (F - G) t z)
    (hE : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖plainFieldL2 K (u t)‖ ^ 2 = 2 * ∫ s in 0..t, work s)
    (hk : IntegrableOn k (Ioo 0 T)) (hw : IntegrableOn work (Ioo 0 T))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hwork : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      2 * work t ≤ k t * ‖plainFieldL2 K (u t)‖ ^ 2) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t :=
  hF.ae_eq_at_each_time hT hG
    (ae_eq_of_weightedGaussian_energyWork_le hT hU hE hk hw hk₀ hwork)

end KineticTheory.Boltzmann.AMUXY.ARMA
