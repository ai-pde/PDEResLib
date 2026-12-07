import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyEquation

/-! # Recovering the lower-weight trace of the homogeneous polynomial equation -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace RealInnerProductSpace
  PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The continuous frozen collision form evaluated on a lower separated test. -/
theorem frozen_lowerCollision_eq_test {K : CollisionKernel 3}
    {s γ w k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (g p : WeightedJet 0 m₀ k) (P : WeightedJet s m₀ (k + γ / 2))
    (hg : g.IsReal) (hP : P.IsReal) (hp : p.SameTopCoeffs P)
    (n : Modes) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
      (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
    integrateVelocityForm μ Q.pairing (lowerBackgroundComponent hd (g + maxwellianState 0 m₀ k))
      (lowerPhaseEnergyComponent he P) (phaseEnergyTest s (w + γ / 2) n c φ) =
      (star c * collisionMoment K n ψ g.density p.perturbation).re := by
  intro ψ
  let g' := g + maxwellianState 0 m₀ k
  have hg' : g'.IsReal := (WeightedJet.realSubmodule 0 m₀ k).add_mem hg
    (maxwellianState_isReal 0 m₀ k)
  have hi : 9 / 2 < derivativeWeight m₀ k none :=
    hw.trans_le (show w ≤ derivativeWeight m₀ k none by
      linarith [commonWeight_le m₀ k none])
  have h := phaseCollision_eq_tested_moment hK hk hs₀ hs hγ hγ₁ hkin hw Q
    g' p hg' hP hp hd he n c φ
  have hcol : collisionMoment K n ψ g'.perturbation p.perturbation =
      collisionMoment K n ψ g.density p.perturbation := by
    obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment _ hi
    unfold collisionMoment
    apply integral_congr_ae
    filter_upwards [g.ae_perturbation_add_maxwellianState] with x hx
    apply congrArg (UnitAddTorus.mFourier (-n) x * ·)
    exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hx
      Filter.EventuallyEq.rfl ((Lp.memLp (J (g'.component none x))).ae_eq (hJ _))
      ((Lp.memLp (J (p.component none x))).ae_eq (hJ _)) ψ
  exact h.trans (congrArg (fun z : ℂ => (star c * z).re) hcol)

end KineticTheory.Boltzmann.AMSY
