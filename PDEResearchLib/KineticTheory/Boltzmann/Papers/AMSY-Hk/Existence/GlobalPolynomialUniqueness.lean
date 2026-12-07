import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationCollisionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyEquation

/-! # Lower-weight energy for uniqueness of the polynomial summand -/

open MeasureTheory Set PDEResLib
open scoped NNReal InnerProductSpace RealInnerProductSpace SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lower-weight strong-dual operator for the two additional terms
of the homogeneous difference in (S1). Its boundedness gives the
square-integrable contribution to the Gelfand time derivative. -/
def polynomialLowerCorrection {K : CollisionKernel 3} {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (M : ℝ) :
    WeightedJet 0 m₀ k →L[ℝ]
      StrongDual ℝ (Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s (w + γ / 2)) 2 μ) :=
  let C := integrateVelocityForm μ Q.pairing
  let G := lowerBackgroundComponent (s := 0) hd
  let J := lowerPhaseEnergyComponent (s := s) he
  let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
  let cut := ((gaussianSpatialEmbedding m₀ k).comp (gaussianSpatialCutoff R hk)).restrictScalars ℝ
  (C.flip (J (maxwellianState s m₀ (k + γ / 2)))).comp G -
    M • (H.j.comp ((lowerRealPhasePivot hw).comp cut))

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cutoff in the lower-weight difference equation has nonnegative
diagonal in the real velocity pivot. -/
theorem lowerPolynomial_cutoff_nonneg {w k : ℝ} {m₀ : ℝ≥0}
    (hw : w ≤ derivativeWeight m₀ k none) (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (p : WeightedJet 0 m₀ k) (hp : p.IsReal) :
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk p)
    0 ≤ ⟪lowerRealPhasePivot hw z, lowerRealPhasePivot hw p⟫_ℝ := by
  intro z
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [ae_lowerRealPhasePivot hw p hp,
    ae_lowerRealPhasePivot hw z (gaussianEmbeddedCutoff_isReal R hk hp),
    ae_gaussianSpatialEmbedding_cutoff R hk p none] with x hx hz hc
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hx, hz, hc] with v hv hzv hcv
  rw [RCLike.inner_apply]
  change 0 ≤ lowerRealPhasePivot hw p x v * lowerRealPhasePivot hw z x v
  have he : z.perturbation x v = Landau.cutoff R v * p.perturbation x v := by
    unfold WeightedJet.perturbation
    rw [hcv, Complex.re_ofReal_mul]
  rw [hv, hzv, he]
  calc
    _ ≤ Landau.cutoff R v * (bracket v ^ w * p.perturbation x v) ^ 2 :=
      mul_nonneg (Landau.cutoff_nonneg R v) (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Testing the lower-pivot cutoff gives the same physical Fourier moment
as the cutoff correction in the polynomial weak equation. -/
theorem lowerPolynomial_cutoff_eq_test {s w k d : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hd : w ≤ d) (hw : w ≤ derivativeWeight m₀ k none)
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (p : WeightedJet 0 m₀ k) (hp : p.IsReal)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let H := phaseSignGelfandBetween μ hs hd
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk p)
    let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
      (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
    let r := derivativeWeight m₀ k none
    H.j (lowerRealPhasePivot hw z) (phaseEnergyTest s d n c φ) =
      (star c * phaseMomentCLM r n ψ
        ((weightedVelocityCutoff R r).compLpL 2 volume (p.component none))).re := by
  intro H z ψ r
  rw [GelfandTriple.j_apply]
  have hm := lowerRealPhasePivot_inner_test hs hd hw z (gaussianEmbeddedCutoff_isReal R hk hp)
    n c φ
  change ⟪lowerRealPhasePivot hw z, H.ι (phaseEnergyTest s d n c φ)⟫_ℝ =
    (star c * phaseMomentCLM r n ψ _).re
  rw [hm]
  have hz : z.moment n ψ = phaseMomentCLM r n ψ
      ((weightedVelocityCutoff R r).compLpL 2 volume (p.component none)) :=
    congrArg (phaseMomentCLM r n ψ) (gaussianSpatialEmbedding_cutoff_component R hk p none)
  exact congrArg (fun z : ℂ => (star c * z).re) hz

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- In the right slot of a collision moment the perturbation of the Maxwellian state represents
the standard Maxwellian. -/
private theorem collisionMoment_maxwellianState_right {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (p : WeightedJet 0 m₀ k)
    (n : Fin 3 → ℤ) (φ : 𝓢(Vel 3, ℂ)) :
    collisionMoment K n φ p.perturbation (maxwellianState 0 m₀ k).perturbation =
      collisionMoment K n φ p.perturbation (fun _ => stdMaxwellian 3) := by
  let w := derivativeWeight m₀ k none
  let m := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let u : WeightedVelocitySpace 3 w := WeightedBesselPotentialSpace.ofSchwartz m
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  have hM : (fun v => (velocityRepresentative u v).re) =ᵐ[volume] stdMaxwellian 3 :=
    (velocityRepresentative_ofSchwartz m).mono fun v hv => by
      change (velocityRepresentative u v).re = _
      rw [show velocityRepresentative u v = m v from hv]
      simp [m, SchwartzMap.postcompCLM_apply, stdMaxwellianPowerRealSchwartz_apply]
  unfold collisionMoment
  apply integral_congr_ae
  filter_upwards [(memLp_const u : MemLp (fun _ : Position => u) 2 volume).coeFn_toLp] with x hx
  change maxwellianPhase w x = u at hx
  rw [show (maxwellianState 0 m₀ k).perturbation x =
      (fun v => (velocityRepresentative u v).re) by
    unfold WeightedJet.perturbation
    rw [maxwellianState_component_none]
    change (fun v => (velocityRepresentative (maxwellianPhase w x) v).re) = _
    rw [hx]]
  exact congrArg (UnitAddTorus.mFourier (-n) x * ·) <|
    weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin Filter.EventuallyEq.rfl hM
      ((Lp.memLp (J (p.component none x))).ae_eq (hJ _)) ((Lp.memLp (J u)).ae_eq (hJ u)) φ

/-- `(star c * a).re - M * (star c * b).re` equals `-(star c * ((M : ℂ) * b - a)).re`. -/
private theorem lower_correction_real_part (c a b : ℂ) (M : ℝ) :
    (star c * a).re - M * (star c * b).re = -(star c * ((M : ℂ) * b - a)).re := by
  rw [show star c * ((M : ℂ) * b - a) = (M : ℂ) * (star c * b) - star c * a by ring,
    Complex.sub_re, Complex.re_ofReal_mul]
  ring

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restored Maxwellian collision in the lower pivot represents the
same physical moment as the Maxwellian correction of (S1). -/
theorem lowerPolynomial_Maxwellian_eq_test {K : CollisionKernel 3} {s γ w k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (p : WeightedJet 0 m₀ k) (hp : p.IsReal)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
      (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
    integrateVelocityForm μ Q.pairing (lowerBackgroundComponent hd p)
      (lowerPhaseEnergyComponent he (maxwellianState s m₀ (k + γ / 2)))
      (phaseEnergyTest s (w + γ / 2) n c φ) =
        (star c * collisionMoment K n ψ p.perturbation (fun _ => stdMaxwellian 3)).re := by
  intro ψ
  let Z := maxwellianState s m₀ (k + γ / 2)
  let z := maxwellianState 0 m₀ k
  have hkl : k ≤ k + γ / 2 := by linarith
  have hz : z.SameTopCoeffs Z := by
    intro m
    have hm := Z.toDistribution_coeff_inclusion hs₀ hkl none m
    rw [inclusion_maxwellianState] at hm
    exact hm
  have hm := phaseCollision_eq_tested_moment hK hk hs₀ hs hγ hγ₁ hkin hw Q
    p z hp (maxwellianState_isReal s m₀ (k + γ / 2)) hz hd he n c φ
  have hw' : 9 / 2 < derivativeWeight m₀ k none := by
    linarith [commonWeight_le m₀ k none]
  exact hm.trans (congrArg (fun v : ℂ => (star c * v).re)
    (collisionMoment_maxwellianState_right hK hk hs hγ hγ₁ hkin hw' p n ψ))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two lower-energy correction terms jointly give the negative of
the correction in the physical separated residual. -/
theorem polynomialLowerCorrection_eq_test {K : CollisionKernel 3} {s γ w k : ℝ}
    {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hwk : w ≤ derivativeWeight m₀ k none) (hk₀ : 0 ≤ k - 2 * m₀)
    (R : ℕ) (M : ℝ) (p : WeightedJet 0 m₀ k) (hp : p.IsReal)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let ψ := SchwartzMap.postcompCLM Complex.ofRealCLM
      (weightedSchwartzCLM w (weightedSchwartzCLM w φ))
    polynomialLowerCorrection hs₀ hγ Q hd he hwk hk₀ R M p
        (phaseEnergyTest s (w + γ / 2) n c φ) =
      -(star c * polynomialPhaseCorrection K R M n ψ (p.component none)).re := by
  intro ψ
  let x := phaseEnergyTest s (w + γ / 2) n c φ
  let H := phaseSignGelfandBetween μ hs₀ (show w ≤ w + γ / 2 by linarith)
  let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk₀ p)
  let U := lowerPhaseEnergyComponent he (maxwellianState s m₀ (k + γ / 2))
  change integrateVelocityForm μ Q.pairing (lowerBackgroundComponent hd p) U x -
    M * H.j (lowerRealPhasePivot hwk z) x = _
  have hM := lowerPolynomial_Maxwellian_eq_test hK hk hs₀ hs hγ hγ₁ hkin hw Q
    hd he p hp n c φ
  have hχ := lowerPolynomial_cutoff_eq_test hs₀ (show w ≤ w + γ / 2 by linarith)
    hwk R hk₀ p hp n c φ
  change integrateVelocityForm μ Q.pairing (lowerBackgroundComponent hd p) U x =
    (star c * collisionMoment K n ψ p.perturbation (fun _ => stdMaxwellian 3)).re at hM
  change H.j (lowerRealPhasePivot hwk z) x = _ at hχ
  exact (congrArg₂ (· - ·) hM (congrArg (M * ·) hχ)).trans
    (lower_correction_real_part c _ _ M)

end KineticTheory.Boltzmann.AMSY
