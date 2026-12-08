import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.MixedSource
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialViscous
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence

/-! # The physical mixed forcing on smooth time tests of (S1) -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal Interval SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the weight used to represent the Gaussian source leaves its
physical collision moment unchanged. -/
theorem collisionMoment_eq_of_polynomial_weights {K : CollisionKernel 3}
    {s γ k l : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (f q : WeightedJet 0 m₀ k) (g : WeightedJet 0 m₀ l) (hq : q.SameTopCoeffs g)
    (n : Modes) (φ : S) :
    collisionMoment K n φ f.perturbation q.perturbation =
      collisionMoment K n φ f.perturbation g.perturbation := by
  let w := derivativeWeight m₀ k none
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  have hdist := hq.ae_component_toDistribution_eq none
  unfold collisionMoment
  apply integral_congr_ae
  filter_upwards [hdist] with x hx
  have hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f.perturbation x v) 1 volume :=
    (Lp.memLp (J (f.component none x))).ae_eq (hJ (f.component none x))
  have hq' : MemLp (fun v => bracket v ^ (3 : ℕ) * q.perturbation x v) 1 volume :=
    (Lp.memLp (J (q.component none x))).ae_eq (hJ (q.component none x))
  have hEq : q.perturbation x =ᵐ[volume] g.perturbation x :=
    (velocityRepresentative_congr (q.component none x) (g.component none x) hx).mono
      fun _ h => congrArg Complex.re h
  exact congrArg (UnitAddTorus.mFourier (-n) x * ·)
    (weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
      Filter.EventuallyEq.rfl hEq hf hq' φ)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed source on the adjoint tests is the sum of the physical collision moments.
Conjugate reflection gives two copies of the same real pairing. -/
theorem AdjointTestSpace.mixedSource_eq_sum {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (f q : WeightedJet 0 m₀ k) (x : AdjointTestSpace T) (t : ℝ) :
    let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
    let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
    let ψ := adjointTimeCoeffs x.indices n x.scalarTime φ t
    (∑ j ∈ x.indices.image n, collisionMoment K j (weightedAdjointModeTest m₀ k j (ψ j))
      f.perturbation q.perturbation).re =
      ∑ i ∈ x.support, (2 * x i) * i.time t *
        (collisionMoment K i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)
          f.perturbation q.perturbation).re := by
  intro n φ ψ
  let Q (j : Modes) : S →ₗ[ℝ] ℂ :=
    (collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw j
      (f.component none) (q.component none)).restrictScalars ℝ
  have hQ (j : Modes) (χ : S) : Q j χ = collisionMoment K j χ f.perturbation q.perturbation :=
    collisionMomentPhaseTestₗ_apply hK hk hs hγ hγ₁ hkin hw j
      (f.component none) (q.component none) χ
  simp only [← hQ]
  rw [sum_weightedAdjointMode_linear, Complex.re_sum, AdjointTestSpace.indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [n, φ, AdjointSeparatedTest.reflectedMode, AdjointSeparatedTest.reflectedVelocity,
    Bool.false_eq_true, ite_false, if_true, hQ, weightedAdjointModeTest_neg_conj,
    collisionMoment_neg_conj, Complex.re_ofReal_mul, Complex.conj_re, AdjointTestSpace.scalarTime]
  ring

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the mixed trial bound in (E1) to the actual smooth time tests used
by the projected transposition solver. -/
theorem PolynomialMixedTrialBound.adjoint_pointwise {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hBound : PolynomialMixedTrialBound K s γ m₀ k) :
    ∃ C ≥ (0 : ℝ), ∀ {T : ℝ} (f q : WeightedJet 0 m₀ k)
      (g : WeightedJet 0 m₀ (k + 2 * m₀))
      (F : WeightedJet s m₀ (k + γ / 2))
      (G : WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀))
      (x : AdjointTestSpace T) (t : ℝ),
      f.IsReal → g.IsReal → f.SameTopCoeffs F → g.SameTopCoeffs G → q.SameTopCoeffs g →
      |∑ i ∈ x.support, (2 * x i) * i.time t *
        (collisionMoment K i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)
          f.perturbation q.perturbation).re| ≤
        C * (‖f‖ * ‖G‖ + ‖F‖ * ‖g‖) * ‖x.realized s m₀ (k + γ / 2) t‖ := by
  obtain ⟨C, hC, hTrial⟩ := hBound
  refine ⟨C, hC, fun {T} f q g F G x t hf hg hF hG hq => ?_⟩
  let n (i : AdjointSeparatedTest T × Bool) := i.1.reflectedMode i.2
  let φ (i : AdjointSeparatedTest T × Bool) := i.1.reflectedVelocity i.2
  let ψ := adjointTimeCoeffs x.indices n x.scalarTime φ t
  let h := x.realized s m₀ (k + γ / 2) t
  have hSchwartz : HasSchwartzTopCoeffs h ψ :=
    hasSchwartzTopCoeffs_adjointTimeTest s m₀ (k + γ / 2) x.indices n x.scalarTime φ t
  have hZero (j : Modes) : j ∉ x.indices.image n → ψ j = 0 :=
    adjointTimeCoeffs_eq_zero x.indices n x.scalarTime φ t j
  have hM := hTrial (x.indices.image n) f g F G h ψ hf hg
    (x.realized_isReal s m₀ (k + γ / 2) t) hF hG hSchwartz hZero
  have he := x.mixedSource_eq_sum hK hk hkin hs hγ hγ₁ hw f q t
  rw [← he]
  simp only [collisionMoment_eq_of_polynomial_weights hK hk hkin hs hγ hγ₁ hw f q g hq]
  simpa only [n, φ, ψ, h, Complex.re_sum] using hM

/-- A product bound on the integrand gives a bound by the product of the time $L^2$ norms of the
two test profiles. -/
private theorem abs_integral_le_of_test_profile {ν : Measure ℝ}
    {l a b : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hl : Integrable l ν) (ha : MemLp a 2 ν) (hb : MemLp b 2 ν)
    (ha₀ : ∀ t, 0 ≤ a t) (hb₀ : ∀ t, 0 ≤ b t)
    (h : ∀ᵐ t ∂ν, |l t| ≤ C * (a t * b t)) :
    |∫ t, l t ∂ν| ≤ (C * √(∫ t, a t ^ 2 ∂ν)) * √(∫ t, b t ^ 2 ∂ν) := by
  have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν)
    Real.HolderConjugate.two_two (ae_of_all _ ha₀) (ae_of_all _ hb₀)
    (by simpa using ha : MemLp a (ENNReal.ofReal 2) ν)
    (by simpa using hb : MemLp b (ENNReal.ofReal 2) ν)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hmul
  calc
    _ ≤ ∫ t, |l t| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ t, C * (a t * b t) ∂ν := integral_mono_ae hl.abs
      ((ha.integrable_mul hb).const_mul C) h
    _ = C * ∫ t, a t * b t ∂ν := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmul hC).trans_eq (mul_assoc _ _ _).symm

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The separated mixed moments define precisely the bounded forcing required
by the viscous transposition problem. The instantaneous estimate comes from (E1). -/
theorem PolynomialMixedTrialBound.adjoint_functional {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hT : 0 ≤ T)
    (hBound : PolynomialMixedTrialBound K s γ m₀ k)
    (f q : ℝ → WeightedJet 0 m₀ k) (g : ℝ → WeightedJet 0 m₀ (k + 2 * m₀))
    (F : ℝ → WeightedJet s m₀ (k + γ / 2))
    (G : ℝ → WeightedJet s m₀ (k + γ / 2 + 2 * s + 2 * m₀)) :
    let ν := volume.restrict (Ioo 0 T)
    let a (t : ℝ) := ‖f t‖ * ‖G t‖ + ‖F t‖ * ‖g t‖
    let H (t : ℝ) (n : Modes) (φ : S) := collisionMoment K n φ (f t).perturbation (q t).perturbation
    MemLp f 2 ν → MemLp q 2 ν → MemLp a 2 ν →
    (∀ᵐ t ∂ν, (f t).IsReal ∧ (g t).IsReal ∧ (f t).SameTopCoeffs (F t) ∧
      (g t).SameTopCoeffs (G t) ∧ (q t).SameTopCoeffs (g t)) →
    ∃ b ≥ (0 : ℝ), ∀ x : AdjointTestSpace T,
      |polynomialSourceFunctional H m₀ k x| ≤
        b * √(∫ t in 0..T, (x.realized 1 m₀ (k + 3 * m₀) t).energy) := by
  intro ν a H hf hq ha hrel
  obtain ⟨C, hC, hPoint⟩ := hBound.adjoint_pointwise hK hk hkin hs hγ hγ₁ hw
  obtain ⟨D, hD, hNorm⟩ := exists_norm_sq_le_energy (s := 1) (m₀ := m₀) (k := k + 3 * m₀)
  have hwI : k + γ / 2 ≤ k + 3 * (m₀ : ℝ) := by linarith only [hm]
  let I : WeightedJet 1 m₀ (k + 3 * m₀) →L[ℂ] WeightedJet s m₀ (k + γ / 2) :=
    WeightedJet.inclusion hs.le hwI
  let b := C * ‖I‖ * √(∫ t, a t ^ 2 ∂ν) * √D
  refine ⟨b, by dsimp [b]; positivity, fun x => ?_⟩
  let u := x.realized 1 m₀ (k + 3 * m₀)
  let r (i : AdjointSeparatedTest T) (t : ℝ) :=
    i.time t * (H t i.mode (weightedAdjointModeTest m₀ k i.mode i.velocity)).re
  let l (t : ℝ) := ∑ i ∈ x.support, (2 * x i) * r i t
  have hr (i : AdjointSeparatedTest T) : Integrable (r i) ν := by
    let φ := weightedAdjointModeTest m₀ k i.mode i.velocity
    obtain ⟨Q, hQ⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw i.mode φ
    have h := Q.memLp_of_bilin 1 (WeightedJet.memLp_top_component hf)
      (WeightedJet.memLp_top_component hq)
    have he (t : ℝ) : Q ((f t).component none) ((q t).component none) = H t i.mode φ :=
      (hQ ((f t).component none) ((q t).component none)).2
    have hh : Integrable (fun t => (H t i.mode φ).re) ν :=
      (Complex.reCLM.integrable_comp (memLp_one_iff_integrable.mp h)).congr
        (ae_of_all _ fun t => congrArg Complex.re (he t))
    exact hh.bdd_mul i.time.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => SchwartzMap.norm_le_seminorm ℝ i.time t)
  have hl : Integrable l ν := integrable_finsetSum _ fun i _ => (hr i).const_mul (2 * x i)
  have hEq : (∫ t, l t ∂ν) = polynomialSourceFunctional H m₀ k x := by
    change (∫ t, ∑ i ∈ x.support, (2 * x i) * r i t ∂ν) = _
    rw [integral_finsetSum _ fun i _ => (hr i).const_mul (2 * x i)]
    simp only [integral_const_mul, polynomialSourceFunctional, Finsupp.linearCombination_apply,
      Finsupp.sum, smul_eq_mul, r, ν, mul_assoc]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm 2 (x i) _
  have hu : MemLp u 2 ν := by
    rw [show ν = volume.restrict (Icc 0 T) from restrict_Ioo_eq_restrict_Icc]
    exact memLp_restrict_of_continuousOn isCompact_Icc
      (x.continuous_realized 1 m₀ (k + 3 * m₀)).continuousOn
  have hbd : ∀ᵐ t ∂ν, |l t| ≤ C * ‖I‖ * (a t * ‖u t‖) := by
    filter_upwards [hrel] with t ht
    have hpoint := hPoint (f t) (q t) (g t) (F t) (G t) x t
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
    have he : I (u t) = x.realized s m₀ (k + γ / 2) t :=
      x.inclusion_realized hs.le hwI t
    have ha₀ : 0 ≤ a t := by dsimp [a]; positivity
    have hmul (y z w v : ℝ) : y * z * (w * v) = y * w * (z * v) := by ring
    have hn : ‖x.realized s m₀ (k + γ / 2) t‖ ≤ ‖I‖ * ‖u t‖ :=
      (congrArg norm he.symm).le.trans (I.le_opNorm (u t))
    have hl' : |l t| ≤ C * a t * ‖x.realized s m₀ (k + γ / 2) t‖ := by
      simpa only [l, r, H, mul_assoc] using hpoint
    exact hl'.trans ((mul_le_mul_of_nonneg_left hn (mul_nonneg hC ha₀)).trans_eq
      (hmul C (a t) ‖I‖ ‖u t‖))
  have hI := abs_integral_le_of_test_profile (mul_nonneg hC (norm_nonneg I))
    hl ha hu.norm (fun t => by dsimp [a]; positivity) (fun t => norm_nonneg (u t)) hbd
  have hE : Integrable (fun t => (u t).energy) ν := WeightedJet.integrable_energy hu
  have hSq := integral_mono ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu)
    (hE.const_mul D) (fun t => (hNorm (u t)).2)
  rw [integral_const_mul] at hSq
  have hSqrt := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_mul (by linarith : 0 ≤ D)] at hSqrt
  rw [← hEq]
  refine hI.trans ?_
  have he : (∫ t in 0..T, (u t).energy) = ∫ t, (u t).energy ∂ν := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hSqrt (by positivity)).trans_eq (mul_assoc _ _ _).symm

end KineticTheory.Boltzmann.AMSY
