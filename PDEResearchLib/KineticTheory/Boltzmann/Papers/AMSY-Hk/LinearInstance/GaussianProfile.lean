import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardSolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSplittingEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSemigroup
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianPolynomialReal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalSplittingWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianDecayEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileHypotheses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalSplittingDissipation

/-! # Real Gaussian profile in the weighted spaces -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped NNReal ENNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardProfileInstances

/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k

set_option maxHeartbeats 980000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The time-weighted Gaussian Sobolev profile determines an unweighted real
lift with the same weighted dissipation. -/
theorem exists_real_lift_of_weighted_profile {s γ k T rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hRate : 0 ≤ rate) (f : ℝ → WeightedJet 0 m₀ k)
    (z : ℝ → WeightedJet s m₀ (k + γ / 2)) (hz : MemLp z 2 ν[T])
    (hReal : ∀ᵐ t ∂ν[T], (f t).IsReal)
    (he : ∀ᵐ t ∂ν[T], ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        (((Real.exp (rate * t) : ℂ) • f t).component a x).toDistribution) :
    ∃ u : ℝ → WeightedJet.realSubmodule s m₀ (k + γ / 2),
      MemLp u 2 ν[T] ∧ ForwardPhysicalLift hs hγ T u f ∧
        (fun t => (Real.exp (rate * t) : ℂ) • (u t).val) =ᵐ[ν[T]] z := by
  let A := (∫ t, ‖z t‖ ^ 2 ∂ν[T]) + 1
  have hA : (∫ t, ‖z t‖ ^ 2 ∂ν[T]) < A := by dsimp [A]; linarith
  let estimate := @hasVelocityDissipation_of_time_weighted_lift s γ T k rate A m₀ hRate f z
  let hD := estimate hz he hA
  let lift := @HasVelocityDissipation.exists_forwardRealLift s γ k T A m₀ hs hγ f hD
  obtain ⟨u, hu, hPhysical, _⟩ := lift hReal
  refine ⟨u, hu, hPhysical, ?_⟩
  let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  filter_upwards [hPhysical, he] with t hEq ht
  apply WeightedJet.component_none_injective s m₀ (k + γ / 2)
  apply Lp.ext
  let a : ℂ := Real.exp (rate * t)
  let x := (u t).val
  have hc := x.toDistribution_component_inclusion hs (show k ≤ k + γ / 2 by linarith) none
  have hc' : ∀ᵐ y : Position ∂volume, ((f t).component none y).toDistribution =
      (x.component none y).toDistribution := by
    filter_upwards [hc] with y hy
    exact ((congrArg (fun p : WeightedJet 0 m₀ k => (p.component none y).toDistribution)
      hEq).symm).trans hy
  have h₁ : (a • x).component none = a • x.component none := map_smul _ _ _
  have h₂ : (a • f t).component none = a • (f t).component none := map_smul _ _ _
  change ∀ᵐ y : Position ∂volume, ((a • x).component none y) = (z t).component none y
  rw [h₁]
  have hz' := ht none
  change ∀ᵐ y : Position ∂volume,
    ((z t).component none y).toDistribution = (((a • f t).component none) y).toDistribution at hz'
  rw [h₂] at hz'
  filter_upwards [hc', hz', Lp.coeFn_smul a (x.component none),
    Lp.coeFn_smul a ((f t).component none)] with y hy hzy hxS hfS
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [hxS, Pi.smul_apply, WeightedBesselPotentialSpace.toDistribution_smul, hzy,
    hfS, Pi.smul_apply, WeightedBesselPotentialSpace.toDistribution_smul, hy]

/-- Reexpress the grazing lower bound with the spherical Jacobian. -/
theorem exists_grazing_sin_lower_bound {K : CollisionKernel 3} {s a c : ℝ}
    (ha : a ≤ Real.pi / 2) (hc : 0 < c)
    (h : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ)) :
    ∃ b > (0 : ℝ), ∀ θ ∈ Ioc 0 a, b * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ) := by
  refine ⟨(2 / Real.pi) * c, by positivity, ?_⟩
  intro θ hθ
  let x := 2 * θ / Real.pi
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) hθ.1.le) Real.pi_pos.le
  have hx₁ : x ≤ 1 := by
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith [hθ.2.trans ha])
  have hArg : Real.pi / 2 * x = θ := by dsimp [x]; field_simp
  have hSin := Real.le_sin_mul hx hx₁
  rw [hArg] at hSin
  have hpow : θ * θ ^ (-2 - 2 * s) = θ ^ (-1 - 2 * s) := by
    rw [show (-1 : ℝ) - 2 * s = 1 + (-2 - 2 * s) by ring, Real.rpow_add hθ.1, Real.rpow_one]
  have heq : x * (c * θ ^ (-2 - 2 * s)) = (2 / Real.pi * c) * θ ^ (-1 - 2 * s) := by
    rw [← hpow]
    dsimp [x]
    ring
  have hz : 0 ≤ c * θ ^ (-2 - 2 * s) := mul_nonneg hc.le (Real.rpow_nonneg hθ.1.le _)
  exact heq.ge.trans (mul_le_mul hSin (h θ hθ) hz (hx.trans hSin))

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The paper's kernel assumptions give the microscopic decay estimate in the
Gaussian spatial norm used to construct the summand. -/
theorem exists_gaussianSpatial_decay_of_sin {K : CollisionKernel 3} {s γ a c : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hs : 0 < s) (hs₁ : s < 1)
    (hγ : 0 < γ) (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hSin : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
        (hGen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0),
        ∃ κ > (0 : ℝ), ∀ t ≥ 0,
          ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) - gaussianSpatialMacroProj).comp
            (gaussianSpatialSemigroup S hS t)‖ ≤ 2 * Real.exp (-κ * t) := by
  have haπ : a ≤ Real.pi := ha.2.trans (by linarith [Real.pi_pos])
  have hγs : 0 ≤ γ + 2 * s := by positivity
  have hkin' : ∀ r > 0, K.kin r = r ^ γ := fun r hr => hkin r hr.le
  let mode := @exists_modeSemigroups K γ s a c B hK hs hs₁ hγs ha.1 haπ hc hkin'
  let available := mode hSin
  obtain ⟨S, hMode⟩ := available
  let hGen := hMode.1
  let hS := hMode.2
  let phase := @exists_phaseSemigroup_decay K S hGen hS γ s a c B
  let decay := phase hK hs hs₁ hγs ha.1 haπ hc hkin'
  let bound := decay hSin
  obtain ⟨κ, hBound⟩ := bound
  refine ⟨S, hGen, hS, κ, hBound.1, fun t ht => ?_⟩
  let spatial := norm_gaussianSpatialSemigroup_sub_macro_le S hS
    (C := 2 * Real.exp (-κ * t)) ht
  exact spatial (by positivity) (hBound.2 t ht)


set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The paper's kernel assumptions give the microscopic decay estimate in the
Gaussian spatial norm used to construct the summand. -/
theorem exists_gaussianSpatial_decay_for_splitting {K : CollisionKernel 3} {s γ a c : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hs : 0 < s) (hs₁ : s < 1)
    (hγ : 0 < γ) (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ)) :
    ∃ b > (0 : ℝ),
      (∀ θ ∈ Ioc 0 a, b * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) ∧
      ∃ (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
        (hGen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0),
        ∃ κ > (0 : ℝ), ∀ t ≥ 0,
          ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) - gaussianSpatialMacroProj).comp
            (gaussianSpatialSemigroup S hS t)‖ ≤ 2 * Real.exp (-κ * t) := by
  let angular := @exists_grazing_sin_lower_bound K s a c ha.2 hc
  let lower := angular hang
  obtain ⟨b, hb⟩ := lower
  let decay := @exists_gaussianSpatial_decay_of_sin K s γ a b B hK hs hs₁ hγ ha hb.1 hkin
  exact ⟨b, hb.1, hb.2, decay hb.2⟩

set_option maxHeartbeats 990000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
/-- A real local solution admits a real Gaussian Volterra summand with
the physical polynomial weak equation, for the same cutoff on the horizon. -/
theorem IsWeakSolution.exists_real_gaussian_polynomial_splitting
    {K : CollisionKernel 3} {s γ a c k T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ (GaussianVelocitySpace 3))
    (hGen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)
    (hT : 0 < T) (R : ℕ) (M : ℝ) (hk₀ : 0 ≤ k - 2 * m₀)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    {f₀ : J[m₀, k]} {f : ℝ → J[m₀, k]} (hf : IsWeakSolution K T f₀ f) :
    let A := gaussianSpatialSemigroup S hS
    let E := gaussianSpatialEmbedding m₀ k
    let L := (M : ℂ) • gaussianSpatialCutoff R hk₀
    ∃ u : ℝ → GaussianSpatialSpace, ContinuousOn u (Icc 0 T) ∧
      let q (t : ℝ) := E (u t)
      let p (t : ℝ) := f t - q t
      let H (t : ℝ) := L (p t)
      (∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => A (t - r) (H r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, A (t - r) (H r)) ∧
      PolynomialWeakEquation K T R M f p q f₀ ∧
      ∀ l : ℝ, ∀ᵐ t ∂ν[T], (gaussianSpatialEmbedding m₀ l (u t)).IsReal := by
  intro A E L
  let split := @IsWeakSolution.exists_gaussian_polynomial_splitting K s γ a c k T B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ ha haπ hc hang S hGen hS hT R M hk₀ hw f f₀
  let solution := split hf
  obtain ⟨u, hu, _, hVolterra, hEq⟩ := solution
  have hγs : 0 ≤ γ + 2 * s := by linarith
  have hkin' : ∀ r > 0, K.kin r = r ^ γ := fun r hr => hkin r hr.le
  let realTop := @gaussianSpatialVolterra_real_top K s γ T k B m₀
    hK hs hγs hkin' S hGen hS R M hk₀ f u
  let hU0 := realTop hf.2.1 hu
  let hTop := hU0 hVolterra
  refine ⟨u, hu, hVolterra, hEq, fun l => ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  exact gaussianSpatialEmbedding_isReal_of_top m₀ l (u t) (hTop t (Ioo_subset_Icc_self ht))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The norm of the Gaussian embedding obeys the convolution decay bound with exponential factor
$e^{-λt}$ and gap `rate - lam`. -/
private theorem gaussianEmbedding_norm_le_at_time {m₀ : ℝ≥0} {k l t rate lam B : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (S : C0Semigroup ℂ GaussianSpatialSpace) (ht : 0 ≤ t) (hlam : lam < rate)
    (A : WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace)
    (hS : ∀ r ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
      gaussianSpatialMacroProj).comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (p : ℝ → WeightedJet 0 m₀ k) (u : GaussianSpatialSpace)
    (hZero : (p t + gaussianSpatialEmbedding m₀ k u).HasZeroHydroMoments)
    (hB : 0 ≤ B) (hSup : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖p r‖ ≤ B)
    (htB : Real.exp (lam * t) * ‖p t‖ ≤ B)
    (hInt : IntervalIntegrable (fun r => S (t - r) (A (p r))) volume 0 t)
    (hEq : u = ∫ r in (0 : ℝ)..t, S (t - r) (A (p r))) :
    ‖gaussianSpatialEmbedding m₀ l u‖ ≤
      (‖gaussianSpatialEmbedding m₀ l‖ * (2 * ‖A‖ / (rate - lam) + ‖weightedMacroPart hk‖)) *
        (Real.exp (-lam * t) * B) := by
  let E := gaussianSpatialEmbedding m₀ l
  let C := 2 * ‖A‖ / (rate - lam) + ‖weightedMacroPart hk‖
  let estimate := @exp_mul_norm_gaussianPart_le m₀ k t rate lam B hk S ht hlam A hS
  let actual := estimate p u hZero hSup htB
  have h := actual hInt hEq
  rw [max_eq_right hB] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-lam * t))
  have hExp : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
  have h'' : ‖u‖ ≤ C * B * Real.exp (-lam * t) := by
    calc
      _ = (Real.exp (lam * t) * ‖u‖) * Real.exp (-lam * t) := by
        rw [mul_right_comm, hExp, one_mul]
      _ ≤ _ := h'
  calc
    ‖E u‖ ≤ ‖E‖ * ‖u‖ := E.le_opNorm u
    _ ≤ ‖E‖ * (C * B * Real.exp (-lam * t)) := mul_le_mul_of_nonneg_left h'' (norm_nonneg E)
    _ = (‖E‖ * C) * (Real.exp (-lam * t) * B) := by ring

set_option maxHeartbeats 920000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian supremum comparison holds after embedding the same
Volterra summand at any fixed polynomial weight. -/
theorem ae_gaussianEmbedding_norm_le_polynomial_sup {m₀ : ℝ≥0} {k l T rate lam B : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (S : C0Semigroup ℂ GaussianSpatialSpace) (hlam : lam < rate)
    (A : WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace)
    (hS : ∀ r ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
      gaussianSpatialMacroProj).comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (p : ℝ → WeightedJet 0 m₀ k) (u : ℝ → GaussianSpatialSpace)
    (hZero : ∀ᵐ t ∂ν[T], (p t + gaussianSpatialEmbedding m₀ k (u t)).HasZeroHydroMoments)
    (hB : 0 ≤ B) (hSup : ∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-lam * t) * B)
    (hVol : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (A (p r))) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, S (t - r) (A (p r))) :
    ∀ᵐ t ∂ν[T], ‖gaussianSpatialEmbedding m₀ l (u t)‖ ≤
      (‖gaussianSpatialEmbedding m₀ l‖ * (2 * ‖A‖ / (rate - lam) + ‖weightedMacroPart hk‖)) *
        (Real.exp (-lam * t) * B) := by
  have hExp (t : ℝ) : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
  have hWeighted : ∀ᵐ t ∂ν[T], Real.exp (lam * t) * ‖p t‖ ≤ B := by
    filter_upwards [hSup] with t ht
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans_eq ?_
    rw [← mul_assoc, hExp, one_mul]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo, hZero, hWeighted]
    with t ht hZ hPt
  have hSubset : Ioc 0 t ⊆ Ioo 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hOn : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖p r‖ ≤ B :=
    ae_mono (Measure.restrict_mono_set _ hSubset) hWeighted
  obtain ⟨hInt, hEq⟩ := hVol t (Ioo_subset_Icc_self ht)
  let result := @gaussianEmbedding_norm_le_at_time m₀ k l t rate lam B hk S ht.1.le hlam A hS
  exact result p (u t) hZ hB hOn hPt hInt hEq

/-- The weighted jet space `WeightedJet s m k`. -/
local notation "GJet[" s "," m "," k "]" => WeightedJet s m k

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the Gaussian dissipation estimate to the physical Volterra
summand, using the finite-horizon local norms for its polynomial source. -/
theorem exists_gaussian_volterra_E2 {K : CollisionKernel 3}
    {s γ a c lam rate k l : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hkm : Measurable K.kin) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
    (hGen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)
    (hlam : 0 ≤ lam) (hRate : lam < rate)
    (hMicro : ∀ t ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
      gaussianSpatialMacroProj).comp (gaussianSpatialSemigroup S hS t)‖ ≤
        2 * Real.exp (-rate * t))
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (L : GJet[0, m₀, k] →L[ℂ] GaussianSpatialSpace) :
    ∃ C ≥ (0 : ℝ), ∀ {T : ℝ}, 0 < T → ∀ (f : ℝ → GJet[0, m₀, k]) (u : ℝ → GaussianSpatialSpace),
      let q t := gaussianSpatialEmbedding m₀ k (u t)
      let p t := f t - q t
      let A := gaussianSpatialSemigroup S hS
      let F t := L (p t)
      MemLp f ⊤ ν[T] → ContinuousOn u (Icc 0 T) →
      (∀ᵐ t ∂ν[T], (f t).HasZeroHydroMoments) →
      (∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => A (t - r) (F r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, A (t - r) (F r)) →
      ∃ z : ℝ → GJet[s, m₀, l], MemLp z 2 ν[T] ∧
        (∀ᵐ t ∂ν[T], ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
          ((z t).component a x).toDistribution =
            ((gaussianSpatialEmbedding m₀ l
              (Real.exp (lam * t) • u t)).component a x).toDistribution) ∧
        (∫ t, ‖z t‖ ^ 2 ∂ν[T]) ≤ C * ∫ t, ‖Real.exp (lam * t) • p t‖ ^ 2 ∂ν[T] := by
  let uniform := @exists_gaussian_splitting_energy K s γ a c lam rate k B m₀
    hK hs₀ hs hγ hγ₁ ha haπ hc hkm hkin hang S hGen hS hlam hRate hMicro hk L l
  obtain ⟨C, hC, hEstimate⟩ := uniform
  refine ⟨C, hC, ?_⟩
  intro T hT f u q p A F hf hu hZero hVolterra
  haveI : IsFiniteMeasure ν[T] := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hq : MemLp q 2 ν[T] :=
    memLp_of_continuousOn_Icc ((gaussianSpatialEmbedding m₀ k).continuous.comp_continuousOn hu)
  have hp : MemLp p 2 ν[T] := (hf.mono_exponent le_top).sub hq
  have hW : MemLp (fun t => Real.exp (lam * t) • p t) 2 ν[T] :=
    hp.smul (memLp_exp_time (rate := lam))
  have huLp : MemLp u 2 ν[T] := memLp_of_continuousOn_Icc hu
  have hZero' : ∀ᵐ t ∂ν[T], (p t + q t).HasZeroHydroMoments := by
    filter_upwards [hZero] with t ht
    exact (sub_add_cancel (f t) (q t)).symm ▸ ht
  let bound := hEstimate hT p u hp hW huLp.1
  exact bound hZero' hVolterra

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weighted Gaussian lift describes the same polynomial summand when
its physical moments are taken at a lower velocity weight. -/
theorem ae_gaussian_weighted_profile_to_physical {s e l T rate : ℝ} {m₀ : ℝ≥0}
    (hel : l ≤ e) (u : ℝ → GaussianSpatialSpace) (z : ℝ → WeightedJet s m₀ e)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        ((gaussianSpatialEmbedding m₀ e
          (Real.exp (rate * t) • u t)).component a x).toDistribution) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        (((Real.exp (rate * t) : ℂ) •
          gaussianSpatialEmbedding m₀ l (u t)).component a x).toDistribution := by
  filter_upwards [he] with t ht a
  let U := Real.exp (rate * t) • u t
  have hTop := gaussianSpatialEmbedding_sameTopCoeffs (m₀ := m₀) hel U
  have hSame := hTop.ae_component_toDistribution_eq a
  have hScale : gaussianSpatialEmbedding m₀ l U =
      (Real.exp (rate * t) : ℂ) • gaussianSpatialEmbedding m₀ l (u t) :=
    (gaussianSpatialEmbedding m₀ l).map_smul (Real.exp (rate * t) : ℂ) (u t)
  filter_upwards [ht a, hSame] with x hx hy
  exact hx.trans (hy.symm.trans (congrArg
    (fun v : WeightedJet 0 m₀ l => (v.component a x).toDistribution) hScale))

set_option maxHeartbeats 920000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Gaussian Sobolev trajectory at the strong mixed weight determines the
real collision input and retains the time-weighted dissipation budget. -/
theorem exists_real_gaussian_mixed_profile {s γ l T rate : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hRate : 0 ≤ rate)
    (u : ℝ → GaussianSpatialSpace)
    (z : ℝ → WeightedJet s m₀ (l + γ / 2 + 2 * s))
    (hz : MemLp z 2 (volume.restrict (Ioo 0 T)))
    (hReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (gaussianSpatialEmbedding m₀ l (u t)).IsReal)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        ((gaussianSpatialEmbedding m₀ (l + γ / 2 + 2 * s)
          (Real.exp (rate * t) • u t)).component a x).toDistribution) :
    let e := l + γ / 2 + 2 * s
    let q t := gaussianSpatialEmbedding m₀ l (u t)
    let R := forwardRealInclusion (m₀ := m₀) hs (show l ≤ e by dsimp [e]; linarith)
    let ν := volume.restrict (Ioo 0 T)
    ∃ g : ℝ → WeightedJet.realSubmodule s m₀ e,
      MemLp g 2 ν ∧ (fun t => (R (g t)).val) =ᵐ[ν] q ∧
      (fun t => (Real.exp (rate * t) : ℂ) • (g t).val) =ᵐ[ν] z := by
  intro e q R ν
  let γ' := γ + 4 * s
  have hγ' : 0 ≤ γ' := by dsimp [γ']; linarith
  have hle : l ≤ e := by dsimp [e]; linarith
  have hE : e = l + γ' / 2 := by dsimp [e, γ']; ring
  let transfer := @ae_gaussian_weighted_profile_to_physical s e l T rate m₀ hle u z
  have hePhysical := transfer he
  have aux : ∀ {gweight : ℝ}, gweight = l + γ' / 2 →
      ∀ (v : ℝ → WeightedJet s m₀ gweight),
        MemLp v 2 ν →
        (∀ᵐ t ∂ν, ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
          ((v t).component a x).toDistribution =
            (((Real.exp (rate * t) : ℂ) • q t).component a x).toDistribution) →
        ∀ hld : l ≤ gweight,
        ∃ g : ℝ → WeightedJet.realSubmodule s m₀ gweight, MemLp g 2 ν ∧
          (fun t => (forwardRealInclusion (m₀ := m₀) hs hld (g t)).val) =ᵐ[ν] q ∧
          (fun t => (Real.exp (rate * t) : ℂ) • (g t).val) =ᵐ[ν] v := by
    intro d hd
    subst d
    intro v hv hEq hld
    let real := @exists_real_lift_of_weighted_profile s γ' l T rate m₀ hs hγ' hRate q v
    exact real hv hReal hEq
  exact aux hE z hz hePhysical hle

set_option maxHeartbeats 700000 in
/-- If `∀ w, ‖L w‖ ≤ A * ‖w‖` and `WeightedProfileMemLp ν[T] rate u`, then
`forwardProfileDissipation T rate p` is bounded above by `A ^ 2 * forwardProfileDissipation T rate
u`. -/
private theorem weighted_dissipation_of_bounded_lift {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A T rate : ℝ} {p : ℝ → X} {u : ℝ → W} (L : W →L[ℝ] X)
    (hu : WeightedProfileMemLp ν[T] rate u)
    (hp : (fun t => L (u t)) =ᵐ[ν[T]] p)
    (hL : ∀ w, ‖L w‖ ≤ A * ‖w‖) :
    forwardProfileDissipation T rate p ≤ A ^ 2 * forwardProfileDissipation T rate u := by
  have hU : MemLp (fun t => Real.exp (rate * t) • u t) 2 ν[T] := hu
  have hP : MemLp (fun t => Real.exp (rate * t) • p t) 2 ν[T] :=
    ((L.comp_memLp' hU).ae_eq (hp.mono fun t ht => by
      change L (Real.exp (rate * t) • u t) = Real.exp (rate * t) • p t
      change L (u t) = p t at ht
      rw [map_smul, ht]))
  have hUI := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hPI := (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP
  have hs (t : ℝ) (a : W) : ‖Real.exp (rate * t) • a‖ = Real.exp (rate * t) * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hs' (t : ℝ) (a : X) : ‖Real.exp (rate * t) • a‖ = Real.exp (rate * t) * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [hs] at hUI
  simp only [hs'] at hPI
  unfold forwardProfileDissipation
  rw [← integral_const_mul]
  apply integral_mono_ae hPI (hUI.const_mul _)
  filter_upwards [hp] with t ht
  rw [← mul_pow, ← ht]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_left_comm A (Real.exp (rate * t))]
  exact mul_le_mul_of_nonneg_left (hL (u t)) (Real.exp_nonneg _)

set_option maxHeartbeats 870000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial trajectory can be measured in the forward dissipation space
on the right side of the Gaussian Volterra estimate. -/
theorem exists_forwardProfileDissipation_physical_bound {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) :
    ∃ C ≥ (0 : ℝ), ∀ {T rate : ℝ} {u : ℝ → WeightedJet.realSubmodule s m₀ (k + γ / 2)}
      {p : ℝ → WeightedJet 0 m₀ k}, ForwardPhysicalLift hs hγ T u p →
        WeightedProfileMemLp ν[T] rate u →
        forwardProfileDissipation T rate p ≤ C * forwardProfileDissipation T rate u := by
  let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let V := (WeightedJet.realSubmodule 0 m₀ k).subtypeL
  let L := V.comp I
  obtain ⟨A, _, hL⟩ := L.bound
  refine ⟨A ^ 2, sq_nonneg _, ?_⟩
  intro T rate u p hp hu
  exact weighted_dissipation_of_bounded_lift L hu hp hL

end KineticTheory.Boltzmann.AMSY
