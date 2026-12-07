import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianCollisionBridge
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianForcedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianReal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-! # The physical weak equation for Gaussian Duhamel solutions -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap Interval InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

/-- The two linearized collision terms tested in a spatial Fourier mode. -/
def gaussianPhysicalCollisionMoment (K : CollisionKernel 3) (n : Modes)
    (φ : 𝓢(V, ℂ)) (u : GaussianPhaseSpace 3) : ℂ :=
  let f (x : Position) (v : V) := Real.sqrt (stdMaxwellian 3 v) * (u x v).re
  ∫ x : Position, UnitAddTorus.mFourier (-n) x *
    (weakCollision K (stdMaxwellian 3) (f x) φ +
      weakCollision K (f x) (stdMaxwellian 3) φ)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the graph of the Gaussian mode operator the collision pairing equals the physical
Fourier-mode collision moment. -/
private theorem gaussianCollision_graphMode_eq_moment {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (φ : 𝓢(V, ℂ)) (n : Modes)
    (U : GaussianPhaseSpace 3) (d : Lp ℂ 2 K.collisionMeasure)
    (hR : ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume, (U x v).im = 0)
    (hD : (torusModeCoeff G n U, d) ∈ (coreCollisionDifferenceOp K).graph) :
    let hp : 0 ≤ γ + 2 * s := add_nonneg hγ.le (mul_nonneg (by norm_num) hs₀)
    (-⟪coreCollision hK hs hp (fun r hr => hkin r hr.le) (gaussianMomentTest φ), d⟫_ℂ) =
      gaussianPhysicalCollisionMoment K n φ U := by
  intro hp
  let D := coreCollisionDifferenceOp K
  have hu := LinearPMap.mem_domain_of_mem_graph hD
  have he : D ⟨torusModeCoeff G n U, hu⟩ = d := by
    obtain ⟨u, hu', hdu⟩ := (LinearPMap.mem_graph_iff D).mp hD
    exact (congrArg D (Subtype.ext hu'.symm)).trans hdu
  rw [← he]
  exact gaussian_modeCollision_eq_physical hK hk hkin hs₀ hs hγ hγ₁ φ U n hR hu

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical collision source of a real Gaussian mild mode is
integrable on the full time interval of the weak test. -/
theorem integrableOn_gaussianPhysicalCollisionMoment_of_mild {K : CollisionKernel 3}
    {s γ a c T : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Modes) (S : C0Semigroup ℂ G) (hGen : S.generator = modeOperator K n)
    (hS : S.IsBound 1 0) (hT : 0 < T) (R : ℝ → G) (U : ℝ → GaussianPhaseSpace 3)
    (hR : IntegrableOn R (Ioo 0 T))
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T), torusModeCoeff G n (U t) = S.mild 0 R t)
    (hReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Position ∂volume,
      ∀ᵐ v : V ∂volume, (U t x v).im = 0)
    (φ : 𝓢(V, ℂ)) :
    IntegrableOn (fun t => gaussianPhysicalCollisionMoment K n φ (U t)) (Ioo 0 T) := by
  let μ := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hp : 0 ≤ γ + 2 * s := by positivity
  have hpw (r : ℝ) (hr : 0 < r) : K.kin r = r ^ γ := hkin r hr.le
  obtain ⟨d, hd, _, _, _⟩ := exists_mild_collisionDifference_of_integrable hK hs₀ hs hp
    ha haπ hc hpw hang n S hGen hS hT hR
  let L := -innerSL ℂ (coreCollision hK hs hp hpw (gaussianMomentTest φ))
  have hL : Integrable (fun t => L (d t)) μ := L.integrable_comp
    ((Lp.memLp d).integrable (by norm_num))
  refine hL.congr ?_
  filter_upwards [hd, hU, hReal] with t ht hut hrt
  have hg : (torusModeCoeff G n (U t), d t) ∈ (coreCollisionDifferenceOp K).graph :=
    hut.symm ▸ ht
  exact gaussianCollision_graphMode_eq_moment hK hk hkin hs₀.le hs hγ hγ₁ φ n
    (U t) (d t) hrt hg

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mode primitive of a real Gaussian Duhamel solution gives the two
physical collision terms of (S2) against the separated tests of §7. -/
theorem gaussianMode_duhamel_physical_primitive {K : CollisionKernel 3}
    {s γ a c T : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (n : Modes) (S : C0Semigroup ℂ G) (hGen : S.generator = modeOperator K n)
    (hS : S.IsBound 1 0) (hT : 0 < T) (R : ℝ → G) (U : ℝ → GaussianPhaseSpace 3)
    (hR : IntegrableOn R (Ioo 0 T))
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T), torusModeCoeff G n (U t) = S.mild 0 R t)
    (hReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Position ∂volume,
      ∀ᵐ v : V ∂volume, (U t x v).im = 0)
    (φ : 𝓢(V, ℂ)) :
    ⟪(gaussianMomentTest φ : G), S.mild 0 R T⟫_ℂ =
      ∫ t in (0 : ℝ)..T, gaussianPhysicalCollisionMoment K n φ (U t) +
        ⟪(gaussianMomentTest (transportTest n φ) : G), S.mild 0 R t⟫_ℂ +
        ⟪(gaussianMomentTest φ : G), R t⟫_ℂ := by
  have hp : 0 ≤ γ + 2 * s := by positivity
  have hpw (r : ℝ) (hr : 0 < r) : K.kin r = r ^ γ := hkin r hr.le
  obtain ⟨d, hd, _, _, he⟩ := exists_mild_collisionDifference_of_integrable hK hs₀ hs hp
    ha haπ hc hpw hang n S hGen hS hT hR
  refine (he (gaussianMomentTest φ)).trans ?_
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [hd, hU, hReal] with t ht hut hrt
  have hg : (torusModeCoeff G n (U t), d t) ∈ (coreCollisionDifferenceOp K).graph :=
    hut.symm ▸ ht
  have hColl := gaussianCollision_graphMode_eq_moment hK hk hkin hs₀.le hs hγ hγ₁ φ n
    (U t) (d t) hrt hg
  rw [gaussianMomentTest_transport, inner_neg_left, hColl, sub_eq_add_neg]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real Gaussian Volterra summand satisfies the physical primitive
of (S2), with the localized polynomial summand as its source. -/
theorem gaussianSpatial_volterra_physical_primitive {K : CollisionKernel 3}
    {s γ a c T k : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hT : 0 < T) (R : ℕ) (M : ℝ)
    (hk₀ : 0 ≤ k - 2 * m₀) (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (hu : ContinuousOn u (Icc 0 T)) (n : Modes) (φ : 𝓢(V, ℂ)) :
    let E := gaussianSpatialEmbedding m₀ k
    let H (t : ℝ) := (M : ℂ) • gaussianSpatialCutoff R hk₀ (f t - E (u t))
    IntegrableOn H (Ioo 0 T) →
    (∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) →
    (E (u T)).moment n φ =
      ∫ t in (0 : ℝ)..T, gaussianPhysicalCollisionMoment K n φ ((u t).component none) +
        (E (u t)).moment n (transportTest n φ) + (E (H t)).moment n φ := by
  intro E H hH hEq
  let P := GaussianSpatialSpace.component none
  let L : G₂ →L[ℂ] G := (torusModeCoeff G n).comp P
  let F (t : ℝ) := L (H t)
  let U (t : ℝ) := P (u t)
  have hF : IntegrableOn F (Ioo 0 T) := L.integrable_comp hH
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : L (u t) = (S n).mild 0 F t :=
    (congrArg L (hEq t ht).2).trans
      (gaussianSpatialMode_duhamel S hS n H ht.1 (hEq t ht).1)
  have hUa : ∀ᵐ t ∂volume.restrict (Ioo 0 T), torusModeCoeff G n (U t) = (S n).mild 0 F t :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun t ht => hv t (Ioo_subset_Icc_self ht)
  have hReal := gaussianSpatialVolterra_real_top hK hs (by positivity : 0 ≤ γ + 2 * s)
    (fun r hr => hkin r hr.le) S hGen hS R M hk₀ f u hf hu hEq
  have hI : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Position ∂volume,
      ∀ᵐ v : V ∂volume, (U t x v).im = 0 :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun t ht =>
      ae_im_gaussianPhase_eq_zero (hReal t (Ioo_subset_Icc_self ht))
  have hStep := gaussianMode_duhamel_physical_primitive hK hk hkin hs₀ hs hγ hγ₁
    ha haπ hc hang n (S n) (hGen n) (hS n) hT F U hF hUa hI φ
  calc
    _ = ⟪(gaussianMomentTest φ : G), (S n).mild 0 F T⟫_ℂ :=
      (moment_gaussianSpatialEmbedding (u T) n φ).trans
        (congrArg (fun z : G => ⟪(gaussianMomentTest φ : G), z⟫_ℂ) (hv T ⟨hT.le, le_rfl⟩))
    _ = _ := hStep.trans (by
      have hMeasure : (volume : Measure ℝ).restrict (Ioo 0 T) = volume.restrict (uIoc 0 T) :=
        restrict_Ioo_eq_restrict_Ioc.trans (congrArg _ (uIoc_of_le hT.le).symm)
      have hUa' : ∀ᵐ t ∂volume.restrict (uIoc 0 T),
          torusModeCoeff G n (U t) = (S n).mild 0 F t := hMeasure ▸ hUa
      apply intervalIntegral.integral_congr_ae_restrict
      filter_upwards [hUa'] with t ht
      have hu' := (moment_gaussianSpatialEmbedding (m₀ := m₀) (k := k)
        (u t) n (transportTest n φ)).trans
        (congrArg (fun z : G => ⟪(gaussianMomentTest (transportTest n φ) : G), z⟫_ℂ) ht)
      have hH' := moment_gaussianSpatialEmbedding (m₀ := m₀) (k := k) (H t) n φ
      exact congrArg₂ (· + ·) (congrArg (_ + ·) hu'.symm) hH'.symm)


/-- Convert the primitive of a separated collision test to the time
integration-by-parts identity of the weak equation. -/
theorem separated_test_of_primitive {T : ℝ} (hT : 0 < T)
    (m p : ℝ → ℂ) (hp : IntegrableOn p (Ioo 0 T))
    (hm : ∀ t ∈ Icc 0 T, m t = ∫ r in (0 : ℝ)..t, p r)
    (η : 𝓢(ℝ, ℝ)) (hηT : η T = 0) :
    (∫ t in Ioo 0 T, (↑(deriv (η : ℝ → ℝ) t) : ℂ) * m t + (η t : ℂ) * p t) = 0 := by
  have hpI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hp
  have hm₂ (a : ℝ) (ha : a ∈ Icc 0 T) (b : ℝ) (hb : b ∈ Icc 0 T) :
      m b - m a = ∫ r in a..b, p r := by
    rw [hm b hb, hm a ha]
    exact intervalIntegral.integral_interval_sub_left
      (hpI.mono_set (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hb))
      (hpI.mono_set (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ha))
  have hd : Continuous (deriv (η : ℝ → ℝ)) :=
    (η.smooth 1).continuous_deriv (by norm_num)
  have hd₁ : IntegrableOn (deriv (η : ℝ → ℝ)) (Ioo 0 T) :=
    hd.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hη (a : ℝ) (_ : a ∈ Icc 0 T) (b : ℝ) (_ : b ∈ Icc 0 T) :
      η b - η a = ∫ r in a..b, deriv η r := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => ((η.smooth 1).differentiable (by norm_num) r).hasDerivAt)
      (hd.intervalIntegrable a b)
  have h := TimeDependent.integral_eq_sub_of_bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)) hd₁ hp hη hm₂
    (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  have h0 : m 0 = 0 := (hm 0 ⟨le_rfl, hT.le⟩).trans intervalIntegral.integral_same
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at h
  simpa only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, hηT, h0,
    Complex.ofReal_zero, zero_mul, mul_zero, sub_zero] using h


set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian (S2) primitive gives the weak time test with zero initial
datum and the physical collision, transport and localized source terms. -/
theorem gaussianSpatial_volterra_weak_test_integrable {K : CollisionKernel 3}
    {s γ a c T k : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hT : 0 < T) (R : ℕ) (M : ℝ)
    (hk₀ : 0 ≤ k - 2 * m₀) (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (hu : ContinuousOn u (Icc 0 T)) (n : Modes) (φ : 𝓢(V, ℂ))
    (η : 𝓢(ℝ, ℝ)) (hηT : η T = 0) :
    let E := gaussianSpatialEmbedding m₀ k
    let H (t : ℝ) := (M : ℂ) • gaussianSpatialCutoff R hk₀ (f t - E (u t))
    IntegrableOn H (Ioo 0 T) →
    (∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) →
    let p (t : ℝ) := gaussianPhysicalCollisionMoment K n φ ((u t).component none) +
      (E (u t)).moment n (transportTest n φ) + (E (H t)).moment n φ
    IntegrableOn (fun t => (↑(deriv (η : ℝ → ℝ) t) : ℂ) * (E (u t)).moment n φ +
      (η t : ℂ) * p t) (Ioo 0 T) ∧
    (∫ t in Ioo 0 T, (↑(deriv (η : ℝ → ℝ) t) : ℂ) * (E (u t)).moment n φ +
      (η t : ℂ) * p t) = 0 := by
  intro E H hH hEq p
  let P := GaussianSpatialSpace.component none
  let L := (torusModeCoeff G n).comp P
  have hF : IntegrableOn (fun t => L (H t)) (Ioo 0 T) := L.integrable_comp hH
  have hMode : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      torusModeCoeff G n (P (u t)) = (S n).mild 0 (fun r => L (H r)) t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    exact (congrArg L (hEq t ht').2).trans
      (gaussianSpatialMode_duhamel S hS n H ht.1.le (hEq t ht').1)
  have hR := gaussianSpatialVolterra_real_top hK hs (by positivity : 0 ≤ γ + 2 * s)
    (fun r hr => hkin r hr.le) S hGen hS R M hk₀ f u hf hu hEq
  have hReal : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Position ∂volume,
      ∀ᵐ v : V ∂volume, (P (u t) x v).im = 0 :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun t ht =>
      ae_im_gaussianPhase_eq_zero (hR t (Ioo_subset_Icc_self ht))
  have hcol := integrableOn_gaussianPhysicalCollisionMoment_of_mild hK hk hkin hs₀ hs hγ hγ₁
    ha haπ hc hang n (S n) (hGen n) (hS n) hT (fun t => L (H t)) (fun t => P (u t))
    hF hMode hReal φ
  let top := (WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none).comp E
  have hInt : IntegrableOn u (Ioo 0 T) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hTransport := ((phaseMomentCLM (derivativeWeight m₀ k none) n
    (transportTest n φ)).comp top).integrable_comp hInt
  have hSource := ((phaseMomentCLM (derivativeWeight m₀ k none) n φ).comp top).integrable_comp hH
  have hp : IntegrableOn p (Ioo 0 T) := (hcol.add hTransport).add hSource
  have hm : ContinuousOn (fun t => (E (u t)).moment n φ) (Icc 0 T) :=
    ((phaseMomentCLM (derivativeWeight m₀ k none) n φ).comp top).continuous.comp_continuousOn hu
  have hη : MemLp η ⊤ (volume.restrict (Ioo 0 T)) :=
    memLp_top_of_bound η.continuous.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hd : Continuous (deriv (η : ℝ → ℝ)) := (η.smooth 1).continuous_deriv (by norm_num)
  refine ⟨?_, ?_⟩
  · exact (((Complex.continuous_ofReal.comp hd).continuousOn.mul hm).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).add (hp.mul_of_top_right hη.ofReal)
  refine separated_test_of_primitive hT (fun t => (E (u t)).moment n φ) p hp ?_ η hηT
  intro t ht
  by_cases ht₀ : 0 < t
  · have hsub : Ioo (0 : ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    exact gaussianSpatial_volterra_physical_primitive hK hk hkin hs₀ hs hγ hγ₁ ha haπ hc
      hang S hGen hS ht₀ R M hk₀ f u
      (hf.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
      (hu.mono (Icc_subset_Icc_right ht.2)) n φ (hH.mono_set hsub)
      (fun r hr => hEq r (Icc_subset_Icc_right ht.2 hr))
  · have h0 : t = 0 := le_antisymm (le_of_not_gt ht₀) ht.1
    subst t
    rw [(hEq 0 ⟨le_rfl, hT.le⟩).2, intervalIntegral.integral_same,
      intervalIntegral.integral_same]
    have h := moment_gaussianSpatialEmbedding (m₀ := m₀) (k := k) (0 : G₂) n φ
    simpa only [map_zero, inner_zero_right] using h

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian (S2) primitive gives the weak time test with zero initial
datum and the physical collision, transport and localized source terms. -/
theorem gaussianSpatial_volterra_weak_test {K : CollisionKernel 3}
    {s γ a c T k : ℝ} {B m₀ : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hT : 0 < T) (R : ℕ) (M : ℝ)
    (hk₀ : 0 ≤ k - 2 * m₀) (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).IsReal)
    (hu : ContinuousOn u (Icc 0 T)) (n : Modes) (φ : 𝓢(V, ℂ))
    (η : 𝓢(ℝ, ℝ)) (hηT : η T = 0) :
    let E := gaussianSpatialEmbedding m₀ k
    let H (t : ℝ) := (M : ℂ) • gaussianSpatialCutoff R hk₀ (f t - E (u t))
    IntegrableOn H (Ioo 0 T) →
    (∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) →
    let p (t : ℝ) := gaussianPhysicalCollisionMoment K n φ ((u t).component none) +
      (E (u t)).moment n (transportTest n φ) + (E (H t)).moment n φ
    (∫ t in Ioo 0 T, (↑(deriv (η : ℝ → ℝ) t) : ℂ) * (E (u t)).moment n φ +
      (η t : ℂ) * p t) = 0 := by
  intro E H hH hEq p
  exact (gaussianSpatial_volterra_weak_test_integrable hK hk hkin hs₀ hs hγ hγ₁
    ha haπ hc hang S hGen hS hT R M hk₀ f u hf hu n φ η hηT hH hEq).2

end KineticTheory.Boltzmann.AMSY
