import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianConstruction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialWeakForm

/-! # The weak polynomial equation for the Volterra splitting -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Gaussian localized source moment equals the phase moment of the cutoff zeroth jet
component, multiplied by the localization coefficient. -/
private theorem gaussianLocalizedSource_moment {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (M : ℝ) (hk₀ : 0 ≤ k - 2 * m₀) (p : WeightedJet 0 m₀ k)
    (n : Modes) (φ : 𝓢(Vel 3, ℂ)) :
    let w := derivativeWeight m₀ k none
    (gaussianSpatialEmbedding m₀ k ((M : ℂ) • gaussianSpatialCutoff R hk₀ p)).moment n φ =
      (M : ℂ) * phaseMomentCLM w n φ
        ((weightedVelocityCutoff R w).compLpL 2 volume (p.component none)) := by
  intro w
  unfold WeightedJet.moment
  rw [map_smul, map_smul, gaussianSpatialEmbedding_cutoff_component]
  change phaseMomentCLM w n φ ((M : ℂ) •
    (weightedVelocityCutoff R w).compLpL 2 volume (p.component none)) = _
  exact (phaseMomentCLM w n φ).map_smul _ _

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian Duhamel solution from Step C satisfies the physical separated tests used
to subtract (S2) from the full equation in Step D3. -/
theorem polynomialWeakEquation_of_gaussian_volterra
    {K : CollisionKernel 3} {s γ a c k T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hT : 0 < T) (R : ℕ) (M : ℝ)
    (hk₀ : 0 ≤ k - 2 * m₀) (hw : 9 / 2 < derivativeWeight m₀ k none)
    {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k} (hf : IsWeakSolution K T f₀ f)
    (u : ℝ → G₂) (hu : ContinuousOn u (Icc 0 T)) :
    let E := gaussianSpatialEmbedding m₀ k
    let q (t : ℝ) := E (u t)
    let p (t : ℝ) := f t - q t
    let H (t : ℝ) := (M : ℂ) • gaussianSpatialCutoff R hk₀ (p t)
    IntegrableOn H (Ioo 0 T) →
    (∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) →
    PolynomialWeakEquation K T R M f p q f₀ := by
  intro E q p H hH hEq
  have hcq : ContinuousOn q (Icc 0 T) := E.continuous.comp_continuousOn hu
  have hqi : IntegrableOn q (Ioo 0 T) :=
    hcq.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hq : MemLp q 2 (volume.restrict (Ioo 0 T)) :=
    (memLp_two_iff_integrable_sq_norm hqi.aestronglyMeasurable).2
      ((hcq.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  apply polynomialWeakEquation_of_gaussian_tests hK hfwd hk hkin hs₀.le hs hγ hγ₁ hw R M hf hq
  intro n φ η _ hη
  have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl T) (hη ht))
  have htest := gaussianSpatial_volterra_weak_test_integrable hK hk hkin hs₀ hs hγ hγ₁
    ha haπ hc hang S hGen hS hT R M hk₀ f u hf.2.1 hu n φ η hηT hH hEq
  have hc (t : ℝ) : gaussianPhysicalCollisionMoment K n φ ((u t).component none) =
      collisionMoment K n φ (fun _ => stdMaxwellian 3) (q t).perturbation +
        collisionMoment K n φ (q t).perturbation (fun _ => stdMaxwellian 3) :=
    gaussianPhysicalCollisionMoment_eq_polynomial hK hk hkin hs hγ.le hγ₁ hw (u t) n φ
  have hL (t : ℝ) : (E (H t)).moment n φ =
      (M : ℂ) * phaseMomentCLM (derivativeWeight m₀ k none) n φ
        ((weightedVelocityCutoff R (derivativeWeight m₀ k none)).compLpL 2 volume
          ((p t).component none)) := gaussianLocalizedSource_moment R M hk₀ (p t) n φ
  let A (t : ℝ) := (q t).moment n (transportTest n φ)
  let C (t : ℝ) := collisionMoment K n φ (fun _ => stdMaxwellian 3) (q t).perturbation +
    collisionMoment K n φ (q t).perturbation (fun _ => stdMaxwellian 3)
  let L (t : ℝ) := (M : ℂ) * phaseMomentCLM (derivativeWeight m₀ k none) n φ
    ((weightedVelocityCutoff R (derivativeWeight m₀ k none)).compLpL 2 volume
      ((p t).component none))
  let g (t : ℝ) := (↑(deriv (η : ℝ → ℝ) t) : ℂ) * (q t).moment n φ
  let j (t : ℝ) := g t + (η t : ℂ) *
    (gaussianPhysicalCollisionMoment K n φ ((u t).component none) + A t + (E (H t)).moment n φ)
  let j' (t : ℝ) := g t + (η t : ℂ) * (A t + C t + L t)
  change IntegrableOn j (Ioo 0 T) ∧ (∫ t in Ioo 0 T, j t) = 0 at htest
  change IntegrableOn j' (Ioo 0 T) ∧ (∫ t in Ioo 0 T, j' t) = 0
  have he : j = j' := funext fun t => by
    change g t + (η t : ℂ) *
      (gaussianPhysicalCollisionMoment K n φ ((u t).component none) + A t + (E (H t)).moment n φ) =
      g t + (η t : ℂ) * (A t + C t + L t)
    have hc' : gaussianPhysicalCollisionMoment K n φ ((u t).component none) = C t := hc t
    have hL' : (E (H t)).moment n φ = L t := hL t
    rw [hc', hL', add_comm (C t) (A t)]
  rwa [← he]

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A local solution supplies the Gaussian Volterra summand and the
polynomial weak equation with the same datum, for the common cutoff. -/
theorem IsWeakSolution.exists_gaussian_polynomial_splitting
    {K : CollisionKernel 3} {s γ a c k T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (S : Modes → C0Semigroup ℂ G) (hGen : ∀ n, (S n).generator = modeOperator K n)
    (hS : ∀ n, (S n).IsBound 1 0) (hT : 0 < T) (R : ℕ) (M : ℝ)
    (hk₀ : 0 ≤ k - 2 * m₀) (hw : 9 / 2 < derivativeWeight m₀ k none)
    {f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k} (hf : IsWeakSolution K T f₀ f) :
    let A := gaussianSpatialSemigroup S hS
    let E := gaussianSpatialEmbedding m₀ k
    let L := (M : ℂ) • gaussianSpatialCutoff R hk₀
    ∃ u : ℝ → G₂, ContinuousOn u (Icc 0 T) ∧
      let q (t : ℝ) := E (u t)
      let p (t : ℝ) := f t - q t
      let H (t : ℝ) := L (p t)
      IntegrableOn H (Ioo 0 T) ∧
      (∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => A (t - r) (H r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, A (t - r) (H r)) ∧
      PolynomialWeakEquation K T R M f p q f₀ := by
  intro A E L
  let ν := volume.restrict (Ioo 0 T)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hI : IntegrableOn f (Ioo 0 T) := hf.1.integrable (by norm_num)
  have hA : A.IsBound 1 0 := gaussianSpatialSemigroup_isBound S hS
  have hVol := @exists_gaussianSpatialVolterra m₀ k T M A hA R hk₀ hT.le f hI
  dsimp only at hVol
  obtain ⟨u, hu, hH, hVolterra⟩ := hVol
  have hEq := @polynomialWeakEquation_of_gaussian_volterra K s γ a c k T B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ ha haπ hc hang S hGen hS hT R M hk₀ hw f f₀ hf u hu
  dsimp only at hEq
  exact ⟨u, hu, hH, hVolterra, hEq hH hVolterra⟩

end KineticTheory.Boltzmann.AMSY
