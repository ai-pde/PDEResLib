import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointConjugation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointRiesz

/-! # Residuals for finite sums of separated weak tests -/

open MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The velocity distribution of the zeroth component of `f` at spatial frequency `n`. -/
def separatedMomentOnTest {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet 0 m₀ k) (n : Λ) : S →L[ℂ] ℂ :=
  (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none)).toDistribution

/-- The transposed transport test as a complex continuous linear map. -/
def transportTestOnSchwartz (n : Λ) : S →L[ℂ] S :=
  ∑ i : Fin 3, (-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
    SchwartzMap.smulLeftCLM ℂ (fun v : V => ((v i - (0 : V) i : ℝ) : ℂ))

/-- `transportTestOnSchwartz n φ` equals `transportTest n φ`. -/
theorem transportTestOnSchwartz_apply (n : Λ) (φ : S) :
    transportTestOnSchwartz n φ = transportTest n φ := by
  simp only [transportTestOnSchwartz, transportTest, sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext v
  have h : (fun v : V => ((v i - (0 : V) i : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (FourierSchwartz.hasTemperateGrowth_coord_sub i 0)
  rw [SchwartzMap.smulLeftCLM_apply_apply h, FourierSchwartz.coordMul_apply, smul_eq_mul]

/-- The frozen collision moment at one spatial frequency, linear in the Schwartz test. -/
private def frozenCollisionOnTest {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : WeightedJet 0 m₀ k) (n : Λ) :
    S →ₗ[ℂ] ℂ :=
  collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n
    (g.component none + maxwellianPhase _) (f.component none)

/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `s < 1`, `0 ≤ γ`, `γ ≤ 1`, `∀ r ≥
0, K.kin r = r ^ γ`, and `9 / 2 < derivativeWeight m₀ k none`. Then `frozenCollisionOnTest hK hk
hs hγ hγ₁ hkin hw g f n φ` equals `collisionMoment K n φ g.density f.perturbation`. -/
private theorem frozenCollisionOnTest_apply {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : WeightedJet 0 m₀ k) (n : Λ) (φ : S) :
    frozenCollisionOnTest hK hk hs hγ hγ₁ hkin hw g f n φ =
      collisionMoment K n φ g.density f.perturbation :=
  adjointCollisionMoment_eq_of_density hK hk hkin hs hγ hγ₁ hw g f n φ

/-- The spatial part of the frozen residual for one velocity test. -/
def frozenSpatialResidual (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ} (κ lam : ℝ)
    (g f : WeightedJet 0 m₀ k) (n : Λ) (φ : S) : ℂ :=
  f.moment n (transportTest n φ) + collisionMoment K n φ g.density f.perturbation -
    2 * (κ : ℂ) * f.moment n (viscosityTest m₀ lam φ)

/-- The frozen spatial residual at one Fourier mode as a linear functional on velocity tests. -/
def frozenSpatialResidualₗ {K : CollisionKernel 3}
    {s γ k κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : WeightedJet 0 m₀ k) (n : Λ) : S →ₗ[ℂ] ℂ :=
  let M := (separatedMomentOnTest f n).toLinearMap
  M.comp (transportTestOnSchwartz n).toLinearMap +
    frozenCollisionOnTest hK hk hs hγ hγ₁ hkin hw g f n -
      (2 * (κ : ℂ)) • M.comp (viscosityTestCLM m₀ lam).toLinearMap

/-- Assume `HasAngularTailBound K s B`, `K.kin` is measurable, `s < 1`, `0 ≤ γ`, `γ ≤ 1`, `∀ r ≥
0, K.kin r = r ^ γ`, and `9 / 2 < derivativeWeight m₀ k none`. Then `frozenSpatialResidualₗ (κ :=
κ) (lam := lam) hK hk hs hγ hγ₁ hkin hw g f n φ` equals `frozenSpatialResidual K κ lam g f n φ`.
-/
theorem frozenSpatialResidualₗ_apply {K : CollisionKernel 3}
    {s γ k κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : WeightedJet 0 m₀ k) (n : Λ) (φ : S) :
    frozenSpatialResidualₗ (κ := κ) (lam := lam) hK hk hs hγ hγ₁ hkin hw g f n φ =
      frozenSpatialResidual K κ lam g f n φ := by
  simp only [frozenSpatialResidualₗ, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    transportTestOnSchwartz_apply, frozenCollisionOnTest_apply, viscosityTestCLM_apply,
    separatedMomentOnTest, WeightedJet.moment, frozenSpatialResidual]
  rfl

/-- The real residual used to transpose the separated weak equation. -/
def separatedAdjointResidual (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ} (κ lam : ℝ)
    (g f : WeightedJet 0 m₀ k) (n : Λ) (φ : S) (a b : ℝ) : ℝ :=
  -(b * (f.moment n φ).re + a * (frozenSpatialResidual K κ lam g f n φ).re)

/-- If `f.IsReal`, then `separatedAdjointResidual K κ lam g f (-n) (SchwartzMap.conjCLM φ) a b`
equals `separatedAdjointResidual K κ lam g f n φ a b`. -/
theorem separatedAdjointResidual_neg_conj (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ}
    (κ lam : ℝ) (g f : WeightedJet 0 m₀ k) (hf : f.IsReal) (n : Λ) (φ : S) (a b : ℝ) :
    separatedAdjointResidual K κ lam g f (-n) (SchwartzMap.conjCLM φ) a b =
      separatedAdjointResidual K κ lam g f n φ a b := by
  have he : frozenSpatialResidual K κ lam g f (-n) (SchwartzMap.conjCLM φ) =
      conj (frozenSpatialResidual K κ lam g f n φ) := by
    simp only [frozenSpatialResidual, transportTest_neg_conj, viscosityTest_conj,
      collisionMoment_neg_conj, WeightedJet.moment_neg_conj hf, map_sub, map_add, map_mul,
      map_ofNat, Complex.conj_ofReal]
  simp only [separatedAdjointResidual, he, WeightedJet.moment_neg_conj hf, Complex.conj_re]

/-- The real single-mode residual of a finite sum of separated tests equals the sum of their
separated adjoint residuals. -/
private theorem adjointResidual_singleMode_sum {ι : Type*} {K : CollisionKernel 3}
    {s γ k κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : WeightedJet 0 m₀ k) (n : Λ) (A : Finset ι)
    (φ : ι → S) (a b : ι → ℝ) :
    let X := weightedAdjointModeTest m₀ k n
    (-(f.moment n (X (∑ i ∈ A, (b i : ℂ) • φ i))).re -
      (frozenSpatialResidual K κ lam g f n (X (∑ i ∈ A, (a i : ℂ) • φ i))).re =
      ∑ i ∈ A, separatedAdjointResidual K κ lam g f n (X (φ i)) (a i) (b i)) := by
  intro X
  let M := (separatedMomentOnTest f n).restrictScalars ℝ
  let Q := (frozenSpatialResidualₗ (κ := κ) (lam := lam) hK hk hs hγ hγ₁ hkin hw g f n)
    |>.restrictScalars ℝ
  let Y := weightedAdjointModeTestₗ m₀ k n
  have hM (φ : S) : M (Y φ) = f.moment n (X φ) := rfl
  have hQ (φ : S) : Q (Y φ) = frozenSpatialResidual K κ lam g f n (X φ) :=
    frozenSpatialResidualₗ_apply hK hk hs hγ hγ₁ hkin hw g f n (X φ)
  change -(f.moment n (X (∑ i ∈ A, b i • φ i))).re -
    (frozenSpatialResidual K κ lam g f n (X (∑ i ∈ A, a i • φ i))).re = _
  simp only [separatedAdjointResidual, ← hM, ← hQ, map_sum, map_smul, Complex.re_sum,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- Grouping the separated residuals by Fourier frequency gives the
diagonal evaluation used in the smooth-test energy identity. -/
theorem adjointTimeResidualEnergy_eq_sum {ι : Type*} {K : CollisionKernel 3}
    {s γ k t κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : WeightedJet 0 m₀ k) (A : Finset ι) (n : ι → Λ)
    (η η' : ι → ℝ → ℝ) (φ : ι → S) :
    adjointTimeResidualEnergy K κ lam g f (A.image n)
      (adjointTimeCoeffs A n η φ t) (adjointTimeCoeffs A n η' φ t) =
      ∑ i ∈ A, separatedAdjointResidual K κ lam g f (n i)
        (weightedAdjointModeTest m₀ k (n i) (φ i)) (η i t) (η' i t) := by
  unfold adjointTimeResidualEnergy
  calc
    _ = ∑ j ∈ A.image n, ∑ i ∈ A with n i = j,
        separatedAdjointResidual K κ lam g f j
          (weightedAdjointModeTest m₀ k j (φ i)) (η i t) (η' i t) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← adjointResidual_singleMode_sum hK hk hs hγ hγ₁ hkin hw g f j]
      simp only [adjointTimeCoeffs, frozenSpatialResidual, Complex.sub_re, Complex.add_re,
        ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_im,
        Complex.ofReal_re, zero_mul, sub_zero]
      ring
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem n hi)]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

set_option synthInstance.maxHeartbeats 150000 in
/-- If `g` belongs to $L^2$ with respect to `ν`, then `(fun t : ℝ => (g t).component none)`
belongs to $L^2$ with respect to `ν`. -/
theorem WeightedJet.memLp_top_component {ν : Measure ℝ} {k : ℝ} {m₀ : ℝ≥0}
    {g : ℝ → WeightedJet 0 m₀ k} (hg : MemLp g 2 ν) :
    MemLp (fun t : ℝ => (g t).component none) 2 ν := by
  let J := WeightedJet.component (s := 0) (m₀ := m₀) (k := k) none
  have hm : AEStronglyMeasurable (fun t : ℝ => (g t).component none) ν :=
    J.continuous.comp_aestronglyMeasurable hg.1
  exact hg.of_le hm (ae_of_all _ fun t => (g t).norm_component_le none)

set_option synthInstance.maxHeartbeats 150000 in
/-- Representation of the real viscous residual when tested on the open time interval. -/
private def RealViscousResidualRepresentation (K : CollisionKernel 3)
    {k T : ℝ} {m₀ : ℝ≥0} (κ lam : ℝ) (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ))
    (g : ℝ → WeightedJet 0 m₀ k) : Prop :=
    let μ := volume.restrict (Set.Ioo (0 : ℝ) T)
    let H := WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀)
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∃ R : ℝ → H, MemLp R 2 μ ∧ ∀ t u,
      ⟪R t, u⟫_ℝ = separatedAdjointResidual K κ lam (g t) (I u.val) n φ (η t) (deriv η t)

set_option synthInstance.maxHeartbeats 150000 in
/-- Riesz represents each real separated residual on the viscous phase space.
The frozen field only needs to be square-integrable in the energy space. -/
theorem exists_real_viscous_residual {K : CollisionKernel 3}
    {s γ k T κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)) {g : ℝ → WeightedJet 0 m₀ k}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 T))) :
    RealViscousResidualRepresentation K (T := T) κ lam n φ η g := by
  unfold RealViscousResidualRepresentation
  intro μ H I
  have hg₀ := WeightedJet.memLp_top_component hg
  obtain ⟨R, hR, hReq⟩ := exists_real_viscous_adjoint_riesz (κ := κ) (lam := lam)
    hK hk hs hγ hγ₁ hkin hw n φ η hg₀
  refine ⟨R, hR, fun t u => (hReq t u).trans ?_⟩
  change (-((deriv η t : ℝ) : ℂ) * (I u.val).moment n φ -
    (η t : ℂ) * frozenSpatialResidual K κ lam (g t) (I u.val) n φ).re = _
  simp only [separatedAdjointResidual, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.neg_im, Complex.neg_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  ring


end KineticTheory.Boltzmann.AMSY
