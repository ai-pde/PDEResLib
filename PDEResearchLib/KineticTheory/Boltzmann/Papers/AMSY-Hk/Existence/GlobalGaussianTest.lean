import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSemigroup
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.HypocoercivityModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.Inhomogeneous

/-! # The separated physical tests of a Gaussian Fourier mode -/

open MeasureTheory Set PDEResLib
open scoped NNReal InnerProductSpace SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The square root of the standard three-dimensional Maxwellian as a Schwartz test. -/
private def sqrtMaxwellianTest : S :=
  (stdMaxwellianPowerRealSchwartz 3 (1 / 2) one_half_pos).postcompCLM Complex.ofRealCLM

/-- `sqrtMaxwellianTest v` equals `(Real.sqrt (stdMaxwellian 3 v) : ℂ)`. -/
private theorem sqrtMaxwellianTest_apply (v : V) :
    sqrtMaxwellianTest v = (Real.sqrt (stdMaxwellian 3 v) : ℂ) := by
  exact congrArg Complex.ofReal (congrFun (coe_sqrtMaxwellianSchwartz (d := 3)) v)

/-- The conjugated Schwartz test for a physical velocity moment. -/
def gaussianTestFun (φ : S) : S :=
  SchwartzMap.smulLeftCLM ℂ (sqrtMaxwellianTest : V → ℂ) (SchwartzMap.conjCLM φ)

/-- `gaussianTestFun φ v` equals `(Real.sqrt (stdMaxwellian 3 v) : ℂ) * (starRingEnd ℂ) (φ v)`. -/
theorem gaussianTestFun_apply (φ : S) (v : V) :
    gaussianTestFun φ v = (Real.sqrt (stdMaxwellian 3 v) : ℂ) * (starRingEnd ℂ) (φ v) := by
  rw [gaussianTestFun, SchwartzMap.smulLeftCLM_apply_apply sqrtMaxwellianTest.hasTemperateGrowth,
    sqrtMaxwellianTest_apply, smul_eq_mul]
  rfl

/-- The Gaussian core test corresponding to a physical Schwartz moment. -/
def gaussianMomentTest (φ : S) : schwartzCore 3 :=
  ⟨(gaussianTestFun φ).toLp 2 volume, ⟨_, rfl⟩⟩

/-- Conjugating the Maxwellian factor in the test turns the Gaussian inner
product into the physical distributional pairing. -/
theorem toDistribution_gaussianEmbedding_eq_inner (w : ℝ) (u : G) (φ : S) :
    (gaussianEmbedding 3 w u).toDistribution φ = ⟪(gaussianMomentTest φ : G), u⟫_ℂ := by
  rw [toDistribution_apply_eq_integral_velocityRepresentative, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_velocityRepresentative_gaussianEmbedding w u,
    (gaussianTestFun φ).coeFn_toLp 2 volume] with v hv htest
  rw [hv]
  change φ v * ((Real.sqrt (stdMaxwellian 3 v) : ℂ) * u v) = ⟪_, _⟫_ℂ
  rw [RCLike.inner_apply]
  change _ = u v * (starRingEnd ℂ) ((gaussianTestFun φ).toLp 2 volume v)
  rw [htest, gaussianTestFun_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical moment of the embedded Gaussian phase field is the tested
velocity coefficient of its spatial Fourier mode. -/
theorem moment_gaussianSpatialEmbedding {m₀ : ℝ≥0} {k : ℝ}
    (x : GaussianSpatialSpace) (n : Fin 3 → ℤ) (φ : S) :
    (gaussianSpatialEmbedding m₀ k x).moment n φ =
      ⟪(gaussianMomentTest φ : G), torusModeCoeff G n (x.component none)⟫_ℂ := by
  let w := derivativeWeight m₀ k none
  let p := fun u : PhaseL2 0 w => (phaseFourierCoeff 0 w n u).toDistribution φ
  have he := congrArg p (gaussianSpatialEmbedding_component m₀ k x none)
  have hf := congrArg
    (fun u : WeightedBesselPotentialSpace V ℂ 0 w 2 => u.toDistribution φ)
      (phaseFourierCoeff_gaussianPhaseEmbedding w (x.component none) n)
  exact he.trans (hf.trans (toDistribution_gaussianEmbedding_eq_inner w _ φ))

/-- `transportTest n φ` equals `transportSchwartz n φ`. -/
private theorem transportTest_eq_transportSchwartz (n : Fin 3 → ℤ) (φ : S) :
    transportTest n φ = transportSchwartz n φ := by
  ext v
  rw [transportSchwartz_apply, transportSymbol, inner_waveVector]
  simp only [transportTest, SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul,
    FourierSchwartz.coordMul_apply, WithLp.ofLp_zero, sub_zero, Pi.zero_apply, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The transport term in the Gaussian tested equation has the sign of the
physical Fourier weak transport test. -/
theorem gaussianMomentTest_transport (n : Fin 3 → ℤ) (φ : S) :
    (gaussianMomentTest (transportTest n φ) : G) =
      - (coreTransport n (gaussianMomentTest φ) : G) := by
  rw [transportTest_eq_transportSchwartz, coe_coreTransport]
  have he : (⟨gaussianMomentTest φ, schwartzCore_le_transportOp_domain n
    (gaussianMomentTest φ).property⟩ : (transportOp n).domain) =
      ⟨(gaussianTestFun φ).toLp 2 volume, toLp_mem_transportOp_domain n _⟩ := Subtype.ext rfl
  rw [he, transportOp_toLp]
  apply Lp.ext
  filter_upwards [(gaussianTestFun (transportSchwartz n φ)).coeFn_toLp 2 volume,
    (transportSchwartz n (gaussianTestFun φ)).coeFn_toLp 2 volume,
    Lp.coeFn_neg ((transportSchwartz n (gaussianTestFun φ)).toLp 2 volume)]
    with v hv ht hn
  change (gaussianTestFun (transportSchwartz n φ)).toLp 2 volume v = _
  rw [hv, hn, Pi.neg_apply, ht, gaussianTestFun_apply, transportSchwartz_apply,
    transportSchwartz_apply, gaussianTestFun_apply, map_mul]
  have hconj : (starRingEnd ℂ) (transportSymbol n v) = -transportSymbol n v := by
    unfold transportSymbol
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hconj]
  ring

/-- `evolve.mild 0 F t` is the integral `∫ r in (0 : ℝ)..t, evolve (t - r) (F r)`. -/
private theorem mode_mild_zero_eq_integral (evolve : C0Semigroup ℂ G) (F : ℝ → G) (t : ℝ) :
    evolve.mild 0 F t = ∫ r in (0 : ℝ)..t, evolve (t - r) (F r) := by
  simp only [C0Semigroup.mild, map_zero, zero_add]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking a spatial Fourier coefficient of the Gaussian Duhamel integral
gives the mild solution of the corresponding velocity mode. -/
theorem gaussianSpatialComponentMode_duhamel
    (evolve : (Fin 3 → ℤ) → C0Semigroup ℂ G) (hS : ∀ n, (evolve n).IsBound 1 0)
    (a : SpatialDerivative) (n : Fin 3 → ℤ) (F : ℝ → GaussianSpatialSpace) {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable (fun r => gaussianSpatialSemigroup evolve hS (t - r) (F r))
      volume 0 t) :
    torusModeCoeff G n ((∫ r in (0 : ℝ)..t,
      gaussianSpatialSemigroup evolve hS (t - r) (F r) : GaussianSpatialSpace).component a) =
      (evolve n).mild 0 (fun r => torusModeCoeff G n ((F r).component a)) t := by
  let L := (torusModeCoeff G n).comp (GaussianSpatialSpace.component a)
  change L (∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup evolve hS (t - r) (F r)) = _
  refine (L.intervalIntegral_comp_comm hF).symm.trans ?_
  have he : (∫ r in (0 : ℝ)..t, L (gaussianSpatialSemigroup evolve hS (t - r) (F r))) =
      ∫ r in (0 : ℝ)..t, evolve n (t - r) (torusModeCoeff G n ((F r).component a)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc 0 t := by rwa [uIcc_of_le ht] at hr
    have h : 0 ≤ t - r := sub_nonneg.mpr hr'.2
    change torusModeCoeff G n ((gaussianSpatialSemigroup evolve hS (t - r)
      (F r)).component a) = _
    exact (congrArg (torusModeCoeff G n)
      (gaussianSpatialSemigroup_component evolve hS h (F r) a)).trans
        (torusModeCoeff_phaseSemigroup evolve hS h ((F r).component a) n)
  exact he.trans (mode_mild_zero_eq_integral (evolve n) _ t).symm

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking a spatial Fourier coefficient of the Gaussian Duhamel integral
gives the mild solution of the corresponding velocity mode. -/
theorem gaussianSpatialMode_duhamel
    (evolve : (Fin 3 → ℤ) → C0Semigroup ℂ G) (hS : ∀ n, (evolve n).IsBound 1 0)
    (n : Fin 3 → ℤ) (F : ℝ → GaussianSpatialSpace) {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable (fun r => gaussianSpatialSemigroup evolve hS (t - r) (F r))
      volume 0 t) :
    torusModeCoeff G n ((∫ r in (0 : ℝ)..t,
      gaussianSpatialSemigroup evolve hS (t - r) (F r) : GaussianSpatialSpace).component none) =
      (evolve n).mild 0 (fun r => torusModeCoeff G n ((F r).component none)) t :=
  gaussianSpatialComponentMode_duhamel evolve hS none n F ht hF

end KineticTheory.Boltzmann.AMSY
