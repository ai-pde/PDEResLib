import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.MaxwellianEquilibrium
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedDissipation.WeakFormBridge
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffStability
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorExtension

/-! # Physical collision tests of the linearized Gaussian operator -/

open Filter MeasureTheory Set Metric PDEResLib
open scoped NNReal Topology InnerProductSpace SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The Gaussian velocity space in dimension three. -/
local notation "GaussianL2" => GaussianVelocitySpace 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Assume `J.kin` is measurable, `J.ang` is measurable, and `(fun x : Z => f x.1.2 * g x.1.1 * (φ
(postVel x.1.1 x.1.2 x.2) - φ x.1.1))` is integrable with respect to `J.collisionMeasure`. Then
`Cutoff.weakCollision J f g φ` is the integral `∫ x : Z, f x.1.2 * g x.1.1 * (φ (postVel x.1.1
x.1.2 x.2) - φ x.1.1) ∂J.collisionMeasure`. -/
private theorem cutoff_weakCollision_eq_collisionMeasure {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {f g φ : V → ℝ}
    (hi : Integrable (fun x : Z => f x.1.2 * g x.1.1 *
      (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)) J.collisionMeasure) :
    Cutoff.weakCollision J f g φ =
      ∫ x : Z, f x.1.2 * g x.1.1 *
        (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1) ∂J.collisionMeasure := by
  have hden := (integrable_collisionMeasure_iff J hk hb).mp hi
  rw [integral_collisionMeasure J hk hb, integral_prod _ hden,
    integral_prod _ hden.integral_prod_left]
  unfold Cutoff.weakCollision
  simp only [smul_eq_mul]
  congr 1
  funext v
  congr 1
  funext w
  congr 1
  funext σ
  ring

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an angular-cutoff kernel, the polarized Gaussian Dirichlet form with
a physical velocity test is the sum of the two linearized collision terms. -/
theorem linearizedCollision_cutoff_eq_gaussianForm {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang)
    (hJ : Cutoff.IsGradCutoff J) {g φ : V → ℝ}
    (hg : Measurable g) (hφ : Continuous φ)
    (h₁ : MemLp (linearizedDifference g) 2 J.collisionMeasure)
    (h₂ : MemLp (fun x : Z => Real.sqrt (stdMaxwellian 3 x.1.2) *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * φ x.1.1)) 2 J.collisionMeasure)
    (h₃ : MemLp (fun x : Z => Real.sqrt (stdMaxwellian 3 x.1.1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * φ x.1.2)) 2 J.collisionMeasure)
    (hA : Integrable (fun x : Z => (stdMaxwellian 3 x.1.2 *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * g x.1.1) + stdMaxwellian 3 x.1.1 *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * g x.1.2)) * φ x.1.1) J.collisionMeasure)
    (hB : Integrable (fun x : Z => (stdMaxwellian 3 x.1.2 *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * g x.1.1) + stdMaxwellian 3 x.1.1 *
        (Real.sqrt (stdMaxwellian 3 x.1.2) * g x.1.2)) * φ (postVel x.1.1 x.1.2 x.2))
        J.collisionMeasure)
    (hF₁ : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * g x.1.1) *
        (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)) J.collisionMeasure)
    (hF₂ : Integrable (fun x : Z => (Real.sqrt (stdMaxwellian 3 x.1.2) * g x.1.2) *
      stdMaxwellian 3 x.1.1 * (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)) J.collisionMeasure) :
    let f (v : V) := Real.sqrt (stdMaxwellian 3 v) * g v;
    -(1 / 4 : ℝ) * (∫ x, linearizedDifference g x * linearizedDifference
      (fun v => Real.sqrt (stdMaxwellian 3 v) * φ v) x ∂J.collisionMeasure) =
      weakCollision J (stdMaxwellian 3) f φ + weakCollision J f (stdMaxwellian 3) φ := by
  intro f
  let A (x : Z) := stdMaxwellian 3 x.1.2 * f x.1.1 *
    (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)
  let B (x : Z) := f x.1.2 * stdMaxwellian 3 x.1.1 *
    (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)
  have he : (fun x : Z => (stdMaxwellian 3 x.1.2 * f x.1.1 +
      stdMaxwellian 3 x.1.1 * f x.1.2) * (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)) =
      fun x => A x + B x := by
    funext x
    dsimp only [A, B]
    ring
  have h := integral_linearizedDifference_mul_eq (J := J) (g := g) (W := φ)
    hk hb hg hφ.measurable h₁ h₂ h₃ hA hB
  change _ = -4 * ∫ x : Z, (stdMaxwellian 3 x.1.2 * f x.1.1 +
    stdMaxwellian 3 x.1.1 * f x.1.2) * (φ (postVel x.1.1 x.1.2 x.2) - φ x.1.1)
    ∂J.collisionMeasure at h
  have hAi : Integrable A J.collisionMeasure := hF₁
  have hBi : Integrable B J.collisionMeasure := hF₂
  have hCut₁ : Cutoff.weakCollision J (stdMaxwellian 3) f φ =
      ∫ x : Z, A x ∂J.collisionMeasure :=
    cutoff_weakCollision_eq_collisionMeasure (J := J) (f := stdMaxwellian 3)
      (g := f) (φ := φ) hk hb hF₁
  have hCut₂ : Cutoff.weakCollision J f (stdMaxwellian 3) φ =
      ∫ x : Z, B x ∂J.collisionMeasure :=
    cutoff_weakCollision_eq_collisionMeasure (J := J) (f := f)
      (g := stdMaxwellian 3) (φ := φ) hk hb hF₂
  rw [h, he, integral_add hAi hBi,
    weakCollision_eq_cutoff_weakCollision hJ hφ (stdMaxwellian 3) f,
    weakCollision_eq_cutoff_weakCollision hJ hφ f (stdMaxwellian 3), hCut₁, hCut₂]
  ring

/-- A continuous physical collision test established on Schwartz velocity
profiles extends to the Gaussian form domain by graph approximation. -/
theorem gaussianCollision_test_of_schwartz {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hs : s < 1)
    (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (φ : 𝓢(V, ℂ)) (L : GaussianL2 →L[ℝ] ℂ)
    (hCore : ∀ u : schwartzCore 3,
      L u = -⟪coreCollision hK hs hγ hkin (gaussianMomentTest φ),
        coreCollision hK hs hγ hkin u⟫_ℂ)
    (u : (coreCollisionDifferenceOp K).domain) :
    L u = -⟪coreCollision hK hs hγ hkin (gaussianMomentTest φ),
      coreCollisionDifferenceOp K u⟫_ℂ := by
  obtain ⟨g, hSchwartz, hu, hD⟩ := exists_seq_schwartz_tendsto K u
  have hOne := (L.continuous.tendsto _).comp hu
  have hTwo := (((innerSL ℂ (coreCollision hK hs hγ hkin
    (gaussianMomentTest φ))).continuous.tendsto _).comp hD).neg
  refine tendsto_nhds_unique hOne (hTwo.congr fun j => ?_)
  exact (hCore ⟨g j, hSchwartz j⟩).symm

/-- Assume `NonCutoff.HasAngularTailBound K s B`, `K.kin` is measurable, `∀ r ≥ 0, K.kin r = r ^
γ`, `0 ≤ γ`, and `0 < ε`. Then `(fun x : Z => f x.1.2 * g x.1.1)` is integrable with respect to
`K.angularTruncation ε` with respect to `.collisionMeasure`. -/
private theorem integrable_angularTruncation_schwartz_pair {K : CollisionKernel 3}
    {s γ ε : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (hε : 0 < ε) (f g : 𝓢(V, ℝ)) :
    Integrable (fun x : Z => f x.1.2 * g x.1.1) (K.angularTruncation ε).collisionMeasure := by
  have hw (a : 𝓢(V, ℝ)) : Integrable (fun v => bracket v ^ γ * |a v|) := by
    refine ((weightedSchwartzCLM γ a).integrable.norm).congr (ae_of_all _ fun v => ?_)
    change ‖weightedSchwartzCLM γ a v‖ = bracket v ^ γ * |a v|
    rw [weightedSchwartzCLM_apply, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
      Real.norm_eq_abs]
  let G (v : V) := Real.sqrt |g v|
  have hG : Measurable G := Real.continuous_sqrt.measurable.comp
    (continuous_abs.measurable.comp g.continuous.measurable)
  have hGs (v : V) : G v ^ 2 = |g v| := Real.sq_sqrt (abs_nonneg _)
  have hGi : Integrable (fun v => bracket v ^ γ * G v ^ 2) := by simpa only [hGs] using hw g
  have hi := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin
    hγ hε f.continuous.measurable hG (hw f) hGi
  refine hi.norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((f.continuous.measurable.comp measurable_fst.snd).mul
      (g.continuous.measurable.comp measurable_fst.fst)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, hGs, Real.norm_eq_abs (g x.1.1), Real.norm_eq_abs |g x.1.1|,
      abs_abs]

/-- The square root of the standard three-dimensional Maxwellian as a Schwartz test. -/
private def sqrtMaxwellianRealTest : 𝓢(V, ℝ) :=
  stdMaxwellianPowerRealSchwartz 3 (1 / 2) one_half_pos

/-- Multiplication of a real Schwartz test by the square root of the standard Maxwellian. -/
private def sqrtMaxwellianTimesTest (g : 𝓢(V, ℝ)) : 𝓢(V, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (sqrtMaxwellianRealTest : V → ℝ) g

/-- `sqrtMaxwellianTimesTest g v` equals `Real.sqrt (stdMaxwellian 3 v) * g v`. -/
private theorem sqrtMaxwellianTimesTest_apply (g : 𝓢(V, ℝ)) (v : V) :
    sqrtMaxwellianTimesTest g v = Real.sqrt (stdMaxwellian 3 v) * g v := by
  rw [sqrtMaxwellianTimesTest,
    SchwartzMap.smulLeftCLM_apply_apply sqrtMaxwellianRealTest.hasTemperateGrowth, smul_eq_mul]
  exact congrArg (· * g v) (congrFun (coe_sqrtMaxwellianSchwartz (d := 3)) v)

/-- Assume `NonCutoff.HasAngularTailBound K s B`, `s < 1`, `0 ≤ γ + 2 * s`, and `∀ r > 0, K.kin r
= r ^ γ`. Then `linearizedDifference g` belongs to $L^2$ with respect to `K.collisionMeasure`. -/
private theorem memLp_linearizedDifference_schwartz {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hs : s < 1) (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (g : 𝓢(V, ℝ)) : MemLp (linearizedDifference g) 2 K.collisionMeasure := by
  let G := g.postcompCLM Complex.ofRealCLM
  have h := memLp_pairDifference_schwartz hK (by norm_num) hs hγ hkin
    sqrtMaxwellianRealTest G
  have hEq : pairDifference sqrtMaxwellianRealTest G =
      collisionDifference (G : V → ℂ) := by
    unfold collisionDifference
    rw [show (sqrtMaxwellianRealTest : V → ℝ) = _ from coe_sqrtMaxwellianSchwartz]
  rw [hEq] at h
  exact h.re.ae_eq (ae_of_all _ fun x => by
    change (collisionDifference G x).re = _
    rw [re_collisionDifference]
    rfl)

/-- `fun v => bracket v ^ γ * g v ^ 2` is integrable. -/
private theorem integrable_weightedSchwartz_sq (γ : ℝ) (g : 𝓢(V, ℝ)) :
    Integrable (fun v => bracket v ^ γ * g v ^ 2) := by
  let G := SchwartzMap.smulLeftCLM ℝ (g : V → ℝ) g
  refine ((weightedSchwartzCLM γ G).integrable).congr (ae_of_all _ fun v => ?_)
  change weightedSchwartzCLM γ G v = bracket v ^ γ * g v ^ 2
  dsimp only [G]
  rw [weightedSchwartzCLM_apply, SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth,
    smul_eq_mul, pow_two]

/-- `fun v => bracket v ^ γ * |g v|` is integrable. -/
private theorem integrable_weightedSchwartz_abs (γ : ℝ) (g : 𝓢(V, ℝ)) :
    Integrable (fun v => bracket v ^ γ * |g v|) := by
  refine ((weightedSchwartzCLM γ g).integrable.norm).congr (ae_of_all _ fun v => ?_)
  change ‖weightedSchwartzCLM γ g v‖ = bracket v ^ γ * |g v|
  rw [weightedSchwartzCLM_apply, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
    Real.norm_eq_abs]

set_option maxHeartbeats 900000 in
/-- The angular-cutoff linearized identity on real Schwartz velocity profiles. -/
theorem linearizedCollision_schwartz_angularTruncation {K : CollisionKernel 3}
    {s γ ε : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hε : 0 < ε) (g φ : 𝓢(V, ℝ)) :
    let J := K.angularTruncation ε
    let f := sqrtMaxwellianTimesTest g;
    -(1 / 4 : ℝ) * (∫ x, linearizedDifference g x *
      linearizedDifference (sqrtMaxwellianTimesTest φ) x ∂J.collisionMeasure) =
      weakCollision J (stdMaxwellian 3) f φ + weakCollision J f (stdMaxwellian 3) φ := by
  intro J f
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let q := sqrtMaxwellianRealTest
  let ψ := sqrtMaxwellianTimesTest φ
  have hμ (v : V) : μ v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hq (v : V) : q v ^ 2 = μ v := by
    rw [hμ, show q v = Real.sqrt (stdMaxwellian 3 v) from
      congrFun (coe_sqrtMaxwellianSchwartz (d := 3)) v, Real.sq_sqrt (stdMaxwellian_pos v).le]
  have hFi (v : V) : f v = Real.sqrt (stdMaxwellian 3 v) * g v :=
    sqrtMaxwellianTimesTest_apply g v
  have hψ (v : V) : ψ v = Real.sqrt (stdMaxwellian 3 v) * φ v :=
    sqrtMaxwellianTimesTest_apply φ v
  have hPair₁ := integrable_angularTruncation_schwartz_pair hK hk hkin hγ hε μ f
  have hPair₂ := integrable_angularTruncation_schwartz_pair hK hk hkin hγ hε f μ
  have hbnd (v : V) : ‖φ v‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := SchwartzMap.norm_le_seminorm ℝ φ v
  let bound := SchwartzMap.seminorm ℝ 0 0 φ
  let φ₀ (x : Z) := φ x.1.1
  let φ₁ (x : Z) := φ (postVel x.1.1 x.1.2 x.2)
  have hφ₀ : AEStronglyMeasurable φ₀ J.collisionMeasure :=
    (φ.continuous.measurable.comp measurable_fst.fst).aestronglyMeasurable
  have hφ₁ : AEStronglyMeasurable φ₁ J.collisionMeasure :=
    (φ.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂J.collisionMeasure, ‖φ₁ x - φ₀ x‖ ≤ 2 * bound :=
    ae_of_all _ fun _ => (norm_sub_le _ _).trans ((add_le_add (hbnd _) (hbnd _)).trans_eq
      (two_mul _).symm)
  have h₂i := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ hε
    μ.continuous.measurable ψ.continuous.measurable (integrable_weightedSchwartz_abs γ μ)
    (integrable_weightedSchwartz_sq γ ψ)
  have h₃i := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ hε
    (ψ.continuous.measurable.pow_const 2) q.continuous.measurable
    ((integrable_weightedSchwartz_sq γ ψ).congr
      (ae_of_all _ fun v => by
        change bracket v ^ γ * ψ v ^ 2 = bracket v ^ γ * |ψ v ^ 2|
        rw [abs_of_nonneg (sq_nonneg (ψ v))]))
    (integrable_weightedSchwartz_sq γ q)
  have h₂ : MemLp (fun x : Z => Real.sqrt (stdMaxwellian 3 x.1.2) *
      (Real.sqrt (stdMaxwellian 3 x.1.1) * φ x.1.1)) 2 J.collisionMeasure := by
    simp_rw [← hψ, ← (congrFun (coe_sqrtMaxwellianSchwartz (d := 3)))]
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
    exact h₂i.congr (ae_of_all _ fun x => by
      change μ x.1.2 * ψ x.1.1 ^ 2 = ‖q x.1.2 * ψ x.1.1‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow, hq])
  have h₃ : MemLp (fun x : Z => Real.sqrt (stdMaxwellian 3 x.1.1) *
      (Real.sqrt (stdMaxwellian 3 x.1.2) * φ x.1.2)) 2 J.collisionMeasure := by
    simp_rw [← hψ, ← (congrFun (coe_sqrtMaxwellianSchwartz (d := 3)))]
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
    exact h₃i.congr (ae_of_all _ fun x => by
      change ψ x.1.2 ^ 2 * q x.1.1 ^ 2 = ‖q x.1.1 * ψ x.1.2‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_comm])
  have hsum : Integrable (fun x : Z => μ x.1.2 * f x.1.1 + f x.1.2 * μ x.1.1)
      J.collisionMeasure := hPair₁.add hPair₂
  have hA := hsum.bdd_mul hφ₀ (ae_of_all _ fun x => hbnd x.1.1)
  have hB := hsum.bdd_mul hφ₁ (ae_of_all _ fun x => hbnd (postVel x.1.1 x.1.2 x.2))
  have hF₁ := hPair₁.bdd_mul (hφ₁.sub hφ₀) hdiff
  have hF₂ := hPair₂.bdd_mul (hφ₁.sub hφ₀) hdiff
  have h₁ := (memLp_linearizedDifference_schwartz hK hs (by positivity)
    (fun r hr => hkin r hr.le) g).mono_measure (collisionMeasure_angularTruncation_le K ε)
  have hJ := K.isGradCutoff_angularTruncation (hK.hasFiniteMomentumTransfer (by norm_num) hs) hε
  change -(1 / 4 : ℝ) * (∫ x, linearizedDifference g x * linearizedDifference ψ x
    ∂J.collisionMeasure) = _
  rw [show (ψ : V → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) * φ v from funext hψ]
  rw [show (f : V → ℝ) = fun v => Real.sqrt (stdMaxwellian 3 v) * g v from funext hFi]
  refine linearizedCollision_cutoff_eq_gaussianForm (J := J) (g := (g : V → ℝ))
    (φ := (φ : V → ℝ)) hk
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) hJ g.continuous.measurable
    φ.continuous h₁ h₂ h₃ ?_ ?_ ?_ ?_
  · exact hA.congr (ae_of_all _ fun x => by simp only [hμ, hFi, φ₀]; ring)
  · exact hB.congr (ae_of_all _ fun x => by simp only [hμ, hFi, φ₁]; ring)
  · exact hF₁.congr (ae_of_all _ fun x => by simp only [hμ, hFi, Pi.sub_apply, φ₁, φ₀]; ring)
  · exact hF₂.congr (ae_of_all _ fun x => by simp only [hμ, hFi, Pi.sub_apply, φ₁, φ₀]; ring)

set_option maxHeartbeats 900000 in
/-- The hard-potential linearized Gaussian form on real Schwartz tests
agrees with the two physical weak collision terms after cutoff removal. -/
theorem linearizedCollision_schwartz_eq_gaussianForm {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (g φ : 𝓢(V, ℝ)) :
    let f := sqrtMaxwellianTimesTest g;
    -(1 / 4 : ℝ) * (∫ x, linearizedDifference g x *
      linearizedDifference (sqrtMaxwellianTimesTest φ) x ∂K.collisionMeasure) =
      weakCollision K (stdMaxwellian 3) f φ + weakCollision K f (stdMaxwellian 3) φ := by
  intro f
  let ψ := sqrtMaxwellianTimesTest φ
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : (μ : V → ℝ) = stdMaxwellian 3 := by
    funext v
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  let D (p : (V × V) × (V × V)) :=
    (symmetrizedProduct g p.2 - symmetrizedProduct g p.1) *
      (symmetrizedProduct ψ p.2 - symmetrizedProduct ψ p.1)
  have hD (p : V × V) : D (p, p) = 0 := by simp [D]
  have he (x : Z) : D (collisionPair x) =
      linearizedDifference g x * linearizedDifference ψ x := by
    rw [linearizedDifference_eq_symmetrizedProduct, linearizedDifference_eq_symmetrizedProduct]
  have hp (u : 𝓢(V, ℝ)) : MemLp (linearizedDifference u) 2 K.collisionMeasure :=
    memLp_linearizedDifference_schwartz hK hs (by positivity) (fun r hr => hkin r hr.le) u
  have hI := (hp g).integrable_mul (hp ψ)
  have hlim := (tendsto_integral_angularTruncation_of_collisionPair_eq hk hK.measurable_ang
    hkin hγ hD (fun x _ => he x) hI).const_mul (-(1 / 4 : ℝ))
  have hQ (a b : 𝓢(V, ℝ)) :
      Tendsto (fun ε => weakCollision (K.angularTruncation ε) a b φ)
        (𝓝[>] 0) (𝓝 (weakCollision K a b φ)) := by
    refine (tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin a b φ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hgrad := K.isGradCutoff_angularTruncation
      (hK.hasFiniteMomentumTransfer (by norm_num) hs) (show 0 < ε from hε)
    exact (weakCollision_eq_cutoff_weakCollision hgrad φ.continuous a b).symm
  have hlimQ := (hQ μ f).add (hQ f μ)
  change _ = weakCollision K (stdMaxwellian 3) f φ + weakCollision K f (stdMaxwellian 3) φ
  rw [← hμ]
  refine tendsto_nhds_unique hlim (hlimQ.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hμ]
  exact (linearizedCollision_schwartz_angularTruncation hK hk hkin hs₀ hs hγ.le
    (show 0 < ε from hε) g φ).symm

/-- The complex $L^2$ class of a real Schwartz test, bundled as a member of the Schwartz core. -/
private def realSchwartzCore (g : 𝓢(V, ℝ)) : schwartzCore 3 :=
  ⟨(g.postcompCLM Complex.ofRealCLM).toLp 2 volume, ⟨_, rfl⟩⟩

/-- On the real Schwartz core the collision map is represented almost everywhere by half the
collision difference. -/
theorem ae_coreCollision_schwartz {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hs : s < 1) (hγ : 0 ≤ γ + 2 * s) (hkin : ∀ r > 0, K.kin r = r ^ γ)
    (g : 𝓢(V, ℂ)) :
    let u : schwartzCore 3 := ⟨g.toLp 2 volume, ⟨g, rfl⟩⟩
    ⇑(coreCollision hK hs hγ hkin u) =ᵐ[K.collisionMeasure]
      fun x => (1 / 2 : ℂ) * collisionDifference g x := by
  intro u
  have hu := schwartzCore_le_coreCollisionDifferenceOp_domain hK (by norm_num) hs hγ hkin
    u.property
  let v : (coreCollisionDifferenceOp K).domain := ⟨u.val, hu⟩
  let w : (collisionDifferenceOp K).domain :=
    ⟨u.val, (coreCollisionDifferenceOp_le K).1 hu⟩
  have he : coreCollision hK hs hγ hkin u = collisionDifferenceOp K w :=
    (coreCollisionDifferenceOp_le K).2 (show v.val = w.val from rfl)
  rw [he]
  filter_upwards [coeFn_collisionDifferenceOp K w,
    ae_pairDifference_congr K (fun z => Real.sqrt (stdMaxwellian 3 z))
      ((g.memLp 2 volume).coeFn_toLp)] with x hx hy
  exact hx.trans (congrArg ((1 / 2 : ℂ) * ·) hy)

set_option maxHeartbeats 850000 in
/-- The polarized closed Gaussian form on real Schwartz profiles agrees
with the linearized physical weak collision operator. -/
theorem gaussian_form_eq_linearizedCollision_schwartz_real {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (g φ : 𝓢(V, ℝ)) :
    let hp : 0 ≤ γ + 2 * s := add_nonneg hγ.le (mul_nonneg (by norm_num) hs₀)
    let hpw := fun r (hr : 0 < r) => hkin r hr.le
    let f (v : V) := Real.sqrt (stdMaxwellian 3 v) * g v
    (-⟪coreCollision hK hs hp hpw (gaussianMomentTest (φ.postcompCLM Complex.ofRealCLM)),
      coreCollision hK hs hp hpw (realSchwartzCore g)⟫_ℂ) =
      ((weakCollision K (stdMaxwellian 3) f φ +
        weakCollision K f (stdMaxwellian 3) φ : ℝ) : ℂ) := by
  intro hp hpw f
  let ψ := sqrtMaxwellianTimesTest φ
  have hφ : gaussianMomentTest (φ.postcompCLM Complex.ofRealCLM) = realSchwartzCore ψ := by
    apply Subtype.ext
    change (gaussianTestFun (φ.postcompCLM Complex.ofRealCLM)).toLp 2 volume =
      (ψ.postcompCLM Complex.ofRealCLM).toLp 2 volume
    congr 1
    ext v
    rw [gaussianTestFun_apply]
    change (Real.sqrt (stdMaxwellian 3 v) : ℂ) * (starRingEnd ℂ) (φ v : ℂ) = (ψ v : ℂ)
    rw [Complex.conj_ofReal, sqrtMaxwellianTimesTest_apply, Complex.ofReal_mul]
  rw [hφ, L2.inner_def]
  let D (x : Z) := linearizedDifference g x * linearizedDifference ψ x
  have hD : Integrable D K.collisionMeasure :=
    (memLp_linearizedDifference_schwartz hK hs hp hpw g).integrable_mul
      (memLp_linearizedDifference_schwartz hK hs hp hpw ψ)
  have hCore (h : 𝓢(V, ℝ)) :
      ⇑(coreCollision hK hs hp hpw (realSchwartzCore h)) =ᵐ[K.collisionMeasure]
        fun x => (1 / 2 : ℂ) * (linearizedDifference h x : ℂ) := by
    refine (ae_coreCollision_schwartz hK hs hp hpw (h.postcompCLM Complex.ofRealCLM)).mono
      fun x hx => ?_
    change coreCollision hK hs hp hpw (realSchwartzCore h) x =
      (1 / 2 : ℂ) * collisionDifference (h.postcompCLM Complex.ofRealCLM) x at hx
    exact hx.trans (congrArg ((1 / 2 : ℂ) * ·) (by
      unfold collisionDifference pairDifference linearizedDifference perturbationTest collisionPair
      push_cast
      rfl))
  have hEq : (∫ x, ⟪coreCollision hK hs hp hpw (realSchwartzCore ψ) x,
      coreCollision hK hs hp hpw (realSchwartzCore g) x⟫_ℂ ∂K.collisionMeasure) =
      (1 / 4 : ℂ) * ((∫ x, D x ∂K.collisionMeasure : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hD, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hCore ψ, hCore g] with x hx hy
    rw [hx, hy, RCLike.inner_apply]
    change (1 / 2 : ℂ) * (linearizedDifference g x : ℂ) *
      (starRingEnd ℂ) ((1 / 2 : ℂ) * (linearizedDifference ψ x : ℂ)) =
      (1 / 4 : ℂ) * (D x : ℂ)
    rw [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
    unfold D
    push_cast
    ring
  rw [hEq]
  have hr := linearizedCollision_schwartz_eq_gaussianForm hK hk hkin hs₀ hs hγ g φ
  have hf : (sqrtMaxwellianTimesTest g : V → ℝ) = f := funext (sqrtMaxwellianTimesTest_apply g)
  change -(1 / 4 : ℝ) * (∫ x, D x ∂K.collisionMeasure) =
    weakCollision K (stdMaxwellian 3) (sqrtMaxwellianTimesTest g) φ +
      weakCollision K (sqrtMaxwellianTimesTest g) (stdMaxwellian 3) φ at hr
  rw [hf] at hr
  have hr' := congrArg Complex.ofReal hr
  push_cast at hr'
  simpa only [neg_mul, Complex.ofReal_add] using hr'

/-- `gaussianMomentTest` preserves addition. -/
private theorem gaussianMomentTest_add (φ χ : 𝓢(V, ℂ)) :
    gaussianMomentTest (φ + χ) = gaussianMomentTest φ + gaussianMomentTest χ := by
  have he : gaussianTestFun (φ + χ) = gaussianTestFun φ + gaussianTestFun χ := by
    ext v
    simp only [gaussianTestFun_apply, add_apply, map_add, mul_add]
  apply Subtype.ext
  change (gaussianTestFun (φ + χ)).toLp 2 volume =
    (gaussianTestFun φ).toLp 2 volume + (gaussianTestFun χ).toLp 2 volume
  rw [he]
  exact map_add (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

/-- `gaussianMomentTest` preserves scalar multiplication. -/
private theorem gaussianMomentTest_smul (c : ℂ) (φ : 𝓢(V, ℂ)) :
    gaussianMomentTest (c • φ) = (starRingEnd ℂ) c • gaussianMomentTest φ := by
  have he : gaussianTestFun (c • φ) = (starRingEnd ℂ) c • gaussianTestFun φ := by
    ext v
    simp only [gaussianTestFun_apply, smul_apply, smul_eq_mul, map_mul]
    ring
  apply Subtype.ext
  change (gaussianTestFun (c • φ)).toLp 2 volume =
    (starRingEnd ℂ) c • (gaussianTestFun φ).toLp 2 volume
  rw [he]
  exact map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

set_option maxHeartbeats 850000 in
/-- On a real Schwartz velocity profile, the Gaussian collision form
represents the linearized operator tested against a complex velocity test. -/
theorem gaussian_form_eq_linearizedCollision_schwartz_test {K : CollisionKernel 3}
    {s γ : ℝ} {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (g : 𝓢(V, ℝ)) (φ : 𝓢(V, ℂ)) :
    let hp : 0 ≤ γ + 2 * s := add_nonneg hγ.le (mul_nonneg (by norm_num) hs₀)
    let hpw := fun r (hr : 0 < r) => hkin r hr.le
    let f (v : V) := Real.sqrt (stdMaxwellian 3 v) * g v
    (-⟪coreCollision hK hs hp hpw (gaussianMomentTest φ),
      coreCollision hK hs hp hpw (realSchwartzCore g)⟫_ℂ) =
      weakCollision K (stdMaxwellian 3) f φ + weakCollision K f (stdMaxwellian 3) φ := by
  intro hp hpw f
  let a := φ.postcompCLM Complex.reCLM
  let b := φ.postcompCLM Complex.imCLM
  let R := SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
  have he : φ = R a + Complex.I • R b := by
    ext v
    simp only [R, a, b, add_apply, smul_apply, smul_eq_mul, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    refine (memLp_moment_schwartz μ).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hf : MemLp (fun v : V => bracket v ^ (3 : ℕ) * f v) 1 volume :=
    (memLp_moment_schwartz (sqrtMaxwellianTimesTest g)).ae_eq
      (ae_of_all _ fun v => congrArg (bracket v ^ (3 : ℕ) * ·) (sqrtMaxwellianTimesTest_apply g v))
  let L := weakCollisionSchwartzTestₗ hK hk hs hγ.le hγ₁ hkin hμ hf +
    weakCollisionSchwartzTestₗ hK hk hs hγ.le hγ₁ hkin hf hμ
  have hR (v : 𝓢(V, ℝ)) :
      -⟪coreCollision hK hs hp hpw (gaussianMomentTest (R v)),
        coreCollision hK hs hp hpw (realSchwartzCore g)⟫_ℂ = L (R v) := by
    have h := gaussian_form_eq_linearizedCollision_schwartz_real hK hk hkin hs₀ hs hγ g v
    change _ = weakCollision K (stdMaxwellian 3) f (fun z => (v z : ℂ)) +
      weakCollision K f (stdMaxwellian 3) (fun z => (v z : ℂ))
    rw [weakCollision_ofReal_schwartz_test _ _ _ _ v.differentiable,
      weakCollision_ofReal_schwartz_test _ _ _ _ v.differentiable, ← Complex.ofReal_add]
    exact h
  change _ = L φ
  have hstar : (starRingEnd ℂ) ((starRingEnd ℂ) Complex.I) = Complex.I := star_star _
  rw [he, gaussianMomentTest_add, gaussianMomentTest_smul, map_add, map_smul, inner_add_left,
    inner_smul_left, hstar, map_add, map_smul, neg_add, ← mul_neg,
    hR a, hR b, smul_eq_mul]

set_option maxHeartbeats 850000 in
/-- The physical test of the linearized collision operator is continuous
in the real physical density associated with a Gaussian velocity profile. -/
theorem exists_real_gaussianCollisionTest {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (φ : 𝓢(V, ℂ)) :
    ∃ L : GaussianL2 →L[ℝ] ℂ, ∀ u : GaussianL2,
      let f (v : V) := Real.sqrt (stdMaxwellian 3 v) * (u v).re
      L u = weakCollision K (stdMaxwellian 3) f φ + weakCollision K f (stdMaxwellian 3) φ := by
  let w : ℝ := 5
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w (by norm_num [w])
  obtain ⟨Q, hQ⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin φ
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    refine (memLp_moment_schwartz μ).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  let m := hμ.toLp _
  let A := J.comp ((gaussianEmbedding 3 w).restrictScalars ℝ)
  refine ⟨(Q m + Q.flip m).comp A, fun u => ?_⟩
  let f (v : V) := Real.sqrt (stdMaxwellian 3 v) * (u v).re
  have he : (A u : V → ℝ) =ᵐ[volume] fun v => bracket v ^ (3 : ℕ) * f v := by
    have h := hJ (gaussianEmbedding 3 w u)
    filter_upwards [h, ae_velocityRepresentative_gaussianEmbedding w u] with v hv hEv
    change J (gaussianEmbedding 3 w u) v = _
    rw [hv, hEv, Complex.re_ofReal_mul]
  have hf := (Lp.memLp (A u)).ae_eq he
  have hAu : hf.toLp _ = A u := Lp.ext ((hf.coeFn_toLp).trans he.symm)
  change Q m (A u) + Q (A u) m = _
  rw [← hAu, hQ hμ hf, hQ hf hμ]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex linear extension of the two physical collision tests
agrees with the Gaussian form on its full velocity graph domain. -/
theorem exists_gaussianCollisionTest_of_formDomain {K : CollisionKernel 3} {s γ : ℝ}
    {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (φ : 𝓢(V, ℂ)) :
    let hp : 0 ≤ γ + 2 * s := add_nonneg hγ.le (mul_nonneg (by norm_num) hs₀)
    let hpw := fun r (hr : 0 < r) => hkin r hr.le
    ∃ L : GaussianL2 →L[ℂ] ℂ,
      (∀ u : GaussianL2,
        let F (a : ℂ → ℝ) (v : V) := Real.sqrt (stdMaxwellian 3 v) * a (u v)
        L u = (weakCollision K (stdMaxwellian 3) (F Complex.re) φ +
          weakCollision K (F Complex.re) (stdMaxwellian 3) φ) +
          Complex.I * (weakCollision K (stdMaxwellian 3) (F Complex.im) φ +
            weakCollision K (F Complex.im) (stdMaxwellian 3) φ)) ∧
      ∀ u : (coreCollisionDifferenceOp K).domain,
        L u = -⟪coreCollision hK hs hp hpw (gaussianMomentTest φ),
          coreCollisionDifferenceOp K u⟫_ℂ := by
  intro hp hpw
  obtain ⟨Q, hQ⟩ := exists_real_gaussianCollisionTest hK hk hkin hs hγ.le hγ₁ φ
  let I₀ : GaussianL2 →L[ℝ] GaussianL2 :=
    ((-Complex.I) • ContinuousLinearMap.id ℂ GaussianL2).restrictScalars ℝ
  let I₁ : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  let C := Q + I₁.comp (Q.comp I₀)
  let A := coreCollision hK hs hp hpw (gaussianMomentTest φ)
  have hC (u : GaussianL2) : C u = Q u + Complex.I * Q ((-Complex.I) • u) := rfl
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    let m := stdMaxwellianPowerRealSchwartz 3 1 one_pos
    refine (memLp_moment_schwartz m).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hPair {f g : V → ℝ}
      (hf : MemLp (fun v => bracket v ^ (3 : ℕ) * f v) 1 volume) (he : f =ᵐ[volume] g) :
      weakCollision K (stdMaxwellian 3) f φ + weakCollision K f (stdMaxwellian 3) φ =
        weakCollision K (stdMaxwellian 3) g φ + weakCollision K g (stdMaxwellian 3) φ := by
    rw [weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
      (Filter.EventuallyEq.rfl) he hμ hf φ,
      weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
        he (Filter.EventuallyEq.rfl) hf hμ φ]
  have hSch (g : 𝓢(V, ℂ)) :
      let a := g.postcompCLM Complex.reCLM
      let b := g.postcompCLM Complex.imCLM
      let u : schwartzCore 3 := ⟨g.toLp 2 volume, ⟨g, rfl⟩⟩
      C u = -⟪A, coreCollision hK hs hp hpw u⟫_ℂ := by
    intro a b u
    let R := SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
    have he : g = R a + Complex.I • R b := by
      ext v
      simp only [R, a, b, add_apply, smul_apply, smul_eq_mul, SchwartzMap.postcompCLM_apply,
        Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have h_u : u = realSchwartzCore a + Complex.I • realSchwartzCore b := by
      apply Subtype.ext
      change SchwartzMap.toLpCLM ℂ ℂ 2 volume g =
        SchwartzMap.toLpCLM ℂ ℂ 2 volume (R a) +
          Complex.I • SchwartzMap.toLpCLM ℂ ℂ 2 volume (R b)
      rw [he, map_add, map_smul]
    have h₁ : (sqrtMaxwellianTimesTest a : V → ℝ) =ᵐ[volume]
        fun v => Real.sqrt (stdMaxwellian 3 v) * ((u : GaussianL2) v).re := by
      filter_upwards [(g.memLp 2 volume).coeFn_toLp] with v hv
      change (g.toLp 2 volume) v = g v at hv
      change sqrtMaxwellianTimesTest a v =
        Real.sqrt (stdMaxwellian 3 v) * ((g.toLp 2 volume) v).re
      rw [sqrtMaxwellianTimesTest_apply, hv]
      rfl
    have h₂ : (sqrtMaxwellianTimesTest b : V → ℝ) =ᵐ[volume]
        fun v => Real.sqrt (stdMaxwellian 3 v) *
          (((-Complex.I) • (u : GaussianL2)) v).re := by
      filter_upwards [(g.memLp 2 volume).coeFn_toLp,
        Lp.coeFn_smul (-Complex.I) (u : GaussianL2)] with v hv hI
      change (g.toLp 2 volume) v = g v at hv
      rw [sqrtMaxwellianTimesTest_apply, hI, Pi.smul_apply, smul_eq_mul]
      change _ = Real.sqrt (stdMaxwellian 3 v) * ((-Complex.I) * (g.toLp 2 volume) v).re
      rw [hv, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
      rfl
    have ha := gaussian_form_eq_linearizedCollision_schwartz_test hK hk hkin hs₀ hs hγ hγ₁ a φ
    have hb := gaussian_form_eq_linearizedCollision_schwartz_test hK hk hkin hs₀ hs hγ hγ₁ b φ
    have hq₁ : Q u = -⟪A, coreCollision hK hs hp hpw (realSchwartzCore a)⟫_ℂ := by
      rw [hQ]
      exact (hPair (memLp_moment_schwartz (sqrtMaxwellianTimesTest a)) h₁).symm.trans
        (by rw [show (sqrtMaxwellianTimesTest a : V → ℝ) = _ from
          funext (sqrtMaxwellianTimesTest_apply a)]; exact ha.symm)
    have hq₂ : Q ((-Complex.I) • (u : GaussianL2)) =
        -⟪A, coreCollision hK hs hp hpw (realSchwartzCore b)⟫_ℂ := by
      rw [hQ]
      exact (hPair (memLp_moment_schwartz (sqrtMaxwellianTimesTest b)) h₂).symm.trans
        (by rw [show (sqrtMaxwellianTimesTest b : V → ℝ) = _ from
          funext (sqrtMaxwellianTimesTest_apply b)]; exact hb.symm)
    rw [hC, hq₁, hq₂, h_u, map_add, map_smul, inner_add_right, inner_smul_right,
      mul_neg, ← neg_add]
  have hCore (u : schwartzCore 3) : C u = -⟪A, coreCollision hK hs hp hpw u⟫_ℂ := by
    obtain ⟨g, hg⟩ := u.property
    have h : u = (⟨g.toLp 2 volume, ⟨g, rfl⟩⟩ : schwartzCore 3) := Subtype.ext hg.symm
    exact h ▸ hSch g
  have hLinear (c : ℂ) (u : GaussianL2) : C (c • u) = c • C u := by
    have hClosed : IsClosed {u : GaussianL2 | C (c • u) = c • C u} :=
      isClosed_eq (C.continuous.comp (continuous_const_smul c)) (C.continuous.const_smul c)
    have hSub : (schwartzCore 3 : Set GaussianL2) ⊆
        {u : GaussianL2 | C (c • u) = c • C u} := by
      intro u hu
      let v : schwartzCore 3 := ⟨u, hu⟩
      change C ((c • v : schwartzCore 3) : GaussianL2) = c • C (v : GaussianL2)
      rw [hCore, hCore, map_smul, inner_smul_right, smul_neg]
      rfl
    exact closure_minimal hSub hClosed (dense_schwartzCore u)
  let L : GaussianL2 →L[ℂ] ℂ :=
    { toFun := C
      map_add' := C.map_add
      map_smul' := hLinear
      cont := C.continuous }
  refine ⟨L, fun u => ?_, fun u => ?_⟩
  · change C u = _
    rw [hC, hQ, hQ]
    have he : (fun v => Real.sqrt (stdMaxwellian 3 v) *
        (((-Complex.I) • u) v).re) =ᵐ[volume]
        fun v => Real.sqrt (stdMaxwellian 3 v) * (u v).im := by
      filter_upwards [Lp.coeFn_smul (-Complex.I) u] with v hv
      rw [hv, Pi.smul_apply, smul_eq_mul, neg_mul, Complex.neg_re,
        Complex.I_mul_re, neg_neg]
    have hgi : MemLp (fun v => bracket v ^ (3 : ℕ) *
        (Real.sqrt (stdMaxwellian 3 v) * (u v).im)) 1 volume := by
      obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment 5 (by norm_num)
      let w := gaussianEmbedding 3 5 ((-Complex.I) • u)
      refine (Lp.memLp (J w)).ae_eq ?_
      filter_upwards [hJ w, ae_velocityRepresentative_gaussianEmbedding 5 ((-Complex.I) • u), he]
        with v hv hw hv'
      change J w v = _
      rw [hv, hw, Complex.re_ofReal_mul, hv']
    rw [← hPair hgi he.symm]
  · exact gaussianCollision_test_of_schwartz hK hs hp hpw φ C hCore u

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a real Gaussian phase profile, the form test of a Fourier mode equals the
physical Fourier coefficient of the two tested linearized collision terms. -/
theorem gaussian_modeCollision_eq_physical {K : CollisionKernel 3} {s γ : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (φ : 𝓢(V, ℂ))
    (u : GaussianPhaseSpace 3) (n : Fin 3 → ℤ)
    (hReal : ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume, (u x v).im = 0)
    (hu : torusModeCoeff GaussianL2 n u ∈ (coreCollisionDifferenceOp K).domain) :
    let hp : 0 ≤ γ + 2 * s := add_nonneg hγ.le (mul_nonneg (by norm_num) hs₀)
    let hpw := fun r (hr : 0 < r) => hkin r hr.le
    let f (x : Position) (v : V) := Real.sqrt (stdMaxwellian 3 v) * (u x v).re
    (-⟪coreCollision hK hs hp hpw (gaussianMomentTest φ),
      coreCollisionDifferenceOp K ⟨torusModeCoeff GaussianL2 n u, hu⟩⟫_ℂ) =
      ∫ x : Position, UnitAddTorus.mFourier (-n) x *
        (weakCollision K (stdMaxwellian 3) (f x) φ +
          weakCollision K (f x) (stdMaxwellian 3) φ) := by
  intro hp hpw f
  obtain ⟨L, hL, hGraph⟩ := exists_gaussianCollisionTest_of_formDomain hK hk hkin hs₀ hs hγ hγ₁ φ
  rw [← hGraph ⟨torusModeCoeff GaussianL2 n u, hu⟩]
  change L (torusModeCoeff GaussianL2 n u) = _
  rw [← torusModeCoeff_compLpL L, torusModeCoeff_apply, UnitAddTorus.mFourierCoeff]
  change (∫ x : Position, UnitAddTorus.mFourier (-n) x * (L.compLpL 2 volume u) x) = _
  refine integral_congr_ae (μ := (volume : Measure Position)) ?_
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    let m := stdMaxwellianPowerRealSchwartz 3 1 one_pos
    refine (memLp_moment_schwartz m).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hzero : MemLp (fun v : V => bracket v ^ (3 : ℕ) * (0 : ℝ)) 1 volume := by
    simp only [mul_zero]
    exact MemLp.zero
  filter_upwards [L.coeFn_compLpL u, hReal] with x hx hr
  rw [hx, hL]
  let g (v : V) := Real.sqrt (stdMaxwellian 3 v) * (u x v).im
  have hz : (0 : V → ℝ) =ᵐ[volume] g :=
    hr.mono fun v hv => by
      change 0 = Real.sqrt (stdMaxwellian 3 v) * (u x v).im
      rw [hv, mul_zero]
  have hq₁ := weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    Filter.EventuallyEq.rfl hz hμ hzero φ
  have hq₂ := weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    hz Filter.EventuallyEq.rfl hzero hμ φ
  have he₁ : weakCollision K (stdMaxwellian 3) g φ = 0 := by
    rw [← hq₁]
    simp [weakCollision]
  have he₂ : weakCollision K g (stdMaxwellian 3) φ = 0 := by
    rw [← hq₂]
    simp [weakCollision]
  change UnitAddTorus.mFourier (-n) x * (_ + Complex.I *
    (weakCollision K (stdMaxwellian 3) g φ + weakCollision K g (stdMaxwellian 3) φ)) = _
  rw [he₁, he₂, add_zero, mul_zero, add_zero]

end KineticTheory.Boltzmann.AMSY
