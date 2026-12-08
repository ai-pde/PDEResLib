import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.LaplacianTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.TimeTestEnergy
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.WeakEquationConjugation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealPhaseSobolev

/-! # Residuals for finite sums of separated weak tests -/

section

/-! ## The viscous adjoint residual on separated tests in §7 -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℂ)

private theorem memLp_top_schwartz_time (η : 𝓢(ℝ, ℝ)) (ν : Measure ℝ) : MemLp η ⊤ ν :=
  memLp_top_of_bound η.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 η)
    (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))

private theorem memLp_adjoint_time_factors {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure ℝ} [IsFiniteMeasure ν] (η : 𝓢(ℝ, ℝ))
    (M B : E) {D : ℝ → E} (hD : MemLp D 2 ν) :
    MemLp (fun t => -(deriv (η : ℝ → ℝ) t) • M - η t • (B + D t)) 2 ν := by
  have hη := memLp_top_schwartz_time η ν
  have hη' : MemLp (deriv (η : ℝ → ℝ)) ⊤ ν :=
    (memLp_top_schwartz_time (SchwartzMap.derivCLM ℝ ℝ η) ν).ae_eq
      (ae_of_all _ (SchwartzMap.derivCLM_apply ℝ η))
  have hM : MemLp (fun _ : ℝ => M) 2 ν := memLp_const M
  have hB : MemLp (fun _ : ℝ => B) 2 ν := memLp_const B
  exact (hM.smul hη'.neg).sub ((hB.add hD).smul hη)

private theorem memLp_map {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ν : Measure ℝ}
    (D : E →L[ℝ] G) {f : ℝ → E} (hf : MemLp f 2 ν) : MemLp (fun t => D (f t)) 2 ν :=
  (D.comp_memLp (hf.toLp _)).ae_eq (hf.coeFn_toLp.fun_comp D)

/-- The tested frozen equation, before taking real parts, gives an
L²-in-time dual residual on the weighted order-zero phase space. -/
theorem exists_memLp_frozen_complex_residual {K : CollisionKernel 3}
    {s γ w T : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (n : Fin 3 → ℤ) (φ : S) (η : 𝓢(ℝ, ℝ))
    {g : ℝ → PhaseL2 0 w} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ P : ℝ → PhaseL2 0 w →L[ℝ] ℂ,
      MemLp P 2 (volume.restrict (Ioo 0 T)) ∧ ∀ t u,
        let G (x : Position) (v : V) := stdMaxwellian 3 v + (velocityRepresentative (g t x) v).re
        P t u = -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * phaseMomentCLM _ n φ u -
          (η t : ℂ) * (phaseMomentCLM _ n (transportTest n φ) u +
            collisionMoment K n φ G (fun x v => (velocityRepresentative (u x) v).re)) := by
  obtain ⟨R, hR⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)
  let M := (phaseMomentCLM w n φ).restrictScalars ℝ
  let B := (phaseMomentCLM w n (transportTest n φ)).restrictScalars ℝ
  let F (t : ℝ) := g t + maxwellianPhase w
  have hF : MemLp F 2 μ := hg.add (memLp_const _)
  refine ⟨_, memLp_adjoint_time_factors (ν := μ) η M B (memLp_map R hF), ?_⟩
  intro t u G
  have he := (hR (g t) u).2
  change R (F t) u = _ at he
  simp only [sub_apply, smul_apply, add_apply, Complex.real_smul, Complex.ofReal_neg, M, B, he]
  rfl

/-- A square-integrable dual residual defines a bounded linear functional
on the time-space of the weak solution. -/
theorem exists_L2_time_residual_functional {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ν : Measure ℝ} {P : ℝ → E →L[ℝ] F} (hP : MemLp P 2 ν) :
    ∃ L : Lp E 2 ν →L[ℝ] F, ∀ u, L u = ∫ t, P t (u t) ∂ν := by
  let A : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  let L := (A.lpPairing ν 2 2).flip (hP.toLp P)
  refine ⟨L, fun u => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hP.coeFn_toLp.mono fun t ht => by simp [A, ht])

end KineticTheory.Boltzmann.AMSY
end

end

open MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace ComplexConjugate PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "V" => Vel 3
local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(V, ℂ)

/-- The Fourier mode `n` of the derivative-free component of `f`, as a functional on velocity
tests. -/
def separatedMomentOnTest {m₀ : ℝ≥0} {k : ℝ}
    (f : PhaseSobolev 0 m₀ k) (n : Λ) : S →L[ℂ] ℂ :=
  (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.derivative none)).toDistribution

/-- The transposed transport test as a complex continuous linear map. -/
def transportTestOnSchwartz (n : Λ) : S →L[ℂ] S :=
  ∑ i : Fin 3, (-2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) •
    SchwartzMap.smulLeftCLM ℂ (fun v : V => ((v i - (0 : V) i : ℝ) : ℂ))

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

private def frozenCollisionOnTest {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : PhaseSobolev 0 m₀ k) (n : Λ) :
    S →ₗ[ℂ] ℂ :=
  collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n
    (g.derivative none + maxwellianPhase _) (f.derivative none)

private theorem frozenCollisionOnTest_apply {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : PhaseSobolev 0 m₀ k) (n : Λ) (φ : S) :
    frozenCollisionOnTest hK hk hs hγ hγ₁ hkin hw g f n φ =
      collisionMoment K n φ g.density f.perturbation :=
  adjointCollisionMoment_eq_of_density hK hk hkin hs hγ hγ₁ hw g f n φ

/-- The spatial part of the frozen residual for one velocity test. -/
def frozenSpatialResidual (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ} (κ lam : ℝ)
    (g f : PhaseSobolev 0 m₀ k) (n : Λ) (φ : S) : ℂ :=
  f.moment n (transportTest n φ) + collisionMoment K n φ g.density f.perturbation -
    2 * (κ : ℂ) * f.moment n (viscosityTest m₀ lam φ)

/-- `frozenSpatialResidual` as a complex-linear map in the velocity test. -/
def frozenSpatialResidualₗ {K : CollisionKernel 3}
    {s γ k κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : PhaseSobolev 0 m₀ k) (n : Λ) : S →ₗ[ℂ] ℂ :=
  let M := (separatedMomentOnTest f n).toLinearMap
  M.comp (transportTestOnSchwartz n).toLinearMap +
    frozenCollisionOnTest hK hk hs hγ hγ₁ hkin hw g f n -
      (2 * (κ : ℂ)) • M.comp (viscosityTestCLM m₀ lam).toLinearMap

theorem frozenSpatialResidualₗ_apply {K : CollisionKernel 3}
    {s γ k κ lam : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g f : PhaseSobolev 0 m₀ k) (n : Λ) (φ : S) :
    frozenSpatialResidualₗ (κ := κ) (lam := lam) hK hk hs hγ hγ₁ hkin hw g f n φ =
      frozenSpatialResidual K κ lam g f n φ := by
  simp only [frozenSpatialResidualₗ, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    transportTestOnSchwartz_apply, frozenCollisionOnTest_apply, viscosityTestCLM_apply,
    separatedMomentOnTest, PhaseSobolev.moment, frozenSpatialResidual]
  rfl

/-- The real residual used to transpose the separated weak equation. -/
def separatedAdjointResidual (K : CollisionKernel 3) {m₀ : ℝ≥0} {k : ℝ} (κ lam : ℝ)
    (g f : PhaseSobolev 0 m₀ k) (n : Λ) (φ : S) (a b : ℝ) : ℝ :=
  -(b * (f.moment n φ).re + a * (frozenSpatialResidual K κ lam g f n φ).re)

theorem PhaseSobolev.memLp_top_derivative {ν : Measure ℝ} {k : ℝ} {m₀ : ℝ≥0}
    {g : ℝ → PhaseSobolev 0 m₀ k} (hg : MemLp g 2 ν) :
    MemLp (fun t : ℝ => (g t).derivative none) 2 ν := by
  let J := PhaseSobolev.derivative (s := 0) (m₀ := m₀) (k := k) none
  have hm : AEStronglyMeasurable (fun t : ℝ => (g t).derivative none) ν :=
    J.continuous.comp_aestronglyMeasurable hg.1
  exact hg.of_le hm (ae_of_all _ fun t => (g t).norm_derivative_le none)


end KineticTheory.Boltzmann.AMSY
