import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».FunctionClasses
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.WeakSolutions.PhaseEquation

/-! # The shared phase equation for the physical and perturbative formulations -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open WeakSolutions

local notation "Phase" => PhaseSpace 3 3

/-- Restrict the physical formulation to the shared smooth tests. -/
def sharedPhysicalTest {T : ℝ} (φ : PhaseTest 3 T) : PhysicalTest T where
  toFun := φ.toFun
  smooth := φ.smooth.of_le (by simp)
  compact := φ.compact
  vanishesBeforeEnd := φ.vanishesBeforeEnd

/-- The shared source of the non-perturbative equation is the integrated cutoff limit. -/
def cutoffCollisionSource (K : CollisionKernel 3) {T : ℝ} (F : ℝ → Phase → ℝ)
    (φ : PhaseTest 3 T) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ t in Ioo 0 T,
    cutoffPhaseCollision K ε (F t) (fun z => φ.toFun (t, z))

/-- The ARMA weak equation supplies the shared physical equation for every smooth phase test. -/
theorem IsWeakSolutionF.hasPhaseWeakEquation {K : CollisionKernel 3} {T : ℝ}
    {F₀ : Phase → ℝ} {F : ℝ → Phase → ℝ} (hF : IsWeakSolutionF K T F₀ F) :
    HasPhaseWeakEquation 3 T F₀ F (cutoffCollisionSource K F) := by
  refine ⟨hF.1, hF.2.1, fun φ => ?_⟩
  obtain ⟨hS, _, _, hQ⟩ := hF.2.2 (sharedPhysicalTest φ)
  refine ⟨hS, ?_⟩
  let S (t : ℝ) := ∫ z, F t z * φ.freeDerivative t z
  let I := ∫ z : Phase, F₀ z * φ.toFun (0, z)
  have he : cutoffCollisionSource K F φ = -(∫ t in Ioo 0 T, S t) - I := hQ.limUnder_eq
  change -(∫ t in Ioo 0 T, S t) = I + cutoffCollisionSource K F φ
  rw [he]
  ring

/-- The source of the Gaussian equation includes the velocity-dependent damping.
The transport test is the same as in the physical equation. -/
def gaussianCollisionSource (K : CollisionKernel 3) {T : ℝ} (ρ κ : ℝ)
    (g : ℝ → Phase → ℝ) (φ : PhaseTest 3 T) : ℝ :=
  (limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ t in Ioo 0 T,
    modifiedCutoffPhaseCollision K ε ρ κ t (g t) (g t) (fun z => φ.toFun (t, z))) -
      ∫ t in Ioo 0 T, ∫ z, g t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))

/-- Separate damping from transport to use the shared testing and moment identities.
Local integrability against the damping test suffices for this separation. -/
theorem IsWeakGaussianSolution.hasPhaseWeakEquation {K : CollisionKernel 3} {T ρ κ : ℝ}
    {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ}
    (hg : IsWeakGaussianSolution K T ρ κ g₀ g)
    (hD : ∀ φ : PhaseTest 3 T, IntegrableOn
      (fun t => ∫ z, g t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))) (Ioo 0 T))
    (hSlices : ∀ (φ : PhaseTest 3 T), ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z => g t z * φ.freeDerivative t z) ∧
      Integrable (fun z => g t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z)))) :
    HasPhaseWeakEquation 3 T g₀ g (gaussianCollisionSource K ρ κ g) := by
  refine ⟨hg.1, hg.2.1, fun φ => ?_⟩
  obtain ⟨hS, _, _, hQ⟩ := hg.2.2 (sharedPhysicalTest φ)
  let S (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
  let D (t : ℝ) := ∫ z, g t z * (κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))
  let A (t : ℝ) := ∫ z, g t z *
    (φ.freeDerivative t z - κ * (1 + ‖z.2‖ ^ 2) * φ.toFun (t, z))
  let I := ∫ z, g₀ z * φ.toFun (0, z)
  have hA : IntegrableOn A (Ioo 0 T) := hS
  have he : A =ᵐ[volume.restrict (Ioo 0 T)] fun t => S t - D t := by
    filter_upwards [hSlices φ] with t ht
    simp only [A, S, D, mul_sub]
    exact integral_sub ht.1 ht.2
  have hSD : IntegrableOn (fun t => S t - D t) (Ioo 0 T) := hA.congr he
  have hfree : IntegrableOn S (Ioo 0 T) := by
    have hsum := hSD.add (hD φ)
    change IntegrableOn (fun t => S t - D t + D t) (Ioo 0 T) at hsum
    simpa only [sub_add_cancel] using hsum
  refine ⟨hfree, ?_⟩
  have hsource : gaussianCollisionSource K ρ κ g φ =
      (-(∫ t in Ioo 0 T, A t) - I) - ∫ t in Ioo 0 T, D t :=
    congrArg (fun x => x - ∫ t in Ioo 0 T, D t) hQ.limUnder_eq
  change -(∫ t in Ioo 0 T, S t) = I + gaussianCollisionSource K ρ κ g φ
  rw [hsource, integral_congr_ae he, integral_sub hfree (hD φ)]
  ring

/-- Local spacetime integrability in the time slab supplies both compact-test
integrability conditions for separating the Gaussian damping from transport. -/
theorem IsWeakGaussianSolution.hasPhaseWeakEquation_of_locallyIntegrable
    {K : CollisionKernel 3} {T ρ κ : ℝ} {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ}
    (hg : IsWeakGaussianSolution K T ρ κ g₀ g)
    (hLoc : LocallyIntegrable (fun y : ℝ × Phase => g y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume)) :
    HasPhaseWeakEquation 3 T g₀ g (gaussianCollisionSource K ρ κ g) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  have hTransport (φ : PhaseTest 3 T) : Integrable
      (fun y : ℝ × Phase => g y.1 y.2 * φ.freeDerivative y.1 y.2) (ν.prod volume) :=
    hLoc.integrable_smul_right_of_hasCompactSupport φ.continuous_freeDerivative
      φ.hasCompactSupport_freeDerivative
  have hDamp (φ : PhaseTest 3 T) : Integrable
      (fun y : ℝ × Phase => g y.1 y.2 * (κ * (1 + ‖y.2.2‖ ^ 2) * φ.toFun y))
      (ν.prod volume) :=
    hLoc.integrable_smul_right_of_hasCompactSupport
      ((by fun_prop : Continuous fun y : ℝ × Phase => κ * (1 + ‖y.2.2‖ ^ 2)).mul
        φ.smooth.continuous) φ.compact.mul_left
  exact hg.hasPhaseWeakEquation (fun φ => (hDamp φ).integral_prod_left)
    (fun φ => (hTransport φ).prod_right_ae.and (hDamp φ).prod_right_ae)

/-- The uniform Gaussian velocity bound gives local integrability for
the conjugated unknown when its exponent stays below the solution weight. -/
theorem locallyIntegrable_gaussianProfile_of_sliceBounds {T ρ κ ρ₀ m M : ℝ}
    {g : ℝ → Phase → ℝ} (hg : Measurable (fun y : ℝ × Phase => g y.1 y.2))
    (hm : 0 ≤ m) (hρ : ρ ≤ ρ₀) (hκ : 0 ≤ κ)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Vel 3,
      VelocitySobolevBound m (gaussianWeightedSlice ρ₀ (g t) x) M) :
    LocallyIntegrable (fun y : ℝ × Phase => gaussianProfile ρ κ g y.1 y.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  refine locallyIntegrable_of_ae_velocityL2_bound (M := ENNReal.ofReal M)
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.mul hg) ENNReal.ofReal_ne_top ?_
  filter_upwards [hL, ae_restrict_mem measurableSet_Ioo] with t ht htime
  filter_upwards [ht] with x hx
  refine (eLpNorm_mono fun v => ?_).trans (hx.eLpNorm_le hm)
  unfold gaussianProfile gaussianGauge gaussianWeightedSlice
  simp only [bracket_sq, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (mul_nonneg hκ (show 0 ≤ t from htime.1.le))).trans hρ)
    (by positivity))) (abs_nonneg _)

/-- The non-perturbative `Ẽ` class supplies the shared weak equation for
the Gaussian-conjugated solution, including the velocity damping. -/
theorem IsWeakSolutionF.hasGaussianPhaseWeakEquation_of_Etilde
    {K : CollisionKernel 3} {T m : ℝ} {F₀ : Phase → ℝ} {F : ℝ → Phase → ℝ}
    (hF : IsWeakSolutionF K T F₀ F) (hClass : Etilde T m F) (hm : 0 ≤ m) :
    ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, ∀ κ ≥ 0,
      HasPhaseWeakEquation 3 T (fun z => gaussianGauge ρ κ (0, z) * F₀ z)
        (gaussianProfile ρ κ F) (gaussianCollisionSource K ρ κ (gaussianProfile ρ κ F)) := by
  obtain ⟨hMeas, _, ρ₀, hρ₀, M, hL⟩ := hClass
  exact ⟨ρ₀, hρ₀, fun ρ hρ κ hκ =>
    (hF.isWeakGaussianSolution ρ κ).hasPhaseWeakEquation_of_locallyIntegrable
      (locallyIntegrable_gaussianProfile_of_sliceBounds hMeas hm hρ hκ hL)⟩

/-- The non-perturbative `B̃` class uses its uniform velocity L² bound
for the compact tests of the shared weak equation. -/
theorem IsWeakSolutionF.hasGaussianPhaseWeakEquation_of_Btilde
    {K : CollisionKernel 3} {T m : ℝ} {F₀ : Phase → ℝ} {F : ℝ → Phase → ℝ}
    (hF : IsWeakSolutionF K T F₀ F) (hClass : Btilde T m F) :
    ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, ∀ κ ≥ 0,
      HasPhaseWeakEquation 3 T (fun z => gaussianGauge ρ κ (0, z) * F₀ z)
        (gaussianProfile ρ κ F) (gaussianCollisionSource K ρ κ (gaussianProfile ρ κ F)) := by
  obtain ⟨hMeas, hCont, ρ₀, hρ₀, M, b, hb, hL⟩ := hClass
  have hE : Etilde T 0 F := ⟨hMeas, hCont, ρ₀, hρ₀, M,
    hL.mono fun _ ht => ht.mono fun _ hx => hx.1⟩
  exact hF.hasGaussianPhaseWeakEquation_of_Etilde hE le_rfl

/-- Read a shared phase test in the perturbative weak formulation used by JFA and AA. -/
def sharedPerturbationTest {T : ℝ} (φ : PhaseTest 3 T) : JFA.PhysicalPhaseTest T where
  toFun := φ.toFun
  smooth := φ.smooth
  compact := φ.compact
  vanishesBeforeEnd := φ.vanishesBeforeEnd

/-- The integrated collision source in the perturbation equation is the quadratic form
minus the linearized operator. -/
def perturbationCollisionSource (K : CollisionKernel 3) {T : ℝ}
    (g : ℝ → Phase → ℝ) (φ : PhaseTest 3 T) : ℝ :=
  ∫ t in Ioo 0 T,
    JFA.physicalPhaseCollision K (g t) (g t) (fun z => φ.toFun (t, z)) -
      JFA.physicalLinearizedPairing K (g t) (fun z => φ.toFun (t, z))

/-- The JFA and AA physical weak predicate supplies the shared phase equation for the
perturbation, with the existing continuous collision forms as its source. -/
theorem hasPhaseWeakEquation_of_perturbative {K : CollisionKernel 3} {T : ℝ}
    {g₀ : Phase → ℝ} {g : ℝ → Phase → ℝ}
    (hg : JFA.IsPhysicalWeakSolution K T g₀ g) :
    HasPhaseWeakEquation 3 T g₀ g (perturbationCollisionSource K g) := by
  refine ⟨hg.1, hg.2.1, fun φ => ?_⟩
  obtain ⟨hS, hL, hQ, h⟩ := hg.2.2 (sharedPerturbationTest φ)
  refine ⟨hS, ?_⟩
  let S (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
  let L (t : ℝ) := JFA.physicalLinearizedPairing K (g t) (fun z => φ.toFun (t, z))
  let Q (t : ℝ) := JFA.physicalPhaseCollision K (g t) (g t) (fun z => φ.toFun (t, z))
  let I := ∫ z : Phase, g₀ z * φ.toFun (0, z)
  change Integrable S (volume.restrict (Ioo 0 T)) at hS
  change Integrable L (volume.restrict (Ioo 0 T)) at hL
  change Integrable Q (volume.restrict (Ioo 0 T)) at hQ
  change (∫ t in Ioo 0 T, -S t + L t - Q t) = I at h
  have h₁ : (∫ t in Ioo 0 T, -S t + L t - Q t) =
      -(∫ t in Ioo 0 T, S t) + (∫ t in Ioo 0 T, L t) - ∫ t in Ioo 0 T, Q t := by
    calc
      _ = (∫ t in Ioo 0 T, -S t + L t) - ∫ t in Ioo 0 T, Q t :=
        integral_sub (hS.neg.add hL) hQ
      _ = ((∫ t in Ioo 0 T, -S t) + ∫ t in Ioo 0 T, L t) - ∫ t in Ioo 0 T, Q t :=
        congrArg (fun a => a - ∫ t in Ioo 0 T, Q t) (integral_add hS.neg hL)
      _ = _ := by rw [integral_neg]
  have h₂ : perturbationCollisionSource K g φ =
      (∫ t in Ioo 0 T, Q t) - ∫ t in Ioo 0 T, L t :=
    integral_sub hQ hL
  change -(∫ t in Ioo 0 T, S t) = I + perturbationCollisionSource K g φ
  rw [h₁] at h
  rw [h₂]
  linarith

end KineticTheory.Boltzmann.AMUXY.ARMA
