import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.ComponentScaling
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Spaces.FixedSpaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.ParticleFormExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.EnergyTestAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.LinearRieszLift
/-! # The physical adjoint of the scaled fixed-weight energy -/
open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "S" => smoothCollisionCore
local notation "D" => smoothPhaseDerivatives
local notation "A" => PhaseMultiIndex 3 3
/-- The adjoint test for one energy coordinate. Both weights are on
the differentiated test before the outer derivative is taken. -/
def fixedEnergyAdjointComponent (ℓ : ℝ) (a : A) : S →ₗ[ℝ] S :=
  ((-1 : ℝ) ^ (∑ i, a i)) • (smoothCollisionCoreDerivative a).comp
    ((smoothCollisionCoreWeight (2 * ℓ)).comp (smoothCollisionCoreDerivative a))
/-- The corresponding physical test for the full scaled pivot. -/
def scaledFixedEnergyAdjoint (n : ℕ) (ℓ : ℝ) (c : A → ℝ) : S →ₗ[ℝ] S :=
  ∑ a : Ix (I n n), c a.val ^ 2 • fixedEnergyAdjointComponent ℓ a.val
/-- Linearity in the compact physical test at a fixed energy element. -/
def fixedPhysicalTestLinear {n : ℕ} {ℓ : ℝ} (u : FixedEnergy n ℓ) : S →ₗ[ℝ] ℝ :=
  { toFun := fun ψ => phasePhysicalTestDual ψ u
    map_add' := fun f g => by
      simp only [phasePhysicalTestDual_apply, Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_phasePhysicalTestDual_integrand f u)
        (integrable_phasePhysicalTestDual_integrand g u)
    map_smul' := fun r f => by
      simp only [phasePhysicalTestDual_apply, RingHom.id_apply, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] }
/-- Testing in the scaled pivot equals the distributional pairing with
its physical adjoint on compact smooth fields. -/
theorem inner_scaledFixedEnergyCore_eq_testDual {n : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (c : A → ℝ) (hc : ∀ a, 0 < c a) (u : FixedEnergy n ℓ) (φ : S) :
    ⟪scaleEnergy c hc u, scaleEnergy c hc (smoothEnergyLinear (I n n) (fun _ => ℓ) φ)⟫ =
      phasePhysicalTestDual (scaledFixedEnergyAdjoint n ℓ c φ) u := by
  let F := smoothEnergyLinear (I n n) (fun _ => ℓ) φ
  let T (a : Ix (I n n)) := smoothCollisionCoreWeight ℓ (smoothCollisionCoreDerivative a.val φ)
  let U (a : Ix (I n n)) : 𝓢(Phase, ℝ) := (T a).property.2.toSchwartzMap (T a).property.1
  have hF (a : Ix (I n n)) : F.components a = (U a).toLp 2 volume := by
    apply Lp.ext
    exact ((smoothEnergyLinear_spec _ _ φ).2 a).trans (SchwartzMap.coeFn_toLp (U a) 2 volume).symm
  have hComp (a : Ix (I n n)) :
      ⟪u.components a, F.components a⟫ =
        phasePhysicalTestDual (fixedEnergyAdjointComponent ℓ a.val φ) u := by
    rw [hF, inner_phaseComponent_eq_integral (fun _ _ => hℓ), phasePhysicalTestDual_apply]
    simp only [fixedEnergyAdjointComponent, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    have he : phaseBracketMul ℓ (U a : Phase → ℝ) = phaseBracketMul (2 * ℓ) (D φ a.val) := by
      change phaseBracketMul ℓ (phaseBracketMul ℓ (D φ a.val)) = _
      exact phaseBracketMul_twice ℓ _
    rw [he]
    change _ = (-1 : ℝ) ^ (∑ i, a.val i) *
      D (phaseBracketMul (2 * ℓ) (D φ a.val)) a.val z * u.representative z
    ring
  let L := fixedPhysicalTestLinear u
  change inner ℝ (scaleEnergy c hc u).components (scaleEnergy c hc F).components = _
  rw [PiLp.inner_apply]
  simp only [scaleEnergy_component, real_inner_smul_left, real_inner_smul_right, hComp]
  change _ = L (scaledFixedEnergyAdjoint n ℓ c φ)
  simp only [scaledFixedEnergyAdjoint, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  let x := phasePhysicalTestDual (fixedEnergyAdjointComponent ℓ a.val φ) u
  change c a.val * (c a.val * x) = c a.val ^ 2 * x
  ring
end KineticTheory.Boltzmann.AMUXY.AA
