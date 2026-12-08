import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialTransportLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.FrozenCorrection
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Setting

/-!
# The spatial energy equation tested by separated physical fields

The framework's weak equation is tested by `V`-valued functions of time. For a separated test
`θ(t) ψ` with `ψ` the exact energy lift of a physical Schwartz test `φ`, this file identifies the
time term, the transport term and the initial term with their physical forms `−∫ θ' (g, φ)`,
`−∫ θ (g, v·∇_x φ)` and `θ(0) (g₀, φ)`.

## Main results

* `spatialBackwardTestLift`: the preimage of `φ` in the regularized test domain.
* `spatialWeakSolution_separated_test`: the identity for separated tests.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "S" => 𝓢(Phase, ℝ)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)

/-- The preimage of a Schwartz physical test in the regularized spatial
test domain. -/
def spatialBackwardTestLift (N : ℕ) : S →L[ℝ] V N :=
  (schwartzPhaseEnergy (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1)).comp
    (spatialPhysicalTestLift N)

/-- The time term, transport term and the initial value of the spatial
framework equation have their physical form on separated tests. -/
theorem spatialWeakSolution_separated_test
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {N : ℕ} (P : LinearEvolutionData (V N) W (H N))
    (hι : P.ι = regularizedToEnergy N 0 (fun _ => 0))
    (hσ : ∀ v w, -P.skewForm v (P.ι w) = ⟪regularizedTransport isTransportWeight_spatial w, P.ι v⟫)
    {u₀ : H N} {F : ℝ → StrongDual ℝ W} {u : ℝ → W} (hu : P.IsWeakSolution u₀ F u)
    (hMem : MemLp u 2 P.μ)
    (φ : S) {η : ℝ → ℝ} (hη : η ∈ backwardTests ℝ P.T) :
    let A (t : ℝ) :=
      -deriv η t * (∫ z, (P.incWH (u t)).representative z * φ z) -
      η t * (∫ z, (P.incWH (u t)).representative z * schwartzPhaseTransport φ z) +
      η t * P.gardingForm t (u t) (spatialBackwardTestLift N φ)
    Integrable A P.μ ∧ (∫ t, A t ∂P.μ) =
      η 0 * (∫ z, u₀.representative z * φ z) +
      (∫ t in Ioo 0 P.T, η t * F t (P.incVW (spatialBackwardTestLift N φ))) := by
  intro A
  let v := spatialBackwardTestLift N φ
  let h (t : ℝ) := η t • v
  have hh : h ∈ backwardTests (V N) P.T :=
    ⟨hη.1.smul contDiff_const, fun t ht => by simp [h, hη.2 t ht]⟩
  have hD (t : ℝ) : deriv h t = deriv η t • v :=
    deriv_smul_const (differentiable_of_mem_backwardTests hη t) v
  have hi (a : H N) : ⟪a, P.ι v⟫ = ∫ z, a.representative z * φ z := by
    rw [hι]
    change ⟪a, regularizedToEnergy N 0 (fun _ => 0)
      (schwartzPhaseEnergy (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1)
        (spatialPhysicalTestLift N φ))⟫ = _
    rw [regularizedToEnergy_schwartzPhaseEnergy, inner_spatialPhysicalTestLift]
  have hS (a : H N) : P.skewForm v a = ∫ z, a.representative z * schwartzPhaseTransport φ z := by
    have he v w := hσ v w
    simp_rw [hι] at he
    exact spatialPhysicalTestLift_transport N φ a P.skewForm he
  have hEq := hu h hh
  have hA (t : ℝ) : P.adjointDual h t (u t) = A t := by
    rw [P.adjointDual_apply, hD]
    simp only [h, map_smul, real_inner_smul_right, smul_apply, smul_eq_mul, hi, hS]
    dsimp only [A, v]
    ring
  refine ⟨(integrable_dual_apply (P.memLp_adjointDual hh) hMem).congr (ae_of_all _ hA), ?_⟩
  simp_rw [← P.adjointDual_apply, hA] at hEq
  simpa only [LinearEvolutionData.dataFunctional, h, map_smul, real_inner_smul_right, hi,
    smul_apply, smul_eq_mul] using hEq

end KineticTheory.Boltzmann.AMUXY.JFA
