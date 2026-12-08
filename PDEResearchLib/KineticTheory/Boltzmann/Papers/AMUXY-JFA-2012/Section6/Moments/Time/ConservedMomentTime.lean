import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.ConservationTransport
import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestSeparation

/-!
# Time representatives of the conserved coefficients

The five conserved moments (mass, momentum, energy) satisfy local conservation laws
`∂_t m + ∇_x·F = 0`, with no collision terms. This file obtains their time primitives in `L²(ℝ³_x)`
from the physical conserved-moment tests, using the Toolkit test-separation theorem.

## Main results

* `conservedMoment_ae_primitive_of_velocityMomentTests`: the primitives after restriction to the
  spatial graph.
* `spatialNonlinearWeakSolution_conservedMoment_ae_primitive`: the primitives for the local spatial
  solution, with derivative the negative flux divergence.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The conserved velocity-moment tests determine the five
macroscopic time primitives after restriction to the spatial graph. -/
theorem conservedMoment_ae_primitive_of_velocityMomentTests
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) {T : ℝ}
    (hT : 0 < T) {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (i : HydroIdx 3)
    (hTest : ∀ η : 𝓢(ℝ × V, ℝ), (∀ t ≥ T, ∀ x, η (t, x) = 0) →
      VelocityMomentTestIdentity K T u₀.representative (fun t => (u t).toEnergy.representative)
        η (macroBasisSchwartz i)) :
    let ψ := macroBasisSchwartz i
    let a : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    let hN' : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N := by simp; omega
    let q (t : ℝ) := spatialMomentCLM ψ a (u t)
    let r (t : ℝ) := -spatialFluxDivergenceCLM ψ (a := 0) hN' (u t)
    let q₀ := spatialEnergyMomentCLM ψ a u₀
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ s in 0..t, r s := by
  intro ψ a hN' q r q₀
  have hq : MemLp q 2 (volume.restrict (Ioo 0 T)) := (spatialMomentCLM ψ a).comp_memLp' hu
  have hr : MemLp r 2 (volume.restrict (Ioo 0 T)) := ((spatialFluxDivergenceCLM ψ
    hN').comp_memLp' hu).neg
  have hQ (t : ℝ) : (q t : V → ℝ) =ᵐ[volume]
      velocityMoment volume (u t).toEnergy.representative ψ := by
    have h := spatialMomentCLM_apply_ae (u t) ψ hN'.le
    simp only [spatialMomentDerivative_zero, momentSpatialIndex_zero] at h
    exact h
  have hR (t : ℝ) : (r t : V → ℝ) =ᵐ[volume] fun x => -spatialFluxDivergence (u t) ψ 0 x :=
    (Lp.coeFn_neg _).trans ((spatialFluxDivergenceCLM_apply_ae (u t) ψ hN').neg)
  refine ae_eq_add_intervalIntegral_of_forall_weak_schwartz hT
    (hq.integrable one_le_two) (hr.integrable one_le_two) hQ hR
    (spatialEnergyMomentCLM_zero_apply_ae u₀ ψ) ?_
  intro η hη
  simpa only [ψ, mul_neg, integral_neg, sub_neg_eq_add] using
    conservedMoment_of_velocityMomentTest hK hγ (by omega) (u := u) (u₀ := u₀)
      η i (hTest η hη)

/-- The conserved coefficients are Hilbert-valued primitives with
time derivative given by the negative flux divergence. -/
theorem spatialNonlinearWeakSolution_conservedMoment_ae_primitive
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (P : LinearEvolutionData (D N) (W K N) (H N)) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (hT : 0 < P.T) (i : HydroIdx 3) :
    let ψ := macroBasisSchwartz i
    let a : Ix (derivativeOrders N 0) := ⟨0, (derivativeOrders N 0).zero_mem⟩
    let hN' : (∑ j : Fin 3, (0 : Fin 3 → ℕ) j) < N := by simp; omega
    let q (t : ℝ) := spatialMomentCLM ψ a (u t)
    let r (t : ℝ) := -spatialFluxDivergenceCLM ψ (a := 0) hN' (u t)
    let q₀ := spatialEnergyMomentCLM ψ a u₀
    ∀ᵐ t ∂P.μ, q t = q₀ + ∫ s in 0..t, r s := by
  exact conservedMoment_ae_primitive_of_velocityMomentTests hK hγ hN hT hu i
    (fun η hη => spatialNonlinearWeakSolution_velocityMoment hK hsoft hγ hN P L₁ L₂ Γ hP
      h₁ h₂ hΓ hu hF hSol η hη (macroBasisSchwartz i))

end KineticTheory.Boltzmann.AMUXY.JFA
