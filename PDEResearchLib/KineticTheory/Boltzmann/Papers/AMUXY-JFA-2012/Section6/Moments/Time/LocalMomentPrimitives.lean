import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.ActualMomentPrimitive
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.ConservedMomentTime
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.MacroPolynomial

/-!
# Local solution moment primitives used by the interaction energy

This file bundles all the time primitives that the interaction estimate of Lemma 6.3 uses: the
thirteen total Gaussian moments and the conserved polynomial coefficients `a, b, c`, each through
spatial order `N − 1`, with their sources. They are derived from the physical moment tests and the
spatial weak derivatives, so that weighted solvers (Theorem 1.5) can use them through restriction.

## Main results

* `SpatialMomentPrimitives`: the bundle.
* `spatialMomentPrimitives_of_velocityMomentTests`: construction from the physical tests.
* `spatialNonlinearWeakSolution_momentPrimitives`: the bundle for the local spatial solution.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => Fin 3 → ℕ
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow V
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => Lp ℝ 2 (volume : Measure V)

/-- The total Gaussian moments and the conserved polynomial coefficients,
through the spatial derivative order used in Lemma 6.3. -/
structure SpatialMomentPrimitives {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (T : ℝ) (u₀ : H N) (u : ℝ → W K N) : Prop where
  /-- The total tested moments have the full collision and transport source. -/
  total : ∀ (a : A) (ha : (∑ j, a j) < N) (i : MacroMomentIdx),
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    let ψ := macroMomentDual i
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialMomentCLM ψ k (u t) = spatialEnergyMomentCLM ψ k u₀ +
        ∫ r in 0..t, hK.spatialMomentSource hsoft hγ hN ha i (u r)
  /-- The macroscopic coefficients evolve by the conserved fluxes. -/
  polynomial : ∀ (a : A) (ha : (∑ j, a j) < N) (i : HydroIdx 3),
    let k : Ix (derivativeOrders N 0) := ⟨momentSpatialIndex a, momentSpatialIndex_mem ha.le⟩
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      spatialMacroPolynomialCLM k i (u t).toEnergy = spatialMacroPolynomialCLM k i u₀ +
        ∫ r in 0..t, spatialMacroPolynomialSource ha i (u r)

/-- The physical moment tests and spatial weak derivatives supply all
moment primitives used by the interaction estimate. Weighted solvers
can apply this statement to their restriction to the spatial graph. -/
theorem spatialMomentPrimitives_of_velocityMomentTests
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N) {T M : ℝ} (hT : 0 < T)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖(u t).toEnergy‖ ≤ M)
    (hTest : ∀ η : 𝓢(ℝ × V, ℝ), (∀ t ≥ T, ∀ x, η (t, x) = 0) → ∀ ψ : 𝓢(V, ℝ),
      VelocityMomentTestIdentity K T u₀.representative (fun t => (u t).toEnergy.representative)
        η ψ) :
    SpatialMomentPrimitives hK hsoft hγ hN T u₀ u := by
  constructor
  · intro a ha i
    exact hK.ae_eq_differentiatedMoment_primitive hsoft hγ hN i u₀ u hu hM
      (moment_ae_primitive_of_velocityMomentTests hK hsoft hγ hN hT hu hM i
        (fun η hη => hTest η hη (macroMomentDual i))) a ha
  · intro a ha i
    exact ae_eq_macroPolynomial_primitive (by omega) u₀ u hu
      (fun j => conservedMoment_ae_primitive_of_velocityMomentTests hK hγ hN hT hu j
        (fun η hη => hTest η hη (macroBasisSchwartz j))) ha i

/-- The moment primitives follow from the actual local nonlinear weak
solution produced by the spatial iteration. -/
theorem spatialNonlinearWeakSolution_momentPrimitives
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
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ) {M : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ≤ M)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u) :
    SpatialMomentPrimitives hK hsoft hγ hN P.T u₀ u := by
  exact spatialMomentPrimitives_of_velocityMomentTests hK hsoft hγ hN P.T_pos hu hM
    (fun η hη ψ => spatialNonlinearWeakSolution_velocityMoment hK hsoft hγ hN P L₁ L₂ Γ hP
      h₁ h₂ hΓ hu hF hSol η hη ψ)

end KineticTheory.Boltzmann.AMUXY.JFA
