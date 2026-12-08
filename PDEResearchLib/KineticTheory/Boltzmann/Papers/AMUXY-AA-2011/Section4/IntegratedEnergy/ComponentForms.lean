import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.PhysicalComponent
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Nonlinear.ComponentBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.SeparatedPrimitives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.MicroscopicComponentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedEnergyComponents
/-! # Forms shared by the physical tests and energy bounds in AA §4 -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
local notation "J" => plainFieldL2
/-- All three differentiated collision forms for one component and one test weight. -/
structure FixedComponentForms {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} (ℓ r : ℝ) (a : Ix (I n n)) where
  /-- The two parts of the linearized collision form. -/
  L : FixedCollisionInput → W K n ℓ →L[ℝ] P K →L[ℝ] ℝ
  /-- The differentiated quadratic term. -/
  Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P K →L[ℝ] ℝ
  /-- The linear forms act by the tested derivatives on the smooth core. -/
  linear_core : ∀ i, ∀ f g : X, L i (fixedDissipationCore hK n ℓ f)
    (hK.smoothGraphLinear 0 0 0 g) = i.derivativeComponentCore hK a.val r f g
  /-- The quadratic form agrees with its tested derivative on the core. -/
  nonlinear_core : ∀ f g h : X, Q (fixedDissipationCore hK n ℓ f) (fixedDissipationCore hK n ℓ g)
    (hK.smoothGraphLinear 0 0 0 h) = fixedDerivativeCollisionCore hK a r f g h
  /-- A one-sided bound gives square integrability of the source in the component equation. -/
  time_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ u v z, ‖Q u v z‖ ≤ A * ‖u.toEnergy‖ * D v * D z
  /-- The sharper diagonal bound keeps only dissipative factors beyond the energy factor. -/
  diagonal_bound : ∀ hℓ : 0 ≤ ℓ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u z,
    let R := spatialDissipationRestriction hK (fun _ _ => hℓ) u
    let m : W K n ℓ := weightedMicroPart hK (fun _ _ => hℓ) u
    ‖Q u u z‖ ≤ C * ‖u.toEnergy‖ * (D m + (spatialMacroCoefficientGradient R).toReal) * D z
/-- The bounded forms for a test weight between zero and the full fixed exponent. -/
theorem nonempty_fixedComponentForms {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) (hr₀ : 0 ≤ r) (hr : r ≤ ℓ) (a : Ix (I n n)) :
    Nonempty (FixedComponentForms hK ℓ r a) := by
  choose L hL using exists_fixedLinearizedDerivativeForm hK hr₀ hr a
  obtain ⟨C, A, hC, hA, Q, hQ, hTime, hDiag⟩ :=
    exists_fixedNonlinearComponent_bounds hK hhard hn hℓ hr₀ hr a
  exact ⟨⟨L, Q, hL, hQ, ⟨A, hA, hTime⟩, fun _ => ⟨C, hC, hDiag⟩⟩⟩
/-- The strong dual source in the weighted component equation. -/
def FixedComponentForms.source {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    {hK : IsPowerLawNonCutoff K s γ} {a : Ix (I n n)}
    (F : FixedComponentForms hK ℓ r a) (hr : r ≤ ℓ) (u : W K n ℓ) : StrongDual ℝ (P K) :=
  F.Q u u - F.L .first u - F.L .second u -
    fixedTransportCommutator a (restrictFixedDissipation hK hr u)
/-- The component source is square integrable in time under a uniform energy bound
and square-integrable graph norm. -/
theorem FixedComponentForms.source_memLp {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    {hK : IsPowerLawNonCutoff K s γ} {a : Ix (I n n)}
    (F : FixedComponentForms hK ℓ r a) (hr : r ≤ ℓ) {u : ℝ → W K n ℓ} {μ : Measure ℝ}
    (hu : MemLp u 2 μ) {M : ℝ} (hM : ∀ᵐ t ∂μ, ‖(u t).toEnergy‖ ≤ M) :
    MemLp (fun t => F.source hr (u t)) 2 μ := by
  obtain ⟨A, hA, hQ⟩ := F.time_bound
  exact (((fixedDerivativeSource_memLp hu hM F.Q hA hQ).sub ((F.L .first).comp_memLp' hu)).sub
    ((F.L .second).comp_memLp' hu)).sub
    (((fixedTransportCommutator a).comp (restrictFixedDissipation hK hr)).comp_memLp' hu)
end KineticTheory.Boltzmann.AMUXY.AA
