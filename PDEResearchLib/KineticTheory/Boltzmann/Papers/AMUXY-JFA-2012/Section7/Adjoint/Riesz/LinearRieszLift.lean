import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.WeightedRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.CoreAdjoint

/-! # The weighted physical test lift is linear

`WeightedRieszLift.lean` shows that each compact test `φ` has a representative `v` in the
regularized test space with `⟨v, u⟩_H = ∫ φ u` for all `u` in the energy. The energy image is
injective, so `v` is unique and `φ ↦ v` is linear. This file packages that map.

## Main results

* `weightedRieszLiftLinear`: the linear lift from the compact test core.
* `weightedRieszLiftLinear_spec`: its defining identity.
* `exists_weightedRieszLiftLinear_norm_le`: for tests supported in a fixed ball, the lift is bounded
  by the first two Schwartz seminorms.

## Implementation notes

The lift is unique because the inclusion `regularizedToEnergy` is injective and the energy pivot is
a Hilbert space. Linearity follows from uniqueness.
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)

/-- `φ u` is integrable for a compact test `φ` and an element `u` of the energy. -/
theorem integrable_phasePhysicalTestDual_integrand
    {N M : ℕ} {p : A → ℝ} (φ : S) (u : H N M p) :
    Integrable (fun z => (φ : Phase → ℝ) z * u.representative z) volume := by
  let a : PhaseDerivativeIndex (derivativeOrders N M) := ⟨0, (derivativeOrders N M).zero_mem⟩
  let W := w (p 0)
  let B := weightedPhaseTest W (φ : Phase → ℝ) φ.property.1.continuous φ.property.2
  have hB : ⇑B =ᵐ[volume] fun z => (φ : Phase → ℝ) z * (W z.2)⁻¹ := MemLp.coeFn_toLp _
  refine (L2.integrable_inner B (u.components a)).congr ?_
  have hRep : u.representative = unweightPhase W (u.components a) :=
    phaseComponentRepresentative_apply _ _ a
  filter_upwards [hB] with z hz
  rw [Real.inner_apply, hz, mul_assoc, hRep]
  rfl

/-- Compact smooth physical tests lift linearly to the regularized energy test space. The lift
`v = N(φ)` is characterized by `⟨v, u⟩_H = ∫ φ u` for all `u` in the energy. The lift is defined by
`exists_weightedRieszLift`. It is linear because the energy image of the regularized test space
determines its elements and the defining identity is linear in `φ`. -/
def weightedRieszLiftLinear {N M : ℕ} {p : A → ℝ} (hp : Antitone p) :
    S →ₗ[ℝ] RegularizedTestSpace N M p := by
  let F := fun φ : S => (exists_weightedRieszLift (N := N) (M := M) hp φ).choose
  have hF (φ : S) (u : H N M p) :
      ⟪regularizedToEnergy N M p (F φ), u⟫ = phasePhysicalTestDual φ u :=
    (exists_weightedRieszLift hp φ).choose_spec u
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro φ ψ
    apply regularizedToEnergy_injective N M p
    apply ext_inner_right ℝ
    intro u
    rw [map_add, inner_add_left, hF, hF, hF]
    simp only [phasePhysicalTestDual_apply, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_phasePhysicalTestDual_integrand φ u)
      (integrable_phasePhysicalTestDual_integrand ψ u)
  · intro c φ
    apply regularizedToEnergy_injective N M p
    apply ext_inner_right ℝ
    intro u
    rw [RingHom.id_apply, map_smul, real_inner_smul_left, hF, hF]
    simp only [phasePhysicalTestDual_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul]

/-- The defining identity of the lift: `⟨N(φ), u⟩_H = ∫ φ u`. -/
theorem weightedRieszLiftLinear_spec {N M : ℕ} {p : A → ℝ} (hp : Antitone p)
    (φ : S) (u : H N M p) :
    ⟪regularizedToEnergy N M p (weightedRieszLiftLinear hp φ), u⟫ = phasePhysicalTestDual φ u :=
  (exists_weightedRieszLift hp φ).choose_spec u

/-- A common phase support bounds the lift by the order-zero and order-one Schwartz seminorms of the
test. It is `exists_weightedRieszLift_on_ball` with `D₀` the larger of the two seminorms. -/
theorem exists_weightedRieszLiftLinear_norm_le {N M : ℕ} {p : A → ℝ} (hp : Antitone p) (R : ℝ) :
    ∃ C > 0, ∀ φ : S, tsupport (φ : Phase → ℝ) ⊆ ball 0 R →
      ‖weightedRieszLiftLinear (N := N) (M := M) hp φ‖ ≤ C *
        (SchwartzMap.seminorm ℝ 0 0 (compactCoreSchwartz φ) +
          SchwartzMap.seminorm ℝ 0 1 (compactCoreSchwartz φ)) := by
  obtain ⟨C, hC, h⟩ := exists_weightedRieszLift_on_ball (N := N) (M := M) hp R
  refine ⟨C + 1, by linarith, fun φ hφ => ?_⟩
  let φ' := compactCoreSchwartz φ
  let D := SchwartzMap.seminorm ℝ 0 0 φ' + SchwartzMap.seminorm ℝ 0 1 φ'
  have hD : 0 ≤ D := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  obtain ⟨v, hn, hv⟩ := h φ hφ hD
    (fun z => (SchwartzMap.norm_le_seminorm ℝ φ' z).trans (le_add_of_nonneg_right
      (apply_nonneg _ _)))
    (fun z => by
      change ‖fderiv ℝ φ' z‖ ≤ D
      rw [← norm_iteratedFDeriv_one]
      exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ' 1 z).trans
        (le_add_of_nonneg_left (apply_nonneg _ _)))
  have he : weightedRieszLiftLinear (N := N) (M := M) hp φ = v := by
    apply regularizedToEnergy_injective N M p
    apply ext_inner_right ℝ
    intro u
    rw [weightedRieszLiftLinear_spec, hv]
  rw [he]
  exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD)

end KineticTheory.Boltzmann.AMUXY.JFA
