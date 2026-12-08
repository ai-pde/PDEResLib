import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Bounds.MicroscopicGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.ForwardEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.SpatialFrozen

/-!
# The full linearized forward inequality on the spatial solution graph

In the spatial energy space the dissipation term of (6.10) is `∑_{|α|≤N} (L ∂^α_x g, ∂^α_x g)`, the
integrated linearized Dirichlet form of the spatial derivatives. This file writes it as the squared
norm of one bounded map (the linearized increments of the spatial derivatives), adds the bounded
`L₂` part to the first-linearized frozen data, and obtains for the viscosity limit the forward
inequality with the full linearized operator.

## Main results

* `spatialLinearizedEnergyMap`, `norm_spatialLinearizedEnergyMap_sq`: the dissipation as a squared
  norm.
* `spatialFullLinearizedData`: the framework data with the full linearized operator.
* `exists_spatialFullLinearizedSolution`: the solution with the forward inequality.
-/

open Filter MeasureTheory PDEResLib TimeDependent
open scoped RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "Z" => fun K => Lp ℝ 2 (phaseCollisionMeasure K)

/-- The spatial Dirichlet form is the squared norm of one bounded map
of the linearized velocity differences of the spatial derivatives. -/
def spatialLinearizedEnergyMap {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (N : ℕ) : W K N →L[ℝ] PiLp 2 (fun _ : Ix (derivativeOrders N 0) => Z K) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Ix (derivativeOrders N 0) =>
      (1 / 2 : ℝ) • (phaseLinearizedEnergyMap hK).comp (PhaseDissipationSpace.plainComponentCLM a))

/-- The squared norm of the spatial increment map is the sum over `|α| ≤ N` of the integrated
linearized Dirichlet forms of `∂^α_x u`. -/
theorem norm_spatialLinearizedEnergyMap_sq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (u : W K N) :
    ‖spatialLinearizedEnergyMap hK N u‖ ^ 2 =
      ∑ a : Ix (derivativeOrders N 0),
        (phaseLinearizedEnergy K (u.plainComponent a).toEnergy.representative).toReal := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [phaseLinearizedEnergy_toReal_eq_norm_sq hK]
  change ‖(1 / 2 : ℝ) • phaseLinearizedEnergyMap hK (u.plainComponent a)‖ ^ 2 = _
  rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  norm_num

/-- Add the bounded second linearized term to the first-linearized data. -/
def spatialFullLinearizedData {K : CollisionKernel 3} {N : ℕ}
    (P : LinearEvolutionData (V N) (W K N) (H N))
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : ∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v))
    {C : ℝ} (hC : 0 ≤ C)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C * ‖P.incWH u‖ * ‖P.incWH v‖) :
    LinearEvolutionData (V N) (W K N) (H N) :=
  let B := ((L₁ + L₂).flip.comp P.incVW).flip
  { P with
    gardingForm := fun _ => B
    memLp_gardingForm := memLp_const (p := 2) (μ := P.μ) B
    gardingCoeff := fun t => P.gardingCoeff t + C
    integrableOn_gardingCoeff := P.integrableOn_gardingCoeff.add (integrable_const C)
    gardingCoeff_nonneg := P.gardingCoeff_nonneg.mono (fun _ ht => add_nonneg ht hC)
    garding := by
      filter_upwards [P.garding] with t ht
      intro v
      have h₁ := ht v
      rw [hP] at h₁
      have h₂ := hL₂ (P.incVW v) (P.incVW v)
      rw [Real.norm_eq_abs] at h₂
      have h₂' := (neg_le_neg h₂).trans (neg_abs_le _)
      change _ ≤ L₁ (P.incVW v) (P.incVW v) + L₂ (P.incVW v) (P.incVW v)
      linarith only [h₁, h₂'] }

/-- The untruncated viscosity limit retains the forward inequality for the
full linearized operator. The original first-linearized formulation
records the second part in the source using the same inclusions. -/
theorem exists_spatialFullLinearizedSolution {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {N : ℕ}
    (P : LinearEvolutionData (V N) (W K N) (H N))
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : ∀ t u v, P.gardingForm t u v = L₁ u (P.incVW v))
    (hσ : ∀ v, P.skewForm v (P.ι v) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C * ‖P.incWH u‖ * ‖P.incWH v‖)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (u₀ : H N) {F : ℝ → StrongDual ℝ (W K N)} (hF : MemLp F 2 P.μ) :
    ∃ u : Lp (W K N) 2 P.μ, P.IsWeakSolution u₀ (fun t => F t - L₂ (u t)) u ∧
      ∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 + 2 * (∫ τ in 0..t, ‖spatialLinearizedEnergyMap hK N (u τ)‖
        ^ 2)
        ≤ ‖u₀‖ ^ 2 + 2 * (∫ τ in 0..t, F τ (u τ)) := by
  let Q := spatialFullLinearizedData P L₁ L₂ hP hC hL₂
  have hB (t : ℝ) (u : W K N) (v : V N) :
      Q.gardingForm t u v = L₁ u (P.incVW v) + L₂ u (P.incVW v) := by
    change (L₁ + L₂) u (P.incVW v) = _
    rw [add_apply, add_apply]
  have hD (t : ℝ) (v : V N) : Q.gardingForm t (Q.incVW v) v =
      ‖spatialLinearizedEnergyMap hK N (Q.incVW v)‖ ^ 2 := by
    rw [hB, norm_spatialLinearizedEnergyMap_sq]
    change L₁ (P.incVW v) (P.incVW v) + L₂ (P.incVW v) (P.incVW v) = _
    exact spatialLinearizedEnergy_eq_graphSum hK hsoft L₁ L₂ h₁ h₂ (P.incVW v)
  have hM : ∀ᵐ t ∂Q.μ, ‖Q.gardingForm t‖ ≤ ‖Q.gardingForm 0‖ :=
    ae_of_all _ fun _ => le_rfl
  obtain ⟨u, he, hE⟩ := exists_weak_solution_forwardEnergy Q hσ hF hM
    (spatialLinearizedEnergyMap hK N) hD u₀
  refine ⟨u, ?_, hE⟩
  apply weakSolution_change_form Q P rfl rfl rfl rfl (Lp.memLp u) hF
    (hF.sub (L₂.comp_memLp' (Lp.memLp u))) he
  intro t v
  rw [hP, hB]
  simp only [Pi.sub_apply, Function.comp_apply, sub_apply]
  change _ = _ + ((F t (P.incVW v) - L₂ (u t) (P.incVW v)) - F t (P.incVW v))
  ring

end KineticTheory.Boltzmann.AMUXY.JFA
