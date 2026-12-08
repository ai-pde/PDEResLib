import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.SmoothEnergyCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.MixedFormExtension

/-!
# Linearized forms on the spatial Sobolev graph, §5.2

The energy estimate (5.6) of Section 5.2 (p. 988) uses, on `H^N_x L²_v`, the coercivity (4.2) of
`L₁` applied to each `∂^α_x g` and Proposition 4.4 for `∂^α_x L₂ f`. Since `L₁` and `L₂` act only in
velocity, both are sums over the spatial derivative coordinates of the undifferentiated forms. This
file builds the two summed forms on the spatial dissipation graph.

## Main results

* `plainComponent_smoothSpatial`: the plain component of a smooth input is its spatial derivative.
* `IsPowerLawNonCutoff.exists_spatialParticleEnergyForm`: the first linearized form, with the
  diagonal coercivity of §5.2.
* `IsPowerLawNonCutoff.exists_spatialMixedEnergyForm`: the second linearized form, bounded by the
  ordinary energy norms of both inputs (Proposition 4.4).
-/

open MeasureTheory PDEResLib
open scoped ContDiff

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "D" => phaseCollisionNorm
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0)
  (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))

/-- The energy norm of a plain component is the norm of the corresponding coordinate. -/
private theorem norm_plainComponent_sq {K : CollisionKernel 3} {I : PhaseDerivativeSet 3 3}
    {wt : PhaseWeight 3 3} (u : PhaseDissipationSpace K I wt) (a : Ix I) :
    ‖(u.plainComponent a).toEnergy‖ ^ 2 = ‖u.toEnergy.components a‖ ^ 2 := by
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  rw [PhaseSobolevSpace.norm_sq]
  exact Finset.sum_eq_single i
    (fun j _ hj =>
          False.elim (hj (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders j.property))))
    (by simp)

/-- The collision norm of a plain component is the norm of the corresponding dissipation coordinate.
-/
private theorem collisionNorm_plainComponent_sq {K : CollisionKernel 3}
    {I : PhaseDerivativeSet 3 3} {wt : PhaseWeight 3 3}
    (u : PhaseDissipationSpace K I wt) (a : Ix I) :
    D (u.plainComponent a) ^ 2 = ‖u.coordinates.snd a‖ ^ 2 := by
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  rw [phaseCollisionNorm, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_eq_single i
    (fun j _ hj =>
          False.elim (hj (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders j.property))))
    (by simp)

/-- For a smooth input, the plain component of index `α` is the smooth graph element of the
classical derivative `∂^α_x f`. -/
theorem plainComponent_smoothSpatial {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {N : ℕ} (a : Ix (derivativeOrders N 0)) (f : S) :
    (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f).plainComponent a =
      hK.smoothGraphLinear 0 0 0 (smoothCollisionCoreDerivative a.val f) := by
  let u := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  apply PhaseDissipationSpace.toEnergy_injective
  apply PhaseSobolevSpace.ext_ae
  rw [← plainCollisionGraph_component_eq (u.plainComponent a) i]
  change ⇑(u.toEnergy.components a) =ᵐ[volume] _
  rw [IsPowerLawNonCutoff.smoothDissipationLinear_toEnergy]
  have he := (smoothEnergyLinear_spec (derivativeOrders N 0) (fun _ => 0) f).2 a
  have h₀ : phaseBracketMul 0 (smoothPhaseDerivatives f a.val) =
      (smoothCollisionCoreDerivative a.val f : Phase → ℝ) := by
    funext z
    simp [phaseBracketMul, smoothCollisionCoreDerivative]
  rw [h₀] at he
  exact he.trans (hK.smoothGraphLinear_spec 0 0 0 _).1.symm

/-- The sum over spatial derivative coordinates `α` of a bilinear form `F` on the plain graph,
evaluated on the components `∂^α_x u` and `∂^α_x v`. -/
private def sumSpatialForm {K : CollisionKernel 3} {N : ℕ}
    (F : PlainCollisionGraph K →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ) :
    W K N →L[ℝ] W K N →L[ℝ] ℝ :=
  ∑ a : Ix (derivativeOrders N 0),
    (((ContinuousLinearMap.compL ℝ (W K N) (PlainCollisionGraph K) ℝ).flip
      (PhaseDissipationSpace.plainComponentCLM a)).comp
      (F.comp (PhaseDissipationSpace.plainComponentCLM a)))

/-- Evaluation of `sumSpatialForm` as a finite sum. -/
private theorem sumSpatialForm_apply {K : CollisionKernel 3} {N : ℕ}
    (F : PlainCollisionGraph K →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ) (u v : W K N) :
    sumSpatialForm F u v = ∑ a : Ix (derivativeOrders N 0),
      F (u.plainComponent a) (v.plainComponent a) := by
  simp only [sumSpatialForm, sum_apply]
  rfl

/-- With no derivatives and zero weight, the energy component of a fixed-input form is minus the
undifferentiated velocity pairing. -/
private theorem zeroEnergyComponentCore
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (side : FixedCollisionInput) (f h : S) :
    side.energyComponentCore hK (0 : PhaseMultiIndex 3 3) 0 f h = -side.pairing K [] [] f h := by
  rw [FixedCollisionInput.energyComponentCore_apply]
  simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul, smoothPhaseDerivatives_zero,
    mul_zero]
  congr
  funext z
  simp [phaseBracketMul]

/-- The first-linearized spatial form obeys the diagonal coercivity
estimate of §5.2, with the phase collision energy in every coordinate. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialParticleEnergyForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : W K N →L[ℝ] W K N →L[ℝ] ℝ,
      (∀ u, (1 / 20 : ℝ) * D u ^ 2 - C * ‖u.toEnergy‖ ^ 2 ≤ F u u) ∧
      ∀ f h : S, F (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f)
        (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) h) =
        ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
          (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val) := by
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  obtain ⟨C, hC, F, hD, hCore⟩ := hK.exists_particleEnergyComponentForm hsoft
    (ρ := 0) (ℓ := 0) (by norm_num) (by norm_num) i
  have hDiag (u : PlainCollisionGraph K) :
      (1 / 20 : ℝ) * D u ^ 2 - C * ‖u.toEnergy‖ ^ 2 ≤ F u u := by
    have he : D u ^ 2 = ‖u.coordinates.snd i‖ ^ 2 := by
      rw [phaseCollisionNorm, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_eq_single i
        (fun j _ hj =>
          False.elim (hj (Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders j.property))))
        (by simp)
    rw [he]
    exact hD u
  refine ⟨C, hC, sumSpatialForm F, ?_, ?_⟩
  · intro u
    rw [sumSpatialForm_apply]
    have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => hDiag (u.plainComponent a)
    simp_rw [collisionNorm_plainComponent_sq, norm_plainComponent_sq] at h
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← PiLp.norm_sq_eq_of_L2, ← u.toEnergy.norm_sq] at h
    exact h
  · intro f h
    rw [sumSpatialForm_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [plainComponent_smoothSpatial, hCore, i, zero_mul, zeroEnergyComponentCore]
    rfl

/-- The spatial version of the second-linearized estimate uses the
ordinary energy norms at both inputs. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_spatialMixedEnergyForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : W K N →L[ℝ] W K N →L[ℝ] ℝ,
      (∀ u v, ‖F u v‖ ≤ C * ‖u.toEnergy‖ * ‖v.toEnergy‖) ∧
      ∀ f h : S, F (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) f)
        (hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0) h) =
        ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
          (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val) := by
  let i : Ix (derivativeOrders 0 0) := ⟨0, (derivativeOrders 0 0).zero_mem⟩
  obtain ⟨C, hC, F, hBound, hCore⟩ := hK.exists_mixedEnergyComponentForm hsoft
    (ρ := 0) (ℓ := 0) (by norm_num) (by norm_num) i
  let Kₙ : ℝ := Fintype.card (Ix (derivativeOrders N 0))
  refine ⟨Kₙ * C, by positivity, sumSpatialForm F, ?_, ?_⟩
  · intro u v
    rw [sumSpatialForm_apply]
    have hComp (z : W K N) (a : Ix (derivativeOrders N 0)) :
        ‖(z.plainComponent a).toEnergy‖ ≤ ‖z.toEnergy‖ :=
      le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
        ((norm_plainComponent_sq z a).trans_le
          (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z.toEnergy.components a) 2))
    calc
      _ ≤ ∑ _a : Ix (derivativeOrders N 0), C * ‖u.toEnergy‖ * ‖v.toEnergy‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (hBound _ _).trans
          (by gcongr <;> apply hComp))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Kₙ, mul_assoc]
  · intro f h
    rw [sumSpatialForm_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [plainComponent_smoothSpatial, hCore, i, zero_mul, zeroEnergyComponentCore]
    rfl

end KineticTheory.Boltzmann.AMUXY.JFA
