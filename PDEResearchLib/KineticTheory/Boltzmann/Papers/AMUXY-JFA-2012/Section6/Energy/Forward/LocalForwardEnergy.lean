import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.SpatialForward
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.SpatialUniqueness

/-!
# Retaining the forward estimate for the actual nonlinear solution

The local nonlinear solution of Section 5.2 is produced by the frozen iteration, while the forward
energy inequality is proved for the viscosity-limit solution of a linear problem. This file shows
that both give the same field: freeze the nonlinear source at the iteration limit, solve the
resulting linear problem with the full linearized operator by the viscosity limit, and use
uniqueness in the weaker triple (`SpatialUniqueness`). Hence the forward inequality, the integrated
form of (6.10), holds for the solution of Theorem 5.5.

## Main results

* `spatialNonlinearSolution_forwardEnergy`: the forward inequality for the iteration's solution.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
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

/-- The skew transport form of the spatial frozen data vanishes on the diagonal, because the spatial
energy has no velocity derivatives and `v·∇_x` is antisymmetric. -/
private theorem spatial_skew_diagonal_eq_zero {K : CollisionKernel 3} {N : ℕ}
    (P : LinearEvolutionData (V N) (W K N) (H N))
    (hTest : P.ι = regularizedToEnergy N 0 (fun _ => 0))
    (hSkew : ∀ v z, -P.skewForm v (P.ι z) =
      ⟪regularizedTransport isTransportWeight_spatial z, P.ι v⟫) (v : V N) :
    P.skewForm v (P.ι v) = 0 := by
  have h := abs_inner_spatialTransport_le_min isTransportWeight_spatial
    (regularizedToTransport N 0 (fun _ => 0) v)
  rw [transportToEnergy_regularizedToTransport] at h
  change |⟪regularizedTransport isTransportWeight_spatial v,
    regularizedToEnergy N 0 (fun _ => 0) v⟫| ≤ _ at h
  simp only [min_zero, Nat.cast_zero, mul_zero] at h
  rw [← hTest, ← hSkew, abs_neg, zero_mul, abs_nonpos_iff] at h
  exact h

/-- If `f − g` and `g` are in time `L²`, so is `f`. -/
private theorem memLp_of_difference {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f g : ℝ → E} (h : MemLp (f - g) 2 μ)
    (hg : MemLp g 2 μ) : MemLp f 2 μ := by
  simpa only [sub_add_cancel] using h.add hg

/-- The forward energy inequality is preserved under almost everywhere equality in time of the
solution. -/
private theorem forwardEnergy_congr_ae {E F : Type*} [NormedAddCommGroup F]
    {T : ℝ} {u v : ℝ → E} (h : u =ᵐ[volume.restrict (Ioo 0 T)] v) (A : E → F)
    (D S : ℝ → E → ℝ) {a : ℝ}
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖A (v t)‖ ^ 2 + 2 * (∫ τ in 0..t, D τ (v τ)) ≤ a + 2 * (∫ τ in 0..t, S τ (v τ))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖A (u t)‖ ^ 2 + 2 * (∫ τ in 0..t, D τ (u τ)) ≤ a + 2 * (∫ τ in 0..t, S τ (u τ)) := by
  filter_upwards [h, hv, ae_restrict_mem measurableSet_Ioo] with t ht hEst hI
  have hμ : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioc_subset_Ioo_right hI.2) le_rfl
  have hAE : ∀ᵐ s ∂volume.restrict (Ioc 0 t), u s = v s := ae_mono hμ h
  have hInt (G : ℝ → E → ℝ) : (∫ s in 0..t, G s (u s)) = ∫ s in 0..t, G s (v s) := by
    simp only [intervalIntegral.integral_of_le hI.1.le]
    exact integral_congr_ae (hAE.mono fun s hs => congrArg (G s) hs)
  rwa [ht, hInt D, hInt S]

/-- Both constructions of the local solution give the same field when
the nonlinear source is fixed at the nonlinear limit. The forward
inequality therefore holds for the solution produced by the iteration. -/
theorem spatialNonlinearSolution_forwardEnergy
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 1 ≤ N)
    (P : LinearEvolutionData (V N) (W K N) (H N)) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    {C : ℝ} (hC : 0 ≤ C)
    (hL₂ : ∀ u v, ‖L₂ u v‖ ≤ C * ‖u.toEnergy‖ * ‖v.toEnergy‖)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u) :
    ∀ᵐ t ∂P.μ, ‖(u t).toEnergy‖ ^ 2 +
        2 * (∫ τ in 0..t, ‖spatialLinearizedEnergyMap hK N (u τ)‖ ^ 2) ≤
      ‖u₀‖ ^ 2 + 2 * (∫ τ in 0..t, Γ (u τ) (u τ) (u τ)) := by
  let F (t : ℝ) : StrongDual ℝ (W K N) := Γ (u t) (u t)
  have hForm (t : ℝ) (g : W K N) (v : V N) : P.gardingForm t g v = L₁ g (P.incVW v) := by
    rw [hP.form_eq]
    simp only [Pi.zero_apply, map_zero, zero_apply, sub_zero]
  have hC₂ (f g : W K N) : ‖L₂ f g‖ ≤ C * ‖P.incWH f‖ * ‖P.incWH g‖ := by
    rw [hP.inc_eq]
    exact hL₂ f g
  have hL₂m : MemLp (fun t => L₂ (u t)) 2 P.μ := L₂.comp_memLp' hu
  have hF₂ : MemLp F 2 P.μ :=
    memLp_of_difference (f := F) (g := fun t => L₂ (u t)) hF hL₂m
  obtain ⟨v, hv, hE⟩ := exists_spatialFullLinearizedSolution hK hsoft P L₁ L₂
    hForm (spatial_skew_diagonal_eq_zero P hP.test_eq hP.skew_eq) hC hC₂ h₁ h₂ u₀ hF₂
  let Q := spatialFullLinearizedData P L₁ L₂ hForm hC hC₂
  have hB (t : ℝ) (f : W K N) (g : V N) :
      Q.gardingForm t f g = L₁ f (Q.incVW g) + L₂ f (Q.incVW g) := by
    change (L₁ + L₂) f (P.incVW g) = _
    rw [add_apply, add_apply]
    rfl
  have hTransfer {g : ℝ → W K N} (hg : MemLp g 2 P.μ)
      (he : P.IsWeakSolution u₀ (fun t => F t - L₂ (g t)) g) :
      Q.IsWeakSolution u₀ F g := by
    apply weakSolution_change_form P Q rfl rfl rfl rfl hg
      (hF₂.sub (L₂.comp_memLp' hg)) hF₂ he
    intro t z
    rw [hB, hForm, show Q.incVW = P.incVW from rfl]
    simp only [Pi.sub_apply, Function.comp_apply, sub_apply]
    change _ = L₁ (g t) (P.incVW z) + (F t (P.incVW z) -
      (F t (P.incVW z) - L₂ (g t) (P.incVW z)))
    ring
  have he := spatialFullLinearized_ae_unique hK hsoft hγ hN Q hP.inc_eq hP.test_eq
    hP.skew_eq L₁ L₂ hB h₁ h₂ hu (Lp.memLp v) (hTransfer hu hSol) (hTransfer (Lp.memLp v) hv)
  rw [← hP.inc_eq]
  exact forwardEnergy_congr_ae he P.incWH
    (fun _ z => ‖spatialLinearizedEnergyMap hK N z‖ ^ 2) (fun t z => F t z) hE

end KineticTheory.Boltzmann.AMUXY.JFA
