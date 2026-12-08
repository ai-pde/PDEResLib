import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.TransportForm
/-! # Fixed-weight spaces for AMUXY AA 2011, Sections 1 and 3 -/
open PDEResLib
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
/-- The paper's energy space with the derivative-sum norm, at integer order.
Every component has the same polynomial velocity weight. -/
abbrev FixedEnergy (N : ℕ) (ℓ : ℝ) :=
  PhaseSobolevSpace (derivativeOrders N N) (fun _ => w ℓ)
/-- The intersection of fixed-weight energy with the collision graph
`B^N_ℓ` in Section 3. -/
abbrev FixedDissipation (K : CollisionKernel 3) (N : ℕ) (ℓ : ℝ) :=
  PhaseDissipationSpace K (derivativeOrders N N) (fun _ => w ℓ)
/-- The auxiliary weight increment suffices both for transport and for
the upper bound in Proposition 2.2. -/
def fixedTestShift (s γ : ℝ) : ℝ := max 1 (s + γ / 2)
/-- A common test domain with one extra derivative and the additional
velocity weight needed by transport and the collision form. -/
abbrev FixedTest (N : ℕ) (ℓ s γ : ℝ) :=
  FixedEnergy (N + 1) (ℓ + fixedTestShift s γ)
/-- The map that forgets the extra test orders and velocity weight. -/
def fixedTestToEnergy (N : ℕ) (ℓ s γ : ℝ) :
    FixedTest N ℓ s γ →L[ℝ] FixedEnergy N ℓ :=
  energyRestriction
    (fun _ ha => ⟨ha.1.trans (Nat.le_succ _), ha.2.trans (Nat.le_succ _)⟩)
    (fun _ _ => le_add_of_nonneg_right ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)))
/-- The fixed-weight test inclusion keeps its physical representative. -/
theorem fixedTestToEnergy_representative (N : ℕ) (ℓ s γ : ℝ) (v : FixedTest N ℓ s γ) :
    (fixedTestToEnergy N ℓ s γ v).representative =ᵐ[volume] v.representative := by
  unfold fixedTestToEnergy
  exact energyRestriction_representative _ _ v
/-- The enlarged test space restricts to the transport test space of Part I. -/
def fixedTestToRegularized (N : ℕ) (ℓ s γ : ℝ) :
    FixedTest N ℓ s γ →L[ℝ] RegularizedTestSpace N N (fun _ => ℓ) :=
  energyRestriction (fun _ ha => ha) (fun _ _ => add_le_add_right (le_max_left _ _) ℓ)
/-- Both restrictions preserve the same physical field. -/
private theorem regularizedToEnergy_fixedTestToRegularized (N : ℕ) (ℓ s γ : ℝ)
    (v : FixedTest N ℓ s γ) :
    regularizedToEnergy N N (fun _ => ℓ) (fixedTestToRegularized N ℓ s γ v) =
      fixedTestToEnergy N ℓ s γ v := by
  apply PhaseSobolevSpace.ext_ae
  have h : (fixedTestToRegularized N ℓ s γ v).representative =ᵐ[volume] v.representative := by
    unfold fixedTestToRegularized
    exact energyRestriction_representative _ _ v
  exact ((regularizedToEnergy_representative _).trans h).trans
    (fixedTestToEnergy_representative N ℓ s γ v).symm
/-- Multiplication by velocity times the spatial gradient is bounded from
the auxiliary test space into the fixed-weight pivot. -/
def fixedTransport (N : ℕ) (ℓ s γ : ℝ) :
    FixedTest N ℓ s γ →L[ℝ] FixedEnergy N ℓ :=
  (regularizedTransport (N := N) (M := N)
    (show IsTransportWeight (fun _ => ℓ) from ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩)).comp
      (fixedTestToRegularized N ℓ s γ)
/-- The adjoint transport form satisfies the quasi-skew bound of the
frozen equation in Theorem 3.5. -/
theorem exists_fixedTransportForm (N : ℕ) (ℓ s γ : ℝ) :
    ∃ σ : FixedTest N ℓ s γ →L[ℝ] FixedEnergy N ℓ →L[ℝ] ℝ,
      (∀ v, |σ v (fixedTestToEnergy N ℓ s γ v)| ≤
        frozenTransportBound N N * ‖fixedTestToEnergy N ℓ s γ v‖ ^ 2) ∧
      ∀ v u, -σ v (fixedTestToEnergy N ℓ s γ u) =
        ⟪fixedTransport N ℓ s γ u, fixedTestToEnergy N ℓ s γ v⟫ := by
  have ht : IsTransportWeight (fun _ => ℓ) := ⟨fun _ _ => rfl, fun _ _ _ => le_rfl⟩
  obtain ⟨σ, hdiag, hskew⟩ := exists_regularizedTransportForm (N := N) (M := N)
    antitone_const ht
  refine ⟨σ.comp (fixedTestToRegularized N ℓ s γ), ?_, ?_⟩
  · intro v
    simpa only [ContinuousLinearMap.comp_apply, regularizedToEnergy_fixedTestToRegularized]
      using hdiag (fixedTestToRegularized N ℓ s γ v)
  · intro v u
    simpa only [fixedTransport, ContinuousLinearMap.comp_apply,
      regularizedToEnergy_fixedTestToRegularized] using
      hskew (fixedTestToRegularized N ℓ s γ v) (fixedTestToRegularized N ℓ s γ u)
/-- The test inclusion is injective because it preserves the field. -/
theorem fixedTestToEnergy_injective (N : ℕ) (ℓ s γ : ℝ) :
    Function.Injective (fixedTestToEnergy N ℓ s γ) := by
  intro u v huv
  apply PhaseSobolevSpace.ext_ae
  exact (fixedTestToEnergy_representative N ℓ s γ u).symm.trans
    (huv ▸ fixedTestToEnergy_representative N ℓ s γ v)
/-- The test range contains the compact smooth pivot core. -/
theorem denseRange_fixedTestToEnergy (N : ℕ) (ℓ s γ : ℝ) :
    DenseRange (fixedTestToEnergy N ℓ s γ) := by
  let core := smoothEnergyLinear (derivativeOrders N N) (fun _ => ℓ)
  apply (denseRange_smoothEnergyLinear (derivativeOrders N N) antitone_const :
    DenseRange core).mono
  rintro _ ⟨φ, rfl⟩
  let v := smoothEnergyLinear (derivativeOrders (N + 1) (N + 1))
    (fun _ => ℓ + fixedTestShift s γ) φ
  refine ⟨v, PhaseSobolevSpace.ext_ae ?_⟩
  exact ((fixedTestToEnergy_representative N ℓ s γ v).trans (smoothEnergyLinear_spec _ _ φ).1)
    |>.trans (smoothEnergyLinear_spec _ _ φ).1.symm
end KineticTheory.Boltzmann.AMUXY.AA
