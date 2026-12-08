import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.SpatialAdjointLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.TransportForm

/-!
# Transport acting on the physical spatial tests

The framework's weak equation contains the skew transport form `σ(ψ, g)`. For the exact spatial
energy lift `ψ` of a physical test `φ`, this file shows that it equals the physical pairing
`∫ g (v·∇_x φ)`. The key fact is that the spatial energy adjoint commutes with free transport,
because both involve only spatial derivatives and multiplication by `v`.

## Main results

* `schwartzVelocityCoordinate`, `schwartzPhaseTransport`: multiplication by `vᵢ` and free transport
  on Schwartz tests.
* `regularizedToEnergy_schwartzPhaseEnergy`, `regularizedTransport_schwartzPhaseEnergy`: the
  framework inclusion and transport on lifted Schwartz tests.
* `spatialEnergyTestAdjoint_schwartzPhaseTransport`: the adjoint commutes with transport.
* `spatialPhysicalTestLift_transport`: the transport pairing on lifted tests.
-/

open Filter LineDeriv MeasureTheory PDEResLib
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "ιₓ" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
local notation "eₓ" => fun j : Fin 3 => (phaseDirection (Sum.inl j) : Phase)
local notation "S" => 𝓢(Phase, ℝ)

/-- The velocity coordinate `(x, v) ↦ vᵢ` as a continuous linear functional on phase space. -/
private def phaseVelocityCoordinate (i : Fin 3) : Phase →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Multiplication by a velocity coordinate on Schwartz phase tests. -/
def schwartzVelocityCoordinate (i : Fin 3) : S →L[ℝ] S :=
  SchwartzMap.smulLeftCLM ℝ (phaseVelocityCoordinate i)

/-- Pointwise form of multiplication by `vᵢ`. -/
theorem schwartzVelocityCoordinate_apply (i : Fin 3) (f : S) (z : Phase) :
    schwartzVelocityCoordinate i f z = z.2 i * f z :=
  SchwartzMap.smulLeftCLM_apply_apply (phaseVelocityCoordinate i).hasTemperateGrowth f z

/-- Free transport maps Schwartz phase fields continuously into Schwartz fields. -/
def schwartzPhaseTransport : S →L[ℝ] S :=
  ∑ i : Fin 3, (schwartzVelocityCoordinate i).comp (schwartzPhaseDerivative (ιₓ i))

/-- The Schwartz transport map acts by the classical transport differential. -/
theorem schwartzPhaseTransport_apply (f : S) (z : Phase) :
    schwartzPhaseTransport f z = ∑ i : Fin 3, z.2 i * smoothPhaseDerivatives f (ιₓ i) z := by
  simp only [schwartzPhaseTransport, sum_apply, ContinuousLinearMap.comp_apply,
    schwartzVelocityCoordinate_apply, schwartzPhaseDerivative_apply]

/-- The regularized test inclusion preserves the Schwartz field. -/
theorem regularizedToEnergy_schwartzPhaseEnergy {N M : ℕ} {p : A → ℝ} (f : S) :
    regularizedToEnergy N M p
        (schwartzPhaseEnergy (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1) f) =
      schwartzPhaseEnergy (derivativeOrders N M) p f := by
  apply PhaseSobolevSpace.ext_ae
  exact ((regularizedToEnergy_representative _).trans
    (schwartzPhaseEnergy_representative _ _ f)).trans
      (schwartzPhaseEnergy_representative _ _ f).symm

/-- Applying the framework transport operator to a Schwartz field has
the classical Schwartz representative. -/
theorem regularizedTransport_schwartzPhaseEnergy {N M : ℕ} {p : A → ℝ}
    (hp : IsTransportWeight p) (f : S) :
    regularizedTransport hp
        (schwartzPhaseEnergy (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1) f) =
      schwartzPhaseEnergy (derivativeOrders N M) p (schwartzPhaseTransport f) := by
  let u : RegularizedTestSpace N M p :=
    schwartzPhaseEnergy (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1) f
  let v := regularizedToTransport N M p u
  have h₀ : v.representative =ᵐ[volume] smoothPhaseDerivatives f 0 := by
    rw [smoothPhaseDerivatives_zero]
    exact (energyRestriction_representative _ _ u).trans
      (schwartzPhaseEnergy_representative _ _ f)
  have hD := (mem_phaseSobolevGraph_iff _ v.components).mp v.ofGraph.property
  have he (i : Fin 3) : transportComponentRepresentative v (ιₓ i) =ᵐ[volume]
      smoothPhaseDerivatives f (ιₓ i) :=
    hD.ae_eq (smoothPhaseDerivatives_hasWeakDerivatives (f.smooth ⊤)) h₀ _
      (by simpa using add_spatial_mem_derivativeOrders (derivativeOrders N M).zero_mem i)
  apply PhaseSobolevSpace.ext_ae
  filter_upwards [spatialTransport_representative hp v, ae_all_iff.mpr he,
    schwartzPhaseEnergy_representative (derivativeOrders N M) p (schwartzPhaseTransport f)]
    with z hz hdz hsz
  change (spatialTransport hp v).representative z = _
  rw [hsz, hz, transportDerivatives_zero, schwartzPhaseTransport_apply]
  exact Finset.sum_congr rfl (fun i _ => congrArg (z.2 i * ·) (hdz i))

/-- Spatial derivatives commute with multiplication by a velocity coordinate. -/
private theorem spatialDerivative_schwartzVelocityCoordinate (j i : Fin 3) (f : S) :
    ∂_{eₓ j} (schwartzVelocityCoordinate i f) =
      schwartzVelocityCoordinate i (∂_{eₓ j} f) := by
  ext z
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzVelocityCoordinate_apply]
  have hfun : (schwartzVelocityCoordinate i f : Phase → ℝ) =
      (fun z => z.2 i) * (f : Phase → ℝ) := funext (schwartzVelocityCoordinate_apply i f)
  rw [hfun]
  change fderiv ℝ ((phaseVelocityCoordinate i : Phase → ℝ) * (f : Phase → ℝ)) z (eₓ j) = _
  rw [fderiv_mul (phaseVelocityCoordinate i).differentiableAt f.differentiable.differentiableAt]
  simp [phaseVelocityCoordinate, phaseDirection]

/-- Spatial derivatives commute with phase derivatives on Schwartz tests. -/
private theorem spatialDerivative_schwartzPhaseDerivative (j : Fin 3) (a : A) (f : S) :
    ∂_{eₓ j} (schwartzPhaseDerivative a f) =
      schwartzPhaseDerivative a (∂_{eₓ j} f) := by
  have h (b : A) : (∂_{eₓ j} (schwartzPhaseDerivative b f) : S) =
      schwartzPhaseDerivative (b + ιₓ j) f := by
    ext z
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzPhaseDerivative_apply,
      fderiv_smoothPhaseDerivatives (f.smooth ⊤)]
  have hSingle : (∂_{eₓ j} f : S) = schwartzPhaseDerivative (ιₓ j) f := by
    ext z
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzPhaseDerivative_apply]
    simpa only [smoothPhaseDerivatives_zero, zero_add] using
      fderiv_smoothPhaseDerivatives (f.smooth ⊤) 0 (Sum.inl j) z
  rw [h, hSingle]
  have he (l : List (Fin 3 ⊕ Fin 3)) (c : A) :
      schwartzPhaseDerivative (phaseWordIndex l) (schwartzPhaseDerivative c f) =
        schwartzPhaseDerivative (c + phaseWordIndex l) f := by
    induction l generalizing c with
    | nil =>
      ext z
      simp [phaseWordIndex, schwartzPhaseDerivative_apply]
    | cons k l ih =>
      ext z
      rw [schwartzPhaseDerivative_apply, phaseWordIndex, add_comm (Pi.single k 1),
        ← fderiv_smoothPhaseDerivatives ((schwartzPhaseDerivative c f).smooth ⊤),
        ← schwartzPhaseDerivative_apply, ih, schwartzPhaseDerivative_apply,
        fderiv_smoothPhaseDerivatives (f.smooth ⊤), schwartzPhaseDerivative_apply,
        add_assoc]
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a
  rw [← hl, he, add_comm]

/-- Spatial derivatives commute with free transport. -/
private theorem spatialDerivative_schwartzPhaseTransport (j : Fin 3) (f : S) :
    ∂_{eₓ j} (schwartzPhaseTransport f) =
      schwartzPhaseTransport (∂_{eₓ j} f) := by
  change lineDerivOpCLM ℝ S (eₓ j) (schwartzPhaseTransport f) = _
  simp only [schwartzPhaseTransport, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∂_{eₓ j} (schwartzVelocityCoordinate i
    (schwartzPhaseDerivative (ιₓ i) f)) = _
  rw [spatialDerivative_schwartzVelocityCoordinate, spatialDerivative_schwartzPhaseDerivative]

/-- A derivative word with no velocity derivatives consists of spatial directions only. -/
theorem spatialWord_of_velocityOrder_zero (l : List (Fin 3 ⊕ Fin 3))
    (h : velocityOrder (phaseWordIndex l) = 0) :
    ∀ j ∈ l, ∃ i : Fin 3, j = Sum.inl i := by
  intro j hj
  cases j with
  | inl i => exact ⟨i, rfl⟩
  | inr i =>
    have hi : phaseWordIndex l (Sum.inr i) = 0 := by
      have he := (Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin 3 => phaseWordIndex l (Sum.inr j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact Nat.eq_zero_of_le_zero (he.trans (le_of_eq h))
    have hn (l' : List (Fin 3 ⊕ Fin 3)) (hl : Sum.inr i ∈ l') :
        0 < phaseWordIndex l' (Sum.inr i) := by
      induction l' with
      | nil => simp at hl
      | cons j l' ih =>
        rcases List.mem_cons.mp hl with rfl | hl
        · simp [phaseWordIndex]
        · exact (ih hl).trans_le (Nat.le_add_left _ _)
    exact False.elim ((ne_of_gt (hn l hj)) hi)

/-- Purely spatial derivative words commute with free transport. -/
private theorem spatialWord_schwartzPhaseTransport (l : List (Fin 3 ⊕ Fin 3))
    (h : ∀ j ∈ l, ∃ i : Fin 3, j = Sum.inl i) (f : S) :
    schwartzPhaseDerivativeWord l (schwartzPhaseTransport f) =
      schwartzPhaseTransport (schwartzPhaseDerivativeWord l f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨i, rfl⟩ := h j (List.mem_cons_self)
    change ∂_{eₓ i} (schwartzPhaseDerivativeWord l (schwartzPhaseTransport f)) =
      schwartzPhaseTransport (∂_{eₓ i} (schwartzPhaseDerivativeWord l f))
    rw [ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), spatialDerivative_schwartzPhaseTransport]

/-- The spatial energy test adjoint commutes with the free transport differential. -/
theorem spatialEnergyTestAdjoint_schwartzPhaseTransport (N : ℕ) (f : S) :
    phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0) (schwartzPhaseTransport f) =
      schwartzPhaseTransport (phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0) f) := by
  have hWeight (φ : S) : bracketPhaseSchwartz 0 φ = φ := by
    ext z
    simp [bracketPhaseSchwartz_apply, phaseBracketMul]
  simp only [phaseEnergyTestAdjoint, hWeight, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => congrArg ((_ : ℝ) • ·) ?_
  let l := (exists_phaseWordIndex_eq a.val).choose
  have hl := (exists_phaseWordIndex_eq a.val).choose_spec
  have h := spatialWord_of_velocityOrder_zero l
    (hl.symm ▸ Nat.eq_zero_of_le_zero a.property.2)
  change schwartzPhaseDerivativeWord l.reverse
      (schwartzPhaseDerivativeWord l (schwartzPhaseTransport f)) =
    schwartzPhaseTransport (schwartzPhaseDerivativeWord l.reverse (schwartzPhaseDerivativeWord l f))
  rw [spatialWord_schwartzPhaseTransport l h,
    spatialWord_schwartzPhaseTransport l.reverse (fun j hj => h j (List.mem_reverse.mp hj))]

/-- Lifted spatial tests recover the physical transport pairing for
every solution in the spatial energy space. -/
theorem spatialPhysicalTestLift_transport (N : ℕ) (φ : S)
    (u : PhaseSobolevSpace (derivativeOrders N 0)
      (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0)))
    (σ : RegularizedTestSpace N 0 (fun _ => 0) →L[ℝ]
      PhaseSobolevSpace (derivativeOrders N 0)
        (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0)) →L[ℝ] ℝ)
    (hσ : ∀ v w, -σ v (regularizedToEnergy N 0 (fun _ => 0) w) =
      ⟪regularizedTransport isTransportWeight_spatial w, regularizedToEnergy N 0 (fun _ => 0) v⟫) :
    σ (schwartzPhaseEnergy (derivativeOrders (N + 1) 1) (fun _ => (0 : ℝ) + 1)
      (spatialPhysicalTestLift N φ)) u = ∫ z, u.representative z * schwartzPhaseTransport φ z := by
  rw [regularizedSpatialTransportForm_apply (fun _ _ _ => le_rfl) isTransportWeight_spatial σ hσ,
    real_inner_comm]
  change ⟪u, regularizedTransport isTransportWeight_spatial (schwartzPhaseEnergy
    (derivativeOrders (N + 1) (0 + 1)) (fun _ => (0 : ℝ) + 1) (spatialPhysicalTestLift N φ))⟫ = _
  rw [regularizedTransport_schwartzPhaseEnergy, inner_schwartzPhaseEnergy_eq_integral
    (fun _ _ => le_rfl), spatialEnergyTestAdjoint_schwartzPhaseTransport,
    spatialPhysicalTestLift_adjoint]

end KineticTheory.Boltzmann.AMUXY.JFA
