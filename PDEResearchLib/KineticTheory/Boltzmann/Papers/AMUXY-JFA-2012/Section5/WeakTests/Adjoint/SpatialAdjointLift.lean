import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.EnergyTestAdjoint

/-!
# Exact physical test lifting in the spatial Sobolev energy

For the spatial energy space `H^N_x L²_v`, every physical Schwartz test `φ` is exactly the
differential adjoint `A* ψ` of a Schwartz test `ψ`, namely `ψ = A⁻¹ φ` from `InverseSymbol`. Hence
`(u, ψ)_{H^N_x L²_v} = ∫ u φ` for every energy element `u`. This identity converts the weak equation
of the frozen problem in §5.2 into the paper's physical weak equation. The Fourier argument works
with complex Schwartz functions on the Hilbert product space and returns to real tests at the end.

## Main results

* `spatialPhysicalTestLift`: the lift `ψ = A⁻¹ φ`.
* `spatialPhysicalTestLift_adjoint`: `A* ψ = φ`.
* `inner_spatialPhysicalTestLift`: `(u, ψ)_H = ∫ u φ`.
-/

open FourierTransform LineDeriv MeasureTheory PDEResLib
open scoped FourierTransform LineDeriv RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "X" => PhaseSpace 3 3
local notation "S" => 𝓢(X, ℝ)
local notation "C" => 𝓢(HilbertPhase, ℂ)

/-- The identification of the phase space `ℝ³ × ℝ³` with its Hilbert (`L²` product) version, on
which the Fourier transform is defined. -/
private def phaseHilbertEquiv : X ≃L[ℝ] HilbertPhase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

/-- The real part of a complex Schwartz function on the Hilbert phase space, transported to the
phase space. -/
private def realPhase : C →L[ℝ] S :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ phaseHilbertEquiv).comp
    (SchwartzMap.postcompCLM Complex.reCLM)

/-- A real Schwartz phase test viewed as a complex Schwartz function on the Hilbert phase space. -/
private def complexHilbertPhase : S →L[ℝ] C :=
  (SchwartzMap.postcompCLM Complex.ofRealCLM).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ phaseHilbertEquiv.symm)

/-- Going to the complex Hilbert version and back is the identity on real tests. -/
private theorem realPhase_complexHilbertPhase (f : S) :
    realPhase (complexHilbertPhase f) = f := by
  ext z
  change Complex.re (Complex.ofReal (f (phaseHilbertEquiv.symm (phaseHilbertEquiv z)))) = f z
  rw [Complex.ofReal_re, ContinuousLinearEquiv.symm_apply_apply]

/-- Apply a word of phase coordinate derivatives to a complex Schwartz function on the Hilbert phase
space. -/
private def hilbertPhaseDerivativeWord (l : List (Fin 3 ⊕ Fin 3)) (f : C) : C :=
  l.foldr (fun i g => ∂_{phaseHilbertEquiv (phaseDirection i)} g) f

/-- The spatial Fourier axis `j` is the image of the spatial phase direction `j`. -/
private theorem spatialAxis_eq_phaseDirection (j : Fin 3) :
    spatialAxis j = phaseHilbertEquiv (phaseDirection (.inl j)) := by
  simp [spatialAxis, phaseHilbertEquiv, phaseDirection, EuclideanSpace.basisFun_apply]

/-- Taking real parts commutes with derivative words. -/
private theorem realPhase_schwartzPhaseDerivativeWord (l : List (Fin 3 ⊕ Fin 3)) (f : C) :
    realPhase (hilbertPhaseDerivativeWord l f) = schwartzPhaseDerivativeWord l (realPhase f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change realPhase (∂_{phaseHilbertEquiv (phaseDirection i)} (hilbertPhaseDerivativeWord l f)) =
      ∂_{phaseDirection i} (schwartzPhaseDerivativeWord l (realPhase f))
    rw [← ih]
    ext z
    simp only [realPhase, ContinuousLinearMap.comp_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hg := (hilbertPhaseDerivativeWord l f).differentiable
    exact (congrArg (fun L : X →L[ℝ] ℝ => L (phaseDirection i))
      (Complex.reCLM.hasFDerivAt.comp z
        ((hg (phaseHilbertEquiv z)).hasFDerivAt.comp z
          phaseHilbertEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv).symm

/-- The Fourier transform of a purely spatial derivative word multiplies by `∏ⱼ (2πi ξⱼ)^{αⱼ}`. -/
private theorem fourier_hilbertPhaseDerivativeWord (l : List (Fin 3 ⊕ Fin 3)) (f : C)
    (h : velocityOrder (phaseWordIndex l) = 0) (ξ : HilbertPhase) :
    𝓕 (hilbertPhaseDerivativeWord l f) ξ =
      (∏ j : Fin 3, (2 * Real.pi * Complex.I * (spatialFrequency j ξ : ℂ)) ^
        phaseWordIndex l (Sum.inl j)) * 𝓕 f ξ := by
  induction l with
  | nil => simp [hilbertPhaseDerivativeWord, phaseWordIndex]
  | cons j l ih =>
    have hv : velocityOrder (phaseWordIndex l) ≤ velocityOrder (phaseWordIndex (j :: l)) :=
      velocityOrder_mono (le_add_of_nonneg_left (show 0 ≤ Pi.single j 1 from fun _ => Nat.zero_le _))
    replace hv : velocityOrder (phaseWordIndex l) = 0 := Nat.eq_zero_of_le_zero (h ▸ hv)
    cases j with
    | inr j =>
      have h' := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => phaseWordIndex (Sum.inr j :: l) (Sum.inr i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      change _ ≤ velocityOrder (phaseWordIndex (Sum.inr j :: l)) at h'
      rw [h] at h'
      simp only [phaseWordIndex, Pi.add_apply, Pi.single_eq_same] at h'
      omega
    | inl j =>
      have h1 := fourier_spatialAxis_iterate j 1 (hilbertPhaseDerivativeWord l f) ξ
      simp only [Function.iterate_one, pow_one, spatialAxis_eq_phaseDirection] at h1
      change (𝓕 (∂_{phaseHilbertEquiv (phaseDirection (Sum.inl j))}
        (hilbertPhaseDerivativeWord l f))) ξ = _
      rw [h1, ih hv]
      simp only [phaseWordIndex, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      have he : (∏ i : Fin 3, (2 * Real.pi * Complex.I * (spatialFrequency i ξ : ℂ)) ^
          (Pi.single (Sum.inl j) 1 : A) (Sum.inl i)) =
            2 * Real.pi * Complex.I * (spatialFrequency j ξ : ℂ) := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      rw [he]
      ring

/-- One exact Schwartz lift of a physical test for the spatial
Sobolev energy. -/
def spatialPhysicalTestLift (N : ℕ) : S →L[ℝ] S :=
  realPhase.comp (((spatialEnergyInverse N).restrictScalars ℝ).comp complexHilbertPhase)

/-- The weight `⟨v⟩⁰` acts as the identity on Schwartz tests. -/
private theorem bracketPhaseSchwartz_zero (φ : S) : bracketPhaseSchwartz 0 φ = φ := by
  ext z
  have h := congrFun (bracketPhaseSchwartz_apply 0 φ) z
  simpa only [phaseBracketMul, Real.rpow_zero, one_mul] using h

/-- On the spatial index set with zero weights, the differential adjoint of the energy operator is
the spatial energy operator. -/
private theorem phaseEnergyTestAdjoint_spatial_eq (N : ℕ) (f : C) :
    phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0) (realPhase f) =
      realPhase (spatialEnergyOperator N f) := by
  unfold phaseEnergyTestAdjoint spatialEnergyOperator
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let l := (exists_phaseWordIndex_eq a.val).choose
  have hl : phaseWordIndex l = a.val := (exists_phaseWordIndex_eq a.val).choose_spec
  have hrev : phaseWordIndex l.reverse = a.val := (phaseWordIndex_reverse l).trans hl
  have hv : velocityOrder a.val = 0 := Nat.eq_zero_of_le_zero a.property.2
  have hOrder : (∑ j, a.val j) = ∑ j : Fin 3, a.val (Sum.inl j) := by
    rw [Fintype.sum_sum_type, show (∑ j : Fin 3, a.val (Sum.inr j)) = 0 from hv, add_zero]
  rw [bracketPhaseSchwartz_zero, bracketPhaseSchwartz_zero]
  change (-1 : ℝ) ^ (∑ i, a.val i) • schwartzPhaseDerivativeWord l.reverse
    (schwartzPhaseDerivativeWord l (realPhase f)) = _
  rw [← realPhase_schwartzPhaseDerivativeWord, ← realPhase_schwartzPhaseDerivativeWord,
    ← map_smul]
  congr 1
  have hf : 𝓕 (((-1 : ℝ) ^ (∑ i, a.val i)) • hilbertPhaseDerivativeWord l.reverse
      (hilbertPhaseDerivativeWord l f)) = 𝓕 (signedSpatialTerm a.val f) := by
    have hScalar : ((-1 : ℝ) ^ (∑ i, a.val i)) • hilbertPhaseDerivativeWord l.reverse
        (hilbertPhaseDerivativeWord l f) =
        ((-1 : ℂ) ^ (∑ i, a.val i)) • hilbertPhaseDerivativeWord l.reverse
          (hilbertPhaseDerivativeWord l f) := by
      ext ξ
      simp [Complex.real_smul]
    rw [hScalar]
    ext ξ
    unfold signedSpatialTerm
    change (fourierCLM ℂ C (_ • hilbertPhaseDerivativeWord l.reverse
      (hilbertPhaseDerivativeWord l f))) ξ =
        (fourierCLM ℂ C (_ • spatialSchwartzDerivative _ (spatialSchwartzDerivative _ f))) ξ
    rw [map_smul, map_smul]
    simp only [smul_apply, smul_eq_mul, fourierCLM_apply]
    rw [fourier_hilbertPhaseDerivativeWord l.reverse _ (hrev.symm ▸ hv),
      fourier_hilbertPhaseDerivativeWord l _ (hl.symm ▸ hv), hrev, hl, hOrder,
      fourier_spatialSchwartzDerivative, fourier_spatialSchwartzDerivative]
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg (fun g : C => 𝓕⁻ g) hf

/-- The spatial differential adjoint sends the lifted test to the physical test. -/
theorem spatialPhysicalTestLift_adjoint (N : ℕ) (φ : S) :
    phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0) (spatialPhysicalTestLift N φ) = φ := by
  change phaseEnergyTestAdjoint (derivativeOrders N 0) (fun _ => 0)
    (realPhase (spatialEnergyInverse N (complexHilbertPhase φ))) = φ
  rw [phaseEnergyTestAdjoint_spatial_eq, spatialEnergyOperator_inverse, realPhase_complexHilbertPhase]

/-- Energy-space testing against the lift agrees with ordinary testing
against the original Schwartz test. -/
theorem inner_spatialPhysicalTestLift (N : ℕ) (φ : S)
    (u : PhaseSobolevSpace (derivativeOrders N 0)
      (ContinuousWeight.bracketRpow (Vel 3) ∘ (fun _ => 0))) :
    ⟪u, schwartzPhaseEnergy (derivativeOrders N 0) (fun _ => 0) (spatialPhysicalTestLift N φ)⟫ =
      ∫ z, u.representative z * φ z := by
  rw [inner_schwartzPhaseEnergy_eq_integral (fun _ _ => le_rfl), spatialPhysicalTestLift_adjoint]

end KineticTheory.Boltzmann.AMUXY.JFA
