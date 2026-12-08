import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.LowerEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.PhaseSignPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # Applying the lower-weight time derivative to uniqueness for (S1) -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial lower correction subtracts the localized pivot pairing from the collision
pairing with the Maxwellian state. -/
private theorem polynomialLowerCorrection_apply {K : CollisionKernel 3}
    {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (R : ℕ) (M : ℝ) (p : WeightedJet 0 m₀ k)
    (u : Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s (w + γ / 2)) 2 μ) :
    let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
    let J := lowerPhaseEnergyComponent (s := s) he
    let G := lowerBackgroundComponent (s := 0) hd
    let C := integrateVelocityForm μ Q.pairing
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk p)
    polynomialLowerCorrection hs hγ Q hd he hw hk R M p u =
      C (G p) (J (maxwellianState s m₀ (k + γ / 2))) u -
        M * H.j (lowerRealPhasePivot hw z) u := rfl

/-- Assume `a + c ≤ B`, `b = 0`, `0 ≤ M`, and `0 ≤ d`. Then `a - b + (c - M * d)` is bounded above
by `B`. -/
private theorem homogeneous_difference_diagonal_le
    {a b c d M B : ℝ} (hB : a + c ≤ B) (hb : b = 0)
    (hM : 0 ≤ M) (hd : 0 ≤ d) :
    a - b + (c - M * d) ≤ B := by
  rw [hb, sub_zero]
  linarith only [hB, mul_nonneg hM hd]

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Use the lower Gelfand-time-derivative hypothesis in Step D3. The
transport term vanishes in the pivot and the localization has a
nonpositive diagonal. Thus only the collision diagonal enters Grönwall. -/
theorem PolynomialLowerDifferenceMemW.ae_zero_of_collision_diagonal
    {K : CollisionKernel 3} {s γ w k T M b : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (R : ℕ) (hM : 0 ≤ M) (hb : 0 ≤ b) (hT : 0 < T)
    (hLower : PolynomialLowerDifferenceMemW hs hγ Q hd he hw hk htr R M)
    (g p : ℝ → WeightedJet 0 m₀ k) (P : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hEq : PolynomialWeakEquation K T R M g p 0 0) :
    let ν := volume.restrict (Ioo 0 T)
    let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
    let D := (realVelocityInclusion (s := s) le_rfl
      (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith)).compLpL 2 μ
    let J := lowerPhaseEnergyComponent (s := s) he
    let G := lowerBackgroundComponent (s := 0) hd
    let C := integrateVelocityForm μ Q.pairing
    let U (t : ℝ) := D (J (P t))
    MemLp g ⊤ ν → MemLp p 2 ν → MemLp P 2 ν →
    (∀ᵐ t ∂ν, (g t).IsReal ∧ (p t).IsReal ∧ (P t).IsReal ∧ (p t).SameTopCoeffs (P t)) →
    (∀ᵐ t ∂ν,
      C (G (g t + maxwellianState 0 m₀ k)) (J (P t)) (U t) +
        C (G (p t)) (J (maxwellianState s m₀ (k + γ / 2))) (U t) ≤ b * ‖H.ι (U t)‖ ^ 2) →
    p =ᵐ[ν] 0 := by
  intro ν H D J G C U hg hp hP hRel hCol
  let L := phaseTransport m₀ k w htr
  let W (t : ℝ) := C (G (g t + maxwellianState 0 m₀ k)) (J (P t)) -
    H.j (L (p t)) + polynomialLowerCorrection hs hγ Q hd he hw hk R M (p t)
  obtain ⟨hMemW, hZero, hRep⟩ := hLower hT g p P hEq hg hp hP hRel
  have hDiag : ∀ᵐ t ∂ν, W t (U t) ≤ b * ‖H.ι (U t)‖ ^ 2 := by
    filter_upwards [hRel, hCol, hRep] with t hrt hct hpt
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk (p t))
    have hTr : H.j (L (p t)) (U t) = 0 := by
      refine (GelfandTriple.j_apply H _ _).trans ?_
      exact (congrArg (fun x => ⟪L (p t), x⟫_ℝ) hpt).trans
        (phaseTransport_inner_pivot_eq_zero hw htr (p t) hrt.2.1)
    have hCut : 0 ≤ H.j (lowerRealPhasePivot hw z) (U t) := by
      have heq := (GelfandTriple.j_apply H (lowerRealPhasePivot hw z) (U t)).trans
        (congrArg (fun x => ⟪lowerRealPhasePivot hw z, x⟫_ℝ) hpt)
      exact (lowerPolynomial_cutoff_nonneg hw R hk (p t) hrt.2.1).trans_eq heq.symm
    have hc := polynomialLowerCorrection_apply hs hγ Q hd he hw hk R M (p t) (U t)
    change C (G (g t + maxwellianState 0 m₀ k)) (J (P t)) (U t) - H.j (L (p t)) (U t) +
      polynomialLowerCorrection hs hγ Q hd he hw hk R M (p t) (U t) ≤ _
    let C₀ := C (G (g t + maxwellianState 0 m₀ k)) (J (P t)) (U t)
    let C₁ := C (G (p t)) (J (maxwellianState s m₀ (k + γ / 2))) (U t)
    let tr := H.j (L (p t)) (U t)
    let cut := H.j (lowerRealPhasePivot hw z) (U t)
    have hC : C₀ + C₁ ≤ b * ‖H.ι (U t)‖ ^ 2 := hct
    have heq := congrArg (fun r : ℝ => C₀ - tr + r) hc
    exact heq.le.trans (homogeneous_difference_diagonal_le hC hTr hM hCut)
  exact ae_polynomial_difference_eq_zero_of_diagonal hs (by linarith) hw hT hb
    (hRel.mono fun _ h => h.2.1) hMemW hZero hRep hDiag

end KineticTheory.Boltzmann.AMSY
