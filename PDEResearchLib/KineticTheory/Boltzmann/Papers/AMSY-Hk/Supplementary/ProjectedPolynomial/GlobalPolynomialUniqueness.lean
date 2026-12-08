import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Uniqueness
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

/-! # Lower-weight energy for uniqueness of the polynomial summand -/

open MeasureTheory Set PDEResLib
open scoped NNReal InnerProductSpace RealInnerProductSpace SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

/-- In the homogeneous polynomial difference, the cutoff has a nonpositive
contribution and the collision bound leaves a homogeneous Grönwall inequality. -/
theorem ae_zero_of_polynomial_difference_energy {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple E H} {T b M : ℝ} (hT : 0 < T) (hb : 0 ≤ b) (hM : 0 ≤ M)
    {u : ℝ → E} {F : ℝ → StrongDual ℝ E}
    (hu : G.MemW 0 T 2 2 u F) (h₀ : G.continuousRep 0 T u 0 = 0)
    {q d : ℝ → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      F t (u t) = q t - M * d t ∧ q t ≤ b * ‖G.ι (u t)‖ ^ 2 ∧ 0 ≤ d t) :
    u =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hE : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      F t (u t) + (0 : ℝ) ≤ (2 * b) * (‖G.ι (u t)‖ ^ 2 / 2) + 0 := by
    filter_upwards [h] with t ht
    rw [ht.1]
    linarith only [ht.2.1, mul_nonneg hM ht.2.2]
  obtain ⟨he, _⟩ := difference_energy_le_integrated_forcing hT hu h₀
    (intervalIntegrable_const (c := (0 : ℝ))) (intervalIntegrable_const (c := (0 : ℝ)))
    (intervalIntegrable_const (c := 2 * b)) (by simp) (by simp) (fun _ _ => by positivity) hE
  filter_upwards [he] with t ht
  have hsq : ‖G.ι (u t)‖ ^ 2 ≤ 0 := by
    simp only [intervalIntegral.integral_zero, mul_zero] at ht
    linarith only [ht]
  have hz : ‖G.ι (u t)‖ = 0 := by nlinarith [norm_nonneg (G.ι (u t))]
  exact G.injective ((norm_eq_zero.mp hz).trans (map_zero G.ι).symm)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 850000 in
/-- The lower-weight energy-space formulation of the homogeneous equation
in Step D3 of the splitting note. Both corrections are included in the
dual derivative, whose trace is zero. -/
def PolynomialLowerDifferenceMemW {K : CollisionKernel 3} {s γ w k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (Q : RealWeightedCollisionForm K s γ w)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none)
    (hw : w ≤ derivativeWeight m₀ k none) (hk : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (R : ℕ) (M : ℝ) : Prop :=
  ∀ {T : ℝ}, 0 < T →
    ∀ (g p : ℝ → WeightedJet 0 m₀ k) (P : ℝ → WeightedJet s m₀ (k + γ / 2)),
      let ν := volume.restrict (Ioo 0 T)
      let H := phaseSignGelfandBetween μ hs (show w ≤ w + γ / 2 by linarith)
      let D := (realVelocityInclusion (s := s) le_rfl
        (show w + γ / 2 ≤ w + γ / 2 + 2 * s by linarith)).compLpL 2 μ
      let J := lowerPhaseEnergyComponent (s := s) he
      let G := lowerBackgroundComponent (s := 0) hd
      let L := phaseTransport m₀ k w htr
      let C := integrateVelocityForm μ Q.pairing
      let U (t : ℝ) := D (J (P t))
      let W (t : ℝ) := C (G (g t + maxwellianState 0 m₀ k)) (J (P t)) -
        H.j (L (p t)) + polynomialLowerCorrection hs hγ Q hd he hw hk R M (p t)
      PolynomialWeakEquation K T R M g p 0 0 →
      MemLp g ⊤ ν → MemLp p 2 ν → MemLp P 2 ν →
      (∀ᵐ t ∂ν, (g t).IsReal ∧ (p t).IsReal ∧ (P t).IsReal ∧ (p t).SameTopCoeffs (P t)) →
      H.MemW 0 T 2 2 U W ∧ H.continuousRep 0 T U 0 = 0 ∧
        ∀ᵐ t ∂ν, H.ι (U t) = lowerRealPhasePivot hw (p t)

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Vanishing in the lower pivot determines the entire real polynomial
difference, even though the energy estimate is taken below the solution weight. -/
theorem ae_polynomial_difference_eq_zero_of_pivot {w k T : ℝ} {m₀ : ℝ≥0}
    (hw : w ≤ derivativeWeight m₀ k none) {p : ℝ → WeightedJet 0 m₀ k}
    (hp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (p t).IsReal)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), lowerRealPhasePivot hw (p t) = 0) :
    p =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  filter_upwards [hp, h] with t ht hz
  exact eq_of_lowerRealPhasePivot_eq hw ht (WeightedJet.isReal_zero 0 m₀ k)
    (hz.trans (map_zero (lowerRealPhasePivot hw)).symm)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A real homogeneous difference vanishes in the original phase space
once its lower-pivot derivative satisfies the diagonal energy bound. -/
theorem ae_polynomial_difference_eq_zero_of_diagonal
    {w d k s T b : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hd : w ≤ d) (hw : w ≤ derivativeWeight m₀ k none)
    (hT : 0 < T) (hb : 0 ≤ b)
    {p : ℝ → WeightedJet 0 m₀ k}
    (hp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (p t).IsReal) :
    let E := Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s d) 2 μ
    let H := phaseSignGelfandBetween μ hs hd
    ∀ {u : ℝ → E} {W : ℝ → StrongDual ℝ E},
      H.MemW 0 T 2 2 u W → H.continuousRep 0 T u 0 = 0 →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), H.ι (u t) = lowerRealPhasePivot hw (p t)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), W t (u t) ≤ b * ‖H.ι (u t)‖ ^ 2) →
      p =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  intro E H u W hW h₀ hRep hDiag
  have hu := ae_zero_of_polynomial_difference_energy hT hb (le_refl (0 : ℝ)) hW h₀
    (q := fun t => W t (u t)) (d := fun _ => 0) ?_
  · refine ae_polynomial_difference_eq_zero_of_pivot hw hp ?_
    filter_upwards [hRep, hu] with t ht hz
    rw [← ht, show u t = 0 from hz, map_zero]
  · filter_upwards [hDiag] with t ht
    exact ⟨by simp, ht, le_rfl⟩

end KineticTheory.Boltzmann.AMSY
