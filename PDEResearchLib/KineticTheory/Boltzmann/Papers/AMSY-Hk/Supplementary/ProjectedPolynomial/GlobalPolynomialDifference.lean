import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.LowerEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.LowerTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialLowerTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialWeakForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialLowerEnergy

/-! # Uniqueness of the polynomial equation on a finite horizon -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous polynomial equation has only the zero solution for a
small real background. The constants and the lower trace are inherited
from the collision bound and the separated weak equation. -/
theorem exists_ae_zero_of_homogeneous_polynomialEquation {K : CollisionKernel 3}
    {s γ k w : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hweight : (24 : ℝ) ≤ w - (3 + γ) / 2)
    (hd : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ))
    (hk₀ : 0 ≤ k - 2 * m₀)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    ∃ ε > (0 : ℝ), ∀ {T : ℝ} (_ : 0 < T) (R : ℕ) {M : ℝ}, 0 ≤ M →
      ∀ (g p : ℝ → WeightedJet 0 m₀ k) (P : ℝ → WeightedJet s m₀ (k + γ / 2)),
        let ν := volume.restrict (Ioo 0 T)
        PolynomialWeakEquation K T R M g p 0 0 → MemLp g ⊤ ν → MemLp p 2 ν → MemLp P 2 ν →
        (∀ᵐ t ∂ν, (g t).IsReal ∧ (p t).IsReal ∧ (P t).IsReal ∧ (p t).SameTopCoeffs (P t)) →
        (∀ᵐ t ∂ν, (g t).HasNonnegativeDensity ∧ lowerBackgroundBound 0 hd * ‖g t‖ ≤ ε) →
        p =ᵐ[ν] 0 := by
  have hColl := @exists_polynomialDifference_collision_diagonal K s γ k w B m₀
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hd he Q
  dsimp only at hColl
  obtain ⟨ε, hε, b, hb, hDiag⟩ := hColl
  refine ⟨ε, hε, ?_⟩
  intro T hT R M hM g p P ν hEq hg hp hP hRel hSmall
  have hw₁ : 9 / 2 < w := by
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hwk : w ≤ derivativeWeight m₀ k none :=
    (show w ≤ k - 2 * (m₀ : ℝ) by linarith).trans (commonWeight_le m₀ k none)
  have he₀ := he.trans (commonWeight_le m₀ (k + γ / 2) none)
  have hTrace := @polynomialLowerDifferenceMemW_of_weakEquation K s γ w k B m₀
    hK hk hs₀.le hs hγ.le hγ₁ hkin hw₁ Q.Q hd he₀ hwk hk₀ htr R M
  refine @PolynomialLowerDifferenceMemW.ae_zero_of_collision_diagonal K s γ w k T M b m₀
    hs₀.le hγ.le Q.Q hd he₀ hwk hk₀ htr R hM hb hT hTrace g p P hEq hg hp hP hRel ?_
  filter_upwards [hRel, hSmall] with t ht hsml
  exact hDiag (g t) (p t) (P t) ht.1 hsml.1 hsml.2 ht.2.1 ht.2.2.1 ht.2.2.2

set_option maxHeartbeats 525000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Apply homogeneous uniqueness to the difference of two solutions
with the same source and initial state. -/
theorem ae_eq_of_polynomialWeakEquation_sub_eq_zero {K : CollisionKernel 3}
    {s γ k T M : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (R : ℕ)
    {g p p' q : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k} :
    let ν := volume.restrict (Ioo 0 T)
    MemLp g 2 ν → MemLp p 2 ν → MemLp p' 2 ν →
    PolynomialWeakEquation K T R M g p q f₀ → PolynomialWeakEquation K T R M g p' q f₀ →
    (PolynomialWeakEquation K T R M g (p - p') 0 0 → p - p' =ᵐ[ν] 0) →
    p =ᵐ[ν] p' := by
  intro ν hg hp hp' hEq hEq' hZero
  have h := PolynomialWeakEquation.sub_same_data hK hk hs hγ hγ₁ hkin hw R M
    hg hp hp' hEq hEq'
  filter_upwards [hZero h] with t ht
  exact sub_eq_zero.mp ht

end KineticTheory.Boltzmann.AMSY
