import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionJetExtension

/-! # The mixed spatial commutator in the smooth adjoint estimate -/

open PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The sum of the three Leibniz errors in the adjoint estimate of §7.
The first input is the frozen perturbation, and the second and test inputs
are the same terminal test. Young's inequality absorbs the term linear in
the velocity dissipation of the test. -/
theorem exists_sum_adjoint_commutator_le {K : CollisionKernel 3} {s γ k : ℝ} {m₀ C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : 𝓢(V, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (g h : WeightedJet 0 m₀ k)
        (G U : WeightedJet s m₀ (k + γ / 2)), g.SameTopCoeffs G → h.SameTopCoeffs U →
        let L (a b c : SpatialDerivative) (p : Λ × Λ) :=
          let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ a b c G U U p
          Q z.1 z.2.1 z.2.2
        let F (ij : Second) (p : Λ × Λ) :=
          let a : SpatialDerivative := some (.inr ij)
          let i : SpatialDerivative := some (.inl ij.val.1)
          let j : SpatialDerivative := some (.inl ij.val.2)
          (L a none a p + L i j a p) + L j i a p
        (∀ ij, Summable (fun p => ‖F ij p‖)) ∧ ∀ ε > 0,
          ‖∑ ij : Second, ∑' p, F ij p‖ ≤
            (A * ‖g‖ + ε) * ‖U‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G‖ ^ 2 * ‖h‖ ^ 2 := by
  classical
  intro w d e
  obtain ⟨Q, hQ, hD⟩ := exists_spatial_collision_commutator_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  choose D hD₀ hD using hD
  let A := ∑ ij : Second, D ij
  have hA : 0 ≤ A := Finset.sum_nonneg fun ij _ => hD₀ ij
  refine ⟨Q, hQ, A, hA, ?_⟩
  intro g h G U hg hh L F
  have hterm (ij : Second) := hD ij g h G U U hg hh
  refine ⟨fun ij => (hterm ij).1, fun ε hε => ?_⟩
  have hsum := (norm_sum_le Finset.univ (fun ij : Second => ∑' p, F ij p)).trans
    (Finset.sum_le_sum fun ij _ => (hterm ij).2)
  have hsum' : ‖∑ ij : Second, ∑' p, F ij p‖ ≤
      A * (‖g‖ * ‖U‖ + ‖G‖ * ‖h‖) * ‖U‖ := by
    simpa only [A, Finset.sum_mul] using hsum
  have hy : A * ‖G‖ * ‖h‖ * ‖U‖ ≤ ε * ‖U‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G‖ ^ 2 * ‖h‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ε by positivity)
    field_simp
    nlinarith only [sq_nonneg (2 * ε * ‖U‖ - A * ‖G‖ * ‖h‖)]
  nlinarith only [hsum', hy]

end KineticTheory.Boltzmann.AMSY
