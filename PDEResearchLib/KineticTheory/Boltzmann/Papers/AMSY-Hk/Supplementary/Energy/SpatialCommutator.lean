import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionJetExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # The spatial commutator contribution to the energy inequality -/

open PDEResLib
open scoped NNReal PDEResLib.TorusSobolev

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

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The total second-order commutator contribution (6.9), with the weights
of (6.10). At order zero the commutator vanishes. The two jets represent
the same field in the energy and velocity dissipation spaces. -/
theorem exists_sum_spatialCollisionCommutator_energy_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : (1 / 2 : ℝ) * (k - 2 * (m₀ : ℝ) - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : SchwartzMap V ℂ, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : WeightedJet 0 m₀ k) (u : WeightedJet s m₀ (k + γ / 2)),
        f.SameTopCoeffs u →
        let L (a b c : SpatialDerivative) (p : Λ × Λ) :=
          let z := spatialCollisionJetModes (γ := γ) hm₀ hs₀ a b c u u u p
          Q z.1 z.2.1 z.2.2
        let F (ij : Second) (p : Λ × Λ) :=
          let a : SpatialDerivative := some (.inr ij)
          let i : SpatialDerivative := some (.inl ij.val.1)
          let j : SpatialDerivative := some (.inl ij.val.2)
          (L a none a p + L i j a p) + L j i a p
        (∀ ij, Summable (fun p => ‖F ij p‖)) ∧
          ‖∑ ij : Second, ∑' p, F ij p‖ ≤ A * ‖f‖ * ‖u‖ ^ 2 := by
  classical
  intro w d e
  obtain ⟨Q, hQ, hD⟩ := exists_spatial_collision_commutator_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ (spatial_collision_weight_of_energy_range hs hγ₁ hw)
  choose D hD₀ hD using hD
  refine ⟨Q, hQ, 2 * ∑ ij, D ij, mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun ij _ => hD₀ ij), fun f u hu => ?_⟩
  intro L F
  have h (ij : Second) := hD ij f f u u u hu hu
  refine ⟨fun ij => (h ij).1, ?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ij _ => (h ij).2).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

end KineticTheory.Boltzmann.AMSY
