import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.RegularizedTestSpace

/-! # The viscous test inclusion for the modified velocity weights

The frozen solver of Section 5 tests the equation against a regularized space with one extra
velocity derivative and one extra bracket power. This file checks that this test space embeds in the
modified collision graph `B̃^N_ℓ`, with component exponents `|2s + γ| (ℓ - |β|)` as in the
definition of `H̃^N_ℓ` (p. 920).

## Main results

* `antitone_scaledPolynomialWeight`, `antitone_modifiedWeightExponent`: the exponents decrease with
  the velocity order `|β|`.
* `modifiedWeight_test_step`: one velocity derivative costs `ρ = |2s + γ|` in the exponent. When
  `γ + 2s > -3/2`, the soft dissipation power `s + γ/2` and the extra bracket make up for it.
* `IsPowerLawNonCutoff.exists_modifiedRegularizedToDissipation`: the continuous inclusion of the
  regularized test space into the modified dissipation graph.
-/

open PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

/-- A nonnegative scale `ρ` preserves antitonicity of the polynomial weight `ℓ - |β|`. With `ρ = 1`
this gives the ordinary weights of `H^N_ℓ`, and with `ρ = |2s + γ|` the modified ones. -/
theorem AMUXY.JFA.antitone_scaledPolynomialWeight (ρ ℓ : ℝ) (hρ : 0 ≤ ρ) :
    Antitone (fun a => ρ * polynomialWeightExponent ℓ a) := by
  intro a b h
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Nat.cast_le.mpr (velocityOrder_mono h)) ℓ) hρ

/-- The modified exponent `|2s + γ| (ℓ - |β|)` decreases with the number `|β|` of velocity
derivatives. -/
theorem AMUXY.JFA.antitone_modifiedWeightExponent
    (s γ ℓ : ℝ) : Antitone (modifiedWeightExponent s γ ℓ) :=
  antitone_scaledPolynomialWeight _ ℓ (abs_nonneg _)

/-- One more velocity derivative lowers the modified exponent by `|2s + γ|`. Since `γ + 2s > -3/2`
and the potential is soft, this loss is covered by the dissipation power `s + γ/2` plus the one
extra bracket power of the test space. -/
theorem AMUXY.JFA.modifiedWeight_test_step {s γ : ℝ} (hsoft : SoftPotential s γ)
    (hγ : -3 / 2 < γ + 2 * s) (ℓ : ℝ) (a : PhaseMultiIndex 3 3) (i : Fin 3) :
    modifiedWeightExponent s γ ℓ a + (s + γ / 2) ≤
      modifiedWeightExponent s γ ℓ (a + Pi.single (Sum.inr i) 1) + 1 := by
  have hv : velocityOrder (a + Pi.single (Sum.inr i) 1) = velocityOrder a + 1 := by
    simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    simp [Pi.single_apply]
  have hγ' : γ + 2 * s ≤ 0 := hsoft
  have hρ : |2 * s + γ| ≤ 2 := by rw [abs_of_nonpos (by linarith)]; linarith
  have he : s + γ / 2 = -|2 * s + γ| / 2 := by rw [abs_of_nonpos (by linarith)]; ring
  simp only [modifiedWeightExponent, polynomialWeightExponent, hv, Nat.cast_add, Nat.cast_one, he]
  nlinarith only [hρ]

/-- The weighted test graph used in Theorem 1.5 embeds continuously in the modified dissipation
graph. It needs the same one extra bracket power as the ordinary-weight graph, and the embedding is
compatible with the inclusions into the energy space. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_modifiedRegularizedToDissipation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (hγ : -3 / 2 < γ + 2 * s)
    (N : ℕ) (ℓ : ℝ) :
    let p := modifiedWeightExponent s γ ℓ
    ∃ j : RegularizedTestSpace N N p →L[ℝ] PhaseDissipationSpace K (derivativeOrders N N)
        (ContinuousWeight.bracketRpow (Vel 3) ∘ p),
      PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N N p :=
  hK.exists_regularizedToDissipation_of_shift hsoft (antitone_modifiedWeightExponent s γ ℓ)
    (modifiedWeight_test_step hsoft hγ ℓ)

end KineticTheory.Boltzmann
