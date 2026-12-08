import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeakDerivatives
import PDEResearchLib.Toolkit.PDE.Continuation.EnergyHierarchy

/-! # Summing the triangular microscopic dissipation estimates in (6.16)

After (6.16) on p. 1006, the paper takes "a suitable positive linear combination with respect to `α`
and `β`" so that the lower-order terms `‖W̃^{ℓ-|β'|} ∂^{α'}_{β'} g₂‖²_{B⁰}` on the right are
absorbed by the dissipation on the left. The terms of lower velocity order are triangular: the
estimate for an index of velocity rank `|β|` only involves dissipation of strictly smaller rank.
This file proves the elementary fact that such a triangular system can be summed with positive
weights.

## Main results

* `exists_positive_dissipationWeights`: there are weights `η > 0` with
  `∑ᵢ ηᵢ A ∑_{rank j < rank i} Dⱼ ≤ (c/2) ∑ᵢ ηᵢ Dᵢ` for all `D ≥ 0`.
* `exists_weightedComponent_energy_combination`: the same weights turn the integrated component
  inequalities `Eᵢ + c Dᵢ ≤ E₀ᵢ + F + A ∑_{rank j < rank i} Dⱼ` into one inequality for the combined
  energy and dissipation.

The Toolkit supplies the triangular weights with a constant array of coefficients.
-/

open PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Absorb a finite triangular array of lower-rank dissipation terms by a positive combination of
the diagonal terms. The rank is the number of velocity derivatives `|β|` in the application to
(6.16) (p. 1006). -/
theorem exists_positive_dissipationWeights {ι : Type*} [Fintype ι]
    (rank : ι → ℕ) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ η : ι → ℝ, (∀ i, 0 < η i) ∧ ∀ D : ι → ℝ, (∀ i, 0 ≤ D i) →
      (∑ i, η i * (A * ∑ j, if rank j < rank i then D j else 0)) ≤
        (c / 2) * ∑ i, η i * D i := by
  obtain ⟨η, hη, h⟩ := exists_pos_weights_triangular_le rank (fun _ _ => A)
    (fun _ _ => hA) (θ := c / 2) (by positivity)
  refine ⟨η, hη, fun D hD => ?_⟩
  simpa only [Finset.mul_sum, mul_ite, mul_zero] using h D hD

/-- Integrated component inequalities with triangular lower-order dissipation combine, with the same
positive weights, into one inequality for the energy and half the dissipation. -/
theorem exists_weightedComponent_energy_combination {ι : Type*} [Fintype ι]
    (rank : ι → ℕ) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ η : ι → ℝ, (∀ i, 0 < η i) ∧ ∀ (E E₀ D : ι → ℝ) (F : ℝ), (∀ i, 0 ≤ D i) →
      (∀ i, E i + c * D i ≤ E₀ i + F + A * ∑ j, if rank j < rank i then D j else 0) →
      (∑ i, η i * E i) + (c / 2) * (∑ i, η i * D i) ≤
        (∑ i, η i * E₀ i) + (∑ i, η i) * F := by
  obtain ⟨η, hη, h⟩ := exists_pos_weights_energy_combination rank (fun _ _ => A)
    (fun _ _ => hA) (θ := c / 2) (by positivity)
  refine ⟨η, hη, fun E E₀ D F hD hE => ?_⟩
  have he := h E E₀ D F c hD (fun i => by
    simpa only [Finset.mul_sum, mul_ite, mul_zero] using hE i)
  rwa [show c - c / 2 = c / 2 by ring] at he

end KineticTheory.Boltzmann.AMUXY.JFA
