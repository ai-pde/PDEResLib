import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.WeightedFourierTests
import PDEResearchLib.Toolkit.ODE.AbsolutelyContinuous
import PDEResearchLib.Toolkit.FunctionalAnalysis.Duality.DualityExistence

/-! # Energy lower bound from the smooth adjoint collision estimate -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

private theorem mul_le_diagonal_dissipation {α A g y z : ℝ} (hα : 0 < α) :
    A * g * y * z ≤ α * z ^ 2 + A ^ 2 / (4 * α) * g ^ 2 * y ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * α by positivity)
  field_simp [hα.ne']
  nlinarith only [sq_nonneg (2 * α * z - A * g * y)]

/-- The velocity dissipation absorbs the product of the weighted
background and the two diagonal velocity norms. -/
theorem adjoint_diagonal_le_of_error_profiles {Q α β A B g G y z X : ℝ}
    (hα : 0 < α)
    (h : Q + α * z ^ 2 + β * X ≤ A * G * y * z + B * (1 + g) * y ^ 2) :
    Q + β * X ≤ (B * (1 + g) + A ^ 2 / (4 * α) * G ^ 2) * y ^ 2 := by
  linarith only [h, mul_le_diagonal_dissipation (A := A) (g := G) (y := y) (z := z) hα]

/-- A positive diagonal fractional dissipation absorbs the spatial
commutator in (7.6) when the frozen energy norm is small. -/
theorem exists_adjoint_smallness_of_diagonal_commutator {A β C : ℝ}
    (hA : 0 ≤ A) (hβ : 0 < β) (hC : 1 ≤ C) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ {z g G d U y I P : ℝ}, 0 ≤ U → 0 ≤ g → g ≤ δ → U ≤ C * d →
        P + β * d ≤ I →
        z ≤ P + (A * g + ε) * U + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 →
        z ≤ I + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 := by
  let ε := β / (4 * C)
  let δ := ε / (1 + A)
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, ε, hδ, hε, fun {z g G d U y I P} hU hg hgs hd hp hz => ?_⟩
  have hAg : A * g ≤ ε := by
    have h₁ := mul_le_mul_of_nonneg_left hgs hA
    have h₂ : (1 + A) * δ = ε := by
      dsimp only [δ]
      field_simp
    linarith only [h₁, h₂, hδ.le]
  have heq : 2 * ε * C = β / 2 := by
    dsimp only [ε]
    field_simp
    ring
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_right (hU.trans hd) (by linarith)
  have hE : (A * g + ε) * U ≤ β * d := calc
    _ ≤ (2 * ε) * U := mul_le_mul_of_nonneg_right (by linarith) hU
    _ ≤ (2 * ε) * (C * d) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = β / 2 * d := by rw [← mul_assoc, heq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd₀
  linarith only [hp, hz, hE]

end KineticTheory.Boltzmann.AMSY
