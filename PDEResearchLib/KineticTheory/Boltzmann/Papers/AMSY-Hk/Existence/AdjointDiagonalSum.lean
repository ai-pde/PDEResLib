import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointLowerBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTopProfiles

/-! # Combining the diagonal bounds for the energy in the adjoint problem -/

open MeasureTheory PDEResLib
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- Assume `0 ≤ g`, `0 ≤ A`, and `0 ≤ B`. Then `A * (1 + g) + B * (1 + G) ^ 2` is bounded above by
`(A + B) * (1 + g + (1 + G) ^ 2)`. -/
private theorem adjoint_error_profile_rate_le {g G A B : ℝ}
    (hg : 0 ≤ g) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * (1 + g) + B * (1 + G) ^ 2 ≤ (A + B) * (1 + g + (1 + G) ^ 2) := by
  nlinarith only [mul_nonneg hA (sq_nonneg (1 + G)),
    mul_nonneg hB (show 0 ≤ 1 + g by linarith)]

/-- In the second spatial derivatives, the coefficient depending on the
frozen perturbation is integrable in time under the energy and dissipation bounds. -/
theorem adjoint_second_diagonal_of_norm_bounds {Q α β A C₀ C₁ g G y z X : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hg : 0 ≤ g) (hG : 0 ≤ G) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : Q + α * z ^ 2 + β * X ≤ A * (1 + (C₀ * g + 1)) * y ^ 2 +
      A * (C₁ * G + 1) * y * z) :
    Q + β * X ≤
      (A * (2 + C₀) + (A * (1 + C₁)) ^ 2 / (4 * α)) * (1 + g + (1 + G) ^ 2) * y ^ 2 := by
  have h₀ : 1 + (C₀ * g + 1) ≤ (2 + C₀) * (1 + g) := by
    nlinarith only [hg, hC₀]
  have h₁ : C₁ * G + 1 ≤ (1 + C₁) * (1 + G) := by nlinarith only [hG, hC₁]
  have h₂ : A * (1 + (C₀ * g + 1)) * y ^ 2 ≤
      (A * (2 + C₀)) * (1 + g) * y ^ 2 := by
    rw [mul_assoc A (2 + C₀)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hA) (sq_nonneg _)
  have h₃ : A * (C₁ * G + 1) * y * z ≤ (A * (1 + C₁)) * (1 + G) * y * z := by
    rw [mul_assoc A (1 + C₁)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hA) hy) hz
  have hA₀ : 0 ≤ A * (2 + C₀) := by positivity
  have hB : 0 ≤ (A * (1 + C₁)) ^ 2 / (4 * α) := by positivity
  have hb := adjoint_diagonal_le_of_error_profiles
    (B := A * (2 + C₀)) (A := A * (1 + C₁)) (G := 1 + G) (g := g) hα
    (show Q + α * z ^ 2 + β * X ≤
        (A * (1 + C₁)) * (1 + G) * y * z + (A * (2 + C₀)) * (1 + g) * y ^ 2 from
      le_trans h (by linarith only [h₂, h₃]))
  exact hb.trans (mul_le_mul_of_nonneg_right (adjoint_error_profile_rate_le hg hA₀ hB)
    (sq_nonneg _))

/-- The zeroth-order error has the same time-integrable coefficient.
Only the test's low moment uses the norm of its full spatial field. -/
theorem adjoint_top_diagonal_of_norm_bounds {Q α β A L g G Y y z X M M₀ M₁ : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hg : 0 ≤ g) (_hG : 0 ≤ G) (hY : 0 ≤ Y) (hy : Y ≤ y) (hz : 0 ≤ z)
    (_hM : 0 ≤ M) (hMb : M ≤ L * y) (hM₀ : 0 ≤ M₀) (hM₀b : M₀ ≤ g + 1)
    (hM₁ : 0 ≤ M₁) (hM₁b : M₁ ≤ G + 1)
    (h : Q + α * z ^ 2 + β * X ≤ A * (Y ^ 2 + M * M₀ * Y + M * M₁ * z)) :
    Q + β * X ≤
      (A * (1 + L) + (A * L) ^ 2 / (4 * α)) * (1 + g + (1 + G) ^ 2) * y ^ 2 := by
  have hy₀ : 0 ≤ y := hY.trans hy
  have h₀ : Y ^ 2 ≤ (1 + g) * y ^ 2 :=
    (pow_le_pow_left₀ hY hy _).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  have h₁ : M * M₀ * Y ≤ L * (1 + g) * y ^ 2 := calc
    _ ≤ (L * y) * (g + 1) * y := mul_le_mul
      (mul_le_mul hMb hM₀b hM₀ (mul_nonneg hL hy₀)) hy hY (by positivity)
    _ = _ := by ring
  have h₂ : M * M₁ * z ≤ L * (1 + G) * y * z := calc
    _ ≤ (L * y) * (G + 1) * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul hMb hM₁b hM₁ (mul_nonneg hL hy₀)) hz
    _ = _ := by ring
  have hA₀ : 0 ≤ A * (1 + L) := by positivity
  have hB : 0 ≤ (A * L) ^ 2 / (4 * α) := by positivity
  have hsum : A * (Y ^ 2 + M * M₀ * Y + M * M₁ * z) ≤
      (A * L) * (1 + G) * y * z + (A * (1 + L)) * (1 + g) * y ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) hA]
  have hb := adjoint_diagonal_le_of_error_profiles
    (B := A * (1 + L)) (A := A * L) (G := 1 + G) (g := g) hα (h.trans hsum)
  exact hb.trans (mul_le_mul_of_nonneg_right (adjoint_error_profile_rate_le hg hA₀ hB)
    (sq_nonneg _))

/-- Combine the undifferentiated and second-derivative diagonal bounds,
and retain a positive fraction of the fractional dissipation after
absorbing the spatial commutator. -/
theorem exists_adjoint_sum_diagonal_with_dissipation_le {A β₀ β₂ C : ℝ}
    (hA : 0 ≤ A) (hβ₀ : 0 < β₀) (hβ₂ : 0 < β₂) (hC : 1 ≤ C) :
    ∃ δ ε β : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < β ∧
      ∀ {z g G R₀ R₂ y e d₀ U : ℝ} {R D W : Second → ℝ},
        0 ≤ g → g ≤ δ → 0 ≤ U → 0 ≤ d₀ → (∀ i, 0 ≤ D i) →
        U ≤ C * (d₀ + ∑ i, D i) →
        R₀ + β₀ * d₀ ≤ e →
        (∀ i, R i + β₂ * D i ≤ R₂ * W i) →
        z ≤ R₀ + (∑ i, R i) + (A * g + ε) * U + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 →
        z + β * (d₀ + ∑ i, D i) ≤ e + R₂ * (∑ i, W i) + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 := by
  let β := min β₀ β₂ / 2
  have hβ : 0 < β := half_pos (lt_min hβ₀ hβ₂)
  obtain ⟨δ, ε, hδ, hε, habsorb⟩ := exists_adjoint_smallness_of_diagonal_commutator hA hβ hC
  refine ⟨δ, ε, β, hδ, hε, hβ, ?_⟩
  intro z g G R₀ R₂ y e d₀ U R D W hg hgs hU hd₀ hD hreg h₀ h₂ hbound
  have h₀' := (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left β₀ β₂) hd₀) R₀).trans h₀
  have h₂' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right β₀ β₂) (hD i)) (R i)).trans (h₂ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₂'
  have hd : R₀ + (∑ i, R i) + β * (d₀ + ∑ i, D i) ≤
      e + R₂ * (∑ i, W i) - β * (d₀ + ∑ i, D i) := by
    dsimp [β]
    linarith only [h₀', h₂']
  have h := habsorb hU hg hgs hreg hd hbound
  linarith only [h]

/-- Combine the undifferentiated and second-derivative diagonal bounds,
and absorb the spatial commutator by taking the frozen perturbation small. -/
theorem exists_adjoint_sum_diagonal_le {A β₀ β₂ C : ℝ}
    (hA : 0 ≤ A) (hβ₀ : 0 < β₀) (hβ₂ : 0 < β₂) (hC : 1 ≤ C) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ {z g G R₀ R₂ y e d₀ U : ℝ} {R D W : Second → ℝ},
        0 ≤ g → g ≤ δ → 0 ≤ U → 0 ≤ d₀ → (∀ i, 0 ≤ D i) →
        U ≤ C * (d₀ + ∑ i, D i) →
        R₀ + β₀ * d₀ ≤ e →
        (∀ i, R i + β₂ * D i ≤ R₂ * W i) →
        z ≤ R₀ + (∑ i, R i) + (A * g + ε) * U + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 →
        z ≤ e + R₂ * (∑ i, W i) + A ^ 2 / (4 * ε) * G ^ 2 * y ^ 2 := by
  let β := min β₀ β₂
  have hβ : 0 < β := lt_min hβ₀ hβ₂
  obtain ⟨δ, ε, hδ, hε, habsorb⟩ := exists_adjoint_smallness_of_diagonal_commutator hA hβ hC
  refine ⟨δ, ε, hδ, hε, ?_⟩
  intro z g G R₀ R₂ y e d₀ U R D W hg hgs hU hd₀ hD hreg h₀ h₂ hbound
  have h₀' := (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left β₀ β₂) hd₀) R₀).trans h₀
  have h₂' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_right β₀ β₂) (hD i)) (R i)).trans (h₂ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h₂'
  have hd : R₀ + (∑ i, R i) + β * (d₀ + ∑ i, D i) ≤ e + R₂ * (∑ i, W i) := by
    dsimp [β]
    linarith only [h₀', h₂']
  exact habsorb hU hg hgs hreg hd hbound

end KineticTheory.Boltzmann.AMSY
