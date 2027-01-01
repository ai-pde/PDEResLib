import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.DecayIteration
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Iteration of the decay towards affine functions

Suppose that an approximation of `u` by an affine function on a ball improves by the factor
`θ^{1+α}/2` on the ball which is `θ` times smaller, up to an error `(r/ρ)^{1+α} (ε ρ |∇ℓ| + N)`. If
`ε` is small, then `u` is approximated by affine functions with the error `r^{1+α}` on all balls.
The slopes of the affine functions stay bounded, because their differences form a geometric series.

## Main results

* `exists_affine_iteration`: the iteration over all scales.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- `ImprovesAffine s α θ ε N ρ z u`: if `u` has the distance `X` from an affine function `ℓ` on a
ball `B_r(z)`, `r ≤ ρ`, then it has the distance `θ^{1+α} X/2 + (r/ρ)^{1+α} (ε ρ |∇ℓ| + N)` from
another affine function on `B_{θr}(z)`. The distances are averages with the exponent `s`. -/
def ImprovesAffine {d : ℕ} (s : ℝ≥0∞) (α θ ε N ρ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (r c X : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r → r ≤ ρ → 0 ≤ X →
    eLpNorm (fun y ↦ u y - (c + l (y - z))) s ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal X →
    ∃ (c' : ℝ) (l' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      eLpNorm (fun y ↦ u y - (c' + l' (y - z))) s ((euclidean d).avgMeasure z (θ * r)) ≤
        ENNReal.ofReal (θ ^ (1 + α) / 2 * X + (r / ρ) ^ (1 + α) * (ε * (ρ * ‖l‖) + N))

/-- **Iteration over the scales.** For small `ε`, depending on `d`, `α` and `θ`, a function with the
improvement property is approximated by affine functions with the error `C (X + N) (r/ρ)^{1+α}` on
all balls `B_r(z)`, `r ≤ ρ`, where `X` is the average of `u` over `B_ρ(z)`. -/
theorem exists_affine_iteration (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α θ : ℝ} (hα : 0 < α)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (ε N ρ X : ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ N → 0 < ρ → 0 ≤ X →
      ImprovesAffine s α θ ε N ρ z u →
      eLpNorm u s ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal X → ∀ r, 0 < r → r ≤ ρ →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
        eLpNorm (fun y ↦ u y - (c + l (y - z))) s ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + N) * (r / ρ) ^ (1 + α)) := by
  obtain ⟨K, hK0, hK⟩ := exists_affine_coeff_le d hs
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := exists_approximation_of_improvement_of_slope (euclidean d) hs
    (by linarith : (1 : ℝ) < 1 + α) hθ hθ1 hK0
  refine ⟨ε₀, C, hε₀, hC, fun z ε N ρ X u hε hε0 hN hρ hX himp hu r hr hrρ ↦ ?_⟩
  have hfd : ∀ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      fderiv ℝ (fun y ↦ c + l (y - z)) z = l := fun c l ↦
    ((l.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_add c).fderiv
  obtain ⟨_, ⟨c, l, rfl⟩, h1⟩ := h {p | ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
    p = fun y ↦ c + l (y - z)} (fun p ↦ ‖fderiv ℝ p z‖) z ε N ρ X u
    (fun y ↦ 0 + (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y - z)) hε hε0 hN hρ hX ⟨0, 0, rfl⟩
    (by rw [hfd]; exact norm_zero)
    (by
      rintro _ ⟨c, l, rfl⟩ _ ⟨c', l', rfl⟩ r D hr hD h
      rw [hfd, hfd]
      have h1 := hK z r (c' - c) (l' - l) hr
      have h2 : (fun y ↦ c' - c + (l' - l) (y - z)) =
          (fun y ↦ c' + l' (y - z)) - fun y ↦ c + l (y - z) := by
        ext y
        simp only [Pi.sub_apply, sub_apply]
        ring
      rw [h2] at h1
      have h3 := h1.trans (mul_le_mul_right h _)
      rw [← ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      calc r * ‖l'‖ ≤ r * (‖l‖ + ‖l' - l‖) := by
            gcongr
            exact norm_le_norm_add_norm_sub' l' l
        _ ≤ _ := by
            rw [mul_add]
            exact add_le_add le_rfl ((le_max_right _ _).trans h3))
    (by
      have h1 : (u - fun y ↦ 0 + (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y - z)) = u := by
        ext y
        simp
      rwa [h1])
    (by
      rintro r Y _ hr hrρ hY ⟨c, l, rfl⟩ hY'
      obtain ⟨c', l', h1⟩ := himp r c Y l hr hrρ hY hY'
      refine ⟨_, ⟨c', l', rfl⟩, ?_⟩
      rw [hfd]
      exact h1) r hr hrρ
  exact ⟨c, l, h1⟩

end EllipticRegularity
