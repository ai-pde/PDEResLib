import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure

/-!
# Iteration of a decay estimate over geometric scales

Let `P` be a class of functions. Suppose that an approximation of `u` by an element of `P` on a
cylinder improves by the factor `θ^β/2` on the cylinder which is `θ` times smaller, up to an error
of the size `r^β`. Then `u` is approximated by elements of `P` with the error `r^β` on all smaller
cylinders. Nothing else is assumed about `P`.

## Main results

* `exists_approximation_of_improvement`: the iteration over all scales.
-/

open MeasureTheory Set
open scoped ENNReal

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Iteration over the scales.** If the distance `Y` of `u` from `P` on `Q_r(z)` becomes
`θ^β Y/2 + N (r/ρ)^β` on `Q_{θr}(z)`, for all `r ≤ ρ`, then the distance on `Q_r(z)` is at most
`C (X₀ + N) (r/ρ)^β`, where `X₀` is the distance on `Q_ρ(z)`. The distances are averages with the
exponent `s`. -/
theorem exists_approximation_of_improvement (G : CylinderGeometry X μ) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Set (X → ℝ)) (z : X) (ρ X₀ N : ℝ) (u p₀ : X → ℝ), 0 < ρ → 0 ≤ X₀ →
      0 ≤ N → p₀ ∈ P → eLpNorm (u - p₀) s (G.avgMeasure z ρ) ≤ ENNReal.ofReal X₀ →
      (∀ (r Y : ℝ) (p : X → ℝ), 0 < r → r ≤ ρ → 0 ≤ Y → p ∈ P →
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal Y →
        ∃ p' ∈ P, eLpNorm (u - p') s (G.avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (θ ^ β / 2 * Y + N * (r / ρ) ^ β)) →
      ∀ r, 0 < r → r ≤ ρ → ∃ p ∈ P,
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal (C * (X₀ + N) * (r / ρ) ^ β) := by
  set t := θ ^ β with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  set D := (1 / θ) ^ G.dim with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D / t * (1 + 2 / t), by positivity,
    fun P z ρ X₀ N u p₀ hρ hX₀ hN hp₀ hu himp r hr hrρ ↦ ?_⟩
  set M := X₀ + 2 / t * N with hM
  have hM0 : 0 ≤ M := by positivity
  have hiter : ∀ k : ℕ, ∃ p ∈ P,
      eLpNorm (u - p) s (G.avgMeasure z (θ ^ k * ρ)) ≤ ENNReal.ofReal (M * t ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨p₀, hp₀, ?_⟩
      rw [pow_zero, one_mul, pow_zero, mul_one]
      refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
      exact le_add_of_nonneg_right (by positivity)
    | succ k ih =>
      obtain ⟨p, hp, hpu⟩ := ih
      have hrρ : θ ^ k * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (pow_le_one₀ hθ.le hθ1.le)
      obtain ⟨p', hp', h1⟩ := himp (θ ^ k * ρ) (M * t ^ k) p (by positivity) hrρ (by positivity)
        hp hpu
      have hratio : (θ ^ k * ρ / ρ) ^ β = t ^ k := by
        rw [mul_div_cancel_right₀ _ hρ.ne', ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, mul_comm,
          Real.rpow_mul hθ.le, Real.rpow_natCast]
      have hr' : θ * (θ ^ k * ρ) = θ ^ (k + 1) * ρ := by ring
      rw [hr', hratio] at h1
      refine ⟨p', hp', h1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have h2 : N ≤ t / 2 * M := by
        have h3 : t / 2 * M = t / 2 * X₀ + N := by
          rw [hM]
          field_simp
        have : 0 ≤ t / 2 * X₀ := by positivity
        linarith
      calc t / 2 * (M * t ^ k) + N * t ^ k ≤ t / 2 * (M * t ^ k) + t / 2 * M * t ^ k := by gcongr
        _ = _ := by ring
  -- the other radii
  obtain ⟨k, hk1, hk2⟩ :=
    exists_nat_pow_near_of_lt_one (div_pos hr hρ) ((div_le_one hρ).2 hrρ) hθ hθ1
  obtain ⟨p, hp, hpu⟩ := hiter k
  rw [lt_div_iff₀ hρ] at hk1
  rw [div_le_iff₀ hρ] at hk2
  refine ⟨p, hp, (CylinderGeometry.eLpNorm_avgMeasure_le (G := G) hs z hr hk2 _).trans
    ((mul_le_mul_right hpu _).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (θ ^ k * ρ / r) ^ G.dim ≤ D := by
    refine Real.rpow_le_rpow (by positivity) ?_ G.dim_nonneg
    rw [div_le_div_iff₀ hr hθ, one_mul]
    calc θ ^ k * ρ * θ = θ ^ (k + 1) * ρ := by ring
      _ ≤ r := hk1.le
  have h2 : t ^ k ≤ (r / ρ) ^ β / t := by
    rw [le_div_iff₀ ht0, ← pow_succ, ht, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, mul_comm,
      Real.rpow_mul hθ.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hρ).2 hk1.le) hβ
  have h3 : M ≤ (1 + 2 / t) * (X₀ + N) := by
    have h4 : 0 ≤ 2 / t * X₀ := by positivity
    calc M = X₀ + 2 / t * N := hM
      _ ≤ X₀ + 2 / t * N + (2 / t * X₀ + N) := by linarith
      _ = _ := by ring
  calc (θ ^ k * ρ / r) ^ G.dim * (M * t ^ k) ≤
        D * ((1 + 2 / t) * (X₀ + N) * ((r / ρ) ^ β / t)) := by gcongr
    _ = _ := by ring

end EllipticRegularity
