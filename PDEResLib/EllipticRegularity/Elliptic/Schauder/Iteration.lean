import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine

/-!
# Iteration of the decay towards affine functions

Suppose that an approximation of `u` by an affine function on a ball improves by the factor
`θ^{1+α}/2` on the ball which is `θ` times smaller, up to an error `(r/ρ)^{1+α} (ε ρ |∇ℓ| + N)`. If
`ε` is small, then `u` is approximated by affine functions with the error `r^{1+α}` on all balls.
The slopes of the affine functions stay bounded, because their differences form a geometric series.

## Main results

* `exists_affine_iteration`: the iteration over all scales.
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
  set t := θ ^ (1 + α) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  set a := θ ^ α with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hθ _
  have ha1 : a < 1 := Real.rpow_lt_one hθ.le hθ1 hα
  have hta : t = θ * a := by rw [ht, Real.rpow_add hθ, Real.rpow_one]
  set D := (1 / θ) ^ (d : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set K₁ := K * (t + D) / θ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set K₂ := K₁ / (1 - a) with hK₂
  have h1a : 0 < 1 - a := by linarith
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨t / (4 * K₂), D / t * (1 + 4 / t), by positivity, by positivity,
    fun z ε N ρ X u hε hε0 hN hρ hX himp hu ↦ ?_⟩
  set M := X + 4 / t * N with hM
  have hM0 : 0 ≤ M := by positivity
  -- the affine functions on the balls of radius `θ^k ρ`
  have hiter : ∀ k : ℕ, ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      eLpNorm (fun y ↦ u y - (c + l (y - z))) s ((euclidean d).avgMeasure z (θ ^ k * ρ)) ≤
        ENNReal.ofReal (M * t ^ k) ∧ ρ * ‖l‖ ≤ K₂ * M * (1 - a ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 0, ?_, by simp⟩
      simp only [pow_zero, one_mul, mul_one, zero_apply, add_zero, sub_zero]
      refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hM]
      have : 0 ≤ 4 / t * N := by positivity
      linarith
    | succ k ih =>
      obtain ⟨c, l, hcl, hl⟩ := ih
      have hr : 0 < θ ^ k * ρ := by positivity
      have hrρ : θ ^ k * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (pow_le_one₀ hθ.le hθ1.le)
      obtain ⟨c', l', h1⟩ := himp (θ ^ k * ρ) c (M * t ^ k) l hr hrρ (by positivity) hcl
      have hr' : θ * (θ ^ k * ρ) = θ ^ (k + 1) * ρ := by ring
      have hr0 : 0 < θ ^ (k + 1) * ρ := by positivity
      have hratio : (θ ^ k * ρ / ρ) ^ (1 + α) = t ^ k := by
        rw [mul_div_cancel_right₀ _ hρ.ne', ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, mul_comm,
          Real.rpow_mul hθ.le, Real.rpow_natCast]
      have hak : 0 ≤ a ^ k := by positivity
      have hl1 : ρ * ‖l‖ ≤ K₂ * M := hl.trans (mul_le_of_le_one_right (by positivity) (by linarith))
      have h2 : eLpNorm (fun y ↦ u y - (c' + l' (y - z))) s
          ((euclidean d).avgMeasure z (θ ^ (k + 1) * ρ)) ≤ ENNReal.ofReal (M * t ^ (k + 1)) := by
        rw [← hr']
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hratio]
        have h3 : ε * (ρ * ‖l‖) ≤ t / 4 * M := by
          calc ε * (ρ * ‖l‖) ≤ t / (4 * K₂) * (K₂ * M) := by gcongr
            _ = _ := by field_simp
        have h4 : N ≤ t / 4 * M := by
          have h5 : t / 4 * M = t / 4 * X + N := by
            rw [hM]
            field_simp
          have : 0 ≤ t / 4 * X := by positivity
          linarith
        calc t / 2 * (M * t ^ k) + t ^ k * (ε * (ρ * ‖l‖) + N) ≤
              t / 2 * (M * t ^ k) + t ^ k * (t / 4 * M + t / 4 * M) := by gcongr
          _ = _ := by ring
      refine ⟨c', l', h2, ?_⟩
      -- the difference of the slopes
      have h5 := hK z (θ ^ (k + 1) * ρ) (c' - c) (l' - l) hr0
      have h6 : (fun y ↦ c' - c + (l' - l) (y - z)) =
          (fun y ↦ u y - (c + l (y - z))) - fun y ↦ u y - (c' + l' (y - z)) := by
        ext y
        simp only [Pi.sub_apply, sub_apply]
        ring
      have h7 : eLpNorm (fun y ↦ u y - (c + l (y - z))) s
          ((euclidean d).avgMeasure z (θ ^ (k + 1) * ρ)) ≤ ENNReal.ofReal (D * (M * t ^ k)) := by
        have h8 := CylinderGeometry.eLpNorm_avgMeasure_le (G := euclidean d) hs z hr0
          (r := θ ^ k * ρ) (by rw [← hr']; exact mul_le_of_le_one_left hr.le hθ1.le)
          fun y ↦ u y - (c + l (y - z))
        have h9 : θ ^ k * ρ / (θ ^ (k + 1) * ρ) = 1 / θ := by
          rw [pow_succ]
          field_simp
        rw [h9] at h8
        refine h8.trans ?_
        rw [ENNReal.ofReal_mul hD0.le]
        exact mul_le_mul_right hcl _
      rw [h6] at h5
      have h8 : θ ^ (k + 1) * ρ * ‖l' - l‖ ≤ K * (D * (M * t ^ k) + M * t ^ (k + 1)) := by
        refine (le_max_right |c' - c| _).trans ?_
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
        refine h5.trans ((mul_le_mul_right ((eLpNorm_sub_le hs).trans
          (add_le_add h7 h2)) _).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK0.le]
      have h9 : ρ * ‖l' - l‖ ≤ K₁ * M * a ^ k := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < θ ^ (k + 1))
        calc θ ^ (k + 1) * (ρ * ‖l' - l‖) = θ ^ (k + 1) * ρ * ‖l' - l‖ := by ring
          _ ≤ _ := h8
          _ = θ ^ (k + 1) * (K₁ * M * a ^ k) := by
              have h10 : t ^ k = θ ^ k * a ^ k := by rw [hta, mul_pow]
              rw [hK₁, pow_succ t k, h10]
              field_simp
              ring
      have h10 : K₂ * (1 - a) = K₁ := by
        rw [hK₂]
        field_simp
      calc ρ * ‖l'‖ ≤ ρ * (‖l‖ + ‖l' - l‖) := by
            gcongr
            calc ‖l'‖ = ‖l + (l' - l)‖ := by rw [add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
        _ ≤ K₂ * M * (1 - a ^ k) + K₂ * (1 - a) * M * a ^ k := by
            rw [h10, mul_add]
            exact add_le_add hl h9
        _ = _ := by ring
  -- the other radii
  intro r hr hrρ
  obtain ⟨k, hk1, hk2⟩ :=
    exists_nat_pow_near_of_lt_one (div_pos hr hρ) ((div_le_one hρ).2 hrρ) hθ hθ1
  obtain ⟨c, l, hcl, -⟩ := hiter k
  rw [lt_div_iff₀ hρ] at hk1
  rw [div_le_iff₀ hρ] at hk2
  refine ⟨c, l, ?_⟩
  refine (CylinderGeometry.eLpNorm_avgMeasure_le (G := euclidean d) hs z hr hk2 _).trans
    ((mul_le_mul_right hcl _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (θ ^ k * ρ / r) ^ (d : ℝ) ≤ D := by
    refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg d)
    rw [div_le_div_iff₀ hr hθ, one_mul]
    calc θ ^ k * ρ * θ = θ ^ (k + 1) * ρ := by ring
      _ ≤ r := hk1.le
  have h2 : t ^ k ≤ (r / ρ) ^ (1 + α) / t := by
    rw [le_div_iff₀ ht0, ← pow_succ, ht, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, mul_comm,
      Real.rpow_mul hθ.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hρ).2 hk1.le) (by positivity)
  have h3 : M ≤ (1 + 4 / t) * (X + N) := by
    have h4 : 0 ≤ 4 / t * X := by positivity
    calc M = X + 4 / t * N := hM
      _ ≤ X + 4 / t * N + (4 / t * X + N) := by linarith
      _ = _ := by ring
  calc (θ ^ k * ρ / r) ^ (d : ℝ) * (M * t ^ k) ≤
        D * ((1 + 4 / t) * (X + N) * ((r / ρ) ^ (1 + α) / t)) := by gcongr
    _ = _ := by ring

end EllipticRegularity
