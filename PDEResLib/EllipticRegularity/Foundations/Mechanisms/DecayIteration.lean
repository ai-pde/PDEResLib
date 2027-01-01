import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Iteration of a decay estimate over geometric scales

Let `P` be a class of functions. Suppose that an approximation of `u` by an element of `P` on a
cylinder improves by the factor `θ^β/2` on the cylinder which is `θ` times smaller, up to an error
of the size `r^β`. Then `u` is approximated by elements of `P` with the error `r^β` on all smaller
cylinders. Nothing else is assumed about `P`.

## Main results

* `exists_approximation_of_improvement`: the iteration over all scales.
* `exists_approximation_of_improvement_of_slope`: the iteration when the error also contains a small
  multiple of the slope of the approximating function.
-/

open MeasureTheory Set
open scoped ENNReal

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **From geometric scales to all scales.** An approximation of `u` by elements of `P` with the
error `M θ^{βk}` on the cylinders `Q_{θ^k ρ}(z)` gives one with the error `C M (r/ρ)^β` on all
cylinders `Q_r(z)`, `r ≤ ρ`. -/
theorem exists_approximation_of_geometric (G : CylinderGeometry X μ) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Set (X → ℝ)) (z : X) (ρ M : ℝ) (u : X → ℝ), 0 < ρ → 0 ≤ M →
      (∀ k : ℕ, ∃ p ∈ P, eLpNorm (u - p) s (G.avgMeasure z (θ ^ k * ρ)) ≤
        ENNReal.ofReal (M * (θ ^ β) ^ k)) →
      ∀ r, 0 < r → r ≤ ρ → ∃ p ∈ P,
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal (C * M * (r / ρ) ^ β) := by
  have ht0 : 0 < θ ^ β := Real.rpow_pos_of_pos hθ _
  refine ⟨(1 / θ) ^ G.dim / θ ^ β, by positivity, fun P z ρ M u hρ hM0 hiter r hr hrρ ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ :=
    exists_nat_pow_near_of_lt_one (div_pos hr hρ) ((div_le_one hρ).2 hrρ) hθ hθ1
  obtain ⟨p, hp, hpu⟩ := hiter k
  refine ⟨p, hp, (CylinderGeometry.eLpNorm_avgMeasure_le (G := G) hs z hr
    ((div_le_iff₀ hρ).1 hk2) _).trans ((mul_le_mul_right hpu _).trans ?_)⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : θ ^ k * ρ / r ≤ 1 / θ := by
    rw [lt_div_iff₀ hρ, pow_succ] at hk1
    rw [div_le_div_iff₀ hr hθ]
    linarith
  have h2 : (θ ^ β) ^ k ≤ (r / ρ) ^ β / θ ^ β := by
    rw [le_div_iff₀ ht0, ← pow_succ, Real.rpow_pow_comm hθ.le]
    gcongr
  calc (θ ^ k * ρ / r) ^ G.dim * (M * (θ ^ β) ^ k) ≤
        (1 / θ) ^ G.dim * (M * ((r / ρ) ^ β / θ ^ β)) := by
          gcongr
          exact G.dim_nonneg
    _ = _ := by ring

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
  obtain ⟨C, hC, hgeo⟩ := exists_approximation_of_geometric G hs hβ hθ hθ1
  refine ⟨C * (1 + 2 / t), by positivity,
    fun P z ρ X₀ N u p₀ hρ hX₀ hN hp₀ hu himp r hr hrρ ↦ ?_⟩
  set M := X₀ + 2 / t * N with hM
  have hM0 : 0 ≤ M := by positivity
  have hN2 : N ≤ t / 2 * M := by
    rw [hM, mul_add, show t / 2 * (2 / t * N) = N by field_simp]
    exact le_add_of_nonneg_left (by positivity)
  have hiter (k : ℕ) : ∃ p ∈ P,
      eLpNorm (u - p) s (G.avgMeasure z (θ ^ k * ρ)) ≤ ENNReal.ofReal (M * t ^ k) := by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, mul_one]
      exact ⟨p₀, hp₀, hu.trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (by positivity)))⟩
    | succ k ih =>
      obtain ⟨p, hp, hpu⟩ := ih
      obtain ⟨p', hp', h1⟩ := himp (θ ^ k * ρ) (M * t ^ k) p (by positivity)
        (mul_le_of_le_one_left hρ.le (pow_le_one₀ hθ.le hθ1.le)) (by positivity) hp hpu
      rw [mul_div_cancel_right₀ _ hρ.ne', ← Real.rpow_pow_comm hθ.le, ← mul_assoc,
        ← pow_succ'] at h1
      refine ⟨p', hp', h1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      calc t / 2 * (M * t ^ k) + N * t ^ k ≤ t / 2 * (M * t ^ k) + t / 2 * M * t ^ k := by gcongr
        _ = _ := by ring
  obtain ⟨p, hp, hpu⟩ := hgeo P z ρ M u hρ hM0 hiter r hr hrρ
  refine ⟨p, hp, hpu.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C (1 + 2 / t)]
  gcongr
  linarith [(by positivity : 0 ≤ 2 / t * X₀)]

/-- **The change of the slope in one step.** Let `p` have the distance `Y` from `u` on `Q_r(z)`, and
`p'` the distance `t Y` on `Q_{θr}(z)`. If the slopes `σ` of `p` and `p'` differ by at most
`K D / r'` whenever the distance of `p` and `p'` on `Q_{r'}(z)` is `D`, then `σ(p')` is at most
`σ(p) + K (θ^{-dim} + t) Y / (θ r)`. -/
private theorem mul_slope_le_of_improvement (G : CylinderGeometry X μ) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {θ K t r Y : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) (hr : 0 < r) (hY : 0 ≤ Y) {z : X}
    {σ : (X → ℝ) → ℝ} {u p p' : X → ℝ}
    (hσ : ∀ r D, 0 < r → 0 ≤ D →
      eLpNorm (p' - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal D → r * σ p' ≤ r * σ p + K * D)
    (hp : eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal Y)
    (hp' : eLpNorm (u - p') s (G.avgMeasure z (θ * r)) ≤ ENNReal.ofReal (t * Y)) :
    θ * r * σ p' ≤ θ * r * σ p + K * (((1 / θ) ^ G.dim + t) * Y) := by
  refine hσ _ _ (by positivity) (by positivity) ?_
  have h1 := CylinderGeometry.eLpNorm_avgMeasure_le (G := G) hs z (mul_pos hθ hr)
    (mul_le_of_le_one_left hr.le hθ1.le) (u - p)
  rw [show r / (θ * r) = 1 / θ by field_simp] at h1
  rw [← sub_sub_sub_cancel_left p p' u, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  exact (eLpNorm_sub_le hs).trans (add_le_add (h1.trans (mul_le_mul_right hp _)) hp')

/-- **Iteration over the scales with a slope term.** Let `σ p` be a number, the slope of `p`, which
changes by at most `K D/r` between two elements of `P` with the distance `D` on `Q_r(z)`. If the
distance `Y` of `u` from `p ∈ P` on `Q_r(z)` becomes `θ^β Y/2 + (r/ρ)^β (ε ρ σ(p) + N)` on
`Q_{θr}(z)` for another element of `P`, where `β > 1` and `ε` is small, then the distance of `u`
from `P` on `Q_r(z)` is at most `C (X₀ + N) (r/ρ)^β`. The slopes stay bounded because their
differences form a geometric series. -/
theorem exists_approximation_of_improvement_of_slope (G : CylinderGeometry X μ) {s : ℝ≥0∞}
    (hs : 1 ≤ s) {β θ K : ℝ} (hβ : 1 < β) (hθ : 0 < θ) (hθ1 : θ < 1) (hK : 0 < K) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (P : Set (X → ℝ)) (σ : (X → ℝ) → ℝ) (z : X) (ε N ρ X₀ : ℝ)
      (u p₀ : X → ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ N → 0 < ρ → 0 ≤ X₀ → p₀ ∈ P → σ p₀ = 0 →
      (∀ p ∈ P, ∀ p' ∈ P, ∀ r D, 0 < r → 0 ≤ D →
        eLpNorm (p' - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal D → r * σ p' ≤ r * σ p + K * D) →
      eLpNorm (u - p₀) s (G.avgMeasure z ρ) ≤ ENNReal.ofReal X₀ →
      (∀ (r Y : ℝ) (p : X → ℝ), 0 < r → r ≤ ρ → 0 ≤ Y → p ∈ P →
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal Y →
        ∃ p' ∈ P, eLpNorm (u - p') s (G.avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (θ ^ β / 2 * Y + (r / ρ) ^ β * (ε * (ρ * σ p) + N))) →
      ∀ r, 0 < r → r ≤ ρ → ∃ p ∈ P,
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal (C * (X₀ + N) * (r / ρ) ^ β) := by
  have hβ0 : 0 < β := by linarith
  set t := θ ^ β with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  set a := θ ^ (β - 1) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hθ _
  have h1a : 0 < 1 - a := sub_pos.2 (Real.rpow_lt_one hθ.le hθ1 (by linarith))
  have hta : t = θ * a := by rw [ht, ha, ← Real.rpow_one_add' hθ.le (by linarith)]; ring_nf
  set D := (1 / θ) ^ G.dim
  have hD0 : 0 < D := by positivity
  set K₁ := K * (t + D) / θ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set K₂ := K₁ / (1 - a) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hK₂a : K₂ * (1 - a) = K₁ := div_mul_cancel₀ _ h1a.ne'
  obtain ⟨C, hC, hiter⟩ := exists_approximation_of_geometric G hs hβ0.le hθ hθ1
  refine ⟨t / (4 * K₂), C * (1 + 4 / t), by positivity, by positivity,
    fun P σ z ε N ρ X₀ u p₀ hε hε0 hN hρ hX hp₀ hσ₀ hσ hu himp r hr hrρ ↦ ?_⟩
  set M := X₀ + 4 / t * N with hM
  have hM0 : 0 ≤ M := by positivity
  have hN4 : N ≤ t / 4 * M := by
    rw [hM, mul_add, show t / 4 * (4 / t * N) = N by field_simp]
    exact le_add_of_nonneg_left (by positivity)
  have hk (k : ℕ) : ∃ p ∈ P, eLpNorm (u - p) s (G.avgMeasure z (θ ^ k * ρ)) ≤
      ENNReal.ofReal (M * t ^ k) ∧ ρ * σ p ≤ K₂ * M * (1 - a ^ k) := by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, mul_one, sub_self, mul_zero]
      exact ⟨p₀, hp₀, hu.trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (by positivity))), by simp [hσ₀]⟩
    | succ k ih =>
      obtain ⟨p, hp, hpu, hpσ⟩ := ih
      have hr0 : 0 < θ ^ k * ρ := by positivity
      obtain ⟨p', hp', h1⟩ := himp (θ ^ k * ρ) (M * t ^ k) p hr0
        (mul_le_of_le_one_left hρ.le (pow_le_one₀ hθ.le hθ1.le)) (by positivity) hp hpu
      have h2 : eLpNorm (u - p') s (G.avgMeasure z (θ * (θ ^ k * ρ))) ≤
          ENNReal.ofReal (t * (M * t ^ k)) := by
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_div_cancel_right₀ _ hρ.ne', ← Real.rpow_pow_comm hθ.le]
        have h3 : ε * (ρ * σ p) ≤ t / 4 * M := by
          calc ε * (ρ * σ p) ≤ ε * (K₂ * M) :=
                mul_le_mul_of_nonneg_left (hpσ.trans (mul_le_of_le_one_right (by positivity)
                  (sub_le_self _ (by positivity)))) hε
            _ ≤ t / (4 * K₂) * (K₂ * M) := by gcongr
            _ = _ := by field_simp
        calc t / 2 * (M * t ^ k) + t ^ k * (ε * (ρ * σ p) + N) ≤
              t / 2 * (M * t ^ k) + t ^ k * (t / 4 * M + t / 4 * M) := by gcongr
          _ = _ := by ring
      refine ⟨p', hp', by rwa [pow_succ' θ, mul_assoc, pow_succ' t, mul_left_comm M], ?_⟩
      have h8 := mul_slope_le_of_improvement G hs hθ hθ1 ht0.le hr0 (by positivity)
        (hσ p hp p' hp') hpu h2
      have h9 : ρ * σ p' ≤ ρ * σ p + K₁ * M * a ^ k := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < θ * θ ^ k)
        convert h8 using 1
        · ring
        · rw [hK₁, show t ^ k = θ ^ k * a ^ k by rw [hta, mul_pow]]
          field_simp
          ring
      calc ρ * σ p' ≤ K₂ * M * (1 - a ^ k) + K₂ * (1 - a) * M * a ^ k := by
            rw [hK₂a]
            linarith
        _ = _ := by ring
  obtain ⟨p, hp, hpu⟩ := hiter P z ρ M u hρ hM0 (fun k ↦ (hk k).imp fun p h ↦ ⟨h.1, h.2.1⟩) r hr hrρ
  refine ⟨p, hp, hpu.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc C (1 + 4 / t)]
  gcongr
  linarith [(by positivity : 0 ≤ 4 / t * X₀)]

/-- **Power decay from geometric decay.** If a nonnegative increasing function `φ` on `(0, R]`
satisfies `φ(θ r) ≤ γ φ(r)`, then `φ(r) ≤ C (r/R)^α φ(R)`, with an exponent `α < 1` and a constant
which depend only on `θ` and `γ`. -/
theorem exists_le_rpow_of_geometric_decay {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hγ1 : γ < 1) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (φ : ℝ → ℝ) (R : ℝ), 0 < R →
      (∀ r, 0 < r → r ≤ R → 0 ≤ φ r) → (∀ r s, 0 < r → r ≤ s → s ≤ R → φ r ≤ φ s) →
      (∀ r, 0 < r → r ≤ R → φ (θ * r) ≤ γ * φ r) →
      ∀ r, 0 < r → r ≤ R → φ r ≤ C * (r / R) ^ α * φ R := by
  obtain ⟨α, C, hα, hC, h⟩ := exists_le_rpow_of_le_mul_add hθ hθ1 (le_max_right γ 0)
    (max_lt hγ1 one_pos) one_pos
  refine ⟨min α (1 / 2), C, by positivity, (min_le_right _ _).trans_lt (by norm_num), hC,
    fun φ R hR h0 hmono hdecay r hr hrR ↦ ?_⟩
  refine (h φ R 0 hR le_rfl h0 (fun r hr s hs hrs ↦ hmono r s hr.1 hrs hs.2) (fun r hr hrR ↦ ?_)
    r hr hrR).trans ?_
  · rw [zero_mul, add_zero]
    exact (hdecay r hr hrR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 r hr hrR))
  · rw [zero_mul, add_zero]
    have := h0 R hR le_rfl
    gcongr C * ?_ * _
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hR).2 hrR) (min_le_left _ _)

end EllipticRegularity
