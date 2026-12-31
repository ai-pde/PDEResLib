import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure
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
  set t := θ ^ β with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  set D := (1 / θ) ^ G.dim with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D / t, by positivity, fun P z ρ M u hρ hM0 hiter r hr hrρ ↦ ?_⟩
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
  calc (θ ^ k * ρ / r) ^ G.dim * (M * t ^ k) ≤ D * (M * ((r / ρ) ^ β / t)) := by gcongr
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
  obtain ⟨p, hp, hpu⟩ := hgeo P z ρ M u hρ hM0 hiter r hr hrρ
  refine ⟨p, hp, hpu.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h3 : M ≤ (1 + 2 / t) * (X₀ + N) := by
    have h4 : 0 ≤ 2 / t * X₀ := by positivity
    calc M = X₀ + 2 / t * N := hM
      _ ≤ X₀ + 2 / t * N + (2 / t * X₀ + N) := by linarith
      _ = _ := by ring
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc C]
  gcongr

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
  have ha1 : a < 1 := Real.rpow_lt_one hθ.le hθ1 (by linarith)
  have hta : t = θ * a := by
    rw [ht, ha, ← Real.rpow_one_add' hθ.le (by linarith)]
    congr 1
    ring
  set D := (1 / θ) ^ G.dim with hD
  have hD0 : 0 < D := by positivity
  set K₁ := K * (t + D) / θ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set K₂ := K₁ / (1 - a) with hK₂
  have h1a : 0 < 1 - a := by linarith
  have hK₂0 : 0 < K₂ := by positivity
  obtain ⟨C, hC, hiter⟩ := exists_approximation_of_geometric G hs hβ0.le hθ hθ1
  refine ⟨t / (4 * K₂), C * (1 + 4 / t), by positivity, by positivity,
    fun P σ z ε N ρ X₀ u p₀ hε hε0 hN hρ hX hp₀ hσ₀ hσ hu himp r hr hrρ ↦ ?_⟩
  set M := X₀ + 4 / t * N with hM
  have hM0 : 0 ≤ M := by positivity
  have hk : ∀ k : ℕ, ∃ p ∈ P, eLpNorm (u - p) s (G.avgMeasure z (θ ^ k * ρ)) ≤
      ENNReal.ofReal (M * t ^ k) ∧ ρ * σ p ≤ K₂ * M * (1 - a ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨p₀, hp₀, ?_, by simp [hσ₀]⟩
      rw [pow_zero, one_mul, pow_zero, mul_one]
      exact hu.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
    | succ k ih =>
      obtain ⟨p, hp, hpu, hpσ⟩ := ih
      have hr0 : 0 < θ ^ k * ρ := by positivity
      obtain ⟨p', hp', h1⟩ := himp (θ ^ k * ρ) (M * t ^ k) p hr0
        (mul_le_of_le_one_left hρ.le (pow_le_one₀ hθ.le hθ1.le)) (by positivity) hp hpu
      have hr' : θ * (θ ^ k * ρ) = θ ^ (k + 1) * ρ := by ring
      have hratio : (θ ^ k * ρ / ρ) ^ β = t ^ k := by
        rw [mul_div_cancel_right₀ _ hρ.ne', ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, mul_comm,
          Real.rpow_mul hθ.le, Real.rpow_natCast]
      have hak : 0 ≤ a ^ k := by positivity
      have hl1 : ρ * σ p ≤ K₂ * M :=
        hpσ.trans (mul_le_of_le_one_right (by positivity) (by linarith))
      have h2 : eLpNorm (u - p') s (G.avgMeasure z (θ ^ (k + 1) * ρ)) ≤
          ENNReal.ofReal (M * t ^ (k + 1)) := by
        rw [← hr']
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hratio]
        have h3 : ε * (ρ * σ p) ≤ t / 4 * M := by
          calc ε * (ρ * σ p) ≤ ε * (K₂ * M) := by gcongr
            _ ≤ t / (4 * K₂) * (K₂ * M) := by gcongr
            _ = _ := by field_simp
        have h4 : N ≤ t / 4 * M := by
          have h5 : t / 4 * M = t / 4 * X₀ + N := by
            rw [hM]
            field_simp
          have : 0 ≤ t / 4 * X₀ := by positivity
          linarith
        calc t / 2 * (M * t ^ k) + t ^ k * (ε * (ρ * σ p) + N) ≤
              t / 2 * (M * t ^ k) + t ^ k * (t / 4 * M + t / 4 * M) := by gcongr
          _ = _ := by ring
      refine ⟨p', hp', h2, ?_⟩
      -- the difference of the slopes
      have hr1 : 0 < θ ^ (k + 1) * ρ := by positivity
      have h7 : eLpNorm (u - p) s (G.avgMeasure z (θ ^ (k + 1) * ρ)) ≤
          ENNReal.ofReal (D * (M * t ^ k)) := by
        have h8 := CylinderGeometry.eLpNorm_avgMeasure_le (G := G) hs z hr1 (r := θ ^ k * ρ)
          (by rw [← hr']; exact mul_le_of_le_one_left hr0.le hθ1.le) (u - p)
        have h9 : θ ^ k * ρ / (θ ^ (k + 1) * ρ) = 1 / θ := by
          rw [pow_succ]
          field_simp
        rw [h9] at h8
        refine h8.trans ?_
        rw [ENNReal.ofReal_mul hD0.le]
        exact mul_le_mul_right hpu _
      have h8 := hσ p hp p' hp' (θ ^ (k + 1) * ρ) (D * (M * t ^ k) + M * t ^ (k + 1)) hr1
        (by positivity) (by
          rw [← sub_sub_sub_cancel_left p p' u, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (eLpNorm_sub_le hs).trans (add_le_add h7 h2))
      have h9 : ρ * σ p' ≤ ρ * σ p + K₁ * M * a ^ k := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < θ ^ (k + 1))
        calc θ ^ (k + 1) * (ρ * σ p') = θ ^ (k + 1) * ρ * σ p' := by ring
          _ ≤ _ := h8
          _ = θ ^ (k + 1) * (ρ * σ p + K₁ * M * a ^ k) := by
              have h10 : t ^ k = θ ^ k * a ^ k := by rw [hta, mul_pow]
              rw [hK₁, pow_succ t k, h10]
              field_simp
              ring
      have h10 : K₂ * (1 - a) = K₁ := by
        rw [hK₂]
        field_simp
      calc ρ * σ p' ≤ K₂ * M * (1 - a ^ k) + K₂ * (1 - a) * M * a ^ k := by
            rw [h10]
            linarith
        _ = _ := by ring
  obtain ⟨p, hp, hpu⟩ := hiter P z ρ M u hρ hM0 (fun k ↦ (hk k).imp fun p h ↦ ⟨h.1, h.2.1⟩) r hr hrρ
  refine ⟨p, hp, hpu.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h3 : M ≤ (1 + 4 / t) * (X₀ + N) := by
    have h4 : 0 ≤ 4 / t * X₀ := by positivity
    calc M = X₀ + 4 / t * N := hM
      _ ≤ X₀ + 4 / t * N + (4 / t * X₀ + N) := by linarith
      _ = _ := by ring
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc C]
  gcongr

/-- **Power decay from geometric decay.** If a nonnegative increasing function `φ` on `(0, R]`
satisfies `φ(θ r) ≤ γ φ(r)`, then `φ(r) ≤ C (r/R)^α φ(R)`, with an exponent `α < 1` and a constant
which depend only on `θ` and `γ`. -/
theorem exists_le_rpow_of_geometric_decay {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hγ1 : γ < 1) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧ ∀ (φ : ℝ → ℝ) (R : ℝ), 0 < R →
      (∀ r, 0 < r → r ≤ R → 0 ≤ φ r) → (∀ r s, 0 < r → r ≤ s → s ≤ R → φ r ≤ φ s) →
      (∀ r, 0 < r → r ≤ R → φ (θ * r) ≤ γ * φ r) →
      ∀ r, 0 < r → r ≤ R → φ r ≤ C * (r / R) ^ α * φ R := by
  obtain ⟨γ', h1, hγ'1⟩ := exists_between (max_lt hγ1 hθ1)
  obtain ⟨hγγ', hθγ'⟩ := max_lt_iff.1 h1
  have hγ'0 : 0 < γ' := hθ.trans hθγ'
  have hlog : Real.log θ < 0 := Real.log_neg hθ hθ1
  set α := Real.log γ' / Real.log θ with hα
  have hθα : θ ^ α = γ' := by
    rw [Real.rpow_def_of_pos hθ, hα, mul_div_cancel₀ _ hlog.ne, Real.exp_log hγ'0]
  have hα0 : 0 < α := div_pos_of_neg_of_neg (Real.log_neg hγ'0 hγ'1) hlog
  refine ⟨α, γ'⁻¹, hα0, ?_, by positivity, fun φ R hR h0 hmono hdecay r hr hrR ↦ ?_⟩
  · rw [hα, div_lt_one_of_neg hlog]
    exact Real.log_lt_log hθ hθγ'
  have hiter (k : ℕ) : φ (θ ^ k * R) ≤ γ' ^ k * φ R := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : 0 < θ ^ k * R := by positivity
      have h3 : θ ^ k * R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1.le)
      rw [pow_succ', mul_assoc]
      calc φ (θ * (θ ^ k * R)) ≤ γ * φ (θ ^ k * R) := hdecay _ h2 h3
        _ ≤ γ' * φ (θ ^ k * R) := mul_le_mul_of_nonneg_right hγγ'.le (h0 _ h2 h3)
        _ ≤ γ' * (γ' ^ k * φ R) := by gcongr
        _ = _ := by ring
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR)
    ((div_le_one hR).2 hrR) hθ hθ1
  have h2 : θ ^ k * R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1.le)
  have h3 : γ' ^ (k + 1) ≤ (r / R) ^ α := by
    rw [← hθα, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, mul_comm, Real.rpow_mul hθ.le,
      Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) hk1.le hα0.le
  calc φ r ≤ φ (θ ^ k * R) := hmono _ _ hr ((div_le_iff₀ hR).1 hk2) h2
    _ ≤ γ' ^ k * φ R := hiter k
    _ = γ'⁻¹ * γ' ^ (k + 1) * φ R := by rw [pow_succ']; field_simp
    _ ≤ _ := by
      have := h0 R hR le_rfl
      gcongr

end EllipticRegularity
