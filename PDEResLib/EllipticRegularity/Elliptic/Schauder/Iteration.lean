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

* `ApproximationSpace.exists_approximation_of_improvement`,
  `ApproximationSpace.exists_approximation_of_improvement_of_slope`: one element of the space
  approximates the function on all scales.
* `exists_uniform_affine_iteration`, `exists_affine_iteration`: the iteration over all scales.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Edizioni della Normale, 2012, Chapter 5.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- **Approximation by improvement.** Let `P` be a set of elements of an approximation space with
the growth exponent `m < β`. If every approximation of `u` in `P` on `Q_r(z)` has an improvement on
`Q_{θr}(z)`, then one element of the space approximates `u` on all `Q_r(z)`, `r ≤ ρ`, with an error
of the order `β`. -/
theorem ApproximationSpace.exists_approximation_of_improvement {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {G : CylinderGeometry X μ} {s : ℝ≥0∞} {m : ℝ} (V : ApproximationSpace G s m)
    (hs : 1 ≤ s) {β θ : ℝ} (hβ : 0 ≤ β) (hmβ : m < β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Set (X → ℝ)) (z : X) (ρ X₀ N : ℝ) (u p₀ : X → ℝ), P ⊆ V.carrier →
      0 < ρ → 0 ≤ X₀ → 0 ≤ N → p₀ ∈ P →
      eLpNorm (u - p₀) s (G.avgMeasure z ρ) ≤ ENNReal.ofReal X₀ →
      (∀ (r Y : ℝ) (p : X → ℝ), 0 < r → r ≤ ρ → 0 ≤ Y → p ∈ P →
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal Y →
        ∃ p' ∈ P, eLpNorm (u - p') s (G.avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (θ ^ β / 2 * Y + N * (r / ρ) ^ β)) →
      ∃ p ∈ V.carrier, ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (u - p) s (G.avgMeasure z r) ≤ ENNReal.ofReal (C * (X₀ + N) * (r / ρ) ^ β) := by
  obtain ⟨C, hC, hiter⟩ :=
    EllipticRegularity.exists_approximation_of_improvement G hs hβ hθ hθ1
  obtain ⟨C', hC', hcamp⟩ := V.existsUnique_approximation hs hβ hmβ
  refine ⟨C' * C, by positivity, fun P z ρ X₀ N u p₀ hP hρ hX₀ hN hp₀ hstart hstep ↦ ?_⟩
  obtain ⟨p, ⟨hp, hpu⟩, -⟩ := hcamp z ρ (C * (X₀ + N)) u hρ (by positivity) fun r hr hrρ ↦
    (hiter P z ρ X₀ N u p₀ hρ hX₀ hN hp₀ hstart hstep r hr hrρ).imp fun p hp ↦ ⟨hP hp.1, hp.2⟩
  exact ⟨p, hp, by simpa only [mul_assoc] using hpu⟩

/-- **Approximation by improvement with a slope term.** Let the elements of an approximation space
with the growth exponent `1` be the functions `T(c, l)`, where `T` is additive and `r ‖l‖` is
bounded by the average of `T(c, l)` over `Q_r(z)`. If every approximation of `u` by `T(c, l)` on
`Q_r(z)` has an improvement on `Q_{θr}(z)` up to the error `(r/ρ)^β (ε ρ ‖l‖ + N)`, where `β > 1`
and `ε` is small, then one function `T(c, l)` approximates `u` on all `Q_r(z)`, `r ≤ ρ`, with an
error of the order `β`. -/
theorem ApproximationSpace.exists_approximation_of_improvement_of_slope {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {G : CylinderGeometry X μ}
    {s : ℝ≥0∞} (V : ApproximationSpace G s 1) (hs : 1 ≤ s) {β θ K : ℝ} (hβ : 1 < β) (hθ : 0 < θ)
    (hθ1 : θ < 1) (hK : 0 < K) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (T : ℝ × E → X → ℝ) (z : X) (ε N ρ X₀ : ℝ) (u : X → ℝ),
      (∀ v w, T v - T w = T (v - w)) → (∀ p, p ∈ V.carrier ↔ ∃ v, T v = p) →
      (∀ v r, 0 < r → ENNReal.ofReal (r * ‖v.2‖) ≤
        ENNReal.ofReal K * eLpNorm (T v) s (G.avgMeasure z r)) →
      0 ≤ ε → ε ≤ ε₀ → 0 ≤ N → 0 < ρ → 0 ≤ X₀ →
      eLpNorm u s (G.avgMeasure z ρ) ≤ ENNReal.ofReal X₀ →
      (∀ (r Y : ℝ) (v : ℝ × E), 0 < r → r ≤ ρ → 0 ≤ Y →
        eLpNorm (u - T v) s (G.avgMeasure z r) ≤ ENNReal.ofReal Y →
        ∃ w, eLpNorm (u - T w) s (G.avgMeasure z (θ * r)) ≤
          ENNReal.ofReal (θ ^ β / 2 * Y + (r / ρ) ^ β * (ε * (ρ * ‖v.2‖) + N))) →
      ∃ v, ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (u - T v) s (G.avgMeasure z r) ≤ ENNReal.ofReal (C * (X₀ + N) * (r / ρ) ^ β) := by
  obtain ⟨ε₀, C, hε₀, hC, hiter⟩ :=
    EllipticRegularity.exists_approximation_of_improvement_of_slope G hs hβ hθ hθ1 hK
  obtain ⟨C', hC', hcamp⟩ := V.existsUnique_approximation hs (by linarith) hβ
  refine ⟨ε₀, C' * C, hε₀, by positivity,
    fun T z ε N ρ X₀ u hsub hmem hT hε hε0 hN hρ hX₀ hu hstep ↦ ?_⟩
  -- the slope depends only on the function
  have hσ : ∀ v, (Function.invFun T (T v)).2 = v.2 := fun v ↦ by
    have h1 := hT (Function.invFun T (T v) - v) 1 one_pos
    rw [← hsub, Function.invFun_eq (f := T) ⟨v, rfl⟩, sub_self, eLpNorm_zero, mul_zero,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, one_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have h0 : T 0 = 0 := by simpa using (hsub 0 0).symm
  have happ := hiter (range T) (fun p ↦ ‖(Function.invFun T p).2‖) z ε N ρ X₀ u 0 hε hε0 hN hρ hX₀
    ⟨0, h0⟩ (by rw [← h0, hσ]; exact norm_zero) (by
      rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ r D hr hD h
      rw [hsub] at h
      have h1 := (hT (w - v) r hr).trans (mul_le_mul_right h _)
      rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      rw [hσ, hσ]
      have h2 := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' w.2 v.2) hr.le
      rw [mul_add] at h2
      exact h2.trans (add_le_add le_rfl h1)) (by rwa [sub_zero]) (by
      rintro r Y _ hr hrρ hY ⟨v, rfl⟩ hv
      obtain ⟨w, hw⟩ := hstep r Y v hr hrρ hY hv
      exact ⟨_, ⟨w, rfl⟩, by rwa [hσ]⟩)
  obtain ⟨p, ⟨hp, hpu⟩, -⟩ := hcamp z ρ (C * (X₀ + N)) u hρ (by positivity) fun r hr hrρ ↦
    (happ r hr hrρ).imp fun p hp ↦ ⟨(hmem p).2 hp.1, hp.2⟩
  obtain ⟨v, rfl⟩ := (hmem p).1 hp
  exact ⟨v, by simpa only [mul_assoc] using hpu⟩

/-- A sum with the weights `1`, `a`, `b` is at most `1 + a + b` times the sum. -/
theorem weighted_add_three_le {x y w a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : x + a * y + b * w ≤ (1 + a + b) * (x + y + w) := by
  have h : 0 ≤ (a + b) * x + (1 + b) * y + (1 + a) * w := by positivity
  linarith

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
improvement property is approximated by one affine function with the error `C (X + N) (r/ρ)^{1+α}`
on all balls `B_r(z)`, `r ≤ ρ`, where `X` is the average of `u` over `B_ρ(z)`. -/
theorem exists_uniform_affine_iteration (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α θ : ℝ} (hα : 0 < α)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (ε N ρ X : ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ N → 0 < ρ → 0 ≤ X →
      ImprovesAffine s α θ ε N ρ z u →
      eLpNorm u s ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal X →
      ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ ρ →
        eLpNorm (fun y ↦ u y - (c + l (y - z))) s ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C * (X + N) * (r / ρ) ^ (1 + α)) := by
  obtain ⟨K, hK0, hK⟩ := exists_affine_coeff_le d hs
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := (affineSpace d hs).exists_approximation_of_improvement_of_slope
    (E := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hs (by linarith : (1 : ℝ) < 1 + α) hθ hθ1 hK0
  refine ⟨ε₀, C, hε₀, hC, fun z ε N ρ X u hε hε0 hN hρ hX himp hu ↦ ?_⟩
  have hmem : ∀ p, p ∈ (affineSpace d hs).carrier ↔
      ∃ v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), (fun y ↦ v.1 + v.2 (y - z)) = p := fun p ↦
    ⟨fun ⟨v, hv⟩ ↦ ⟨(v.1 + v.2 z, v.2), by ext y; simp [← hv, affineFun_apply]⟩,
      fun ⟨v, hv⟩ ↦ ⟨(v.1 - v.2 z, v.2), by ext y; simp [← hv, affineFun_apply]; ring⟩⟩
  obtain ⟨v, hv⟩ := h (fun v y ↦ v.1 + v.2 (y - z)) z ε N ρ X u
    (fun v w ↦ by ext y; simp; ring) hmem
    (fun v r hr ↦ (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans (hK z r v.1 v.2 hr))
    hε hε0 hN hρ hX hu
    fun r Y v hr hrρ hY hv ↦ (himp r v.1 Y v.2 hr hrρ hY hv).elim fun c ⟨l, h⟩ ↦ ⟨(c, l), h⟩
  exact ⟨v.1, v.2, hv⟩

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
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := exists_uniform_affine_iteration d hs hα hθ hθ1
  exact ⟨ε₀, C, hε₀, hC, fun z ε N ρ X u hε hε0 hN hρ hX himp hu r hr hrρ ↦
    (h z ε N ρ X u hε hε0 hN hρ hX himp hu).imp fun c ⟨l, h⟩ ↦ ⟨l, h r hr hrρ⟩⟩

end EllipticRegularity
