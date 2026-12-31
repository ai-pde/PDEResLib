import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Absorption with a weight

In a local estimate `δ^k g(z) ≤ a + θ δ^k sup_{B_δ(z)} g` the last term is absorbed for small `θ`,
if `g` is bounded. The proof looks at the supremum of `g` with the weight `(R − dist(z, x₀))^k`. The
bound of `g` does not enter the result.

## Main results

* `le_of_local_absorption`: the bound of `g` in the interior of a ball.
-/

open Set Metric

namespace EllipticRegularity

/-- **Absorption with a weight.** Let `g ≥ 0` be bounded on `B_R(x₀) ∩ Ω`, and suppose that
`δ^k g(z) ≤ a + 2^{−(k+1)} δ^k M` whenever `z ∈ B_R(x₀) ∩ Ω`, `2δ ≤ R − dist(z, x₀)` and `g ≤ M` on
`B̄_δ(z) ∩ Ω`. Then `(R − dist(z, x₀))^k g(z) ≤ 2^{k+1} a` in `B_R(x₀) ∩ Ω`. -/
theorem le_of_local_absorption {X : Type*} [PseudoMetricSpace X] {Ω : Set X} {x₀ : X} {R a K : ℝ}
    {k : ℕ} {g : X → ℝ} (hg0 : ∀ z ∈ ball x₀ R ∩ Ω, 0 ≤ g z) (hgK : ∀ z ∈ ball x₀ R ∩ Ω, g z ≤ K)
    (h : ∀ z ∈ ball x₀ R ∩ Ω, ∀ δ M, 0 < δ → 2 * δ ≤ R - dist z x₀ →
      (∀ y ∈ closedBall z δ ∩ Ω, g y ≤ M) → δ ^ k * g z ≤ a + (1 / 2) ^ (k + 1) * (δ ^ k * M)) :
    ∀ z ∈ ball x₀ R ∩ Ω, (R - dist z x₀) ^ k * g z ≤ 2 ^ (k + 1) * a := by
  intro z₀ hz₀
  set V := ball x₀ R ∩ Ω with hV
  set w : X → ℝ := fun z ↦ (R - dist z x₀) ^ k * g z with hw
  have hD : ∀ z ∈ V, 0 < R - dist z x₀ := fun z hz ↦ sub_pos.2 (mem_ball.1 hz.1)
  have hbdd : BddAbove (w '' V) := by
    refine ⟨R ^ k * K, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact mul_le_mul (pow_le_pow_left₀ (hD z hz).le (sub_le_self _ dist_nonneg) k) (hgK z hz)
      (hg0 z hz) (pow_nonneg ((hD z hz).le.trans (sub_le_self _ dist_nonneg)) k)
  set s := sSup (w '' V) with hs
  have hle : ∀ z ∈ V, w z ≤ s := fun z hz ↦ le_csSup hbdd (mem_image_of_mem w hz)
  have hstep : ∀ z ∈ V, w z ≤ 2 ^ k * a + s / 2 := fun z hz ↦ by
    set δ := (R - dist z x₀) / 2 with hδ
    have hδ0 : 0 < δ := half_pos (hD z hz)
    have h1 := h z hz δ (s / δ ^ k) hδ0 (by rw [hδ]; linarith) fun y hy ↦ by
      have h2 : δ ≤ R - dist y x₀ := by
        have := dist_triangle y z x₀
        have := mem_closedBall.1 hy.1
        linarith
      have hyV : y ∈ V := ⟨mem_ball.2 (by linarith), hy.2⟩
      rw [le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0.le h2 k) (hg0 y hyV)).trans
        (hle y hyV)
    rw [mul_div_cancel₀ _ (by positivity : δ ^ k ≠ 0)] at h1
    have h3 : w z = 2 ^ k * (δ ^ k * g z) := by
      rw [hw, ← mul_assoc, ← mul_pow, hδ, mul_div_cancel₀ _ two_ne_zero]
    have h4 : (2 : ℝ) ^ k * (1 / 2) ^ (k + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc w z = 2 ^ k * (δ ^ k * g z) := h3
      _ ≤ 2 ^ k * (a + (1 / 2) ^ (k + 1) * s) := by gcongr
      _ = 2 ^ k * a + 2 ^ k * (1 / 2) ^ (k + 1) * s := by ring
      _ = _ := by rw [h4]; ring
  have h5 : s ≤ 2 ^ k * a + s / 2 := csSup_le ⟨_, mem_image_of_mem w hz₀⟩ (by
    rintro _ ⟨z, hz, rfl⟩
    exact hstep z hz)
  calc w z₀ ≤ s := hle z₀ hz₀
    _ ≤ 2 * (2 ^ k * a) := by linarith
    _ = _ := by ring

end EllipticRegularity
