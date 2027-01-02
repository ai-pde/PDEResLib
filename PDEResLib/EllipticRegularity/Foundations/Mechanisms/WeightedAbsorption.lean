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
  set V := ball x₀ R ∩ Ω
  set w : X → ℝ := fun z ↦ (R - dist z x₀) ^ k * g z with hw
  have hD (z) (hz : z ∈ V) : 0 < R - dist z x₀ := sub_pos.2 (mem_ball.1 hz.1)
  have hbdd : BddAbove (w '' V) := ⟨R ^ k * K, by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : R - dist z x₀ ≤ R := sub_le_self _ dist_nonneg
    exact mul_le_mul (pow_le_pow_left₀ (hD z hz).le h1 k) (hgK z hz) (hg0 z hz)
      (pow_nonneg ((hD z hz).le.trans h1) k)⟩
  set s := sSup (w '' V)
  have hle (z) (hz : z ∈ V) : w z ≤ s := le_csSup hbdd (mem_image_of_mem w hz)
  have h5 : s ≤ 2 ^ k * a + s / 2 := by
    refine csSup_le ⟨_, mem_image_of_mem w hz₀⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, R - dist z x₀ = 2 * δ := ⟨_, (mul_div_cancel₀ _ two_ne_zero).symm⟩
    have hδ0 : 0 < δ := by linarith [hD z hz]
    have h1 := h z hz δ (s / δ ^ k) hδ0 hδ.ge fun y hy ↦ by
      have h2 : δ ≤ R - dist y x₀ := by
        linarith [dist_triangle y z x₀, mem_closedBall.1 hy.1]
      have hyV : y ∈ V := ⟨mem_ball.2 (by linarith), hy.2⟩
      rw [le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0.le h2 k) (hg0 y hyV)).trans
        (hle y hyV)
    rw [mul_div_cancel₀ _ (by positivity : δ ^ k ≠ 0)] at h1
    calc w z = 2 ^ k * (δ ^ k * g z) := by simp only [hw, hδ, mul_pow, mul_assoc]
      _ ≤ 2 ^ k * (a + (1 / 2) ^ (k + 1) * s) := by gcongr
      _ = _ := by rw [one_div_pow, pow_succ]; field_simp
  calc w z₀ ≤ 2 * (2 ^ k * a) := by linarith [hle z₀ hz₀]
    _ = _ := by ring

end EllipticRegularity
