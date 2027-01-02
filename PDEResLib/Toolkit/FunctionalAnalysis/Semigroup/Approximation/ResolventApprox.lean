import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Basic

/-!
# Convergence of resolvents of approximating operators

Let `A` be an operator with a right inverse `R` of `λ − A`, and `B_n` bounded operators with
inverses `R_n` of `λ − B_n`, uniformly bounded. If `B_n x → A x` for every `x ∈ D(A)`, then
`R_n y → R y` for every `y` (`tendsto_resolvent_of_tendsto`). Proof: with `x = R y ∈ D(A)`,
`R_n y − x = R_n((λ − A)x − (λ − B_n)x) = R_n((B_n − A) x) → 0`.

This replaces the Trotter–Kato theorem in regularity arguments: a bounded regularization with
uniform estimates in a smaller space has resolvents converging to the true resolvent.
-/

open Filter Topology

namespace C0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Resolvent approximation.** -/
theorem tendsto_resolvent_of_tendsto {A : X →ₗ.[ℂ] X} {lam : ℂ} (R : X → X)
    (hR : ∀ y, ∃ hx : R y ∈ A.domain, lam • R y - A ⟨R y, hx⟩ = y)
    (B Rn : ℕ → X →L[ℂ] X) (hRn : ∀ n x, Rn n (lam • x - B n x) = x) {K : ℝ}
    (hK : ∀ n, ‖Rn n‖ ≤ K) (hconv : ∀ x : A.domain, Tendsto (fun n ↦ B n x) atTop (𝓝 (A x)))
    (y : X) : Tendsto (fun n ↦ Rn n y) atTop (𝓝 (R y)) := by
  obtain ⟨hx, hy⟩ := hR y
  have key (n : ℕ) : Rn n y - R y = Rn n (B n (R y) - A ⟨R y, hx⟩) := by
    calc Rn n y - R y = Rn n y - Rn n (lam • R y - B n (R y)) := by rw [hRn]
      _ = _ := by rw [← map_sub]; congr 1; linear_combination (norm := module) -hy
  have hlim : Tendsto (fun n ↦ B n (R y) - A ⟨R y, hx⟩) atTop (𝓝 0) := by
    simpa using (hconv ⟨R y, hx⟩).sub_const (A ⟨R y, hx⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_norm_zero.comp hlim).const_mul K)
  rw [key n]
  exact (Rn n).le_of_opNorm_le (hK n) _

end C0Semigroup
