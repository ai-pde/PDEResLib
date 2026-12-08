import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Basic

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
    (hK : ∀ n, ‖Rn n‖ ≤ K) (hconv : ∀ x : A.domain, Tendsto (fun n => B n x) atTop (𝓝 (A x)))
    (y : X) : Tendsto (fun n => Rn n y) atTop (𝓝 (R y)) := by
  obtain ⟨hx, hy⟩ := hR y
  set x : A.domain := ⟨R y, hx⟩
  have key : ∀ n, Rn n y - R y = Rn n (B n (x : X) - A x) := by
    intro n
    have h1 := hRn n (R y)
    calc Rn n y - R y = Rn n y - Rn n (lam • R y - B n (R y)) := by rw [h1]
      _ = Rn n (y - (lam • R y - B n (R y))) := (map_sub _ _ _).symm
      _ = Rn n (B n (x : X) - A x) := by
        congr 1
        calc y - (lam • R y - B n (R y)) = (lam • R y - A x) - (lam • R y - B n (R y)) := by
              rw [hy]
          _ = B n (x : X) - A x := by abel
  have hlim : Tendsto (fun n => B n (x : X) - A x) atTop (𝓝 0) := by
    simpa using (hconv x).sub_const (A x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (by simpa using (tendsto_norm_zero.comp hlim).const_mul K)
  rw [key n]
  exact ((Rn n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _))

end C0Semigroup
