import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Diagonal subsequences

Countably many properties of subsequences, each of which can be achieved by passing to a further
subsequence, can be achieved by one subsequence.

## Main results

* `PDEResLib.exists_strictMono_forall`.
-/

open Filter

namespace PDEResLib

/-- **The diagonal argument.** Let `P k φ` be properties of subsequences `φ` such that every
subsequence has a further subsequence with `P k`, `P k` passes to subsequences, and `P k` holds if
it holds for a tail. Then one subsequence satisfies all the `P k`. -/
theorem exists_strictMono_forall {P : ℕ → (ℕ → ℕ) → Prop}
    (hex : ∀ k φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ))
    (hsub : ∀ k φ ψ, StrictMono ψ → P k φ → P k (φ ∘ ψ))
    (htail : ∀ k φ m, P k (fun n ↦ φ (n + m)) → P k φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k φ := by
  choose! ψ hψ hP using hex
  let Φ : ℕ → ℕ → ℕ := fun k ↦ Nat.rec (ψ 0 id) (fun k φ ↦ φ ∘ ψ (k + 1) φ) k
  have h0 : Φ 0 = ψ 0 id := rfl
  have hs (k : ℕ) : Φ (k + 1) = Φ k ∘ ψ (k + 1) (Φ k) := rfl
  have hΦ (k : ℕ) : StrictMono (Φ k) := by
    induction k with
    | zero => exact hψ 0 id strictMono_id
    | succ k ih => exact ih.comp (hψ (k + 1) (Φ k) ih)
  have hPΦ (k : ℕ) : P k (Φ k) := by
    cases k with
    | zero => exact hP 0 id strictMono_id
    | succ k => exact hP (k + 1) (Φ k) (hΦ k)
  have hd : StrictMono fun n ↦ Φ n n := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have h1 : n + 1 ≤ ψ (n + 1) (Φ n) (n + 1) := (hψ (n + 1) (Φ n) (hΦ n)).le_apply
    exact hΦ n (Nat.lt_of_succ_le h1)
  refine ⟨fun n ↦ Φ n n, hd, fun k ↦ htail k _ k ?_⟩
  have hθ (n : ℕ) : ∃ θ : ℕ → ℕ, Φ (n + k) = Φ k ∘ θ := by
    induction n with
    | zero => exact ⟨id, by rw [Nat.zero_add]; rfl⟩
    | succ n ih =>
      obtain ⟨θ, h⟩ := ih
      refine ⟨θ ∘ ψ (n + k + 1) (Φ (n + k)), ?_⟩
      rw [show n + 1 + k = n + k + 1 by omega, hs, h]
      rfl
  choose θ hθ using hθ
  have e : (fun n ↦ Φ (n + k) (n + k)) = Φ k ∘ fun n ↦ θ n (n + k) := funext fun n ↦ by
    rw [hθ n]
    rfl
  have hχ : StrictMono fun n ↦ θ n (n + k) := fun m n hmn ↦ (hΦ k).lt_iff_lt.1 <| by
    have h1 : Φ (m + k) (m + k) < Φ (n + k) (n + k) := hd (by omega)
    rwa [hθ m, hθ n] at h1
  rw [e]
  exact hsub k _ _ hχ (hPΦ k)

end PDEResLib
