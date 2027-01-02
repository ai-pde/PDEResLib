import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Diagonal subsequences

Countably many properties of subsequences, each of which can be achieved by passing to a further
subsequence, can be achieved by one subsequence.

## Main results

* `PDEResLib.exists_strictMono_forall`.
* `PDEResLib.exists_eventually_of_forall_subseq`: a monotone family of properties holds eventually
  for some parameter if every subsequence has a further subsequence with one of the properties.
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
  let Φ : ℕ → ℕ → ℕ := fun k ↦ Nat.rec id (fun k φ ↦ φ ∘ ψ k φ) k
  have hs (k : ℕ) : Φ (k + 1) = Φ k ∘ ψ k (Φ k) := rfl
  have hΦ (k : ℕ) : StrictMono (Φ k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hψ k (Φ k) ih)
  have hd : StrictMono fun n ↦ Φ n n := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    exact hΦ n (Nat.lt_of_succ_le ((hψ n (Φ n) (hΦ n)).le_apply))
  refine ⟨fun n ↦ Φ n n, hd, fun k ↦ htail k _ (k + 1) ?_⟩
  have hP' : P k (Φ (k + 1)) := hP k (Φ k) (hΦ k)
  generalize k + 1 = l at hP' ⊢
  have hθ (n : ℕ) : ∃ θ : ℕ → ℕ, Φ (n + l) = Φ l ∘ θ := by
    induction n with
    | zero => exact ⟨id, by rw [Nat.zero_add]; rfl⟩
    | succ n ih =>
      obtain ⟨θ, h⟩ := ih
      refine ⟨θ ∘ ψ (n + l) (Φ (n + l)), ?_⟩
      rw [Nat.add_right_comm, hs, h]
      rfl
  choose θ hθ using hθ
  have e : (fun n ↦ Φ (n + l) (n + l)) = Φ l ∘ fun n ↦ θ n (n + l) := funext fun n ↦ by
    rw [hθ n]
    rfl
  have hχ : StrictMono fun n ↦ θ n (n + l) := fun m n hmn ↦ (hΦ l).lt_iff_lt.1 <| by
    have h1 : Φ (m + l) (m + l) < Φ (n + l) (n + l) := hd (by omega)
    rwa [hθ m, hθ n] at h1
  rw [e]
  exact hsub k _ _ hχ hP'

/-- Let `P k n` be properties which become weaker as `k` increases. If every subsequence `φ` has a
further subsequence along which `P k` holds for one `k`, then there is a `k` such that `P k n` holds
for all large `n`. -/
theorem exists_eventually_of_forall_subseq {P : ℕ → ℕ → Prop}
    (hP : ∀ ⦃k l⦄, k ≤ l → ∀ n, P k n → P l n)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ k, ∀ j, P k (φ (ψ j))) :
    ∃ k, ∀ᶠ n in atTop, P k n := by
  by_contra! H
  obtain ⟨φ, hφ, hn⟩ := extraction_forall_of_frequently (P := fun k n ↦ ¬P k n) H
  obtain ⟨ψ, hψ, k, hk⟩ := h φ hφ
  exact hn (ψ k) (hP hψ.le_apply _ (hk k))

end PDEResLib
