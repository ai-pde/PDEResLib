import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Weak compactness of bounded sequences in a Hilbert space

A bounded sequence in a separable, infinite-dimensional real Hilbert space has a weakly convergent
subsequence. This is the sequential Banach–Alaoglu theorem, transported from the dual by the Riesz
representation.

## Main results

* `Orthonormal.countable_of_separable`: an orthonormal family in a separable space is countable.
* `bounded_seq_weak_subseq_in_hilbert`: **weak sequential compactness** of bounded sequences.
* `bounded_seq_weak_subseq_pair`: the same for two sequences, along a common subsequence.
-/

open Filter Topology
open scoped ENNReal

/-- An orthonormal family in a separable real Hilbert space has a countable index type. -/
theorem Orthonormal.countable_of_separable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun _ ↦ Metric.nonempty_ball.2 (by norm_num)
  have h : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.norm_eq_one, hv.norm_eq_one, hv.inner_eq_zero hij]
    norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

/-- **Bounded sequences in a Hilbert space have weakly convergent
subsequences.**  Sequential form of Banach–Alaoglu for the reflexive Hilbert
case.  Weak convergence is characterised by the inner product:
`x_{φ k} ⇀ a ↔ ∀ v, ⟨x_{φ k}, v⟩ → ⟨a, v⟩`. -/
theorem bounded_seq_weak_subseq_in_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (h_inf_dim : ¬ FiniteDimensional ℝ H)
    {x : ℕ → H} {C : ℝ} (h_bdd : ∀ n, ‖x n‖ ≤ C) :
    ∃ (subseq : ℕ → ℕ) (a : H), StrictMono subseq ∧
      ∀ v : H, Tendsto (fun k ↦ inner ℝ (x (subseq k)) v) atTop
                       (𝓝 (inner ℝ a v)) := by
  have _ := h_inf_dim
  let J := InnerProductSpace.toDual ℝ H
  obtain ⟨l, -, φ, hφ, hl⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C
    (x := fun n ↦ StrongDual.toWeakDual (J (x n))) fun n ↦ by simpa [J] using h_bdd n
  refine ⟨φ, J.symm (WeakDual.toStrongDual l), hφ, fun v ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.continuous_eval continuous_id v).tendsto l).comp hl

/-- A pair of bounded Hilbert-space sequences admits one subsequence along which both
sequences converge weakly. -/
theorem bounded_seq_weak_subseq_pair
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [TopologicalSpace.SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₂]
    (h_inf₁ : ¬ FiniteDimensional ℝ H₁) (h_inf₂ : ¬ FiniteDimensional ℝ H₂)
    {x : ℕ → H₁} {y : ℕ → H₂} {C₁ C₂ : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C₁) (hy : ∀ n, ‖y n‖ ≤ C₂) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧
      (∃ u : H₁, ∀ ψ : H₁,
        Tendsto (fun k ↦ inner ℝ (x (s k)) ψ) atTop (𝓝 (inner ℝ u ψ))) ∧
      (∃ w : H₂, ∀ φ : H₂,
        Tendsto (fun k ↦ inner ℝ (y (s k)) φ) atTop (𝓝 (inner ℝ w φ))) := by
  obtain ⟨s₁, u, hs₁, hu⟩ := bounded_seq_weak_subseq_in_hilbert h_inf₁ hx
  obtain ⟨s₂, w, hs₂, hw⟩ :=
    bounded_seq_weak_subseq_in_hilbert h_inf₂ (x := fun k ↦ y (s₁ k))
      (fun k ↦ hy (s₁ k))
  exact ⟨s₁ ∘ s₂, hs₁.comp hs₂,
    ⟨u, fun ψ ↦ (hu ψ).comp hs₂.tendsto_atTop⟩,
    ⟨w, hw⟩⟩
