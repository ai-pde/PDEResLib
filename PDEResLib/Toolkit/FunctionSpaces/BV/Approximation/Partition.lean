import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.MeyersSerrin
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# A nonnegative partition of unity along a compact exhaustion

For an open subset `Ω` of a finite-dimensional space, `PDEResLib.exists_exhaustion_partition`
gives a compact exhaustion `K 0 ⊆ K 1 ⊆ …` of `Ω` and smooth functions `ψ i ≥ 0`, compactly
supported in `Ω`, such that all partial sums are at most `1` and, on `K m`, only
`ψ 0, …, ψ m` are nonzero and their sum is `1`.

With cutoffs `0 ≤ χ i ≤ 1`, `χ i = 1` on `K i`, the functions are `ψ i = χ i ∏_{j < i} (1 - χ j)`,
whose partial sums are `1 - ∏_{j < n} (1 - χ j)`.
-/

open Set Function TopologicalSpace
open scoped ContDiff

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The partial sums of `χ i ∏_{j < i} (1 - χ j)`. -/
private theorem sum_mul_prod_one_sub (c : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, c i * ∏ j ∈ Finset.range i, (1 - c j) =
      1 - ∏ j ∈ Finset.range n, (1 - c j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

/-- **A nonnegative smooth partition of unity along a compact exhaustion** of an open set. -/
theorem exists_exhaustion_partition (Ω : Opens E) :
    ∃ (K : ℕ → Set E) (ψ : ℕ → E → ℝ), (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ interior (K (m + 1))) ∧ ⋃ m, K m = Ω ∧
      (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧ (∀ i, tsupport (ψ i) ⊆ Ω) ∧
      (∀ i x, 0 ≤ ψ i x) ∧ (∀ n x, ∑ i ∈ Finset.range n, ψ i x ≤ 1) ∧
      (∀ m, ∀ x ∈ K m, ∑ i ∈ Finset.range (m + 1), ψ i x = 1) ∧
      ∀ m, ∀ x ∈ K m, ∀ i ∉ Finset.range (m + 1), ψ i x = 0 := by
  obtain ⟨K, hKc, hKi, hKU⟩ := exists_isCompact_exhaustion_of_isOpen Ω.isOpen
  choose χ hχs hχc hχΩ hχ1 hχI using fun m ↦
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc (hKc m) Ω.isOpen (hKU ▸ subset_iUnion K m)
  have hfac : ∀ (n : ℕ) (x : E), 0 ≤ ∏ j ∈ Finset.range n, (1 - χ j x) := fun n x ↦
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hχI j x).2
  have hzero : ∀ m, ∀ x ∈ K m, ∀ n, m < n → ∏ j ∈ Finset.range n, (1 - χ j x) = 0 :=
    fun m x hx n hn ↦ Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp [hχ1 m hx])
  refine ⟨K, fun i x ↦ χ i x * ∏ j ∈ Finset.range i, (1 - χ j x), hKc, hKi, hKU, fun i ↦ ?_,
    fun i ↦ (hχc i).mul_right, fun i ↦ (tsupport_mul_subset_left).trans (hχΩ i),
    fun i x ↦ mul_nonneg (hχI i x).1 (hfac i x), fun n x ↦ ?_, fun m x hx ↦ ?_,
    fun m x hx i hi ↦ ?_⟩
  · exact (hχs i).mul (contDiff_prod fun j _ ↦ contDiff_const.sub (hχs j))
  · rw [sum_mul_prod_one_sub fun j ↦ χ j x]
    exact sub_le_self _ (hfac n x)
  · rw [sum_mul_prod_one_sub fun j ↦ χ j x, hzero m x hx _ m.lt_succ_self, sub_zero]
  · dsimp only
    rw [hzero m x hx i (by simpa using hi), mul_zero]

end PDEResLib
