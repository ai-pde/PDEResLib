import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ehrling's lemma

Let `X, Y, Z` be normed spaces, `i : X →L Y` a **compact** embedding and `j : Y →L Z` an
**injective** continuous embedding.  Then for every `ε > 0` there is `C(ε)` with

    ‖i u‖_Y ≤ ε ‖u‖_X + C(ε) ‖j (i u)‖_Z      for all `u ∈ X`.

Proof by contradiction: otherwise there are `u_n` with `‖i u_n‖ = 1`, `‖u_n‖ < 1/ε` and
`‖j (i u_n)‖ < 1/n`; compactness of `i` extracts a subsequence with `i u_{φ n} → y`, so
`‖y‖ = 1`, while `j (i u_{φ n}) → j y` and `‖j (i u_{φ n})‖ → 0` force `j y = 0`, hence `y = 0`.

The standard application is `X = H^k(Ω)`, `Y = H^{k−1}(Ω)`, `Z = L¹(Ω)` on a bounded `C¹`
domain (equivalence of the full `H^k` norm with `Σ_{|α|=k} ‖D^α u‖² + ‖u‖²_{L¹}`);
`IsCompactOperator.exists_norm_equiv_add_norm_comp` records that abstract norm-equivalence
consequence.
-/

open Filter Topology

namespace IsCompactOperator

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Ehrling's lemma**: if `i` is compact and `j` is injective, then for every `ε > 0` there is
`C ≥ 0` with `‖i u‖ ≤ ε ‖u‖ + C ‖j (i u)‖` for all `u`. -/
theorem exists_norm_le_mul_add_mul_norm_comp {i : X →L[ℝ] Y} (hi : IsCompactOperator i)
    (j : Y →L[ℝ] Z) (hj : Function.Injective j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X, ‖i u‖ ≤ ε * ‖u‖ + C * ‖j (i u)‖ := by
  by_contra hcon
  push Not at hcon
  -- for every `n` there is `u` violating the inequality with `C = n`
  have hseq : ∀ n : ℕ, ∃ u : X, ε * ‖u‖ + (n : ℝ) * ‖j (i u)‖ < ‖i u‖ := fun n =>
    hcon n (Nat.cast_nonneg n)
  choose u hu using hseq
  -- normalise: `v n = u n / ‖i (u n)‖`
  have hpos : ∀ n, 0 < ‖i (u n)‖ := fun n => by
    have := hu n
    have h1 : 0 ≤ ε * ‖u n‖ := by positivity
    have h2 : 0 ≤ (n : ℝ) * ‖j (i (u n))‖ := by positivity
    linarith
  set v : ℕ → X := fun n => (‖i (u n)‖)⁻¹ • u n with hv
  have hiv : ∀ n, ‖i (v n)‖ = 1 := fun n => by
    simp only [hv, map_smul, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hpos n).ne'
  have hvbound : ∀ n, ‖v n‖ < ε⁻¹ := fun n => by
    have h := hu n
    have h2 : 0 ≤ (n : ℝ) * ‖j (i (u n))‖ := by positivity
    have hlt : ε * ‖u n‖ < ‖i (u n)‖ := by linarith
    simp only [hv, norm_smul, norm_inv, norm_norm]
    rw [← div_eq_inv_mul, div_lt_iff₀ (hpos n)]
    calc ‖u n‖ = ε⁻¹ * (ε * ‖u n‖) := by field_simp
      _ < ε⁻¹ * ‖i (u n)‖ := by gcongr
  have hjv : ∀ n : ℕ, (n : ℝ) * ‖j (i (v n))‖ < 1 := fun n => by
    have h := hu n
    have h1 : 0 ≤ ε * ‖u n‖ := by positivity
    have hlt : (n : ℝ) * ‖j (i (u n))‖ < ‖i (u n)‖ := by linarith
    simp only [hv, map_smul, norm_smul, norm_inv, norm_norm]
    rw [show (n : ℝ) * (‖i (u n)‖⁻¹ * ‖j (i (u n))‖) = (n * ‖j (i (u n))‖) / ‖i (u n)‖ by ring,
      div_lt_one (hpos n)]
    exact hlt
  -- compactness: `i (v n)` lies in a compact set
  have hbdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨ε⁻¹, by rintro _ ⟨n, rfl⟩; simpa using (hvbound n).le⟩
  have hK : IsCompact (closure (i '' Set.range v)) :=
    hi.isCompact_closure_image_of_bounded hbdd
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => i (v n))
    fun n => subset_closure ⟨v n, ⟨n, rfl⟩, rfl⟩
  -- `‖y‖ = 1`
  have hnorm : ‖y‖ = 1 := by
    have h := (continuous_norm.tendsto y).comp hlim
    have : Tendsto (fun n => ‖i (v (φ n))‖) atTop (𝓝 1) := by
      simp only [hiv]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h this
  -- `j y = 0`
  have hjy : j y = 0 := by
    have h1 : Tendsto (fun n => j (i (v (φ n)))) atTop (𝓝 (j y)) :=
      (j.continuous.tendsto y).comp hlim
    have h2 : Tendsto (fun n => j (i (v (φ n)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hφ' : Tendsto (fun n => ((φ n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
      have hlim0 : Tendsto (fun n => ((φ n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hφ'
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim0
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hφn : (1 : ℝ) ≤ φ n := by
        have : 1 ≤ φ n := le_trans hn (hφ.id_le n)
        exact_mod_cast this
      have hφpos : (0 : ℝ) < φ n := by linarith
      have := hjv (φ n)
      have h1 : ‖j (i (v (φ n)))‖ ≤ 1 / (φ n : ℝ) := by
        rw [le_div_iff₀ hφpos]
        linarith
      simpa [one_div] using h1
    exact tendsto_nhds_unique h1 h2
  have : y = 0 := hj (by rw [hjy, map_zero])
  rw [this, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Norm equivalence from Ehrling's lemma.** Suppose `‖·‖_X` splits as a "top-order" seminorm
`A` plus the `Y`-part: `A u ≤ ‖u‖_X` and `‖u‖_X ≤ A u + ‖i u‖`, and `‖j (i u)‖ ≤ K ‖u‖_X`.
Then `‖u‖_X` is equivalent to `A u + ‖j (i u)‖`:

    (A u + ‖j (i u)‖) ≤ (1 + K) ‖u‖_X   and   ‖u‖_X ≤ 2 (1 + C) (A u + ‖j (i u)‖),

where `C = C(1/2)` is the Ehrling constant for `ε = 1/2`. -/
theorem exists_norm_equiv_add_norm_comp {i : X →L[ℝ] Y} (hi : IsCompactOperator i)
    (j : Y →L[ℝ] Z) (hj : Function.Injective j) (A : X → ℝ) (hA0 : ∀ u, 0 ≤ A u)
    (hA1 : ∀ u, A u ≤ ‖u‖) (hA2 : ∀ u, ‖u‖ ≤ A u + ‖i u‖) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u, ‖j (i u)‖ ≤ K * ‖u‖) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : X, c₁ * (A u + ‖j (i u)‖) ≤ ‖u‖ ∧ ‖u‖ ≤ c₂ * (A u + ‖j (i u)‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    hi.exists_norm_le_mul_add_mul_norm_comp j hj (ε := 1 / 2) (by norm_num)
  refine ⟨1 / (1 + K), 2 * (1 + C), by positivity, by positivity, fun u => ?_⟩
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := hA1 u
    have := hK u
    nlinarith [norm_nonneg u]
  · have h1 := hC u
    have h2 := hA2 u
    -- `‖u‖ ≤ A u + ‖i u‖ ≤ A u + ½‖u‖ + C ‖j (i u)‖`
    have h3 : ‖u‖ ≤ 2 * A u + 2 * C * ‖j (i u)‖ := by linarith
    have h4 : 0 ≤ ‖j (i u)‖ := norm_nonneg _
    have h5 := hA0 u
    nlinarith

end IsCompactOperator
