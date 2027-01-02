import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Blocks

/-!
# The inhomogeneous Besov norm `B^s_{p,q}`

For a dyadic cutoff `χ`, `s ∈ ℝ`, `1 ≤ p, q ≤ ∞` and `u ∈ 𝓢'(V, ℂ)`,

  `‖u‖_{B^s_{p,q}} = ‖(2^{js} ‖Δ_j u‖_{L^p})_{j ≥ 0}‖_{ℓ^q}`   (`Cutoff.besovNorm`, in `ℝ≥0∞`),

where `‖Δ_j u‖_{L^p}` is `distLpNorm` (`∞` when `Δ_j u ∉ L^p`) and the `ℓ^q` norm is `eLpNorm` for
the counting measure on `ℕ`. We prove

* the norm axioms: `besovNorm_zero`, `besovNorm_add_le` (Minkowski), `besovNorm_smul`,
  `eq_zero_of_besovNorm_eq_zero` (definiteness, via reconstruction);
* `besovNorm_le_of_cutoff` — **independence of the cutoff**: for two cutoffs `χ, χ'`,
  `‖u‖_{B^s_{p,q}(χ')} ≤ 3 · 2^{|s|} · C_{χ'} · ‖u‖_{B^s_{p,q}(χ)}`.

The `ℓ^q(ℕ)` facts used (scaling, shifts, window sums) are proved in the first section.
-/

open MeasureTheory Filter SchwartzMap
open scoped ENNReal

noncomputable section

namespace Besov

/-! ### `ℓ^q(ℕ)` norms of `ℝ≥0∞`-valued sequences -/

section Seq

variable {q : ℝ≥0∞}

/-- If `q ≠ 0` and `q ≠ ∞`, then the $L^{q}$ seminorm of `a` for `Measure.count` equals `(∑' k, a
k ^ q.toReal) ^ (1 / q.toReal)`. -/
theorem eLpNorm_count_eq (a : ℕ → ℝ≥0∞) (hq0 : q ≠ 0) (hqt : q ≠ ∞) :
    eLpNorm a q Measure.count = (∑' k, a k ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
    Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  rfl

/-- The $L^\infty$ seminorm of `a` for `Measure.count` equals `⨆ k, a k`. -/
theorem eLpNorm_count_top (a : ℕ → ℝ≥0∞) : eLpNorm a ∞ Measure.count = ⨆ k, a k := by
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable, eLpNormEssSup_count]
  rfl

/-- The $L^{q}$ seminorm of `fun k ↦ c * a k` for `Measure.count` equals `c * eLpNorm a q
Measure.count`. -/
theorem eLpNorm_count_const_mul (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) :
    eLpNorm (fun k ↦ c * a k) q Measure.count = c * eLpNorm a q Measure.count :=
  eLpNorm_const_mul_ennreal Measurable.of_discrete.aestronglyMeasurable

/-- **Domination in `ℓ^q`**: if `b j ≤ C a j` for every `j`, then `‖b‖_{ℓ^q} ≤ C ‖a‖_{ℓ^q}`. -/
theorem eLpNorm_count_le_const_mul {a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ j, b j ≤ C * a j) :
    eLpNorm b q Measure.count ≤ C * eLpNorm a q Measure.count :=
  (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ by
    simpa using h j).trans_eq (eLpNorm_count_const_mul C a)

/-- **Reindexing in `ℓ^q`**: if `b j ≤ a (σ j)` on a set on which `σ` is injective, and `b j = 0`
elsewhere, then `‖b‖_{ℓ^q} ≤ ‖a‖_{ℓ^q}`. -/
theorem eLpNorm_count_le_of_reindex (a b : ℕ → ℝ≥0∞) (σ : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hσ : ∀ i j, P i → P j → σ i = σ j → i = j) (h : ∀ j, b j ≤ if P j then a (σ j) else 0) :
    eLpNorm b q Measure.count ≤ eLpNorm a q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    refine iSup_le fun j ↦ (h j).trans ?_
    split_ifs
    exacts [le_iSup a (σ j), bot_le]
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_count_eq _ hq0 hqt, eLpNorm_count_eq _ hq0 hqt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∑' j, b j ^ q.toReal ≤ ∑' j, {j | P j}.indicator (fun j ↦ a (σ j) ^ q.toReal) j := by
        refine tsum_le_tsum fun j ↦ (ENNReal.rpow_le_rpow (h j) hr.le).trans ?_
        by_cases hj : P j <;> simp [hj, ENNReal.zero_rpow_of_pos hr]
    _ = ∑' j : {j | P j}, a (σ j) ^ q.toReal := (tsum_subtype _ _).symm
    _ ≤ ∑' k, a k ^ q.toReal := tsum_comp_le_tsum_of_injective (f := fun j : {j | P j} ↦ σ j)
        (fun i j hij ↦ Subtype.ext (hσ i j i.2 j.2 hij)) fun k ↦ a k ^ q.toReal

/-- Shifting a sequence to the left does not increase its `ℓ^q` norm. -/
theorem eLpNorm_count_succ_le (a : ℕ → ℝ≥0∞) :
    eLpNorm (fun k ↦ a (k + 1)) q Measure.count ≤ eLpNorm a q Measure.count :=
  eLpNorm_count_le_of_reindex a _ (· + 1) (fun _ ↦ True) (by simp) (by simp)

/-- Shifting a sequence to the right (inserting a `0`) does not change its `ℓ^q` norm. -/
theorem eLpNorm_count_shift_le (a b : ℕ → ℝ≥0∞) (h0 : b 0 = 0) (hs : ∀ k, b (k + 1) = a k) :
    eLpNorm b q Measure.count ≤ eLpNorm a q Measure.count :=
  eLpNorm_count_le_of_reindex a b (· - 1) (· ≠ 0) (by omega) fun k ↦ by
    cases k <;> simp [h0, hs]

/-- `∑ j` belongs to `Cutoff.window k, a j ≤ a k + a (k + 1) + Nat.casesOn k 0 (fun m ↦ a m)`. -/
theorem sum_window_le (a : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑ j ∈ Cutoff.window k, a j ≤ a k + a (k + 1) + Nat.casesOn k 0 (fun m ↦ a m) := by
  rcases k with _ | m
  · have : Cutoff.window 0 = {0, 1} := by
      ext j; simp [Cutoff.window]; omega
    rw [this, Finset.sum_pair (by norm_num)]
    simp
  · have : Cutoff.window (m + 1) = {m, m + 1, m + 2} := by
      ext j; simp [Cutoff.window]; omega
    rw [this, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    simp only
    rw [add_comm (a m), add_assoc]

/-- `‖(∑_{j ∈ window k} a_j)_k‖_{ℓ^q} ≤ 3 ‖a‖_{ℓ^q}`. -/
theorem eLpNorm_count_window_le (a : ℕ → ℝ≥0∞) (hq : 1 ≤ q) :
    eLpNorm (fun k ↦ ∑ j ∈ Cutoff.window k, a j) q Measure.count ≤
      3 * eLpNorm a q Measure.count := by
  set b : ℕ → ℝ≥0∞ := fun k ↦ Nat.casesOn k 0 (fun m ↦ a m) with hb
  calc eLpNorm (fun k ↦ ∑ j ∈ Cutoff.window k, a j) q Measure.count
      ≤ eLpNorm (a + (fun k ↦ a (k + 1)) + b) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ by
          simpa using sum_window_le a k
    _ ≤ eLpNorm a q Measure.count + eLpNorm (fun k ↦ a (k + 1)) q Measure.count +
          eLpNorm b q Measure.count := by
        refine (eLpNorm_add_le hq).trans ?_
        gcongr
        exact eLpNorm_add_le hq
    _ ≤ eLpNorm a q Measure.count + eLpNorm a q Measure.count + eLpNorm a q Measure.count := by
        gcongr
        · exact eLpNorm_count_succ_le a
        · exact eLpNorm_count_shift_le a b rfl fun k ↦ rfl
    _ = 3 * eLpNorm a q Measure.count := by ring

/-- `∑_k (∑_{j ∈ window k} a_j)² ≤ 9 ∑_j a_j²`. -/
theorem tsum_sum_window_sq_le (a : ℕ → ℝ≥0∞) :
    ∑' k, (∑ j ∈ Cutoff.window k, a j) ^ 2 ≤ 9 * ∑' j, a j ^ 2 := by
  have h := eLpNorm_count_window_le a (q := 2) one_le_two
  rw [eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top] at h
  have h2 := ENNReal.rpow_le_rpow h (zero_le_two (α := ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  norm_num at h2
  simpa [ENNReal.rpow_two] using h2

end Seq

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

variable (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The sequence `(2^{js} ‖Δ_j u‖_{L^p})_j`. -/
def besovSeq (u : 𝓢'(V, ℂ)) (j : ℕ) : ℝ≥0∞ := weight s j * distLpNorm p (χ.blockOp j u)

/-- The Besov norm `‖u‖_{B^s_{p,q}}` (relative to the cutoff `χ`), in `ℝ≥0∞`. -/
def besovNorm (u : 𝓢'(V, ℂ)) : ℝ≥0∞ := eLpNorm (χ.besovSeq s p u) q Measure.count

variable {s p q}

/-- If `q ≠ 0`, then `χ.besovSeq s p u j` is bounded above by `χ.besovNorm s p q u`. -/
theorem besovSeq_le_besovNorm (hq : q ≠ 0) (u : 𝓢'(V, ℂ)) (j : ℕ) :
    χ.besovSeq s p u j ≤ χ.besovNorm s p q u :=
  eNorm_le_eLpNorm_count (χ.besovSeq s p u) j hq

/-- If `q ≠ 0`, then `distLpNorm p (χ.blockOp j u)` is bounded above by `ENNReal.ofReal ((2 : ℝ) ^
(-(s * j))) * χ.besovNorm s p q u`. -/
theorem distLpNorm_blockOp_le_besovNorm (hq : q ≠ 0) (u : 𝓢'(V, ℂ)) (j : ℕ) :
    distLpNorm p (χ.blockOp j u) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(s * j))) * χ.besovNorm s p q u := by
  have h := χ.besovSeq_le_besovNorm (s := s) (p := p) hq u j
  rw [besovSeq, weight] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- `χ.besovNorm s p q 0` vanishes. -/
@[simp]
theorem besovNorm_zero : χ.besovNorm s p q 0 = 0 := by
  have : χ.besovSeq s p 0 = 0 := by
    funext j
    simp [besovSeq]
  rw [besovNorm, this, eLpNorm_zero]

/-- If `1 ≤ q`, then `χ.besovNorm s p q (u + v)` is bounded above by `χ.besovNorm s p q u +
χ.besovNorm s p q v`. -/
theorem besovNorm_add_le (hq : 1 ≤ q) (u v : 𝓢'(V, ℂ)) :
    χ.besovNorm s p q (u + v) ≤ χ.besovNorm s p q u + χ.besovNorm s p q v := by
  refine (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ ?_).trans
    (eLpNorm_add_le hq)
  simp only [eNorm_eq_self, besovSeq, map_add, Pi.add_apply]
  rw [← mul_add]
  exact mul_le_mul_right (distLpNorm_add_le _ _) _

/-- `χ.besovNorm s p q (c • u)` equals `‖c‖ₑ * χ.besovNorm s p q u`. -/
theorem besovNorm_smul (c : ℂ) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm s p q (c • u) = ‖c‖ₑ * χ.besovNorm s p q u := by
  have h (j) : χ.besovSeq s p (c • u) j = ‖c‖ₑ * χ.besovSeq s p u j := by
    simp only [besovSeq, map_smul, distLpNorm_smul, mul_left_comm]
  rw [besovNorm, funext h]
  exact eLpNorm_count_const_mul _ _

/-- The Besov norm is unchanged under negation. -/
theorem besovNorm_neg (u : 𝓢'(V, ℂ)) : χ.besovNorm s p q (-u) = χ.besovNorm s p q u := by
  rw [← neg_one_smul ℂ u, besovNorm_smul]
  simp

/-- The triangle inequality for the Besov norm of a difference. -/
theorem besovNorm_sub_le (hq : 1 ≤ q) (u v : 𝓢'(V, ℂ)) :
    χ.besovNorm s p q (u - v) ≤ χ.besovNorm s p q u + χ.besovNorm s p q v := by
  rw [sub_eq_add_neg]
  exact (χ.besovNorm_add_le hq u (-v)).trans_eq (by rw [besovNorm_neg])

/-- **Definiteness**: `‖u‖_{B^s_{p,q}} = 0` forces `u = 0`. -/
theorem eq_zero_of_besovNorm_eq_zero (hq : q ≠ 0) {u : 𝓢'(V, ℂ)}
    (h : χ.besovNorm s p q u = 0) : u = 0 := by
  refine χ.eq_zero_of_blockOp_eq_zero fun j ↦ eq_zero_of_distLpNorm_eq_zero (p := p) ?_
  have hj := χ.distLpNorm_blockOp_le_besovNorm (s := s) (p := p) hq u j
  rw [h, mul_zero] at hj
  exact le_antisymm hj bot_le

/-- **Comparison of Besov norms block by block**: if the blocks of `v` are bounded by the blocks of
`u` in a window, `2^{tj} ‖Δ'_j v‖_p ≤ C 2^{sj} ∑_{|i-j| ≤ 1} ‖Δ_i u‖_p`, then
`‖v‖_{B^t_{p,q}} ≤ 3 · 2^{|s|} C ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_le_of_le_sum_window (χ' : Cutoff V) {t : ℝ} {C : ℝ≥0∞} (hq : 1 ≤ q)
    {u v : 𝓢'(V, ℂ)} (h : ∀ j, weight t j * distLpNorm p (χ'.blockOp j v) ≤
      C * (weight s j * ∑ i ∈ window j, distLpNorm p (χ.blockOp i u))) :
    χ'.besovNorm t p q v ≤ 3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * C) * χ.besovNorm s p q u := by
  have hpt (j) : χ'.besovSeq t p v j ≤
      ENNReal.ofReal ((2 : ℝ) ^ |s|) * C * ∑ i ∈ window j, χ.besovSeq s p u i := by
    refine (h j).trans ?_
    rw [mul_comm _ C, mul_assoc]
    refine mul_le_mul_right ?_ C
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [besovSeq, ← mul_assoc]
    exact mul_le_mul_left (weight_le_of_mem_window hi) _
  refine (eLpNorm_count_le_const_mul hpt).trans ?_
  rw [mul_comm 3, mul_assoc _ 3]
  exact mul_le_mul_right (eLpNorm_count_window_le _ hq) _

/-- **Independence of the cutoff**: `‖u‖_{B(χ')} ≤ 3 · 2^{|s|} · C_{χ'} · ‖u‖_{B(χ)}`. -/
theorem besovNorm_le_of_cutoff (χ' : Cutoff V) (hq : 1 ≤ q) (u : 𝓢'(V, ℂ)) :
    χ'.besovNorm s p q u ≤
      3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * χ'.blockConst) * χ.besovNorm s p q u := by
  refine χ.besovNorm_le_of_le_sum_window χ' hq fun k ↦ ?_
  rw [χ.blockOp_sum_window χ' k u, mul_left_comm]
  gcongr
  exact (χ'.distLpNorm_blockOp_le k _).trans (mul_le_mul_right (distLpNorm_sum_le _ _) _)

end Cutoff

end Besov
