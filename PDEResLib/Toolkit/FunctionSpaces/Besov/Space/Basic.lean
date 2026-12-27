import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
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
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt
    Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  rfl

/-- The $L^\infty$ seminorm of `a` for `Measure.count` equals `⨆ k, a k`. -/
theorem eLpNorm_count_top (a : ℕ → ℝ≥0∞) : eLpNorm a ∞ Measure.count = ⨆ k, a k := by
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable, eLpNormEssSup_count]
  rfl

/-- The $L^{q}$ seminorm of `fun k => c * a k` for `Measure.count` equals `c * eLpNorm a q
Measure.count`. -/
theorem eLpNorm_count_const_mul (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) :
    eLpNorm (fun k => c * a k) q Measure.count = c * eLpNorm a q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top, ENNReal.mul_iSup]
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_count_eq _ hq0 hqt, eLpNorm_count_eq _ hq0 hqt]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.rpow_rpow_inv hr.ne']

/-- Shifting a sequence to the left does not increase its `ℓ^q` norm. -/
theorem eLpNorm_count_succ_le (a : ℕ → ℝ≥0∞) :
    eLpNorm (fun k => a (k + 1)) q Measure.count ≤ eLpNorm a q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    exact iSup_le fun k => le_iSup a (k + 1)
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_count_eq _ hq0 hqt, eLpNorm_count_eq _ hq0 hqt]
  exact ENNReal.rpow_le_rpow
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective fun k => a k ^ q.toReal)
    (by positivity)

/-- Shifting a sequence to the right (inserting a `0`) does not change its `ℓ^q` norm. -/
theorem eLpNorm_count_shift_le (a b : ℕ → ℝ≥0∞) (h0 : b 0 = 0) (hs : ∀ k, b (k + 1) = a k) :
    eLpNorm b q Measure.count ≤ eLpNorm a q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    refine iSup_le fun k => ?_
    rcases k with _ | k
    · rw [h0]; exact bot_le
    · rw [hs]; exact le_iSup a k
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_count_eq _ hq0 hqt, eLpNorm_count_eq _ hq0 hqt,
    tsum_eq_zero_add' ENNReal.summable, h0, ENNReal.zero_rpow_of_pos hr, zero_add]
  simp_rw [hs]
  exact le_rfl

/-- `∑ j` belongs to `Cutoff.window k, a j ≤ a k + a (k + 1) + Nat.casesOn k 0 (fun m => a m)`. -/
theorem sum_window_le (a : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑ j ∈ Cutoff.window k, a j ≤ a k + a (k + 1) + Nat.casesOn k 0 (fun m => a m) := by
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
    eLpNorm (fun k => ∑ j ∈ Cutoff.window k, a j) q Measure.count ≤
      3 * eLpNorm a q Measure.count := by
  set b : ℕ → ℝ≥0∞ := fun k => Nat.casesOn k 0 (fun m => a m) with hb
  calc eLpNorm (fun k => ∑ j ∈ Cutoff.window k, a j) q Measure.count
      ≤ eLpNorm (a + (fun k => a (k + 1)) + b) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k => by simpa using sum_window_le a k
    _ ≤ eLpNorm a q Measure.count + eLpNorm (fun k => a (k + 1)) q Measure.count +
          eLpNorm b q Measure.count := by
        refine (eLpNorm_add_le hq).trans ?_
        gcongr
        exact eLpNorm_add_le hq
    _ ≤ eLpNorm a q Measure.count + eLpNorm a q Measure.count + eLpNorm a q Measure.count := by
        gcongr
        · exact eLpNorm_count_succ_le a
        · exact eLpNorm_count_shift_le a b rfl fun k => rfl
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
  enorm_le_eLpNorm_count (χ.besovSeq s p u) j hq

/-- If `q ≠ 0`, then `distLpNorm p (χ.blockOp j u)` is bounded above by `ENNReal.ofReal ((2 : ℝ) ^
(-(s * j))) * χ.besovNorm s p q u`. -/
theorem distLpNorm_blockOp_le_besovNorm (hq : q ≠ 0) (u : 𝓢'(V, ℂ)) (j : ℕ) :
    distLpNorm p (χ.blockOp j u) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(s * j))) * χ.besovNorm s p q u := by
  have h := χ.besovSeq_le_besovNorm (s := s) (p := p) hq u j
  rw [besovSeq, weight] at h
  calc distLpNorm p (χ.blockOp j u)
      = ENNReal.ofReal ((2 : ℝ) ^ (-(s * j))) * (ENNReal.ofReal ((2 : ℝ) ^ (s * j)) *
          distLpNorm p (χ.blockOp j u)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right h _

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
  refine (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j => ?_).trans
    (eLpNorm_add_le hq)
  simp only [enorm_eq_self, besovSeq, map_add, Pi.add_apply]
  rw [← mul_add]
  exact mul_le_mul_right (distLpNorm_add_le _ _) _

/-- `χ.besovNorm s p q (c • u)` equals `‖c‖ₑ * χ.besovNorm s p q u`. -/
theorem besovNorm_smul (c : ℂ) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm s p q (c • u) = ‖c‖ₑ * χ.besovNorm s p q u := by
  have : χ.besovSeq s p (c • u) = fun j => ‖c‖ₑ * χ.besovSeq s p u j := by
    funext j
    simp only [besovSeq, map_smul, distLpNorm_smul]
    ring
  rw [besovNorm, this, eLpNorm_count_const_mul]
  rfl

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
  refine χ.eq_zero_of_blockOp_eq_zero fun j => eq_zero_of_distLpNorm_eq_zero (p := p) ?_
  have hj := χ.distLpNorm_blockOp_le_besovNorm (s := s) (p := p) hq u j
  rw [h, mul_zero] at hj
  exact le_antisymm hj bot_le

/-- **Independence of the cutoff**: `‖u‖_{B(χ')} ≤ 3 · 2^{|s|} · C_{χ'} · ‖u‖_{B(χ)}`. -/
theorem besovNorm_le_of_cutoff (χ' : Cutoff V) (hq : 1 ≤ q) (u : 𝓢'(V, ℂ)) :
    χ'.besovNorm s p q u ≤
      3 * (ENNReal.ofReal ((2 : ℝ) ^ |s|) * χ'.blockConst) * χ.besovNorm s p q u := by
  set C := ENNReal.ofReal ((2 : ℝ) ^ |s|) * χ'.blockConst with hC
  have hpt : ∀ k, χ'.besovSeq s p u k ≤ C * ∑ j ∈ window k, χ.besovSeq s p u j := by
    intro k
    calc χ'.besovSeq s p u k
        = weight s k * distLpNorm p (χ'.blockOp k (∑ j ∈ window k, χ.blockOp j u)) := by
          rw [besovSeq, ← χ.blockOp_sum_window χ' k u]
      _ ≤ weight s k * (χ'.blockConst * ∑ j ∈ window k, distLpNorm p (χ.blockOp j u)) := by
          gcongr
          exact (χ'.distLpNorm_blockOp_le k _).trans
            (mul_le_mul_right (distLpNorm_sum_le _ _) _)
      _ = χ'.blockConst * ∑ j ∈ window k, weight s k * distLpNorm p (χ.blockOp j u) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ χ'.blockConst * ∑ j ∈ window k,
            ENNReal.ofReal ((2 : ℝ) ^ |s|) * weight s j * distLpNorm p (χ.blockOp j u) := by
          gcongr with j hj
          exact weight_le_of_mem_window hj
      _ = C * ∑ j ∈ window k, χ.besovSeq s p u j := by
          rw [hC, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [besovSeq]
          ring
  calc χ'.besovNorm s p q u
      ≤ eLpNorm (fun k => C * ∑ j ∈ window k, χ.besovSeq s p u j) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k => by
          simpa using hpt k
    _ = C * eLpNorm (fun k => ∑ j ∈ window k, χ.besovSeq s p u j) q Measure.count :=
        eLpNorm_count_const_mul _ _
    _ ≤ C * (3 * χ.besovNorm s p q u) := mul_le_mul_right (eLpNorm_count_window_le _ hq) _
    _ = 3 * C * χ.besovNorm s p q u := by ring

end Cutoff

end Besov
