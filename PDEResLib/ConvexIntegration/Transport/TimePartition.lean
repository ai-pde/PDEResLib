import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A quadratic partition of unity in time

For `N ≥ 1` (the time scale is `τ = 1/N`), `ζ N k`, `k < N`, are smooth functions of time with

* `0 ≤ ζ N k ≤ 1` on `[0, 1]` and `Σₖ (ζ N k)² = 1` on `[0, 1]` (`sum_zeta_sq`);
* `ζ N k t ≠ 0 ⇒ N t − k ∈ (−1/3, 4/3)` (`zeta_support`): `ζ N k` lives on
  `((k − 1/3)τ, (k + 4/3)τ)`, within distance `5τ/6` of `tₖ = (k + 1/2)τ`;
* `ζ N k · ζ N k' = 0` when `k + 2 ≤ k'` (`zeta_mul_zeta_eq_zero`): only consecutive indices
  (one odd, one even) overlap;
* `Σₖ ζ N k ≤ 2` on `[0, 1]` (`sum_zeta_le_two`).

This is the partition of unity `{ζᵢ}` of Section 5.2 of Modena–Székelyhidi (2019). It is built
from Mathlib's smooth bumps `φₖ(t) = φ(N t − k)` (support `(−1/3, 4/3)`, value `1` on `[0, 1]`) by
normalizing, `ζₖ = φₖ / √(Σ φ² + 1 − χ)`, where `χ` is a bump equal to `1` on `[0, 1]` that keeps
the normalizer positive.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace ConvexIntegration

/-- The basic bump: `= 1` on `[0, 1]`, support `(−1/3, 4/3)`. -/
noncomputable def puBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 5 / 6, by norm_num, by norm_num⟩

/-- `φₖ(t) = φ(N t − k)`. -/
noncomputable def phiPU (N : ℕ) (k : ℕ) (t : ℝ) : ℝ := puBump ((N : ℝ) * t - k)

/-- `χ = 1` on `[0, 1]`, support `(−1/(3N), 1 + 1/(3N))`. -/
noncomputable def chiPU (N : ℕ) : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 2, 1 / 2 + 1 / (3 * ((N : ℝ) + 1)), by norm_num, by
    have : (0 : ℝ) < 1 / (3 * ((N : ℝ) + 1)) := by positivity
    linarith⟩

/-- The normalizer `Σₖ φₖ² + 1 − χ > 0`. -/
noncomputable def normPU (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, phiPU N k t ^ 2 + (1 - chiPU N t)

/-- **The partition of unity** `ζₖ = φₖ / √(Σ φ² + 1 − χ)`. -/
noncomputable def zeta (N : ℕ) (k : ℕ) (t : ℝ) : ℝ := phiPU N k t / Real.sqrt (normPU N t)

variable {N : ℕ}

/-- `phiPU N k t` is nonnegative. -/
theorem phiPU_nonneg (k : ℕ) (t : ℝ) : 0 ≤ phiPU N k t := puBump.nonneg

/-- `phiPU N k t` is bounded above by `1`. -/
theorem phiPU_le_one (k : ℕ) (t : ℝ) : phiPU N k t ≤ 1 := puBump.le_one

/-- `phiPU N k` is smooth. -/
theorem contDiff_phiPU (k : ℕ) : ContDiff ℝ ∞ (phiPU N k) :=
  puBump.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- `phiPU N k t` is nonzero if and only if `(N : ℝ) * t - k` belongs to `Ioo (-1 / 3 : ℝ) (4 /
3)`. -/
theorem phiPU_ne_zero_iff {k : ℕ} {t : ℝ} :
    phiPU N k t ≠ 0 ↔ (N : ℝ) * t - k ∈ Ioo (-1 / 3 : ℝ) (4 / 3) := by
  have h := puBump.support_eq
  have e : (N : ℝ) * t - k ∈ Function.support puBump ↔ phiPU N k t ≠ 0 := Iff.rfl
  rw [← e, h, Real.ball_eq_Ioo]
  have h1 : (1 / 2 : ℝ) - puBump.rOut = -1 / 3 := by simp [puBump]; norm_num
  have h2 : (1 / 2 : ℝ) + puBump.rOut = 4 / 3 := by simp [puBump]; norm_num
  rw [h1, h2]

/-- If `(N : ℝ) * t - k ∈ Icc (0 : ℝ) 1`, then `phiPU N k t` equals one. -/
theorem phiPU_eq_one {k : ℕ} {t : ℝ} (h : (N : ℝ) * t - k ∈ Icc (0 : ℝ) 1) : phiPU N k t = 1 := by
  apply puBump.one_of_mem_closedBall
  rw [Real.closedBall_eq_Icc]
  have : puBump.rIn = 1 / 2 := rfl
  rw [this]
  constructor <;> linarith [h.1, h.2]

/-- `chiPU N t` is bounded above by `1`. -/
theorem chiPU_le_one (t : ℝ) : chiPU N t ≤ 1 := (chiPU N).le_one

/-- If `t ∈ Icc (0 : ℝ) 1`, then `chiPU N t` equals one. -/
theorem chiPU_eq_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : chiPU N t = 1 := by
  apply (chiPU N).one_of_mem_closedBall
  rw [Real.closedBall_eq_Icc]
  have : (chiPU N).rIn = 1 / 2 := rfl
  rw [this]
  constructor <;> linarith [ht.1, ht.2]

/-- Where `χ ≠ 0` some `φₖ` is positive. -/
theorem exists_phiPU_pos_of_chiPU_ne_zero (hN : 0 < N) {t : ℝ} (ht : chiPU N t ≠ 0) :
    ∃ k ∈ Finset.range N, 0 < phiPU N k t := by
  have hmem : t ∈ Function.support (chiPU N) := ht
  rw [(chiPU N).support_eq, Real.ball_eq_Ioo] at hmem
  have hr : (chiPU N).rOut = 1 / 2 + 1 / (3 * ((N : ℝ) + 1)) := rfl
  rw [hr] at hmem
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : 1 / (3 * ((N : ℝ) + 1)) ≤ 1 / (3 * N) := by
    gcongr; linarith
  have hlo : -1 / (3 * N) < t := by
    have : -1 / (3 * (N : ℝ)) = -(1 / (3 * N)) := by ring
    rw [this]; linarith [hmem.1]
  have hhi : t < 1 + 1 / (3 * N) := by linarith [hmem.2]
  have hNt1 : -1 / 3 < (N : ℝ) * t := by
    have h3 : (N : ℝ) * (-1 / (3 * N)) = -1 / 3 := by field_simp
    nlinarith
  have hNt2 : (N : ℝ) * t < N + 1 / 3 := by
    have h3 : (N : ℝ) * (1 + 1 / (3 * N)) = N + 1 / 3 := by field_simp
    nlinarith
  -- the index `k = min (N - 1) ⌊N t⌋₊`
  set k : ℕ := min (N - 1) ⌊(N : ℝ) * t⌋₊ with hk
  refine ⟨k, Finset.mem_range.2 (lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN one_pos)), ?_⟩
  apply puBump.pos_of_mem_ball
  rw [Real.ball_eq_Ioo]
  have hr' : puBump.rOut = 5 / 6 := rfl
  rw [hr']
  rcases le_or_gt ((N : ℝ) * t) 0 with h0 | h0
  · have : ⌊(N : ℝ) * t⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    have hk0 : k = 0 := by rw [hk, this]; simp
    rw [hk0]; push_cast
    constructor <;> linarith
  · by_cases hfl : ⌊(N : ℝ) * t⌋₊ ≤ N - 1
    · have hkf : k = ⌊(N : ℝ) * t⌋₊ := by rw [hk]; exact min_eq_right hfl
      rw [hkf]
      have h1 := Nat.floor_le h0.le
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * t)
      constructor <;> linarith
    · push Not at hfl
      have hkN : k = N - 1 := by rw [hk]; exact min_eq_left hfl.le
      rw [hkN]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have h1 : (N : ℝ) ≤ ⌊(N : ℝ) * t⌋₊ := by exact_mod_cast (show N ≤ ⌊(N : ℝ) * t⌋₊ by omega)
      have h2 := Nat.floor_le h0.le
      constructor <;> linarith

/-- If `0 < N`, then `normPU N t` is positive. -/
theorem normPU_pos (hN : 0 < N) (t : ℝ) : 0 < normPU N t := by
  unfold normPU
  have hs : 0 ≤ ∑ k ∈ Finset.range N, phiPU N k t ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rcases eq_or_ne (chiPU N t) 0 with h | h
  · rw [h]; linarith
  · obtain ⟨k, hk, hpos⟩ := exists_phiPU_pos_of_chiPU_ne_zero hN h
    have : 0 < ∑ k ∈ Finset.range N, phiPU N k t ^ 2 :=
      lt_of_lt_of_le (pow_pos hpos 2) (Finset.single_le_sum
        (f := fun k ↦ phiPU N k t ^ 2) (fun k _ ↦ sq_nonneg _) hk)
    linarith [chiPU_le_one (N := N) t]

/-- `normPU N` is smooth. -/
theorem contDiff_normPU : ContDiff ℝ ∞ (normPU N) :=
  (ContDiff.sum fun k _ ↦ (contDiff_phiPU k).pow 2).add (contDiff_const.sub (chiPU N).contDiff)

/-- If `0 < N`, then `zeta N k` is smooth. -/
theorem contDiff_zeta (hN : 0 < N) (k : ℕ) : ContDiff ℝ ∞ (zeta N k) := by
  have hs : ContDiff ℝ ∞ fun t ↦ Real.sqrt (normPU N t) :=
    contDiff_normPU.sqrt fun t ↦ (normPU_pos hN t).ne'
  exact (contDiff_phiPU k).mul (hs.inv fun t ↦ (Real.sqrt_pos.2 (normPU_pos hN t)).ne')

/-- `zeta N k t` is nonnegative. -/
theorem zeta_nonneg (k : ℕ) (t : ℝ) : 0 ≤ zeta N k t :=
  div_nonneg (phiPU_nonneg k t) (Real.sqrt_nonneg _)

/-- `ζₖ(t) ≠ 0 ⇒ N t − k ∈ (−1/3, 4/3)`. -/
theorem zeta_support {k : ℕ} {t : ℝ} (h : zeta N k t ≠ 0) :
    (N : ℝ) * t - k ∈ Ioo (-1 / 3 : ℝ) (4 / 3) := by
  apply phiPU_ne_zero_iff.1
  intro h0
  apply h
  simp [zeta, h0]

/-- **The quadratic partition of unity**: `Σₖ ζₖ² = 1` on `[0, 1]`. -/
theorem sum_zeta_sq (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range N, zeta N k t ^ 2 = 1 := by
  have hpos := normPU_pos hN t
  have hnorm : normPU N t = ∑ k ∈ Finset.range N, phiPU N k t ^ 2 := by
    rw [normPU, chiPU_eq_one ht, sub_self, add_zero]
  simp only [zeta, div_pow, Real.sq_sqrt hpos.le]
  rw [← Finset.sum_div, ← hnorm, div_self hpos.ne']

/-- Assume `0 < N`, `t ∈ Icc (0 : ℝ) 1`, and `k ∈ Finset.range N`. Then `zeta N k t ^ 2` is
bounded above by `1`. -/
theorem zeta_sq_le_one (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : ℕ}
    (hk : k ∈ Finset.range N) : zeta N k t ^ 2 ≤ 1 := by
  rw [← sum_zeta_sq hN ht]
  exact Finset.single_le_sum (f := fun k ↦ zeta N k t ^ 2) (fun k _ ↦ sq_nonneg _) hk

/-- Assume `0 < N`, `t ∈ Icc (0 : ℝ) 1`, and `k ∈ Finset.range N`. Then `zeta N k t` is bounded
above by `1`. -/
theorem zeta_le_one (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : ℕ}
    (hk : k ∈ Finset.range N) : zeta N k t ≤ 1 := by
  have h := zeta_sq_le_one hN ht hk
  nlinarith [zeta_nonneg (N := N) k t]

/-- Non-consecutive indices do not overlap. -/
theorem zeta_mul_zeta_eq_zero {k k' : ℕ} (hkk : k + 2 ≤ k') (t : ℝ) :
    zeta N k t * zeta N k' t = 0 := by
  by_contra h
  have h1 := zeta_support (left_ne_zero_of_mul h)
  have h2 := zeta_support (right_ne_zero_of_mul h)
  have : (k : ℝ) + 2 ≤ k' := by exact_mod_cast hkk
  linarith [h1.2, h2.1]

/-- At most two indices are active: `ζₖ(t) ≠ 0 ⇒ k ∈ {m, m + 1}` for `m = ⌊N t − 4/3⌋ + 1`. -/
theorem zeta_ne_zero_cases {k : ℕ} {t : ℝ} (h : zeta N k t ≠ 0) :
    (k : ℤ) = ⌊(N : ℝ) * t - 4 / 3⌋ + 1 ∨ (k : ℤ) = ⌊(N : ℝ) * t - 4 / 3⌋ + 2 := by
  have hs := zeta_support h
  set a : ℝ := (N : ℝ) * t - 4 / 3 with ha
  have h1 : a < (k : ℝ) := by linarith [hs.2]
  have h2 : (k : ℝ) < a + 5 / 3 := by linarith [hs.1]
  have hf1 : ⌊a⌋ < (k : ℤ) := by
    have := Int.floor_le a
    exact_mod_cast (show ((⌊a⌋ : ℤ) : ℝ) < (k : ℝ) by linarith)
  have hf2 : (k : ℤ) < ⌊a⌋ + 3 := by
    have := Int.lt_floor_add_one a
    exact_mod_cast (show ((k : ℤ) : ℝ) < ((⌊a⌋ + 3 : ℤ) : ℝ) by push_cast; linarith)
  omega

/-- A sum over `range N` of terms in `[0, 1]` supported on two indices is at most `2`. -/
theorem sum_zeta_le_two (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range N, zeta N k t ≤ 2 := by
  set m : ℤ := ⌊(N : ℝ) * t - 4 / 3⌋ with hm
  have hsplit : ∀ k ∈ Finset.range N, zeta N k t
      = (if (k : ℤ) = m + 1 then zeta N k t else 0) + (if (k : ℤ) = m + 2 then zeta N k t else 0) := by
    intro k _
    by_cases h0 : zeta N k t = 0
    · simp [h0]
    · rcases zeta_ne_zero_cases h0 with h | h
      · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hone : ∀ c : ℤ, ∑ k ∈ Finset.range N, (if (k : ℤ) = c then zeta N k t else 0) ≤ 1 := by
    intro c
    by_cases hc : ∃ k ∈ Finset.range N, (k : ℤ) = c
    · obtain ⟨k₀, hk₀, hk₀c⟩ := hc
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k _ hne ↦ ite_eq_right fun h ↦ hne (by omega),
        ite_eq_left hk₀c]
      exact zeta_le_one hN ht hk₀
    · push Not at hc
      rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hc k hk)]
      norm_num
  linarith [hone (m + 1), hone (m + 2)]

/-- `ζₖ(t) ≠ 0` forces `t` to be within `5/(6N)` of `tₖ = (k + 1/2)/N`. -/
theorem abs_sub_le_of_zeta_ne_zero (hN : 0 < N) {k : ℕ} {t : ℝ} (h : zeta N k t ≠ 0) :
    |t - ((k : ℝ) + 1 / 2) / N| ≤ 1 / N := by
  have hs := zeta_support h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : t - ((k : ℝ) + 1 / 2) / N = ((N : ℝ) * t - k - 1 / 2) / N := by field_simp; ring
  rw [e, abs_div, abs_of_pos hN', div_le_div_iff_of_pos_right hN', abs_le]
  constructor <;> linarith [hs.1, hs.2]

/-- `ζₖ(t) ≠ 0` with `k < N` forces `t ∈ (−1, 2)`. -/
theorem mem_Ioo_of_zeta_ne_zero (hN : 0 < N) {k : ℕ} (hk : k < N) {t : ℝ} (h : zeta N k t ≠ 0) :
    t ∈ Ioo (-1 : ℝ) 2 := by
  have hs := zeta_support h
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [hs.1]
  · by_contra hc
    push Not at hc
    nlinarith [hs.2]

end ConvexIntegration
