import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Dyadic partitions of unity on the frequency side

A **dyadic cutoff** `χ : V → ℝ` is a `C^∞` function with `χ = 1` on the closed unit ball and
`χ = 0` outside the ball of radius `2`. From it we build

* the **low-frequency cutoffs** `low χ N ξ = χ(2^{-N} ξ)`, `N : ℕ`;
* the **dyadic blocks** `block χ 0 = low χ 0` and `block χ (j + 1) = low χ (j + 1) - low χ j`.

Defining the blocks by telescoping makes the partition identity exact:
`∑_{j ≤ N} block χ j = low χ N` (`sum_range_block`), and this equals `1` on the ball of radius
`2^N`. The block `j ≥ 1` lives in the annulus `2^{j-1} < ‖ξ‖ < 2^{j+1}`, and block `0` in the
ball of radius `2`.

The main structural facts used throughout the Besov theory are:

* `block_succ_eq` — the dyadic scaling law `block χ (j + 1) ξ = block χ 1 (2^{-j} ξ)`;
* `block_mul_sum_window` — for **any two** cutoffs `χ, χ'`, the window
  `W k = {k - 1, k, k + 1}` of `χ`-blocks reproduces each `χ'`-block:
  `block χ' k · ∑_{j ∈ W k} block χ j = block χ' k`.

The latter gives both the "fattened block" identity (`χ' = χ`) and the independence of the
Besov norm from the choice of cutoff. All symbols are also packaged as Schwartz functions
(`blockSchwartz`, `lowSchwartz`), which is the form needed for Fourier multipliers.
-/

open Set Metric Finset
open scoped ContDiff SchwartzMap ENNReal

noncomputable section

namespace Besov

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A dyadic cutoff: a `C^∞` function equal to `1` on the closed unit ball and vanishing outside
the ball of radius `2`. -/
structure Cutoff where
  /-- The underlying function. -/
  toFun : V → ℝ
  /-- `toFun` is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- For every `ξ : V`, if the norm of `ξ` is bounded above by `1`, then `toFun ξ` equals one. -/
  eq_one : ∀ ξ : V, ‖ξ‖ ≤ 1 → toFun ξ = 1
  /-- For every `ξ : V`, if `2` is bounded above by the norm of `ξ`, then `toFun ξ` vanishes. -/
  eq_zero : ∀ ξ : V, 2 ≤ ‖ξ‖ → toFun ξ = 0

variable {V}

namespace Cutoff

/-- Elements of `Cutoff V` can be evaluated as functions of type `V → ℝ`. -/
instance : CoeFun (Cutoff V) fun _ => V → ℝ := ⟨Cutoff.toFun⟩

/-- Dyadic cutoffs exist (a smooth bump with radii `1` and `2`). -/
instance : Nonempty (Cutoff V) := by
  let c : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨⟨c, c.contDiff, fun ξ hξ => c.one_of_mem_closedBall (by simpa using hξ),
    fun ξ hξ => c.zero_of_le_dist (by simpa using hξ)⟩⟩

variable (χ : Cutoff V)

/-! ### Low-frequency cutoffs -/

/-- The low-frequency cutoff `χ(2^{-N} ξ)`. -/
def low (N : ℕ) (ξ : V) : ℝ := χ (((2 : ℝ) ^ N)⁻¹ • ξ)

/-- The norm of `((2 : ℝ) ^ N)⁻¹ • ξ` equals `‖ξ‖ / 2 ^ N`. -/
theorem norm_inv_two_pow_smul (N : ℕ) (ξ : V) :
    ‖((2 : ℝ) ^ N)⁻¹ • ξ‖ = ‖ξ‖ / 2 ^ N := by
  rw [norm_smul, norm_inv, norm_pow, Real.norm_two, div_eq_inv_mul]

/-- If `‖ξ‖ ≤ 2 ^ N`, then `χ.low N ξ` equals one. -/
theorem low_eq_one {N : ℕ} {ξ : V} (h : ‖ξ‖ ≤ 2 ^ N) : χ.low N ξ = 1 :=
  χ.eq_one _ (by rw [norm_inv_two_pow_smul, div_le_one (by positivity)]; exact h)

/-- If `2 ^ (N + 1) ≤ ‖ξ‖`, then `χ.low N ξ` vanishes. -/
theorem low_eq_zero {N : ℕ} {ξ : V} (h : 2 ^ (N + 1) ≤ ‖ξ‖) : χ.low N ξ = 0 :=
  χ.eq_zero _ (by
    rw [norm_inv_two_pow_smul, le_div_iff₀ (by positivity)]
    calc 2 * 2 ^ N = 2 ^ (N + 1) := by ring
      _ ≤ ‖ξ‖ := h)

/-- `χ.low N` is smooth. -/
theorem contDiff_low (N : ℕ) : ContDiff ℝ ∞ (χ.low N) :=
  χ.contDiff.comp (contDiff_const_smul _)

/-- The low-frequency cutoffs are dilates of each other: `χ_{N+1}(ξ) = χ_N(ξ/2)`. -/
theorem low_succ_apply (N : ℕ) (ξ : V) :
    χ.low (N + 1) ξ = χ.low N ((2 : ℝ)⁻¹ • ξ) := by
  simp only [low, smul_smul, pow_succ, mul_inv]

/-! ### Dyadic blocks -/

/-- The dyadic blocks: `block 0 = low 0` and `block (j + 1) = low (j + 1) - low j`. -/
def block : ℕ → V → ℝ
  | 0 => χ.low 0
  | j + 1 => fun ξ => χ.low (j + 1) ξ - χ.low j ξ

/-- `χ.block 0` equals `χ.low 0`. -/
theorem block_zero : χ.block 0 = χ.low 0 := rfl

/-- `χ.block (j + 1) ξ` equals `χ.low (j + 1) ξ - χ.low j ξ`. -/
theorem block_succ (j : ℕ) (ξ : V) : χ.block (j + 1) ξ = χ.low (j + 1) ξ - χ.low j ξ := rfl

/-- **Telescoping**: `∑_{j ≤ N} block j = low N`. -/
theorem sum_range_block (N : ℕ) (ξ : V) : ∑ j ∈ range (N + 1), χ.block j ξ = χ.low N ξ := by
  induction N with
  | zero => simp [block_zero]
  | succ N ih => rw [sum_range_succ, ih, block_succ]; ring

/-- `χ.block j` is smooth. -/
theorem contDiff_block (j : ℕ) : ContDiff ℝ ∞ (χ.block j) := by
  cases j with
  | zero => exact χ.contDiff_low 0
  | succ j => exact (χ.contDiff_low (j + 1)).sub (χ.contDiff_low j)

/-- Block `j` vanishes for `‖ξ‖ ≥ 2^{j+1}`. -/
theorem block_eq_zero_of_le {j : ℕ} {ξ : V} (h : 2 ^ (j + 1) ≤ ‖ξ‖) : χ.block j ξ = 0 := by
  cases j with
  | zero => exact χ.low_eq_zero h
  | succ j =>
    rw [block_succ, χ.low_eq_zero h, χ.low_eq_zero ((pow_le_pow_right₀ one_le_two
      (by omega)).trans h), sub_self]

/-- Block `j + 1` vanishes for `‖ξ‖ ≤ 2^j`. -/
theorem block_succ_eq_zero_of_le {j : ℕ} {ξ : V} (h : ‖ξ‖ ≤ 2 ^ j) :
    χ.block (j + 1) ξ = 0 := by
  rw [block_succ, χ.low_eq_one h, χ.low_eq_one (h.trans (pow_le_pow_right₀ one_le_two
    (by omega))), sub_self]

/-- Support of a block: if `block j ξ ≠ 0` then `‖ξ‖ < 2^{j+1}`, and `2^{j-1} < ‖ξ‖` for
`j ≥ 1`. -/
theorem norm_lt_of_block_ne_zero {j : ℕ} {ξ : V} (h : χ.block j ξ ≠ 0) : ‖ξ‖ < 2 ^ (j + 1) :=
  lt_of_not_ge fun h' => h (χ.block_eq_zero_of_le h')

/-- If `1 ≤ j` and `χ.block j ξ ≠ 0`, then `2 ^ (j - 1)` is strictly less than the norm of `ξ`. -/
theorem lt_norm_of_block_ne_zero {j : ℕ} {ξ : V} (hj : 1 ≤ j) (h : χ.block j ξ ≠ 0) :
    2 ^ (j - 1) < ‖ξ‖ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  exact lt_of_not_ge fun h' => h (χ.block_succ_eq_zero_of_le h')

/-- **Dyadic scaling law** `block (j + 1) ξ = block 1 (2^{-j} ξ)`. -/
theorem block_succ_eq (j : ℕ) (ξ : V) :
    χ.block (j + 1) ξ = χ.block 1 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  simp only [block_succ, low, smul_smul, pow_succ, mul_inv, pow_zero, inv_one, one_mul]
  rw [mul_comm ((2 : ℝ) ^ j)⁻¹]

/-! ### Windows of blocks -/

/-- The window `{k - 1, k, k + 1}` (truncated at `0`). -/
def window (k : ℕ) : Finset ℕ := Finset.Icc (k - 1) (k + 1)

/-- `∑_{j < m} block j = low (m - 1)` for `m ≥ 1`. -/
theorem sum_range_block' {m : ℕ} (hm : 1 ≤ m) (ξ : V) :
    ∑ j ∈ range m, χ.block j ξ = χ.low (m - 1) ξ := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  simpa using χ.sum_range_block i ξ

/-- The window sum equals `1` on the corresponding annulus. -/
theorem sum_window_eq_one {k : ℕ} {ξ : V} (hlt : ‖ξ‖ < 2 ^ (k + 1))
    (hgt : 1 ≤ k → 2 ^ (k - 1) < ‖ξ‖) : ∑ j ∈ window k, χ.block j ξ = 1 := by
  have hIcc : window k = Finset.Ico (k - 1) (k + 2) := by
    ext j; simp only [window, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sub _ (by omega), χ.sum_range_block' (by omega),
    show k + 2 - 1 = k + 1 by omega, χ.low_eq_one hlt.le]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have : k - 1 = 0 ∨ k - 1 = 1 := by omega
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · have hk1 : k = 1 := by omega
      subst hk1; simp
  · rw [χ.sum_range_block' (by omega), χ.low_eq_zero (by
      have h := hgt (by omega)
      calc (2 : ℝ) ^ (k - 1 - 1 + 1) = 2 ^ (k - 1) := by congr 1; omega
        _ ≤ ‖ξ‖ := h.le)]
    simp

/-- **Window identity**: for any two cutoffs, the `χ`-window around `k` reproduces the
`χ'`-block `k`. -/
theorem block_mul_sum_window (χ' : Cutoff V) (k : ℕ) (ξ : V) :
    χ'.block k ξ * ∑ j ∈ window k, χ.block j ξ = χ'.block k ξ := by
  by_cases h : χ'.block k ξ = 0
  · simp [h]
  · rw [χ.sum_window_eq_one (χ'.norm_lt_of_block_ne_zero h)
      (fun hk => χ'.lt_norm_of_block_ne_zero hk h), mul_one]

/-- `j` belongs to `window k` if and only if `k` is bounded above by `j + 1` and `j` is bounded
above by `k + 1`. -/
theorem mem_window_iff {k j : ℕ} : j ∈ window k ↔ k ≤ j + 1 ∧ j ≤ k + 1 := by
  simp only [window, Finset.mem_Icc]; omega

/-- `(window k).card` is bounded above by `3`. -/
theorem card_window_le (k : ℕ) : (window k).card ≤ 3 := by
  simp only [window, Nat.card_Icc]; omega

/-- Blocks with non-adjacent indices have disjoint supports: `θ_i θ_j = 0` for `j ∉ window i`. -/
theorem block_mul_block_eq_zero_of_notMem_window {i j : ℕ} (h : j ∉ window i) (v : V) :
    χ.block i v * χ.block j v = 0 := by
  by_contra hne
  have hi : χ.block i v ≠ 0 := left_ne_zero_of_mul hne
  have hj : χ.block j v ≠ 0 := right_ne_zero_of_mul hne
  have key : ∀ {k l : ℕ}, χ.block k v ≠ 0 → χ.block l v ≠ 0 → k ≤ l + 1 := fun {k l} hk hl => by
    by_contra hlt
    have h1 := (χ.lt_norm_of_block_ne_zero (by omega) hk).trans (χ.norm_lt_of_block_ne_zero hl)
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  exact h (mem_window_iff.2 ⟨key hi hj, key hj hi⟩)

/-! ### Dyadic weights -/

/-- The dyadic weight `2^{js}`. -/
def weight (s : ℝ) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (s * j))

/-- If `j ∈ window k`, then `weight s k` is bounded above by `ENNReal.ofReal ((2 : ℝ) ^ |s|) *
weight s j`. -/
theorem weight_le_of_mem_window {s : ℝ} {k j : ℕ} (hj : j ∈ window k) :
    weight s k ≤ ENNReal.ofReal ((2 : ℝ) ^ |s|) * weight s j := by
  rw [weight, weight, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [mem_window_iff] at hj
  have hk1 : (k : ℝ) ≤ j + 1 := by exact_mod_cast hj.1
  have hj1 : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj.2
  have h1 : |(k : ℝ) - j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have : s * k - s * j ≤ |s| := by
    calc s * k - s * j = s * ((k : ℝ) - j) := by ring
      _ ≤ |s * ((k : ℝ) - j)| := le_abs_self _
      _ = |s| * |(k : ℝ) - j| := abs_mul _ _
      _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
      _ = |s| := mul_one _
  linarith

/-- `weight (s + t) j` equals `weight s j * weight t j`. -/
theorem weight_add (s t : ℝ) (j : ℕ) : weight (s + t) j = weight s j * weight t j := by
  rw [weight, weight, weight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
    add_mul]

/-- `weight 0 j` equals one. -/
theorem weight_zero (j : ℕ) : weight 0 j = 1 := by simp [weight]

/-- If `s₁ ≤ s₂`, then `weight s₁ j` is bounded above by `weight s₂ j`. -/
theorem weight_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (j : ℕ) : weight s₁ j ≤ weight s₂ j :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg j)))

/-- `2^{jℓ} 2^{-jℓ} = 1`. -/
theorem weight_mul_weight_neg (ℓ : ℝ) (j : ℕ) : weight ℓ j * weight (-ℓ) j = 1 := by
  rw [weight, weight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, neg_mul,
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]


/-! ### Schwartz versions of the symbols -/

variable [FiniteDimensional ℝ V]

/-- `(fun ξ : V => (χ.low N ξ : ℂ))` has compact support. -/
theorem hasCompactSupport_low (N : ℕ) :
    HasCompactSupport (fun ξ : V => (χ.low N ξ : ℂ)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : V) (2 ^ (N + 1))) fun ξ hξ => by
    rw [mem_closedBall_zero_iff, not_le] at hξ
    simp [χ.low_eq_zero hξ.le]

/-- `(fun ξ : V => (χ.block j ξ : ℂ))` has compact support. -/
theorem hasCompactSupport_block (j : ℕ) :
    HasCompactSupport (fun ξ : V => (χ.block j ξ : ℂ)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : V) (2 ^ (j + 1))) fun ξ hξ => by
    rw [mem_closedBall_zero_iff, not_le] at hξ
    simp [χ.block_eq_zero_of_le hξ.le]

/-- The low-frequency symbol `χ(2^{-N} ·)` as a Schwartz function. -/
def lowSchwartz (N : ℕ) : 𝓢(V, ℂ) :=
  (χ.hasCompactSupport_low N).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (χ.contDiff_low N))

/-- The block symbol as a Schwartz function. -/
def blockSchwartz (j : ℕ) : 𝓢(V, ℂ) :=
  (χ.hasCompactSupport_block j).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff_block j))

/-- `χ.lowSchwartz N ξ` equals `χ.low N ξ`. -/
@[simp] theorem lowSchwartz_apply (N : ℕ) (ξ : V) : χ.lowSchwartz N ξ = χ.low N ξ := rfl

/-- `χ.blockSchwartz j ξ` equals `χ.block j ξ`. -/
@[simp] theorem blockSchwartz_apply (j : ℕ) (ξ : V) : χ.blockSchwartz j ξ = χ.block j ξ := rfl

end Cutoff

end Besov
