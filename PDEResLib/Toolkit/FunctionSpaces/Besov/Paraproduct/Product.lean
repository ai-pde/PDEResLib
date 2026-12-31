import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Complete
import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Support
import PDEResLib.Toolkit.FunctionSpaces.Besov.Paraproduct.Moments

/-!
# Tame product estimate in `B^s_{p,q}`

For `s > 0`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `f, g ∈ L^p ∩ L^∞` (`exists_besovNorm_mul_le`):

  `‖fg‖_{B^s_{p,q}} ≤ C (‖f‖_∞ ‖g‖_{B^s_{p,q}} + ‖f‖_{B^s_{p,q}} ‖g‖_∞)`.

Proof (Bony): `fg = lim_N S_N f S_{N+2} g` in `L^p` (`tendsto_lowFn`), and exactly
(`lowFn_mul_lowFn_eq_paraproduct_add`)
`S_N f S_{N+2} g = ∑_{k ≤ N+2} S_{k−3}f Δ_k g + ∑_{k ≤ N} S_{k−3}g Δ_k f + ∑_{k ≤ N} Δ_k f Δ̃_k g`.
By spectral support (`Paraproduct/Support.lean`), `Δ_j` kills the terms with `k < j − 4` in all
three groups. Then `‖S_{k−3}f‖_∞ ≲ ‖f‖_∞`, `‖Δ_j‖_{L^p→L^p} ≲ 1`, and every group is bounded by
`2^{js} ∑_{k ≥ j − 4} Y_k ≤ ∑_m c_m 2^{(j+m)s} Y_{j+m}` with `c_m = 2^{s(8 − |m|)} ∈ ℓ¹(ℤ)`
(`s > 0`): a convolution of an `ℓ^q` sequence with an `ℓ¹` sequence. Young's inequality in `ℓ^q`
conclude, after letting `N → ∞` in the (`N`-independent) bound for each `j`.

## Implementation

* `ℓ^q` tools (generic): `intExt` (extension by zero to `ℤ`), `eLpNorm_count_intExt_shift_le`
  (shifts), `eLpNorm_count_tsum_le` (**Minkowski for countable sums**), `eLpNorm_count_conv_le`
  (**Young's inequality `ℓ¹ ⋆ ℓ^q → ℓ^q`**).
* Dyadic convolution weights: `convCoeff s m = 2^{s(8 − |m|)}`, summable for `s > 0`
  (`tsum_convCoeff_ne_top`), with `2^{js} ≤ convCoeff s (k − j) 2^{ks}` for `j ≤ k + 4`
  (`weight_le_convCoeff_mul`); `sum_weight_le_tsum_conv` turns a sum over blocks `k ≥ j − 4` into
  such a convolution, and `eLpNorm_count_nearSum_le` bounds `(2^{ks} ∑_{|i−k|≤2} b_i)_k` in `ℓ^q`.
* Linearity of `blockFn` in norm (`eLpNorm_blockFn_add_le`, `eLpNorm_blockFn_sum_le`), proved
  on the distribution side (`ofFun_add`, `ofFun_sum`).
* **Bony's decomposition** (`lowFn_mul_lowFn_eq_paraproduct_add`), exact at finite level:
  `S_N a · S_{N+2} b = ∑_{k ≤ N} (S_{k−3}b Δ_k a + Δ_k a Δ̃_k b) + ∑_{k ≤ N+2} S_{k−3}a Δ_k b`.
* The three block estimates `eLpNorm_blockFn_lowPart_mul_le`, `eLpNorm_blockFn_mul_nearPart_le`
  (vanishing for `j > k + 4` by spectral support).
-/

open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution

noncomputable section

namespace Besov

/-! ### `ℓ^q` tools: shifts, countable Minkowski, Young's inequality -/

section Seq

variable {q : ℝ≥0∞}

/-- The extension by zero of a sequence on `ℕ` to `ℤ`. -/
def intExt (a : ℕ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ := if 0 ≤ n then a n.toNat else 0

/-- The extension of a sequence to `ℤ` agrees with the sequence on `ℕ`. -/
@[simp]
theorem intExt_natCast (a : ℕ → ℝ≥0∞) (k : ℕ) : intExt a k = a k := by
  simp [intExt]

/-- Extending a sequence by zero to `ℤ` does not change its `ℓ^r` sum. -/
theorem tsum_intExt_rpow (a : ℕ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∑' n : ℤ, intExt a n ^ r = ∑' k, a k ^ r := by
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  have h0 : ∀ n : ℕ, intExt a (-((n : ℤ) + 1)) ^ r = 0 := fun n ↦ by
    rw [intExt, ite_eq_right (by omega), ENNReal.zero_rpow_of_pos hr]
  simp only [h0, tsum_zero, add_zero, intExt_natCast]

/-- Shifting a sequence (by an integer, extending by zero) does not increase its `ℓ^q` norm. -/
theorem eLpNorm_count_intExt_shift_le (a : ℕ → ℝ≥0∞) (m : ℤ) :
    eLpNorm (fun j : ℕ ↦ intExt a (j + m)) q Measure.count ≤ eLpNorm a q Measure.count := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    refine iSup_le fun j ↦ ?_
    unfold intExt
    split_ifs
    · exact le_iSup a _
    · exact zero_le
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  rw [eLpNorm_count_eq _ hq0 hqt, eLpNorm_count_eq _ hq0 hqt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∑' j : ℕ, intExt a (j + m) ^ q.toReal ≤ ∑' n : ℤ, intExt a n ^ q.toReal :=
        tsum_comp_le_tsum_of_injective (f := fun j : ℕ ↦ (j : ℤ) + m)
          (fun x y h ↦ by simpa using h) (fun n ↦ intExt a n ^ q.toReal)
    _ = ∑' k, a k ^ q.toReal := tsum_intExt_rpow a hr

/-- **Minkowski's inequality for countable sums in `ℓ^q`**. -/
theorem eLpNorm_count_tsum_le (F : ℕ → ℕ → ℝ≥0∞) (hq : 1 ≤ q) :
    eLpNorm (fun j ↦ ∑' m, F m j) q Measure.count ≤ ∑' m, eLpNorm (F m) q Measure.count := by
  set S := ∑' d, eLpNorm (F d) q Measure.count with hSdef
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS]; exact le_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hle : ∀ d j, F d j ≤ eLpNorm (F d) q Measure.count := fun d j ↦ by
    simpa using eNorm_le_eLpNorm_count (F d) j hq0
  have hfin : ∀ j, ∑' d, F d j ≠ ∞ := fun j ↦
    ne_top_of_le_ne_top hS (tsum_le_tsum fun d ↦ hle d j)
  refine eLpNorm_count_le_of_le_add (b := fun n j ↦ ∑ d ∈ Finset.range n, F d j)
    (c := fun n j ↦ ∑' d, F (d + n) j) (N := 0) (fun n j ↦ ?_) (fun j ↦ ?_) (fun n _ ↦ ?_)
  · exact (CompleteLattice.summable.hasSum.sum_range_add.tsum_eq).le
  · exact ENNReal.tendsto_sum_nat_add (fun d ↦ F d j) (hfin j)
  · have hfun : (fun j ↦ ∑ d ∈ Finset.range n, F d j) = ∑ d ∈ Finset.range n, F d := by
      funext j; simp
    rw [hfun]
    refine (eLpNorm_sum_le (μ := Measure.count) hq).trans ?_
    exact sum_le_tsum _

/-- **Young's inequality `ℓ¹ ⋆ ℓ^q → ℓ^q`**: for `c ∈ ℓ¹(ℤ)` and `a ∈ ℓ^q(ℕ)`,
`‖(∑_m c_m a_{j+m})_j‖_{ℓ^q} ≤ ‖c‖_{ℓ¹} ‖a‖_{ℓ^q}` (with `a` extended by zero). -/
theorem eLpNorm_count_conv_le (c : ℤ → ℝ≥0∞) (a : ℕ → ℝ≥0∞) (hq : 1 ≤ q) :
    eLpNorm (fun j : ℕ ↦ ∑' m : ℤ, c m * intExt a (j + m)) q Measure.count ≤
      (∑' m, c m) * eLpNorm a q Measure.count := by
  set e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have h1 : ∀ j : ℕ, ∑' m : ℤ, c m * intExt a (j + m) =
      ∑' n : ℕ, c (e n) * intExt a (j + e n) := fun j ↦
    (e.tsum_eq (fun m ↦ c m * intExt a (j + m))).symm
  simp_rw [h1]
  calc eLpNorm (fun j : ℕ ↦ ∑' n : ℕ, c (e n) * intExt a (j + e n)) q Measure.count
      ≤ ∑' n, eLpNorm (fun j : ℕ ↦ c (e n) * intExt a (j + e n)) q Measure.count :=
        eLpNorm_count_tsum_le (fun n j ↦ c (e n) * intExt a (j + e n)) hq
    _ = ∑' n, c (e n) * eLpNorm (fun j : ℕ ↦ intExt a (j + e n)) q Measure.count := by
        congr 1; funext n; exact eLpNorm_count_const_mul _ _
    _ ≤ ∑' n, c (e n) * eLpNorm a q Measure.count :=
        tsum_le_tsum fun n ↦ mul_le_mul_right (eLpNorm_count_intExt_shift_le a _) _
    _ = (∑' m, c m) * eLpNorm a q Measure.count := by
        rw [ENNReal.tsum_mul_right, e.tsum_eq c]

end Seq

/-! ### Dyadic convolution weights -/

namespace Cutoff

section Weights

variable {s : ℝ} {q : ℝ≥0∞}

/-- The convolution weight `2^{s(8 − |m|)}`: it dominates `2^{(j−k)s}` for `k ≥ j − 4`
(`weight_le_convCoeff_mul`) and is summable for `s > 0` (`tsum_convCoeff_ne_top`). -/
def convCoeff (s : ℝ) (m : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (s * (8 - |(m : ℝ)|)))

/-- The convolution coefficients decay like `2^{-s n}` at distance `n` from the diagonal. -/
theorem convCoeff_le (hs : 0 ≤ s) (m : ℤ) (n : ℕ) (h : (n : ℝ) ≤ |(m : ℝ)|) :
    convCoeff s m ≤ ENNReal.ofReal ((2 : ℝ) ^ (8 * s)) * weight (-s) n := by
  rw [convCoeff, weight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  nlinarith [mul_le_mul_of_nonneg_left h hs]

/-- The convolution coefficients are summable for `s > 0`. -/
theorem tsum_convCoeff_ne_top (hs : 0 < s) : ∑' m : ℤ, convCoeff s m ≠ ∞ := by
  have hg : ∑' n : ℕ, weight (-s) n ≠ ∞ := by
    have := geomConst_ne_top hs 1
    rwa [geomConst, eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
      lintegral_count] at this
  have hM : ENNReal.ofReal ((2 : ℝ) ^ (8 * s)) * ∑' n : ℕ, weight (-s) n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hM ?_, ne_top_of_le_ne_top hM ?_⟩
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ convCoeff_le hs.le _ _ ?_
    simp
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ convCoeff_le hs.le _ _ ?_
    have : (((-((n : ℤ) + 1)) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    linarith

/-- `2^{js} ≤ 2^{s(8 − |k − j|)} 2^{ks}` for `j ≤ k + 4` (`s ≥ 0`). -/
theorem weight_le_convCoeff_mul (hs : 0 ≤ s) {j k : ℕ} (h : j ≤ k + 4) :
    weight s j ≤ convCoeff s ((k : ℤ) - j) * weight s k := by
  rw [convCoeff, weight, weight, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h' : (j : ℝ) ≤ k + 4 := by exact_mod_cast h
  have key : (j : ℝ) - k + |(k : ℝ) - j| ≤ 8 := by
    rcases abs_cases ((k : ℝ) - j) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left key hs]

/-- **Sums over blocks `k ≥ j − 4` as convolutions**: if `Y_k ≤ Z_k` for `j ≤ k + 4` and
`Y_k = 0` otherwise, then `2^{js} ∑_{k ∈ S} Y_k ≤ ∑_m c_m (2^{·s} Z)_{j+m}` with
`c = convCoeff s`. -/
theorem sum_weight_le_tsum_conv (hs : 0 ≤ s) (S : Finset ℕ) (j : ℕ) {Y Z : ℕ → ℝ≥0∞}
    (hYZ : ∀ k ∈ S, Y k ≤ if j ≤ k + 4 then Z k else 0) :
    weight s j * ∑ k ∈ S, Y k ≤
      ∑' m : ℤ, convCoeff s m * intExt (fun k ↦ weight s k * Z k) (j + m) := by
  set h : ℤ → ℝ≥0∞ := fun m ↦ convCoeff s m * intExt (fun k ↦ weight s k * Z k) (j + m)
  rw [Finset.mul_sum]
  calc ∑ k ∈ S, weight s j * Y k ≤ ∑ k ∈ S, h ((k : ℤ) - j) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hY := hYZ k hk
        split_ifs at hY with hjk
        · calc weight s j * Y k ≤ (convCoeff s ((k : ℤ) - j) * weight s k) * Z k :=
                mul_le_mul' (weight_le_convCoeff_mul hs hjk) hY
            _ = h ((k : ℤ) - j) := by
                simp only [h]
                rw [show (j : ℤ) + ((k : ℤ) - j) = k by ring, intExt_natCast, mul_assoc]
        · rw [nonpos_iff_eq_zero.mp hY, mul_zero]
          exact zero_le
    _ ≤ ∑' k : ℕ, h ((k : ℤ) - j) := sum_le_tsum _
    _ ≤ ∑' m : ℤ, h m :=
        tsum_comp_le_tsum_of_injective (fun x y hxy ↦ by simpa using hxy) h

/-- `‖(2^{ks} ∑_{|i − k| ≤ 2} b_i)_k‖_{ℓ^q} ≤ ‖c‖_{ℓ¹} ‖(2^{ks} b_k)_k‖_{ℓ^q}`. -/
theorem eLpNorm_count_nearSum_le (hs : 0 < s) (hq : 1 ≤ q) (b : ℕ → ℝ≥0∞) :
    eLpNorm (fun k ↦ weight s k * ∑ i ∈ Finset.Icc (k - 2) (k + 2), b i) q Measure.count ≤
      (∑' m, convCoeff s m) * eLpNorm (fun k ↦ weight s k * b k) q Measure.count := by
  refine (eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun k ↦ ?_).trans
    (eLpNorm_count_conv_le _ _ hq)
  simp only [eNorm_eq_self]
  refine sum_weight_le_tsum_conv hs.le _ k fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [ite_eq_left (by omega)]

end Weights

end Cutoff

/-! ### Algebra of Bony's decomposition -/

/-- The finite algebraic identity behind Bony's decomposition:
`(∑_{i ≤ N} X_i)(∑_{i ≤ N+2} Y_i) = ∑_{k ≤ N} (Y_{≤k−3} X_k + X_k Y_{[k−2,k+2]}) +
∑_{k ≤ N+2} X_{≤k−3} Y_k`. -/
theorem sum_mul_sum_eq_paraproduct_add {R : Type*} [CommSemiring R] (X Y : ℕ → R) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), X i) * (∑ i ∈ Finset.range (N + 2 + 1), Y i) =
      ∑ k ∈ Finset.range (N + 1), ((∑ i ∈ Finset.range (k - 2), Y i) * X k +
          X k * ∑ i ∈ Finset.Icc (k - 2) (k + 2), Y i) +
        ∑ k ∈ Finset.range (N + 3), (∑ i ∈ Finset.range (k - 2), X i) * Y k := by
  have hsplit : ∀ k, (∑ i ∈ Finset.range (k - 2), Y i) * X k +
      X k * ∑ i ∈ Finset.Icc (k - 2) (k + 2), Y i = X k * ∑ i ∈ Finset.range (k + 3), Y i := by
    intro k
    rw [mul_comm, ← mul_add, ← Finset.sum_union]
    · congr 2
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro i
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
  simp_rw [hsplit]
  rw [Finset.sum_mul]
  have h2 : ∀ k ∈ Finset.range (N + 1), X k * ∑ i ∈ Finset.range (N + 2 + 1), Y i =
      X k * ∑ i ∈ Finset.range (k + 3), Y i + ∑ i ∈ Finset.Ico (k + 3) (N + 3), X k * Y i := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, ← mul_add, Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.range (N + 3)) (s' := fun i ↦ Finset.range (i - 2))]
  · exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  · intro k i
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### `ofFun` is additive; Hölder with `L^∞` -/

section OfFun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Equal functions define the same tempered distribution. -/
theorem ofFun_congr {u v : V → ℂ} (hu : MemLp u p volume) (hv : MemLp v p volume) (h : u = v) :
    ofFun p hu = ofFun p hv := by
  subst h
  rfl

/-- The distribution of a sum of `L^p` functions is the sum of the distributions. -/
theorem ofFun_add {u v : V → ℂ} (hu : MemLp u p volume) (hv : MemLp v p volume) :
    ofFun p (hu.add hv) = ofFun p hu + ofFun p hv := by
  rw [ofFun, ofFun, ofFun, MemLp.toLp_add]
  exact PDEResLib.coe_lp_add _ _

/-- The distribution of a finite sum of `L^p` functions is the sum of the distributions. -/
theorem ofFun_sum {ι : Type*} (s : Finset ι) {F : ι → V → ℂ}
    (hF : ∀ i, MemLp (F i) p volume) :
    ofFun p (memLp_finsetSum' s fun i _ ↦ hF i) = ∑ i ∈ s, ofFun p (hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [ofFun_congr _ (MemLp.zero : MemLp (0 : V → ℂ) p volume) Finset.sum_empty,
      Finset.sum_empty, ofFun, MemLp.toLp_zero]
    exact coe_Lp_zero
  | insert a s ha ih =>
    have hs := memLp_finsetSum' s fun i _ ↦ hF i
    rw [ofFun_congr _ ((hF a).add hs) (Finset.sum_insert ha), ofFun_add (hF a) hs, ih,
      Finset.sum_insert ha]

end OfFun

/-- Hölder's inequality with the first factor in `L^∞`. -/
theorem eLpNorm_mul_le_top_mul {p : ℝ≥0∞} {u v : V → ℂ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun x ↦ u x * v x) p volume ≤ eLpNorm u ∞ volume * eLpNorm v p volume := by
  simpa using eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := v) p (· * ·) 1 continuous_mul hu
    (Eventually.of_forall fun x ↦ by simp)

/-- Hölder's inequality with the second factor in `L^∞`. -/
theorem eLpNorm_mul_le_mul_top {p : ℝ≥0∞} {u v : V → ℂ} (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x ↦ u x * v x) p volume ≤ eLpNorm u p volume * eLpNorm v ∞ volume := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_top (f := u) p (· * ·) 1 continuous_mul hv
    (Eventually.of_forall fun x ↦ by simp)

namespace Cutoff

variable (χ : Cutoff V)

/-! ### Blocks of functions: linearity in norm, low and near parts -/

section Blocks

variable {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Triangle inequality for a Littlewood–Paley block of a sum. -/
theorem eLpNorm_blockFn_add_le (j : ℕ) {u v : V → ℂ} (hu : MemLp u p volume)
    (hv : MemLp v p volume) :
    eLpNorm (χ.blockFn j (u + v)) p volume ≤
      eLpNorm (χ.blockFn j u) p volume + eLpNorm (χ.blockFn j v) p volume := by
  rw [← χ.distLpNorm_blockOp_ofFun j (hu.add hv), ← χ.distLpNorm_blockOp_ofFun j hu,
    ← χ.distLpNorm_blockOp_ofFun j hv, ofFun_add, map_add]
  exact distLpNorm_add_le _ _

/-- Triangle inequality for a Littlewood–Paley block of a finite sum. -/
theorem eLpNorm_blockFn_sum_le (j : ℕ) {ι : Type*} (s : Finset ι) {F : ι → V → ℂ}
    (hF : ∀ i, MemLp (F i) p volume) :
    eLpNorm (χ.blockFn j (∑ i ∈ s, F i)) p volume ≤
      ∑ i ∈ s, eLpNorm (χ.blockFn j (F i)) p volume := by
  rw [← χ.distLpNorm_blockOp_ofFun j (memLp_finsetSum' s fun i _ ↦ hF i), ofFun_sum s hF,
    map_sum]
  refine (distLpNorm_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ χ.distLpNorm_blockOp_ofFun j (hF i)

/-- The low-frequency part of an `L^r` function is in `L^r`. -/
theorem memLp_lowPart (k : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp (χ.lowPart k h) r volume :=
  memLp_finsetSum' _ fun i _ ↦ χ.memLp_blockFn i hh

/-- The sum of the five blocks near frequency `2^k` of an `L^r` function is in `L^r`. -/
theorem memLp_nearPart (k : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    MemLp (χ.nearPart k h) r volume :=
  memLp_finsetSum' _ fun i _ ↦ χ.memLp_blockFn i hh

/-- `‖S_{k−3} h‖_{L^r} ≤ C ‖h‖_{L^r}` (all `r`, including `∞`). -/
theorem eLpNorm_lowPart_le (k : ℕ) {h : V → ℂ} (hh : MemLp h r volume) :
    eLpNorm (χ.lowPart k h) r volume ≤ χ.lowConst 1 * eLpNorm h r volume := by
  rcases le_or_gt k 2 with hk | hk
  · have : χ.lowPart k h = 0 := by simp [lowPart, Nat.sub_eq_zero_of_le hk]
    rw [this, eLpNorm_zero]
    exact zero_le
  · have : χ.lowPart k h = χ.lowFn (k - 3) h := by
      funext x
      rw [lowPart, Finset.sum_apply, ← χ.sum_range_blockFn (k - 3) hh x,
        show k - 2 = k - 3 + 1 by omega]
    rw [this]
    exact χ.eLpNorm_lowFn_le _ hh.aestronglyMeasurable

/-- The near part is bounded by the sum of the norms of its five blocks. -/
theorem eLpNorm_nearPart_le (k : ℕ) {h : V → ℂ} :
    eLpNorm (χ.nearPart k h) r volume ≤
      ∑ i ∈ Finset.Icc (k - 2) (k + 2), eLpNorm (χ.blockFn i h) r volume :=
  eLpNorm_sum_le Fact.out

/-- **Bony's decomposition** at finite level:
`S_N a · S_{N+2} b = ∑_{k ≤ N} (S_{k−3}b Δ_k a + Δ_k a Δ̃_k b) + ∑_{k ≤ N+2} S_{k−3}a Δ_k b`. -/
theorem lowFn_mul_lowFn_eq_paraproduct_add (N : ℕ) {a b : V → ℂ} (ha : MemLp a r volume)
    (hb : MemLp b r volume) :
    (fun x ↦ χ.lowFn N a x * χ.lowFn (N + 2) b x) =
      ∑ k ∈ Finset.range (N + 1), ((fun y ↦ χ.lowPart k b y * χ.blockFn k a y) +
          fun y ↦ χ.blockFn k a y * χ.nearPart k b y) +
        ∑ k ∈ Finset.range (N + 3), fun y ↦ χ.lowPart k a y * χ.blockFn k b y := by
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, lowPart, nearPart]
  rw [← χ.sum_range_blockFn N ha x, ← χ.sum_range_blockFn (N + 2) hb x]
  exact sum_mul_sum_eq_paraproduct_add (fun i ↦ χ.blockFn i a x) (fun i ↦ χ.blockFn i b x) N

end Blocks

/-! ### The three block estimates -/

section Estimates

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Paraproduct blocks**: `‖Δ_j(S_{k−3}a · Δ_k b)‖_p ≤ C_Δ C_S ‖a‖_∞ ‖Δ_k b‖_p`, and the
left side vanishes for `j > k + 4` (spectral support). -/
theorem eLpNorm_blockFn_lowPart_mul_le (j k : ℕ) {a b : V → ℂ} (ha : MemLp a ∞ volume)
    (hb : MemLp b p volume) (hbi : MemLp b ∞ volume) :
    eLpNorm (χ.blockFn j (fun y ↦ χ.lowPart k a y * χ.blockFn k b y)) p volume ≤
      if j ≤ k + 4 then χ.blockConst * χ.lowConst 1 * eLpNorm a ∞ volume *
        eLpNorm (χ.blockFn k b) p volume else 0 := by
  split_ifs with hjk
  · have hm : MemLp (fun y ↦ χ.lowPart k a y * χ.blockFn k b y) p volume :=
      (χ.memLp_lowPart k ha).fun_mul (χ.memLp_blockFn k hb)
    calc eLpNorm (χ.blockFn j (fun y ↦ χ.lowPart k a y * χ.blockFn k b y)) p volume
        ≤ χ.blockConst * eLpNorm (fun y ↦ χ.lowPart k a y * χ.blockFn k b y) p volume :=
          χ.eLpNorm_blockFn_le j hm.aestronglyMeasurable
      _ ≤ χ.blockConst * (eLpNorm (χ.lowPart k a) ∞ volume *
            eLpNorm (χ.blockFn k b) p volume) := by
          gcongr
          exact eLpNorm_mul_le_top_mul (χ.memLp_lowPart k ha).aestronglyMeasurable
      _ ≤ χ.blockConst * (χ.lowConst 1 * eLpNorm a ∞ volume *
            eLpNorm (χ.blockFn k b) p volume) := by
          gcongr
          exact χ.eLpNorm_lowPart_le k ha
      _ = _ := by ring
  · rw [χ.blockFn_lowPart_mul_blockFn (Or.inr (by omega)) ha hbi, eLpNorm_zero]

/-- **Remainder blocks**: `‖Δ_j(Δ_k a · Δ̃_k b)‖_p ≤ C_Δ² ‖a‖_∞ ∑_{|i−k|≤2} ‖Δ_i b‖_p`, and the
left side vanishes for `j > k + 4` (spectral support). -/
theorem eLpNorm_blockFn_mul_nearPart_le (j k : ℕ) {a b : V → ℂ} (ha : MemLp a ∞ volume)
    (hb : MemLp b p volume) (hbi : MemLp b ∞ volume) :
    eLpNorm (χ.blockFn j (fun y ↦ χ.blockFn k a y * χ.nearPart k b y)) p volume ≤
      if j ≤ k + 4 then χ.blockConst * χ.blockConst * eLpNorm a ∞ volume *
        ∑ i ∈ Finset.Icc (k - 2) (k + 2), eLpNorm (χ.blockFn i b) p volume else 0 := by
  split_ifs with hjk
  · have hm : MemLp (fun y ↦ χ.blockFn k a y * χ.nearPart k b y) p volume :=
      (χ.memLp_blockFn k ha).fun_mul (χ.memLp_nearPart k hb)
    calc eLpNorm (χ.blockFn j (fun y ↦ χ.blockFn k a y * χ.nearPart k b y)) p volume
        ≤ χ.blockConst * eLpNorm (fun y ↦ χ.blockFn k a y * χ.nearPart k b y) p volume :=
          χ.eLpNorm_blockFn_le j hm.aestronglyMeasurable
      _ ≤ χ.blockConst * (eLpNorm (χ.blockFn k a) ∞ volume *
            eLpNorm (χ.nearPart k b) p volume) := by
          gcongr
          exact eLpNorm_mul_le_top_mul (χ.memLp_blockFn k ha).aestronglyMeasurable
      _ ≤ χ.blockConst * (χ.blockConst * eLpNorm a ∞ volume *
            ∑ i ∈ Finset.Icc (k - 2) (k + 2), eLpNorm (χ.blockFn i b) p volume) := by
          gcongr
          · exact χ.eLpNorm_blockFn_le k ha.aestronglyMeasurable
          · exact χ.eLpNorm_nearPart_le k
      _ = _ := by ring
  · rw [χ.blockFn_blockFn_mul_nearPart (by omega) ha hbi, eLpNorm_zero]

/-- `S_N f · S_{N+2} g → f g` in `L^p`, `p < ∞`, for `f, g ∈ L^p ∩ L^∞`. -/
theorem tendsto_eLpNorm_mul_sub_lowFn_mul (hp : p ≠ ∞) {f g : V → ℂ} (hf : MemLp f p volume)
    (hfi : MemLp f ∞ volume) (hg : MemLp g p volume) (hgi : MemLp g ∞ volume) :
    Tendsto (fun N ↦ eLpNorm ((fun x ↦ f x * g x) -
      fun x ↦ χ.lowFn N f x * χ.lowFn (N + 2) g x) p volume) atTop (𝓝 0) := by
  have hF := χ.tendsto_lowFn hp hf
  have hG := (χ.tendsto_lowFn hp hg).comp (tendsto_add_atTop_nat 2)
  have hup : Tendsto (fun N ↦ eLpNorm (χ.lowFn N f - f) p volume * eLpNorm g ∞ volume +
      χ.lowConst 1 * eLpNorm f ∞ volume * eLpNorm (χ.lowFn (N + 2) g - g) p volume)
      atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.mul_const hF (Or.inr hgi.eLpNorm_ne_top)).add
      (ENNReal.Tendsto.const_mul hG
        (Or.inr (ENNReal.mul_ne_top (χ.lowConst_ne_top 1) hfi.eLpNorm_ne_top)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun N ↦ zero_le)
    (fun N ↦ ?_)
  have heq : ((fun x ↦ f x * g x) - fun x ↦ χ.lowFn N f x * χ.lowFn (N + 2) g x) =
      (fun x ↦ (f x - χ.lowFn N f x) * g x) +
        (fun x ↦ χ.lowFn N f x * (g x - χ.lowFn (N + 2) g x)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hSf := χ.memLp_lowFn N hf
  have hSfi := χ.memLp_lowFn N hfi
  have hSg := χ.memLp_lowFn (N + 2) hg
  rw [heq]
  refine (eLpNorm_add_le Fact.out).trans (add_le_add ?_ ?_)
  · calc eLpNorm (fun x ↦ (f x - χ.lowFn N f x) * g x) p volume
        ≤ eLpNorm (f - χ.lowFn N f) p volume * eLpNorm g ∞ volume :=
          eLpNorm_mul_le_mul_top hg.aestronglyMeasurable
      _ = _ := by rw [eLpNorm_sub_comm]
  · calc eLpNorm (fun x ↦ χ.lowFn N f x * (g x - χ.lowFn (N + 2) g x)) p volume
        ≤ eLpNorm (χ.lowFn N f) ∞ volume * eLpNorm (g - χ.lowFn (N + 2) g) p volume :=
          eLpNorm_mul_le_top_mul hSf.aestronglyMeasurable
      _ ≤ _ := by
          rw [eLpNorm_sub_comm]
          gcongr
          exact χ.eLpNorm_lowFn_le N hfi.aestronglyMeasurable

end Estimates

/-! ### The tame product estimate -/

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Besov norm of an `L^p` function, written with the norms of its Littlewood–Paley blocks. -/
theorem besovNorm_ofFun_eq {h : V → ℂ} (hh : MemLp h p volume) :
    χ.besovNorm s p q (ofFun p hh) =
      eLpNorm (fun k ↦ weight s k * eLpNorm (χ.blockFn k h) p volume) q Measure.count := by
  rw [besovNorm]
  congr 1
  funext k
  rw [besovSeq, χ.distLpNorm_blockOp_ofFun]

/-- **Tame product estimate.** -/
theorem exists_besovNorm_mul_le (hs : 0 < s) (hp : p ≠ ⊤) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℂ} (hf : MemLp f p volume) (_hfi : MemLp f ⊤ volume)
      (hg : MemLp g p volume) (_hgi : MemLp g ⊤ volume)
      (hfg : MemLp (fun x ↦ f x * g x) p volume),
      χ.besovNorm s p q (ofFun p hfg) ≤
        C * (eLpNorm f ⊤ volume * χ.besovNorm s p q (ofFun p hg) +
          χ.besovNorm s p q (ofFun p hf) * eLpNorm g ⊤ volume) := by
  set Sc := ∑' m : ℤ, convCoeff s m with hSc
  set K1 := χ.blockConst * χ.lowConst 1 with hK1
  set K2 := χ.blockConst * χ.blockConst with hK2
  have hSc_ne : Sc ≠ ∞ := tsum_convCoeff_ne_top hs
  refine ⟨Sc * K1 + Sc * (K2 * Sc), ?_, ?_⟩
  · have h1 : K1 ≠ ∞ := ENNReal.mul_ne_top χ.blockConst_ne_top (χ.lowConst_ne_top 1)
    have h2 : K2 ≠ ∞ := ENNReal.mul_ne_top χ.blockConst_ne_top χ.blockConst_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hSc_ne h1,
      ENNReal.mul_ne_top hSc_ne (ENNReal.mul_ne_top h2 hSc_ne)⟩
  intro f g hf hfi hg hgi hfg
  set F := eLpNorm f ⊤ volume with hF
  set G := eLpNorm g ⊤ volume with hG
  set A : ℕ → ℝ≥0∞ := fun k ↦ eLpNorm (χ.blockFn k f) p volume with hA
  set B : ℕ → ℝ≥0∞ := fun k ↦ eLpNorm (χ.blockFn k g) p volume with hB
  rw [χ.besovNorm_ofFun_eq hf, χ.besovNorm_ofFun_eq hg]
  -- the bound sequence: three convolutions
  set T : (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞ := fun Z j ↦
    ∑' m : ℤ, convCoeff s m * intExt (fun k ↦ weight s k * Z k) (j + m) with hT
  set Z1 : ℕ → ℝ≥0∞ := fun k ↦ K1 * F * B k with hZ1
  set Z2 : ℕ → ℝ≥0∞ := fun k ↦ K1 * G * A k with hZ2
  set Z3 : ℕ → ℝ≥0∞ := fun k ↦ K2 * F * ∑ i ∈ Finset.Icc (k - 2) (k + 2), B i with hZ3
  set β : ℕ → ℝ≥0∞ := fun j ↦ T Z1 j + T Z2 j + T Z3 j with hβ
  -- the approximations `S_N f · S_{N+2} g`
  set P : ℕ → V → ℂ := fun N x ↦ χ.lowFn N f x * χ.lowFn (N + 2) g x with hP
  have hPm : ∀ N, MemLp (P N) p volume := fun N ↦
    (χ.memLp_lowFn N hfi).fun_mul (χ.memLp_lowFn (N + 2) hg)
  set e : ℕ → ℝ≥0∞ := fun N ↦ eLpNorm ((fun x ↦ f x * g x) - P N) p volume with he
  -- pointwise bound for each `N`
  have hpt : ∀ N j, χ.besovSeq s p (ofFun p hfg) j ≤ β j + weight s j * (χ.blockConst * e N) := by
    intro N j
    have hsplit : (fun x ↦ f x * g x) = P N + ((fun x ↦ f x * g x) - P N) := by
      rw [add_sub_cancel]
    have h1 : eLpNorm (χ.blockFn j (fun x ↦ f x * g x)) p volume ≤
        eLpNorm (χ.blockFn j (P N)) p volume + χ.blockConst * e N := by
      calc eLpNorm (χ.blockFn j (fun x ↦ f x * g x)) p volume
          = eLpNorm (χ.blockFn j (P N + ((fun x ↦ f x * g x) - P N))) p volume := by
            rw [← hsplit]
        _ ≤ eLpNorm (χ.blockFn j (P N)) p volume +
              eLpNorm (χ.blockFn j ((fun x ↦ f x * g x) - P N)) p volume :=
            χ.eLpNorm_blockFn_add_le j (hPm N) (hfg.sub (hPm N))
        _ ≤ _ := add_le_add le_rfl (χ.eLpNorm_blockFn_le j (hfg.sub (hPm N)).aestronglyMeasurable)
    -- the three groups of Bony's decomposition
    set L1 : ℕ → V → ℂ := fun k y ↦ χ.lowPart k f y * χ.blockFn k g y with hL1
    set L2 : ℕ → V → ℂ := fun k y ↦ χ.lowPart k g y * χ.blockFn k f y with hL2
    set R : ℕ → V → ℂ := fun k y ↦ χ.blockFn k f y * χ.nearPart k g y with hR
    have hL1m : ∀ k, MemLp (L1 k) p volume := fun k ↦
      (χ.memLp_lowPart k hfi).fun_mul (χ.memLp_blockFn k hg)
    have hL2m : ∀ k, MemLp (L2 k) p volume := fun k ↦
      (χ.memLp_lowPart k hgi).fun_mul (χ.memLp_blockFn k hf)
    have hRm : ∀ k, MemLp (R k) p volume := fun k ↦
      (χ.memLp_blockFn k hfi).fun_mul (χ.memLp_nearPart k hg)
    have h2 : eLpNorm (χ.blockFn j (P N)) p volume ≤
        ∑ k ∈ Finset.range (N + 3), eLpNorm (χ.blockFn j (L1 k)) p volume +
        ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (L2 k)) p volume +
        ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (R k)) p volume := by
      have hdec : P N = ∑ k ∈ Finset.range (N + 1), (L2 k + R k) +
          ∑ k ∈ Finset.range (N + 3), L1 k := χ.lowFn_mul_lowFn_eq_paraproduct_add N hf hg
      rw [hdec]
      calc eLpNorm (χ.blockFn j (∑ k ∈ Finset.range (N + 1), (L2 k + R k) +
            ∑ k ∈ Finset.range (N + 3), L1 k)) p volume
          ≤ eLpNorm (χ.blockFn j (∑ k ∈ Finset.range (N + 1), (L2 k + R k))) p volume +
              eLpNorm (χ.blockFn j (∑ k ∈ Finset.range (N + 3), L1 k)) p volume :=
            χ.eLpNorm_blockFn_add_le j (memLp_finsetSum' _ fun k _ ↦ (hL2m k).add (hRm k))
              (memLp_finsetSum' _ fun k _ ↦ hL1m k)
        _ ≤ ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (L2 k + R k)) p volume +
              ∑ k ∈ Finset.range (N + 3), eLpNorm (χ.blockFn j (L1 k)) p volume :=
            add_le_add (χ.eLpNorm_blockFn_sum_le j _ fun k ↦ (hL2m k).add (hRm k))
              (χ.eLpNorm_blockFn_sum_le j _ hL1m)
        _ ≤ ∑ k ∈ Finset.range (N + 1), (eLpNorm (χ.blockFn j (L2 k)) p volume +
                eLpNorm (χ.blockFn j (R k)) p volume) +
              ∑ k ∈ Finset.range (N + 3), eLpNorm (χ.blockFn j (L1 k)) p volume := by
            gcongr with k
            exact χ.eLpNorm_blockFn_add_le j (hL2m k) (hRm k)
        _ = _ := by
            rw [Finset.sum_add_distrib]
            ring
    have h3 : weight s j * ∑ k ∈ Finset.range (N + 3), eLpNorm (χ.blockFn j (L1 k)) p volume ≤
        T Z1 j :=
      sum_weight_le_tsum_conv hs.le _ j fun k _ ↦ χ.eLpNorm_blockFn_lowPart_mul_le j k hfi hg hgi
    have h4 : weight s j * ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (L2 k)) p volume ≤
        T Z2 j :=
      sum_weight_le_tsum_conv hs.le _ j fun k _ ↦ χ.eLpNorm_blockFn_lowPart_mul_le j k hgi hf hfi
    have h5 : weight s j * ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (R k)) p volume ≤
        T Z3 j :=
      sum_weight_le_tsum_conv hs.le _ j fun k _ ↦ χ.eLpNorm_blockFn_mul_nearPart_le j k hfi hg hgi
    calc χ.besovSeq s p (ofFun p hfg) j
        = weight s j * eLpNorm (χ.blockFn j (fun x ↦ f x * g x)) p volume := by
          rw [besovSeq, χ.distLpNorm_blockOp_ofFun]
      _ ≤ weight s j * (∑ k ∈ Finset.range (N + 3), eLpNorm (χ.blockFn j (L1 k)) p volume +
            ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (L2 k)) p volume +
            ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (R k)) p volume +
            χ.blockConst * e N) := by
          gcongr
          exact h1.trans (add_le_add_left h2 _)
      _ = weight s j * ∑ k ∈ Finset.range (N + 3), eLpNorm (χ.blockFn j (L1 k)) p volume +
            weight s j * ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (L2 k)) p volume +
            weight s j * ∑ k ∈ Finset.range (N + 1), eLpNorm (χ.blockFn j (R k)) p volume +
            weight s j * (χ.blockConst * e N) := by ring
      _ ≤ T Z1 j + T Z2 j + T Z3 j + weight s j * (χ.blockConst * e N) := by
          gcongr
      _ = β j + weight s j * (χ.blockConst * e N) := rfl
  -- let `N → ∞`
  have he0 : Tendsto e atTop (𝓝 0) := χ.tendsto_eLpNorm_mul_sub_lowFn_mul hp hf hfi hg hgi
  have hlim : ∀ j, χ.besovSeq s p (ofFun p hfg) j ≤ β j := by
    intro j
    have ht : Tendsto (fun N ↦ β j + weight s j * (χ.blockConst * e N)) atTop
        (𝓝 (β j + weight s j * (χ.blockConst * 0))) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul he0 (Or.inr χ.blockConst_ne_top))
        (Or.inr ENNReal.ofReal_ne_top))
    simp only [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N ↦ hpt N j
  -- `ℓ^q` bounds for the three convolutions
  set nb := eLpNorm (fun k ↦ weight s k * B k) q Measure.count with hnb
  set na := eLpNorm (fun k ↦ weight s k * A k) q Measure.count with hna
  have hTZ : ∀ (K : ℝ≥0∞) (W : ℕ → ℝ≥0∞),
      eLpNorm (T fun k ↦ K * W k) q Measure.count ≤
        Sc * (K * eLpNorm (fun k ↦ weight s k * W k) q Measure.count) := by
    intro K W
    refine (eLpNorm_count_conv_le _ _ hq).trans_eq ?_
    rw [← eLpNorm_count_const_mul K (fun k ↦ weight s k * W k)]
    congr 2
    funext k
    ring
  have hT1 : eLpNorm (T Z1) q Measure.count ≤ Sc * (K1 * F * nb) := hTZ (K1 * F) B
  have hT2 : eLpNorm (T Z2) q Measure.count ≤ Sc * (K1 * G * na) := hTZ (K1 * G) A
  have hT3 : eLpNorm (T Z3) q Measure.count ≤ Sc * (K2 * F * (Sc * nb)) :=
    (hTZ (K2 * F) fun k ↦ ∑ i ∈ Finset.Icc (k - 2) (k + 2), B i).trans
      (by gcongr; exact eLpNorm_count_nearSum_le hs hq B)
  calc χ.besovNorm s p q (ofFun p hfg)
      ≤ eLpNorm β q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j ↦ by simpa using hlim j
    _ ≤ eLpNorm (T Z1) q Measure.count + eLpNorm (T Z2) q Measure.count +
          eLpNorm (T Z3) q Measure.count := by
        refine (eLpNorm_add_le hq).trans ?_
        gcongr
        exact eLpNorm_add_le hq
    _ ≤ Sc * (K1 * F * nb) + Sc * (K1 * G * na) + Sc * (K2 * F * (Sc * nb)) := by
        gcongr
    _ = (Sc * K1 + Sc * (K2 * Sc)) * (F * nb) + Sc * K1 * (na * G) := by ring
    _ ≤ (Sc * K1 + Sc * (K2 * Sc)) * (F * nb) + (Sc * K1 + Sc * (K2 * Sc)) * (na * G) := by
        gcongr
        exact le_self_add
    _ = (Sc * K1 + Sc * (K2 * Sc)) * (F * nb + na * G) := by ring

end Cutoff

end Besov

end
