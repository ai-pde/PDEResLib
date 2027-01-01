import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Borel's lemma with explicit cutoff scales

For a sequence `vⱼ` in a Banach space and scales `0 < εⱼ ≤ 1` with `εⱼ‖vⱼ‖ ≤ 1` for `j ≥ j₀`,
`B(t) = Σⱼ ψ(t/εⱼ) tʲ/j! vⱼ` (`ψ` a smooth cutoff, `ψ = 1` near `0`) is `C^∞` with
`B⁽ʲ⁾(0) = vⱼ` (`contDiff_borel`). The scales are explicit so that the
same series can be used in a scale of spaces (`X^{2k}_{ℂ,η}`, all `k`): the condition is checked
in each space separately. With `Toolkit/Calculus/SmoothGluing.lean` it extends functions that are
`C^∞` on `[0, ∞)` smoothly to `ℝ` (used for BCGJVY's `A₂` in
`KineticTheory/Landau/Implosion/Bridge/A2/Semigroup/A2Orbit.lean`).
-/

open Set Filter Topology
open scoped ContDiff Nat

noncomputable section

namespace Toolkit.Calculus

variable {ψ : ℝ → ℝ}

/-- The scalar Borel term `ψ(t/ε) tʲ/j!`. -/
def borelTerm (ψ : ℝ → ℝ) (ε : ℝ) (j : ℕ) (t : ℝ) : ℝ := ψ (ε⁻¹ * t) * ((j ! : ℝ)⁻¹ * t ^ j)

/-- If `ψ` is smooth, then `borelTerm ψ ε j` is smooth. -/
theorem contDiff_borelTerm (hψ : ContDiff ℝ ∞ ψ) (ε : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (borelTerm ψ ε j) :=
  (hψ.comp (contDiff_const.mul contDiff_id)).mul (contDiff_const.mul (contDiff_id.pow j))

/-- Bounds of the derivatives of a compactly supported smooth cutoff. -/
theorem exists_iteratedDeriv_le (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) :
    ∃ M : ℕ → ℝ, ∀ i t, ‖iteratedDeriv i ψ t‖ ≤ M i := by
  have hc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht ↦ hψ0 t ?_
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
      linarith
  choose M hM using fun i ↦ ((hψ.continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv i))
  exact ⟨M, fun i t ↦ by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hM i t⟩

/-- If `∀ t, 1 ≤ |t| → ψ t = 0` and `1 < |t|`, then `iteratedDeriv i ψ t` vanishes. -/
theorem iteratedDeriv_eq_zero_of_far (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    (i : ℕ) {t : ℝ} (ht : 1 < |t|) : iteratedDeriv i ψ t = 0 := by
  have h : ψ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    have ho : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [ho.mem_nhds ht] with s hs using hψ0 s (le_of_lt hs)
  rw [h.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

/-- **Derivative bounds of the Borel terms**: for `j ≥ k`, `0 < ε ≤ 1`,
`|∂ₜᵏ(ψ(t/ε)tʲ/j!)| ≤ A_k εʲ⁻ᵏ/(j−k)!`. -/
theorem abs_iteratedDeriv_borelTerm_le (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0)
    {M : ℕ → ℝ} (hM : ∀ i t, ‖iteratedDeriv i ψ t‖ ≤ M i) {ε : ℝ} (hε : 0 < ε)
    {j k : ℕ} (hjk : k ≤ j) (t : ℝ) :
    |iteratedDeriv k (borelTerm ψ ε j) t| ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i) * (ε ^ (j - k) / ((j - k)! : ℝ)) := by
  have hf : ContDiff ℝ ∞ fun t ↦ ψ (ε⁻¹ * t) := hψ.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ fun t : ℝ ↦ (j ! : ℝ)⁻¹ * t ^ j := contDiff_const.mul (contDiff_id.pow j)
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hM i 0)
  have hmul := iteratedDeriv_fun_mul (n := k) (x := t)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  unfold borelTerm
  rw [hmul]
  have hdf : ∀ i, iteratedDeriv i (fun t ↦ ψ (ε⁻¹ * t)) t =
      ε⁻¹ ^ i * iteratedDeriv i ψ (ε⁻¹ * t) := fun i ↦ by
    rw [iteratedDeriv_comp_const_mul (hψ.of_le (by exact_mod_cast le_top)) ε⁻¹]
  have hdg : ∀ m, m ≤ j → iteratedDeriv m (fun t : ℝ ↦ (j ! : ℝ)⁻¹ * t ^ j) t =
      ((j - m)! : ℝ)⁻¹ * t ^ (j - m) := fun m hm ↦ by
    rw [iteratedDeriv_const_mul _ ((contDiff_id.pow j).contDiffAt.of_le
      (by exact_mod_cast le_top))]
    rw [show (fun t : ℝ ↦ t ^ j) = (· ^ j) from rfl, iteratedDeriv_pow]
    have e := Nat.factorial_mul_descFactorial hm
    have hj : (j ! : ℝ) ≠ 0 := by positivity
    have hjm : ((j - m)! : ℝ) ≠ 0 := by positivity
    have e' : ((j - m)! : ℝ) * (j.descFactorial m : ℝ) = (j ! : ℝ) := by exact_mod_cast e
    field_simp
    rw [← e']
    ring
  by_cases ht : |t| ≤ ε
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hdf, hdg (k - i) (by omega)]
    have h1 : |iteratedDeriv i ψ (ε⁻¹ * t)| ≤ M i := by
      rw [← Real.norm_eq_abs]; exact hM i _
    have h2 : |t| ^ (j - (k - i)) ≤ ε ^ (j - (k - i)) := pow_le_pow_left₀ (abs_nonneg _) ht _
    have h3 : ((j - (k - i))! : ℝ)⁻¹ ≤ ((j - k)! : ℝ)⁻¹ := by
      have : (j - k)! ≤ (j - (k - i))! := Nat.factorial_le (by omega)
      have h0 : (0 : ℝ) < (j - k)! := by positivity
      exact inv_anti₀ h0 (by exact_mod_cast this)
    have e4 : ε⁻¹ ^ i * ε ^ (j - (k - i)) = ε ^ (j - k) := by
      rw [show j - (k - i) = (j - k) + i by omega, pow_add, inv_pow]
      field_simp
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.2 hε),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.choose i : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j - (k - i))! : ℝ)⁻¹), abs_pow]
    have := hM0 i
    calc (k.choose i : ℝ) * (ε⁻¹ ^ i * |iteratedDeriv i ψ (ε⁻¹ * t)|) *
          (((j - (k - i))! : ℝ)⁻¹ * |t| ^ (j - (k - i)))
        ≤ (k.choose i : ℝ) * (ε⁻¹ ^ i * M i) * (((j - k)! : ℝ)⁻¹ * ε ^ (j - (k - i))) := by
          gcongr
      _ = (k.choose i : ℝ) * M i * (ε ^ (j - k) / ((j - k)! : ℝ)) := by
          rw [← e4]; ring
  · have hzero : ∀ i, iteratedDeriv i (fun t ↦ ψ (ε⁻¹ * t)) t = 0 := fun i ↦ by
      rw [hdf, iteratedDeriv_eq_zero_of_far hψ0 i, mul_zero]
      push Not at ht
      rw [abs_mul, abs_of_pos (inv_pos.2 hε), ← div_eq_inv_mul, lt_div_iff₀ hε, one_mul]
      exact ht
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, abs_zero]
    refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hM0 i)) ?_
    positivity

/-! ### The Borel series -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The Borel series** `B(t) = Σⱼ ψ(t/εⱼ) tʲ/j! vⱼ`. -/
def borel (ψ : ℝ → ℝ) (ε : ℕ → ℝ) (v : ℕ → E) (t : ℝ) : E :=
  ∑' j, borelTerm ψ (ε j) j t • v j

omit [CompleteSpace E] in
/-- If `∀ t, 1 ≤ |t| → ψ t = 0` and `0 < ε`, then the map `fun t ↦ borelTerm ψ ε j t • v` has
compact support. -/
theorem hasCompactSupport_borelTerm_smul (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) (v : E) : HasCompactSupport fun t ↦ borelTerm ψ ε j t • v := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -ε) (b := ε)) fun t ht ↦ ?_
  have h1 : 1 ≤ |ε⁻¹ * t| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hε), ← div_eq_inv_mul, le_div_iff₀ hε, one_mul]
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [borelTerm, hψ0 _ h1]

/-- `fun j : ℕ ↦ A / ((j + (k + 1) - k)! : ℝ)` is summable. -/
theorem summable_inv_factorial_sub (A : ℝ) (k : ℕ) :
    Summable fun j : ℕ ↦ A / ((j + (k + 1) - k)! : ℝ) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial 1)
  have e : (fun j : ℕ ↦ A / ((j + (k + 1) - k)! : ℝ)) =
      fun j ↦ A * ((1 : ℝ) ^ (j + 1) / ((j + 1)! : ℝ)) := by
    funext j
    rw [show j + (k + 1) - k = j + 1 by omega, one_pow]
    ring
  rw [e]
  exact h.mul_left A

omit [CompleteSpace E] in
/-- The derivatives of a vector-valued Borel term. -/
theorem iteratedDeriv_borelTerm_smul (hψ : ContDiff ℝ ∞ ψ) (ε : ℝ) (j k : ℕ) (v : E) (t : ℝ) :
    iteratedDeriv k (fun t ↦ borelTerm ψ ε j t • v) t =
      iteratedDeriv k (borelTerm ψ ε j) t • v :=
  iteratedDeriv_smul_const
    ((contDiff_borelTerm hψ ε j).contDiffAt.of_le (by exact_mod_cast le_top)) v

/-- The derivatives of the Borel term `ψ(t/ε) tʲ/j!` at `0` are those of `tʲ/j!`. -/
theorem iteratedDeriv_borelTerm_zero (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1) (ε : ℝ)
    (j m : ℕ) : iteratedDeriv m (borelTerm ψ ε j) 0 = if m = j then 1 else 0 := by
  have hev : borelTerm ψ ε j =ᶠ[𝓝 0] fun t ↦ (j ! : ℝ)⁻¹ * t ^ j := by
    have h : Tendsto (fun t ↦ |ε⁻¹ * t|) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun t ↦ |ε⁻¹ * t|).tendsto' 0 0 (by simp)
    filter_upwards [h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [borelTerm, hψ1 _ ht, one_mul]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul _ ((contDiff_id.pow j).contDiffAt.of_le
    (by exact_mod_cast le_top))]
  rw [show (fun t : ℝ ↦ t ^ j) = (· ^ j) from rfl, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    field_simp
  · simp

omit [CompleteSpace E] in
/-- **Uniform summable bounds for the derivatives of the Borel terms**, for scales with
`εⱼ‖vⱼ‖ ≤ 1` for `j ≥ j₀`. -/
private theorem exists_summable_borelTerm_smul (hψ : ContDiff ℝ ∞ ψ)
    (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j ∧ ε j ≤ 1) {v : ℕ → E}
    {j₀ : ℕ} (hv : ∀ j, j₀ ≤ j → ε j * ‖v j‖ ≤ 1) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ j t, ‖iteratedFDeriv ℝ k (fun t ↦ borelTerm ψ (ε j) j t • v j) t‖ ≤ u j := by
  obtain ⟨M, hM⟩ := exists_iteratedDeriv_le hψ hψ0
  choose B hB using fun j ↦ (((contDiff_borelTerm hψ (ε j) j).smul (contDiff_const (c := v j)))
    |>.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
    |>.bounded_above_of_compact_support
      ((hasCompactSupport_borelTerm_smul hψ0 (hε j).1 j (v j)).iteratedFDeriv k)
  set A : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i
  refine ⟨fun j ↦ if j₀ + k + 1 ≤ j then A / ((j - k)! : ℝ) else B j, ?_, fun j t ↦ ?_⟩
  · rw [← summable_nat_add_iff (j₀ + k + 1)]
    refine ((summable_nat_add_iff j₀).2 (summable_inv_factorial_sub A k)).congr fun j ↦ ?_
    rw [ite_eq_left (by omega), show j + j₀ + (k + 1) = j + (j₀ + k + 1) by omega]
  · dsimp only
    split_ifs with hj
    · have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by positivity) ((norm_nonneg _).trans (hM i 0))
      have hpow : ε j ^ (j - k) ≤ ε j := pow_le_of_le_one (hε j).1.le (hε j).2 (by omega)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_borelTerm_smul hψ, norm_smul,
        Real.norm_eq_abs]
      calc _ ≤ A * (ε j ^ (j - k) / ((j - k)! : ℝ)) * ‖v j‖ := by
            gcongr
            exact abs_iteratedDeriv_borelTerm_le hψ hψ0 hM (hε j).1 (by omega) t
        _ ≤ A * (ε j / ((j - k)! : ℝ)) * ‖v j‖ := by gcongr
        _ = A / ((j - k)! : ℝ) * (ε j * ‖v j‖) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (hv j (by omega))
    · exact hB j t

/-- **Borel's lemma** (explicit scales): if `0 < εⱼ ≤ 1` and `εⱼ‖vⱼ‖ ≤ 1` for `j ≥ j₀`, the Borel
series is `C^∞` with `B⁽ᵐ⁾(0) = vₘ`. -/
theorem contDiff_borel (hψ : ContDiff ℝ ∞ ψ) (hψ1 : ∀ t, |t| ≤ 1 / 2 → ψ t = 1)
    (hψ0 : ∀ t, 1 ≤ |t| → ψ t = 0) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j ∧ ε j ≤ 1) {v : ℕ → E}
    {j₀ : ℕ} (hv : ∀ j, j₀ ≤ j → ε j * ‖v j‖ ≤ 1) :
    ContDiff ℝ ∞ (borel ψ ε v) ∧ ∀ m, iteratedDeriv m (borel ψ ε v) 0 = v m := by
  have hF (j) : ContDiff ℝ ∞ fun t ↦ borelTerm ψ (ε j) j t • v j :=
    (contDiff_borelTerm hψ (ε j) j).smul contDiff_const
  choose u hu hbound using exists_summable_borelTerm_smul hψ hψ0 hε hv
  refine ⟨contDiff_tsum hF (fun k _ ↦ hu k) fun k j t _ ↦ hbound k j t, fun m ↦ ?_⟩
  have hsm : Summable fun j ↦ iteratedFDeriv ℝ m (fun t ↦ borelTerm ψ (ε j) j t • v j) 0 :=
    .of_norm_bounded (hu m) fun j ↦ hbound m j 0
  unfold borel
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply hF (fun k _ ↦ hu k)
    (fun k j t _ ↦ hbound k j t) (by exact_mod_cast le_top) 0]
  refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) E fun _ ↦ 1).map_tsum hsm).trans ?_
  have e (j) : ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) E (fun _ ↦ 1)
      (iteratedFDeriv ℝ m (fun t ↦ borelTerm ψ (ε j) j t • v j) 0) =
      if m = j then v j else 0 := by
    rw [ContinuousMultilinearMap.apply_apply, ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_borelTerm_smul hψ, iteratedDeriv_borelTerm_zero hψ1, ite_smul,
      one_smul, zero_smul]
  simp_rw [e]
  rw [tsum_eq_single m fun j hj ↦ ite_eq_right hj.symm, ite_eq_left rfl]

end Toolkit.Calculus
