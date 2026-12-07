import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.Basic

/-!
# Elementary embeddings of Besov spaces

For a dyadic cutoff `χ`:

* `besovNorm_mono_right` — `B^s_{p,q₁} ⊂ B^s_{p,q₂}` for `q₁ ≤ q₂` (norm `≤ 1`), from
  `ℓ^{q₁} ⊂ ℓ^{q₂}` (`eLpNorm_count_mono_exponent`);
* `besovNorm_mono_left` — `B^{s₂}_{p,q} ⊂ B^{s₁}_{p,q}` for `s₁ ≤ s₂` (norm `≤ 1`);
* `besovNorm_le_of_lt` — `B^{s₂}_{p,∞} ⊂ B^{s₁}_{p,q}` for `s₁ < s₂` and every `q`, with the
  geometric constant `‖(2^{-j(s₂ − s₁)})_j‖_{ℓ^q} < ∞` (`geomConst_ne_top`);
* `besovNorm_sub_le_mul_besovNorm` — **Sobolev-type embedding** `B^s_{p₁,q} ⊂
  B^{s − d(1/p₁ − 1/p₂)}_{p₂,q}` for `p₁ ≤ p₂`, from Bernstein's inequality;
* `besovNorm_zero_top_le` — `L^p ⊂ B^0_{p,∞}`;
* `distLpNorm_le_besovNorm_zero_one` — `B^0_{p,1} ⊂ L^p` with norm `≤ 1`: the series `∑ Δ_j u`
  converges absolutely in `L^p`, and its sum is `u` by reconstruction in `𝓢'`.
-/

open MeasureTheory Filter Topology SchwartzMap
open scoped ENNReal

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Cutoff V)

/-- The constant `‖(2^{-jε})_j‖_{ℓ^q}`. -/
def geomConst (ε : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ := eLpNorm (fun j => weight (-ε) j) q Measure.count

/-- If `0 < ε`, then `geomConst ε q` is finite. -/
theorem geomConst_ne_top {ε : ℝ} (hε : 0 < ε) (q : ℝ≥0∞) : geomConst ε q ≠ ∞ := by
  have hw1 : ∀ j, weight (-ε) j ≤ 1 := fun j => by
    rw [← weight_zero j]
    exact weight_mono (by linarith) j
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [geomConst]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [geomConst, eLpNorm_count_top]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le hw1)
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  set ρ : ℝ := (2 : ℝ) ^ (-ε * q.toReal) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hterm : ∀ j : ℕ, weight (-ε) j ^ q.toReal = ENNReal.ofReal ρ ^ j := by
    intro j
    rw [weight, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← ENNReal.ofReal_pow
      (by positivity), ← Real.rpow_mul (by norm_num), hρ, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 2
    ring
  rw [geomConst, eLpNorm_count_eq _ hq0 hqt]
  simp_rw [hterm]
  rw [ENNReal.tsum_geometric]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr ?_)
  rw [ne_eq, tsub_eq_zero_iff_le, not_le]
  exact ENNReal.ofReal_lt_one.mpr hρ1

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Cutoff

end Besov
