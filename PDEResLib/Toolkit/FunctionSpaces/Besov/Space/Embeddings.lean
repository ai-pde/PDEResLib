import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Basic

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

/-- `ℓ^{q₁} ⊂ ℓ^{q₂}` with norm `≤ 1` for `q₁ ≤ q₂`. -/
theorem eLpNorm_count_mono_exponent (a : ℕ → ℝ≥0∞) {q₁ q₂ : ℝ≥0∞} (hq₁ : q₁ ≠ 0) (h : q₁ ≤ q₂) :
    eLpNorm a q₂ Measure.count ≤ eLpNorm a q₁ Measure.count := by
  set N := eLpNorm a q₁ Measure.count with hN
  have ha : ∀ k, a k ≤ N := fun k => by
    simpa using eNorm_le_eLpNorm_count a k hq₁ (p := q₁)
  rcases eq_or_ne q₂ ∞ with rfl | hq₂t
  · rw [eLpNorm_count_top]
    exact iSup_le ha
  have hq₁t : q₁ ≠ ∞ := ne_top_of_le_ne_top hq₂t h
  have hq₂0 : q₂ ≠ 0 := (pos_iff_ne_zero.mpr hq₁ |>.trans_le h).ne'
  set r₁ := q₁.toReal
  set r₂ := q₂.toReal
  have hr₁ : 0 < r₁ := ENNReal.toReal_pos hq₁ hq₁t
  have hr₁₂ : r₁ ≤ r₂ := ENNReal.toReal_mono hq₂t h
  have hsum : ∑' k, a k ^ r₁ = N ^ r₁ := by
    rw [hN, eLpNorm_count_eq _ hq₁ hq₁t, one_div, ENNReal.rpow_inv_rpow hr₁.ne']
  rw [eLpNorm_count_eq _ hq₂0 hq₂t]
  calc (∑' k, a k ^ r₂) ^ (1 / r₂)
      ≤ (N ^ r₂) ^ (1 / r₂) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc ∑' k, a k ^ r₂ = ∑' k, a k ^ r₁ * a k ^ (r₂ - r₁) := by
              congr 1; funext k
              rw [← ENNReal.rpow_add_of_nonneg _ _ hr₁.le (by linarith)]
              congr 1; ring
          _ ≤ ∑' k, a k ^ r₁ * N ^ (r₂ - r₁) := by
              gcongr with k
              exact ha k
          _ = N ^ r₁ * N ^ (r₂ - r₁) := by rw [ENNReal.tsum_mul_right, hsum]
          _ = N ^ r₂ := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ hr₁.le (by linarith)]
              congr 1; ring
    _ = N := by
        rw [one_div, ENNReal.rpow_rpow_inv (hr₁.trans_le hr₁₂).ne']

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
  · simp [geomConst, eLpNorm_exponent_zero, Measurable.of_discrete.aestronglyMeasurable]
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

/-- `B^s_{p,q₁} ⊂ B^s_{p,q₂}` for `q₁ ≤ q₂`. -/
theorem besovNorm_mono_right {s : ℝ} {q₁ q₂ : ℝ≥0∞} (hq₁ : q₁ ≠ 0) (h : q₁ ≤ q₂)
    (u : 𝓢'(V, ℂ)) : χ.besovNorm s p q₂ u ≤ χ.besovNorm s p q₁ u :=
  eLpNorm_count_mono_exponent _ hq₁ h

/-- `B^{s₂}_{p,q} ⊂ B^{s₁}_{p,q}` for `s₁ ≤ s₂`. -/
theorem besovNorm_mono_left {s₁ s₂ : ℝ} {q : ℝ≥0∞} (h : s₁ ≤ s₂) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm s₁ p q u ≤ χ.besovNorm s₂ p q u :=
  eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j => by
    simp only [eNorm_eq_self, besovSeq]
    exact mul_le_mul_left (weight_mono h j) _

/-- `B^{s₂}_{p,∞} ⊂ B^{s₁}_{p,q}` for `s₁ < s₂`, with constant `‖(2^{-j(s₂−s₁)})‖_{ℓ^q}`. -/
theorem besovNorm_le_of_lt {s₁ s₂ : ℝ} (q : ℝ≥0∞) (u : 𝓢'(V, ℂ)) :
    χ.besovNorm s₁ p q u ≤ geomConst (s₂ - s₁) q * χ.besovNorm s₂ p ∞ u := by
  set M := χ.besovNorm s₂ p ∞ u
  have hpt : ∀ j, χ.besovSeq s₁ p u j ≤ M * weight (-(s₂ - s₁)) j := fun j => by
    have h := χ.besovSeq_le_besovNorm (s := s₂) (p := p) (q := ∞) ENNReal.top_ne_zero u j
    calc χ.besovSeq s₁ p u j = weight (-(s₂ - s₁)) j * χ.besovSeq s₂ p u j := by
          rw [besovSeq, besovSeq, ← mul_assoc, ← weight_add]
          congr 2
          ring
      _ ≤ weight (-(s₂ - s₁)) j * M := mul_le_mul_right h _
      _ = M * weight (-(s₂ - s₁)) j := mul_comm _ _
  calc χ.besovNorm s₁ p q u ≤ eLpNorm (fun j => M * weight (-(s₂ - s₁)) j) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j => by simpa using hpt j
    _ = M * geomConst (s₂ - s₁) q := eLpNorm_count_const_mul _ _
    _ = geomConst (s₂ - s₁) q * M := mul_comm _ _

/-- **Sobolev-type embedding** `B^s_{p₁,q} ⊂ B^{s − δ}_{p₂,q}`, `δ = d (1/p₁ − 1/p₂)`, `p₁ ≤ p₂`. -/
theorem besovNorm_sub_le_mul_besovNorm {p₂ : ℝ≥0∞} [Fact (1 ≤ p₂)] (hp : p ≤ p₂) (s : ℝ) (q : ℝ≥0∞)
    (u : 𝓢'(V, ℂ)) :
    χ.besovNorm (s - (Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (p₂⁻¹).toReal)) p₂ q u ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (p₂⁻¹).toReal))) *
        χ.lowConst (1 + p₂⁻¹ - p⁻¹)⁻¹ * χ.besovNorm s p q u := by
  set δ := (Module.finrank ℝ V : ℝ) * ((p⁻¹).toReal - (p₂⁻¹).toReal) with hδ
  set C := ENNReal.ofReal ((2 : ℝ) ^ δ) * χ.lowConst (1 + p₂⁻¹ - p⁻¹)⁻¹ with hC
  have hpt : ∀ j, χ.besovSeq (s - δ) p₂ u j ≤ C * χ.besovSeq s p u j := fun j => by
    have hB := χ.distLpNorm_blockOp_le_of_le hp j u
    have hw : weight (s - δ) j * ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ δ) =
        ENNReal.ofReal ((2 : ℝ) ^ δ) * weight s j := by
      rw [weight, weight, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 2
      push_cast
      ring
    calc χ.besovSeq (s - δ) p₂ u j
        ≤ weight (s - δ) j * (ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ δ) *
            χ.lowConst (1 + p₂⁻¹ - p⁻¹)⁻¹ * distLpNorm p (χ.blockOp j u)) :=
          mul_le_mul_right hB _
      _ = C * χ.besovSeq s p u j := by
          rw [besovSeq, hC, ← mul_assoc, ← mul_assoc, hw]
          ring
  calc χ.besovNorm (s - δ) p₂ q u
      ≤ eLpNorm (fun j => C * χ.besovSeq s p u j) q Measure.count :=
        eLpNorm_mono_eNorm Measurable.of_discrete.aestronglyMeasurable fun j => by simpa using hpt j
    _ = C * χ.besovNorm s p q u := eLpNorm_count_const_mul _ _

/-- `L^p ⊂ B^0_{p,∞}`. -/
theorem besovNorm_zero_top_le (u : 𝓢'(V, ℂ)) :
    χ.besovNorm 0 p ∞ u ≤ χ.blockConst * distLpNorm p u := by
  rw [besovNorm, eLpNorm_count_top]
  refine iSup_le fun j => ?_
  rw [besovSeq, weight_zero, one_mul]
  exact χ.distLpNorm_blockOp_le j u

/-- The `B^0_{p,1}` norm is the sum of the `L^p` norms of the blocks. -/
theorem besovNorm_zero_one_eq (u : 𝓢'(V, ℂ)) :
    χ.besovNorm 0 p 1 u = ∑' j, distLpNorm p (χ.blockOp j u) := by
  rw [besovNorm, eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  simp [besovSeq, weight_zero]

/-- `B^0_{p,1} ⊂ L^p` with norm `≤ 1`: `‖u‖_{L^p} ≤ ∑_j ‖Δ_j u‖_{L^p}`. -/
theorem distLpNorm_le_besovNorm_zero_one (u : 𝓢'(V, ℂ)) :
    distLpNorm p u ≤ χ.besovNorm 0 p 1 u := by
  by_cases hB : χ.besovNorm 0 p 1 u = ∞
  · rw [hB]; exact le_top
  rw [besovNorm_zero_one_eq] at hB ⊢
  have hfin : ∀ j, distLpNorm p (χ.blockOp j u) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top hB (le_tsum (fun j => distLpNorm p (χ.blockOp j u)) j)
  choose f hf hfn using fun j => exists_eq_of_distLpNorm_ne_top (hfin j)
  -- absolute convergence in `L^p`
  have hnorm : ∀ j, ‖f j‖ = (distLpNorm p (χ.blockOp j u)).toReal := fun j => by
    rw [← hfn j, ← toReal_eNorm]
  have hsumm : Summable fun j => ‖f j‖ := by
    simp_rw [hnorm]
    exact ENNReal.summable_toReal hB
  obtain ⟨F, hF⟩ := hsumm.of_norm
  -- the sum is `u`
  have hFu : (F : 𝓢'(V, ℂ)) = u := by
    have h1 : HasSum (fun j => ((f j : Lp ℂ p (volume : Measure V)) : 𝓢'(V, ℂ)))
        (F : 𝓢'(V, ℂ)) :=
      hF.map (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume p)
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume p).continuous
    simp_rw [hf] at h1
    have h2 := (h1.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h2 (χ.tendsto_sum_blockOp u)
  -- `‖F‖ ≤ ∑ ‖f_j‖`
  have hle : ‖F‖ ≤ ∑' j, ‖f j‖ := by
    rw [← hF.tsum_eq]
    exact norm_tsum_le_tsum_norm hsumm
  calc distLpNorm p u = ‖F‖ₑ := by rw [← hFu, distLpNorm_coe]
    _ = ENNReal.ofReal ‖F‖ := (ofReal_norm F).symm
    _ ≤ ENNReal.ofReal (∑' j, ‖f j‖) := ENNReal.ofReal_le_ofReal hle
    _ = ∑' j, ENNReal.ofReal ‖f j‖ := ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsumm
    _ = ∑' j, distLpNorm p (χ.blockOp j u) := by
        congr 1; funext j
        rw [ofReal_norm, hfn]

end Cutoff

end Besov
