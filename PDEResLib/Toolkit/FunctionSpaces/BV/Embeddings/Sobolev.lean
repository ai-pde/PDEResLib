import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.CkDomain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic
import PDEResLib.Toolkit.MeasureTheory.Lp.LpInterpolation

/-!
# The Sobolev embedding of `BV`

Let `n = dim E ≥ 2` and `1* = n/(n-1)` (`sobolevConjugate n 1`).

## Main results

* `PDEResLib.MemBV.eLpNorm_le_of_forall_memWkp`: an estimate
  `‖g‖_{L^q(Ω)} ≤ A ‖g‖_{L¹(Ω)} + C |Dg|(Ω)` for all `g ∈ W^{1,1}(Ω; F)` holds for all
  `u ∈ BV(Ω; F)`, for every open `Ω`.
* `PDEResLib.MemBV.eLpNorm_sobolevConjugate_le_variation`: **the Sobolev inequality**
  `‖u‖_{L^{1*}(E)} ≤ C |Du|(E)` for `u ∈ BV(E; F)` (Evans–Gariepy §5.6, Theorem 1).
* `PDEResLib.HasConeCondition.exists_eLpNorm_sobolevConjugate_le_variation`: the embedding
  `BV(Ω; F) ⊆ L^{1*}(Ω; F)` on open sets with the cone condition, in particular on bounded Lipschitz
  domains (`PDEResLib.MemBV.memLp_sobolevConjugate_of_hasLipschitzBoundary`).
* `PDEResLib.MemBV.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary`: on bounded Lipschitz
  domains the embedding into `L^q`, `1 ≤ q < 1*`, is **compact**.

The case `n = 1`, `BV(Ω; F) ⊆ L^∞(Ω; F)`, is in `BV/Embeddings/OneDimensional.lean`.

The first result follows from smooth approximation with convergence of the variation and the lower
semicontinuity of the `L^q` norm; the compactness from the compactness in `L¹` and interpolation.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Passage from `W^{1,1}` to `BV`**: if `‖g‖_{L^q(Ω)} ≤ A ‖g‖_{L¹(Ω)} + C |Dg|(Ω)` for all
`g ∈ W^{1,1}(Ω; F)`, then the same holds for all `u ∈ BV(Ω; F)`. -/
theorem MemBV.eLpNorm_le_of_forall_memWkp {q A C : ℝ≥0∞} (hA : A ≠ ⊤) (hC : C ≠ ⊤)
    (h : ∀ g : E → F, MemWkp μ Ω 1 1 g → eLpNorm g q (μ.restrict Ω) ≤
      A * eLpNorm g 1 (μ.restrict Ω) + C * variation μ Ω g) {u : E → F} (hu : MemBV μ Ω u) :
    eLpNorm u q (μ.restrict Ω) ≤ A * eLpNorm u 1 (μ.restrict Ω) + C * variation μ Ω u := by
  obtain ⟨g, -, hgW, hg1, hgV⟩ := hu.exists_memWkp_tendsto_variation
  have hum := hu.memLp.aestronglyMeasurable
  obtain ⟨φ, hφ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hg1).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (hgW (φ n)).memLp.aestronglyMeasurable) u hum hae).trans ?_
  have hlim : Tendsto (fun n ↦ A * (eLpNorm (g (φ n) - u) 1 (μ.restrict Ω) +
      eLpNorm u 1 (μ.restrict Ω)) + C * variation μ Ω (g (φ n))) atTop
      (𝓝 (A * (0 + eLpNorm u 1 (μ.restrict Ω)) + C * variation μ Ω u)) :=
    (ENNReal.Tendsto.const_mul ((hg1.comp hφ.tendsto_atTop).add tendsto_const_nhds)
      (.inr hA)).add (ENNReal.Tendsto.const_mul (hgV.comp hφ.tendsto_atTop) (.inr hC))
  rw [zero_add] at hlim
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ (h _ (hgW (φ n))).trans ?_)
  gcongr
  calc eLpNorm (g (φ n)) 1 (μ.restrict Ω)
      = eLpNorm ((g (φ n) - u) + u) 1 (μ.restrict Ω) := by rw [sub_add_cancel]
    _ ≤ _ := eLpNorm_add_le le_rfl

/-! ### The whole space -/

/-- **The Sobolev inequality in `BV(E; F)`**, `n = dim E ≥ 2`:
`‖u‖_{L^{n/(n-1)}(E)} ≤ C |Du|(E)`. The constant is that of Mathlib's Gagliardo–Nirenberg–Sobolev
inequality for `p = 1` and depends only on `E` and `μ`. -/
theorem MemBV.eLpNorm_sobolevConjugate_le_variation (hn : 2 ≤ finrank ℝ E) {u : E → F}
    (hu : MemBV μ ⊤ u) :
    eLpNorm u (sobolevConjugate (finrank ℝ E) 1) μ ≤
      eLpNormLESNormFDerivOfEqInnerConst μ 1 * variation μ ⊤ u := by
  have hn1 : (1 : ℝ≥0) < finrank ℝ E := by exact_mod_cast hn
  have h := hu.eLpNorm_le_of_forall_memWkp (q := sobolevConjugate (finrank ℝ E) 1) (A := 0)
    (C := eLpNormLESNormFDerivOfEqInnerConst μ 1) ENNReal.zero_ne_top ENNReal.coe_ne_top
    fun g hg ↦ by
      have h1 := MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq_inner (p := 1) hg le_rfl
        (by omega) (inv_sobolevConjugate one_pos hn1)
      have h2 := hg.eLpNorm_weakIteratedFDeriv_one_le_variation
      simp only [Opens.coe_top, Measure.restrict_univ, zero_mul, zero_add] at h2 ⊢
      refine h1.trans ?_
      simpa using mul_le_mul_right h2 _
  simpa using h

/-- `BV(E; F) ⊆ L^{n/(n-1)}(E; F)` for `n = dim E ≥ 2`. -/
theorem MemBV.memLp_sobolevConjugate (hn : 2 ≤ finrank ℝ E) {u : E → F} (hu : MemBV μ ⊤ u) :
    MemLp u (sobolevConjugate (finrank ℝ E) 1) μ := by
  have h0 := (sobolevConjugate_pos (n := finrank ℝ E) one_pos (by exact_mod_cast hn)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2 h0)).2
    ((hu.eLpNorm_sobolevConjugate_le_variation hn).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2))

/-! ### Domains with the cone condition -/

/-- **The embedding `BV(Ω; F) ⊆ L^{n/(n-1)}(Ω; F)`** on an open set with the cone condition,
`n = dim E ≥ 2`: `‖u‖_{L^{n/(n-1)}(Ω)} ≤ C (‖u‖_{L¹(Ω)} + |Du|(Ω))`. -/
theorem HasConeCondition.exists_eLpNorm_sobolevConjugate_le_variation (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hΩ : HasConeCondition (Ω : Set E)) (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : E → F, MemBV μ Ω u →
      eLpNorm u (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) ≤
        C * (eLpNorm u 1 (μ.restrict Ω) + variation μ Ω u) := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_one_le μ hn
  have hreal : ∀ v : E → ℝ, MemBV μ Ω v →
      eLpNorm v (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) ≤
        C * (eLpNorm v 1 (μ.restrict Ω) + variation μ Ω v) := fun v hv ↦ by
    rw [mul_add]
    refine hv.eLpNorm_le_of_forall_memWkp hC.ne hC.ne fun g hg ↦ ?_
    rw [← mul_add]
    refine (hmain g hg).trans ?_
    gcongr
    rw [eLpNorm_weakFDeriv]
    exact hg.eLpNorm_weakIteratedFDeriv_one_le_variation
  have hq1 : (1 : ℝ≥0∞) ≤ sobolevConjugate (finrank ℝ E) 1 := by
    exact_mod_cast (lt_sobolevConjugate (n := finrank ℝ E) one_pos (by exact_mod_cast hn)).le
  set b := stdOrthonormalBasis ℝ F
  refine ⟨finrank ℝ F * C, ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC, fun u hu ↦ ?_⟩
  have hbi : ∀ i, ‖innerSL ℝ (b i)‖ₑ = 1 := fun i ↦ by
    rw [← ofReal_norm, innerSL_apply_norm, b.norm_eq_one, ENNReal.ofReal_one]
  have hj : ∀ i, eLpNorm (fun x ↦ ⟪b i, u x⟫ • b i) (sobolevConjugate (finrank ℝ E) 1)
      (μ.restrict Ω) ≤ C * (eLpNorm u 1 (μ.restrict Ω) + variation μ Ω u) := fun i ↦ by
    have hv : MemBV μ Ω fun x ↦ ⟪b i, u x⟫ := hu.clm_comp (innerSL ℝ (b i))
    have hm := hv.memLp.aestronglyMeasurable
    calc eLpNorm (fun x ↦ ⟪b i, u x⟫ • b i) _ (μ.restrict Ω)
        = eLpNorm (fun x ↦ ⟪b i, u x⟫) _ (μ.restrict Ω) :=
          eLpNorm_congr_norm_ae (hm.smul_const _) hm
            (.of_forall fun x ↦ by simp [norm_smul])
      _ ≤ C * (eLpNorm (fun x ↦ ⟪b i, u x⟫) 1 (μ.restrict Ω) +
            variation μ Ω fun x ↦ ⟪b i, u x⟫) := hreal _ hv
      _ ≤ _ := by
          gcongr
          · refine eLpNorm_mono hm fun x ↦ ?_
            simpa using norm_inner_le_norm (𝕜 := ℝ) (b i) (u x)
          · simpa [hbi] using variation_clm_comp_le (μ := μ) (Ω := Ω) (innerSL ℝ (b i)) u
  have e : u = ∑ i, fun x ↦ ⟪b i, u x⟫ • b i := funext fun x ↦ by
    rw [Finset.sum_apply]
    exact (b.sum_repr' (u x)).symm
  calc eLpNorm u _ (μ.restrict Ω)
      = eLpNorm (∑ i, fun x ↦ ⟪b i, u x⟫ • b i) _ (μ.restrict Ω) := by rw [← e]
    _ ≤ ∑ i, eLpNorm (fun x ↦ ⟪b i, u x⟫ • b i) _ (μ.restrict Ω) := eLpNorm_sum_le hq1
    _ ≤ ∑ _i : Fin (finrank ℝ F), C * (eLpNorm u 1 (μ.restrict Ω) + variation μ Ω u) :=
        Finset.sum_le_sum fun i _ ↦ hj i
    _ = _ := by simp [mul_assoc]

/-- `BV(Ω; F) ⊆ L^{n/(n-1)}(Ω; F)` on an open set with the cone condition, `n = dim E ≥ 2`. -/
theorem MemBV.memLp_sobolevConjugate_of_hasConeCondition (hΩ : HasConeCondition (Ω : Set E))
    (hn : 2 ≤ finrank ℝ E) {u : E → F} (hu : MemBV μ Ω u) :
    MemLp u (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) := by
  obtain ⟨C, hC, hmain⟩ := hΩ.exists_eLpNorm_sobolevConjugate_le_variation (μ := μ) F hn
  have h0 := (sobolevConjugate_pos (n := finrank ℝ E) one_pos (by exact_mod_cast hn)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2 h0)).2 ((hmain u hu).trans_lt
    (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2 ⟨hu.memLp.eLpNorm_lt_top, hu.2⟩)))

/-- `BV(Ω; F) ⊆ L^{n/(n-1)}(Ω; F)` on a bounded Lipschitz domain, `n = dim E ≥ 2`. -/
theorem MemBV.memLp_sobolevConjugate_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hn : 2 ≤ finrank ℝ E) {u : E → F} (hu : MemBV μ Ω u) :
    MemLp u (sobolevConjugate (finrank ℝ E) 1) (μ.restrict Ω) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact hu.memLp_sobolevConjugate_of_hasConeCondition (hL.hasConeCondition hΩb) hn

/-! ### Compactness in `L^q` -/

/-- **The embedding `BV(Ω; F) ⊆ L^q(Ω; F)` is compact for `1 ≤ q < n/(n-1)`** on a bounded Lipschitz
domain, `n = dim E ≥ 2`: a sequence with `‖wₙ‖_{L¹(Ω)} ≤ M` and `|Dwₙ|(Ω) ≤ M` has a subsequence
converging in `L^q(Ω; F)` to some `u ∈ BV(Ω; F)` with `|Du|(Ω) ≤ M`. -/
theorem MemBV.exists_subseq_tendsto_eLpNorm_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    (hn : 2 ≤ finrank ℝ E) {q : ℝ≥0} (hq1 : 1 ≤ q) (hq : q < sobolevConjugate (finrank ℝ E) 1)
    {w : ℕ → E → F} (hw : ∀ n, MemBV μ Ω (w n)) {M : ℝ}
    (hw1 : ∀ n, eLpNorm (w n) 1 (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hwV : ∀ n, variation μ Ω (w n) ≤ ENNReal.ofReal M) :
    ∃ (u : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemBV μ Ω u ∧
      variation μ Ω u ≤ ENNReal.ofReal M ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) q (μ.restrict Ω)) atTop (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, φ, hφ, hu, huM, hlim⟩ :=
    MemBV.exists_subseq_tendsto_of_hasLipschitzBoundary hL hΩb hw hw1 hwV
  refine ⟨u, φ, hφ, hu, huM, ?_⟩
  obtain ⟨C, hC, hmain⟩ :=
    (hL.hasConeCondition hΩb).exists_eLpNorm_sobolevConjugate_le_variation (μ := μ) F hn
  set Q := sobolevConjugate (finrank ℝ E) 1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast one_pos.trans_le hq1
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hq1.trans_lt hq
  have hQ0 : (0 : ℝ) < Q := one_pos.trans hQ1
  have hQi : (Q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ1
  have hqQ : (Q : ℝ)⁻¹ < (q : ℝ)⁻¹ := (inv_lt_inv₀ hQ0 hq0).2 (by exact_mod_cast hq)
  have hqi : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq1)
  -- the interpolation parameter
  set a : ℝ := ((q : ℝ)⁻¹ - (Q : ℝ)⁻¹) / (1 - (Q : ℝ)⁻¹)
  have ha0 : 0 < a := div_pos (sub_pos.2 hqQ) (sub_pos.2 hQi)
  have ha1 : a ≤ 1 := (div_le_one (sub_pos.2 hQi)).2 (by linarith)
  have hQne : Q ≠ 0 := by exact_mod_cast hQ0.ne'
  have hqne : q ≠ 0 := by exact_mod_cast hq0.ne'
  have hr : ((q : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal a * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 - a) * (Q : ℝ≥0∞)⁻¹ := by
    have e : ∀ r : ℝ≥0, r ≠ 0 → (r : ℝ≥0∞)⁻¹ = ENNReal.ofReal (r : ℝ)⁻¹ := fun r hr ↦ by
      rw [← ENNReal.coe_inv hr, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
    rw [e q hqne, e Q hQne, inv_one, mul_one, ← ENNReal.ofReal_mul (sub_nonneg.2 ha1),
      ← ENNReal.ofReal_add ha0.le (mul_nonneg (sub_nonneg.2 ha1) (inv_pos.2 hQ0).le)]
    congr 1
    have : a * (1 - (Q : ℝ)⁻¹) = (q : ℝ)⁻¹ - (Q : ℝ)⁻¹ :=
      div_mul_cancel₀ _ (sub_pos.2 hQi).ne'
    linarith
  -- a bound in the critical norm
  set B : ℝ≥0∞ :=
    C * ((ENNReal.ofReal M + ENNReal.ofReal M) + (ENNReal.ofReal M + ENNReal.ofReal M))
  have hu1 : eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal M := by
    have h1 : Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict Ω) + ENNReal.ofReal M) atTop
        (𝓝 (0 + ENNReal.ofReal M)) := hlim.add tendsto_const_nhds
    rw [zero_add] at h1
    refine ge_of_tendsto' h1 fun n ↦ ?_
    calc eLpNorm u 1 (μ.restrict Ω) = eLpNorm (w (φ n) - (w (φ n) - u)) 1 (μ.restrict Ω) := by
          rw [sub_sub_cancel]
      _ ≤ eLpNorm (w (φ n)) 1 (μ.restrict Ω) + eLpNorm (w (φ n) - u) 1 (μ.restrict Ω) :=
          eLpNorm_sub_le le_rfl
      _ ≤ _ := by rw [add_comm]; gcongr; exact hw1 _
  have hB : ∀ n, eLpNorm (w (φ n) - u) Q (μ.restrict Ω) ≤ B := fun n ↦ by
    refine (hmain _ ((hw (φ n)).sub hu)).trans ?_
    refine mul_le_mul_right (add_le_add ?_ ?_) C
    · exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hw1 _) hu1)
    · exact (variation_sub_le (hw (φ n)).locallyIntegrableOn hu.locallyIntegrableOn).trans
        (add_le_add (hwV _) huM)
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top hC.ne (by simp)
  have hz : Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict Ω) ^ a * B ^ (1 - a)) atTop
      (𝓝 0) := by
    have h1 := (ENNReal.continuous_rpow_const (y := a)).tendsto 0 |>.comp hlim
    rw [ENNReal.zero_rpow_of_pos ha0] at h1
    simpa using ENNReal.Tendsto.mul_const h1
      (.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ha1) hBt))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ ↦ zero_le)
    fun n ↦ ?_
  refine (Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    ((hw (φ n)).sub hu).memLp.aestronglyMeasurable one_ne_zero (ENNReal.coe_ne_zero.2 hQne)
    ha0.le ha1 hr).trans ?_
  gcongr
  exact hB n

end PDEResLib
