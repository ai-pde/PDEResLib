import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.RellichLq
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.CkDomain
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic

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
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hv := hu.norm
  have h := hv.eLpNorm_le_of_forall_memWkp (q := sobolevConjugate (finrank ℝ E) 1) hC.ne hC.ne
    fun g hg ↦ by
      rw [← mul_add]
      refine (hmain g hg).trans ?_
      gcongr
      rw [eLpNorm_weakFDeriv]
      exact hg.eLpNorm_weakIteratedFDeriv_one_le_variation
  have hm := hu.memLp.aestronglyMeasurable
  rw [eLpNorm_norm _ hm, eLpNorm_norm _ hm, ← mul_add] at h
  refine h.trans ?_
  gcongr
  exact variation_norm_le hu.locallyIntegrableOn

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
  have hQne : (Q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le (hq1.trans hq.le)).ne'
  obtain ⟨a, -, ha1, ha0', hr⟩ := Inequalities.exists_inv_eq_ofReal_mul_inv_add one_ne_zero
    (by exact_mod_cast hq1 : (1 : ℝ≥0∞) ≤ q) (by exact_mod_cast hq.le : (q : ℝ≥0∞) ≤ Q)
  have ha0 := ha0' (by exact_mod_cast hq)
  -- a bound in the critical norm
  set B : ℝ≥0∞ :=
    C * ((ENNReal.ofReal M + ENNReal.ofReal M) + (ENNReal.ofReal M + ENNReal.ofReal M))
  have hu1 : eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal M :=
    eLpNorm_le_of_tendsto_eLpNorm_sub .rfl one_ne_zero
      (fun n ↦ (hw (φ n)).memLp.aestronglyMeasurable) hu.memLp.aestronglyMeasurable hlim
      tendsto_const_nhds fun n ↦ hw1 _
  have hB : ∀ n, eLpNorm (w (φ n) - u) Q (μ.restrict Ω) ≤ B := fun n ↦ by
    refine (hmain _ ((hw (φ n)).sub hu)).trans ?_
    refine mul_le_mul_right (add_le_add ?_ ?_) C
    · exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hw1 _) hu1)
    · exact (variation_sub_le (hw (φ n)).locallyIntegrableOn hu.locallyIntegrableOn).trans
        (add_le_add (hwV _) huM)
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top hC.ne (by simp)
  exact tendsto_eLpNorm_zero_of_interpolate
    (fun n ↦ ((hw (φ n)).sub hu).memLp.aestronglyMeasurable) one_ne_zero hQne ha0 ha1 hr hBt hB hlim

end PDEResLib
