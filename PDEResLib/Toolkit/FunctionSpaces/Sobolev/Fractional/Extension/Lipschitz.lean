import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Reflection
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.ChangeOfVariables
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Restrict
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Embeddings.SobolevInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density

/-!
# Extension of `W^{s,p}` from bounded Lipschitz domains, `0 < s < 1`

Let `E` be a finite-dimensional real normed space (an inner-product space for the bundled
statements), `μ` an additive Haar measure, `1 ≤ p < ∞` and `0 < s < 1`. For a bounded set `Ω`
with Lipschitz boundary (`HasLipschitzBoundary`, `Sobolev/Domains/Defs.lean`) every
`u ∈ W^{s,p}(Ω)` extends to `ū ∈ W^{s,p}(E)` with `‖ū‖_{W^{s,p}(E)} ≤ C ‖u‖_{W^{s,p}(Ω)}`, by a
linear operator (Di Nezza–Palatucci–Valdinoci, *Hitchhiker's guide to the fractional Sobolev
spaces*, Thm 5.4).

**This result is not sharp.** For `0 < s < 1` the extension property holds exactly on the domains
satisfying the *measure density condition* `μ (ball x r ∩ Ω) ≥ c μ (ball x r)` for `x ∈ Ω`,
`0 < r ≤ 1` (Zhou, *Fractional Sobolev extension and imbedding*, Trans. AMS 367 (2015)); its
proof needs a Whitney decomposition and is deferred (design note
`Sobolev/Design-Note/FRACTIONAL-DESIGN.md` §9). Lipschitz domains have measure density.

## Main results

* `PDEResLib.memWsp_iff_of_mem_Ioo`: for `0 < s < 1`, `f ∈ W^{s,p}(Ω)` iff `f ∈ Lᵖ(Ω)` and
  `[f]_{W^{s,p}(Ω)} < ∞`; `WspSpace.enorm_le_of_mem_Ioo`, `WspSpace.eLpNorm_restrict_le_enorm`,
  `WspSpace.fracDiffENorm_le_enorm_of_mem_Ioo`: the norm is equivalent to
  `‖u‖_{Lᵖ(Ω)} + [u]_{W^{s,p}(Ω)}`.
* `PDEResLib.exists_fracDiffENorm_univ_smul_comp_le`: **localized pullbacks**: for a cutoff `φ`
  supported in an open `N` and a map `σ` Lipschitz on `N` pushing `μ|N` forward to at most
  `C μ|U`, `[φ (f ∘ σ)]_{W^{s,p}(E)} ≤ B (‖f‖_{Lᵖ(U)} + [f]_{W^{s,p}(U)})`.
* `LipschitzAtlas.exists_fracDiffENorm_extension_le`: the extension operator by reflection of a
  Lipschitz atlas (`GraphAtlas.extension`, `Sobolev/Domains/Reflection.lean`) is bounded in
  the Gagliardo seminorm.
* `HasLipschitzBoundary.exists_extension_fracDiffENorm_le`: **the extension theorem**, function
  form: for bounded measurable `Ω` with Lipschitz boundary there is a linear operator
  `T : (E → G) →ₗ[ℝ] (E → G)` with `T f = f` on `Ω`, supports in a fixed compact set, respecting
  equality a.e. on `Ω`, and bounded `Lᵖ(Ω) → Lᵖ(E)` and `W^{s,p}(Ω) → W^{s,p}(E)` for **all**
  `1 ≤ p < ∞`, `0 < s < 1` at once.
* `WspSpace.exists_extension_of_hasLipschitzBoundary`: **the extension theorem**, bundled form:
  a continuous linear `T : W^{s,p}(Ω; F) →L[ℝ] W^{s,p}(E; F)` with `(T u)|_Ω = u`, vanishing
  outside a fixed compact set.
* Corollaries: `HasLipschitzBoundary.exists_eLpNorm_le_of_le_fracSobolevConjugate`
  (`W^{s,p}(Ω) ⊂ L^q(Ω)` for `p ≤ q ≤ p*_s`, `sp < n`, endpoint included), and
  `WspSpace.dense_setOf_testFunction_of_hasLipschitzBoundary` (restrictions of test functions on
  `E` are dense in `W^{s,p}(Ω; F)`).

## Proof

Take a Lipschitz atlas of `Ω` (`HasLipschitzBoundary.nonempty_atlas`) and its smooth partition of
unity `ψ none + Σᵢ ψ (some i) = 1` on `closure Ω`. The extension is
`Σ_o ψ o · (f ∘ σ o)` with `σ none = id` (the interior piece, extended by zero) and
`σ (some i)` the fold of the chart `i` (the identity on `Ω`, the reflection across the graph
off `Ω`). Each piece is a localized pullback: `σ o` is Lipschitz on the fold domain and
two-sheeted (`GraphChart.lipschitzOnWith_fold`, `GraphChart.map_fold_le`), so
`[f ∘ σ]_{W^{s,p}(N)} ≲ [f]_{W^{s,p}(Ω)}` (`fracDiffENorm_comp_le_of_map_le`), and the cutoff
localizes it to the whole space (`fracDiffENorm_univ_smul_le_of_thickening_subset`).
-/

open MeasureTheory Set Metric Function Bornology TopologicalSpace Filter Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

/-! ### Order `0 < s < 1` -/

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {f : E → F}

/-- For `0 < s < 1`, **`f ∈ W^{s,p}(Ω)` iff `f ∈ Lᵖ(Ω)` and `[f]_{W^{s,p}(Ω)} < ∞`**. -/
theorem memWsp_iff_of_mem_Ioo (hs : s ∈ Ioo (0 : ℝ) 1) :
    MemWsp μ Ω p s f ↔ MemLp f p (μ.restrict Ω) ∧ fracDiffENorm μ Ω p s f < ⊤ := by
  have h₀ : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 hs.2
  have h₁ : Int.fract s = s := Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩
  have e : fracDiffENorm μ Ω p s (weakIteratedFDeriv μ Ω 0 f) = fracDiffENorm μ Ω p s f := by
    rw [weakIteratedFDeriv_zero]
    exact fracDiffENorm_linearIsometryEquiv_comp
      (continuousMultilinearCurryFin0 ℝ E F).symm f
  rw [MemWsp, h₀, h₁, memWkp_zero_iff, e]
  exact and_congr_right fun _ => ⟨fun h => h hs.1.ne', fun h _ => h⟩

end Order

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- At order `0`, the Sobolev norm is at most the `Lᵖ` norm. -/
private theorem norm_le_norm_toLp_of_eq_zero {k : ℕ} (hk : k = 0) (w : WkpSpace μ Ω p k F) :
    ‖w‖ ≤ ‖w.toLp‖ := by
  subst hk
  refine (WkpSpace.norm_le_sum_eLpNorm w).trans_eq ?_
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, Real.sqrt_one, one_mul, Lp.norm_def]
  congr 1
  rw [weakIteratedFDeriv_zero]
  exact eLpNorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E F).symm _

/-- For `0 < s < 1`: `‖u‖_{W^{s,p}(Ω)} ≤ ‖u‖_{Lᵖ(Ω)} + [u]_{W^{s,p}(Ω)}`. -/
theorem WspSpace.enorm_le_of_mem_Ioo (hs : s ∈ Ioo (0 : ℝ) 1) (u : WspSpace μ Ω p s F) :
    ‖u‖ₑ ≤ eLpNorm u p (μ.restrict Ω) + fracDiffENorm μ Ω p s u := by
  have hfr : Int.fract s ≠ 0 := by rw [Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩]; exact hs.1.ne'
  have h := (u.norm_le_add).trans (add_le_add
    (norm_le_norm_toLp_of_eq_zero (Nat.floor_eq_zero.2 hs.2) u.toWkpSpace) le_rfl)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
    enorm_fracDiffQuotLp hfr, homogeneousWspENorm_of_mem_Ioo hs, Lp.enorm_def]
  rfl

/-- `‖u‖_{Lᵖ(Ω)} ≤ ‖u‖_{W^{s,p}(Ω)}`. -/
theorem WspSpace.eLpNorm_restrict_le_enorm (u : WspSpace μ Ω p s F) :
    eLpNorm u p (μ.restrict Ω) ≤ ‖u‖ₑ := by
  rw [WspSpace.coeFn_def, ← Lp.enorm_def]
  exact enorm_le_iff_norm_le.2 (WspSpace.norm_toLp_le u)

/-- For `0 < s < 1`: `[u]_{W^{s,p}(Ω)} ≤ ‖u‖_{W^{s,p}(Ω)}`. -/
theorem WspSpace.fracDiffENorm_le_enorm_of_mem_Ioo (hs : s ∈ Ioo (0 : ℝ) 1)
    (u : WspSpace μ Ω p s F) : fracDiffENorm μ Ω p s u ≤ ‖u‖ₑ := by
  have hfr : Int.fract s ≠ 0 := by rw [Int.fract_eq_self.2 ⟨hs.1.le, hs.2⟩]; exact hs.1.ne'
  rw [← homogeneousWspENorm_of_mem_Ioo hs]
  exact WspSpace.homogeneousWspENorm_le_enorm hfr u

end Norm

/-! ### Localized pullbacks -/

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ}

/-- **Localized pullbacks.** Let `N` be open, `σ` measurable and `Λ`-Lipschitz on `N`, pushing
`μ|N` forward to at most `C μ|U` (`C < ∞`), and let `φ` be a `C¹` cutoff with compact support in
`N` and `‖φ‖ ≤ 1`. Then for `1 ≤ p < ∞` and `0 < s < 1` there is `B` with
`[φ (f ∘ σ)]_{W^{s,p}(E)} ≤ B (‖f‖_{Lᵖ(U)} + [f]_{W^{s,p}(U)})` for every `f` a.e. strongly
measurable on `U`. -/
theorem exists_fracDiffENorm_univ_smul_comp_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s)
    (hs₁ : s < 1) {U N : Set E} (hN : IsOpen N) {σ : E → E} (hσ : Measurable σ) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hdom : (μ.restrict N).map σ ≤ C • μ.restrict U) {Λ : ℝ≥0}
    (hlip : LipschitzOnWith Λ σ N) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφN : tsupport φ ⊆ N) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
    ∃ B : ℝ≥0, ∀ f : E → G, AEStronglyMeasurable f (μ.restrict U) →
      fracDiffENorm μ univ p s (fun x => φ x • f (σ x)) ≤
        B * (eLpNorm f p (μ.restrict U) + fracDiffENorm μ U p s f) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨δ, hδ, hδN⟩ := hφc.isCompact.exists_thickening_subset_open hN hφN
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  set c := eLpNorm (fracLipKernel (E := E) p s 1 1) p μ
  have hc : c ≠ ⊤ := (eLpNorm_fracLipKernel_lt_top μ hp0 hp' hs₀ hs₁ zero_le_one zero_le_one).ne
  set e := s + (Module.finrank ℝ E : ℝ) * p⁻¹.toReal
  have he : 0 ≤ e := add_nonneg hs₀.le (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  set K : ℝ≥0∞ := ENNReal.ofReal (L ^ s * (2 * ((1 : ℝ≥0) : ℝ)) ^ (1 - s)) +
    2 * ((1 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-s))
  set a₁ : ℝ≥0∞ := (C * C) ^ (1 / p).toReal * (Λ : ℝ≥0∞) ^ e
  set a₂ : ℝ≥0∞ := K * c * C ^ (1 / p).toReal
  have ha₁ : a₁ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.mul_ne_top hC hC))
    (ENNReal.rpow_ne_top_of_nonneg he ENNReal.coe_ne_top)
  have ha₂ : a₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩) hc)
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC)
  refine ⟨(a₁ + a₂).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ha₁, ha₂⟩)]
  have hfσ : AEStronglyMeasurable (f ∘ σ) (μ.restrict N) :=
    hf.comp_of_map_le hσ.aemeasurable hdom
  have h₁ := fracDiffENorm_univ_smul_le_of_thickening_subset (μ := μ) (M := 1) hp hp' hs₀.le
    hN.measurableSet hδ hδN (subset_tsupport φ) hL.lipschitzOnWith
    (fun x _ => by simpa using hφ1 x) hfσ
  have h₂ := fracDiffENorm_comp_le_of_map_le (p := p) hN.measurableSet hσ hdom hlip hs₀.le hf
  have h₃ := eLpNorm_comp_le_of_map_le hf hσ.aemeasurable hdom p
  set X := fracDiffENorm μ U p s f
  set Y := eLpNorm f p (μ.restrict U)
  calc fracDiffENorm μ univ p s (fun x => φ x • f (σ x))
      ≤ ((1 : ℝ≥0) : ℝ≥0∞) * fracDiffENorm μ N p s (f ∘ σ) +
          K * c * eLpNorm (f ∘ σ) p (μ.restrict N) := h₁
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * (a₁ * X) + K * c * (C ^ (1 / p).toReal * Y) := by gcongr
    _ = a₁ * X + a₂ * Y := by simp only [ENNReal.coe_one, one_mul, a₂]; ring
    _ ≤ (a₁ + a₂) * X + (a₁ + a₂) * Y := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = (a₁ + a₂) * (Y + X) := by ring

end Pullback

/-! ### The extension operator of a Lipschitz atlas -/

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {s : ℝ} {Ω : Set E}

/-- **The extension operator of a Lipschitz atlas is bounded in the Gagliardo seminorm**: for a
measurable `Ω`, `1 ≤ p < ∞` and `0 < s < 1` there is `C` with
`[A.extension G f]_{W^{s,p}(E)} ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{W^{s,p}(Ω)})`. -/
theorem LipschitzAtlas.exists_fracDiffENorm_extension_le (A : LipschitzAtlas Ω)
    (hΩ : MeasurableSet Ω) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ≥0, ∀ f : E → G, AEStronglyMeasurable f (μ.restrict Ω) →
      fracDiffENorm μ univ p s (A.extension G f) ≤
        C * (eLpNorm f p (μ.restrict Ω) + fracDiffENorm μ Ω p s f) := by
  have hB : ∀ o, ∃ B : ℝ≥0, ∀ f : E → G, AEStronglyMeasurable f (μ.restrict Ω) →
      fracDiffENorm μ univ p s (fun x => A.partition o x • f (A.foldMap o x)) ≤
        B * (eLpNorm f p (μ.restrict Ω) + fracDiffENorm μ Ω p s f) := fun o => by
    obtain ⟨Λ, hΛ⟩ := A.lipschitzOnWith_foldMap o
    exact exists_fracDiffENorm_univ_smul_comp_le hp hp' hs₀ hs₁ (A.isOpen_foldDomain o)
      (A.measurable_foldMap hΩ o) (by simp) (A.map_foldMap_le μ hΩ o) hΛ
      (by simpa using contDiff_infty.1 (A.contDiff_partition o) 1)
      (A.hasCompactSupport_partition o) (A.tsupport_partition_subset_foldDomain o)
      (A.norm_partition_le_one o)
  choose B hB using hB
  refine ⟨∑ o, B o, fun f hf => ?_⟩
  have e : A.extension G f =
      fun x => ∑ o ∈ Finset.univ, (fun o x => A.partition o x • f (A.foldMap o x)) o x := rfl
  rw [e]
  refine (fracDiffENorm_sum_le Finset.univ hp fun o _ =>
    (A.aestronglyMeasurable_piece μ hΩ o hf).restrict).trans ?_
  refine (Finset.sum_le_sum fun o _ => hB o f hf).trans_eq ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]

end Atlas

/-! ### The extension theorem -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Set E}

/-- **Extension from bounded Lipschitz domains**, function form (Di Nezza–Palatucci–Valdinoci,
Thm 5.4). For a bounded measurable set `Ω` with Lipschitz boundary there is a linear operator
`T : (E → G) →ₗ[ℝ] (E → G)` and a compact set `K` such that `T f = f` on `Ω` (everywhere),
`T f = 0` outside `K`, `T` respects equality a.e. on `Ω` and a.e. strong measurability, and for
**every** `1 ≤ p < ∞` and `0 < s < 1` there is `C` with
`‖T f‖_{Lᵖ(E)} ≤ C ‖f‖_{Lᵖ(Ω)}` and `[T f]_{W^{s,p}(E)} ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{W^{s,p}(Ω)})`.

**Not sharp**: the sharp hypothesis is the measure density condition (Zhou 2015), deferred.
The operator is `GraphAtlas.extension` (reflection across the boundary in the charts of a
Lipschitz atlas, glued by a smooth partition of unity). -/
theorem HasLipschitzBoundary.exists_extension_fracDiffENorm_le (hL : HasLipschitzBoundary Ω)
    (hb : IsBounded Ω) (hΩ : MeasurableSet Ω) :
    ∃ (T : (E → G) →ₗ[ℝ] (E → G)) (K : Set E), IsCompact K ∧
      (∀ f, ∀ x ∈ Ω, T f x = f x) ∧ (∀ f, support (T f) ⊆ K) ∧
      (∀ f g, f =ᵐ[μ.restrict Ω] g → T f =ᵐ[μ] T g) ∧
      (∀ f, AEStronglyMeasurable f (μ.restrict Ω) → AEStronglyMeasurable (T f) μ) ∧
      ∀ (p : ℝ≥0∞) (s : ℝ), 1 ≤ p → p ≠ ⊤ → 0 < s → s < 1 →
        ∃ C : ℝ≥0, ∀ f, AEStronglyMeasurable f (μ.restrict Ω) →
          eLpNorm (T f) p μ ≤ C * eLpNorm f p (μ.restrict Ω) ∧
          fracDiffENorm μ univ p s (T f) ≤
            C * (eLpNorm f p (μ.restrict Ω) + fracDiffENorm μ Ω p s f) := by
  obtain ⟨A⟩ := hL.nonempty_atlas hb
  refine ⟨A.extension G, _, A.isCompact_iUnion_tsupport_partition,
    fun f x hx => A.extension_apply_of_mem f hx, A.support_extension_subset,
    fun f g h => A.extension_ae_eq μ hΩ h, fun f hf => A.aestronglyMeasurable_extension μ hΩ hf,
    fun p s hp hp' hs₀ hs₁ => ?_⟩
  obtain ⟨C, hC⟩ := A.exists_fracDiffENorm_extension_le (μ := μ) (G := G) hΩ hp hp' hs₀ hs₁
  set C₀ : ℝ≥0 := Fintype.card (Option A.ι) * (2 : ℝ≥0) ^ (1 / p).toReal
  refine ⟨max C₀ C, fun f hf => ⟨?_, (hC f hf).trans ?_⟩⟩
  · refine (A.eLpNorm_extension_le μ hΩ hp hf).trans ?_
    have : (Fintype.card (Option A.ι) : ℝ≥0∞) * 2 ^ (1 / p).toReal = C₀ := by
      simp only [C₀, ENNReal.coe_mul, ENNReal.coe_natCast,
        ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, ENNReal.coe_ofNat]
    rw [this]
    gcongr
    exact_mod_cast le_max_left C₀ C
  · gcongr
    exact_mod_cast le_max_right C₀ C

end Extension

/-! ### The bundled extension operator -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} {Ω : Opens E}

/-- **Extension from bounded Lipschitz domains**, bundled form (Di Nezza–Palatucci–Valdinoci,
Thm 5.4): for a bounded open `Ω` with Lipschitz boundary, `1 ≤ p < ∞` and `0 < s < 1`, there is a
continuous linear extension operator `T : W^{s,p}(Ω; F) →L[ℝ] W^{s,p}(E; F)`,
`(T u)|_Ω = u`, and all `T u` vanish a.e. outside a fixed compact set `K`.

**Not sharp**: extension operators exist exactly on the domains with the measure density
condition `μ (ball x r ∩ Ω) ≥ c μ (ball x r)` (Zhou, Trans. AMS 367 (2015)); that sharp form is
deferred (design note `Sobolev/Design-Note/FRACTIONAL-DESIGN.md` §9). -/
theorem WspSpace.exists_extension_of_hasLipschitzBoundary (hL : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ (T : WspSpace μ Ω p s F →L[ℝ] WspSpace μ ⊤ p s F) (K : Set E), IsCompact K ∧
      ∀ u, WspSpace.restrict p s F le_top (T u) = u ∧ ∀ᵐ x ∂μ, x ∉ K → T u x = 0 := by
  have hp1 : 1 ≤ p := Fact.out
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs₀, hs₁⟩
  have hΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  obtain ⟨T, K, hK, hTΩ, hTK, hTae, hTm, hTb⟩ :=
    hL.exists_extension_fracDiffENorm_le μ F hb hΩ
  obtain ⟨C, hC⟩ := hTb p s hp1 hp hs₀ hs₁
  have htop : ∀ f : E → F, fracDiffENorm μ ((⊤ : Opens E) : Set E) p s f =
      fracDiffENorm μ univ p s f := fun f => by rw [Opens.coe_top]
  have hfu : ∀ u : WspSpace μ Ω p s F, AEStronglyMeasurable (u : E → F) (μ.restrict Ω) ∧
      eLpNorm (u : E → F) p (μ.restrict Ω) < ⊤ ∧ fracDiffENorm μ Ω p s u < ⊤ := fun u => by
    obtain ⟨h₁, h₂⟩ := (memWsp_iff_of_mem_Ioo hs).1 u.memWsp
    exact ⟨h₁.aestronglyMeasurable, h₁.eLpNorm_lt_top, h₂⟩
  have hmem : ∀ u : WspSpace μ Ω p s F, MemWsp μ ⊤ p s (T u) := fun u => by
    obtain ⟨h₁, h₂, h₃⟩ := hfu u
    refine (memWsp_iff_of_mem_Ioo hs).2 ⟨?_, ?_⟩
    · rw [restrict_top_eq]
      exact ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').2 ((hC _ h₁).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h₂)))
    · rw [htop]
      exact (hC _ h₁).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.2 ⟨h₂, h₃⟩))
  have hcoe : ∀ u : WspSpace μ Ω p s F,
      (WspSpace.ofMemWsp (hmem u) : E → F) =ᵐ[μ] T u := fun u => by
    simpa only [restrict_top_eq] using WspSpace.coeFn_ofMemWsp (hmem u)
  have hT₀ : ∀ u v : WspSpace μ Ω p s F, (T (u + v : WspSpace μ Ω p s F) : E → F) =ᵐ[μ]
      T u + T v := fun u v => by
    rw [← map_add]
    exact hTae _ _ (Lp.coeFn_add u.toLp v.toLp)
  have hT₁ : ∀ (a : ℝ) (u : WspSpace μ Ω p s F),
      (T (a • u : WspSpace μ Ω p s F) : E → F) =ᵐ[μ] a • T u := fun a u => by
    rw [← map_smul]
    exact hTae _ _ (Lp.coeFn_smul a u.toLp)
  have htopae : ∀ f g : E → F, f =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] g ↔ f =ᵐ[μ] g :=
    fun f g => by rw [restrict_top_eq]
  let T₀ : WspSpace μ Ω p s F →ₗ[ℝ] WspSpace μ ⊤ p s F :=
    { toFun := fun u => WspSpace.ofMemWsp (hmem u)
      map_add' := fun u v => by
        refine WspSpace.ext (Lp.ext ?_)
        show _ =ᵐ[_] ⇑((WspSpace.ofMemWsp (hmem u)).toLp + (WspSpace.ofMemWsp (hmem v)).toLp)
        have h₅ := (htopae _ _).1 (Lp.coeFn_add (WspSpace.ofMemWsp (hmem u)).toLp
          (WspSpace.ofMemWsp (hmem v)).toLp)
        refine (htopae _ _).2 ?_
        filter_upwards [hcoe (u + v), hcoe u, hcoe v, hT₀ u v, h₅] with x h₁ h₂ h₃ h₄ h₅
        rw [h₅, Pi.add_apply, h₁, h₄, Pi.add_apply, ← h₂, ← h₃]
      map_smul' := fun a u => by
        refine WspSpace.ext (Lp.ext ?_)
        show _ =ᵐ[_] ⇑(a • (WspSpace.ofMemWsp (hmem u)).toLp)
        have h₄ := (htopae _ _).1 (Lp.coeFn_smul a (WspSpace.ofMemWsp (hmem u)).toLp)
        refine (htopae _ _).2 ?_
        filter_upwards [hcoe (a • u), hcoe u, hT₁ a u, h₄] with x h₁ h₂ h₃ h₄
        rw [h₄, Pi.smul_apply, h₁, h₃, Pi.smul_apply, ← h₂] }
  have hT₀u : ∀ u, (T₀ u : E → F) =ᵐ[μ] T u := hcoe
  have hbound : ∀ u, ‖T₀ u‖ ≤ (3 * C : ℝ≥0) * ‖u‖ := fun u => by
    obtain ⟨h₁, -, -⟩ := hfu u
    have hL₁ := WspSpace.eLpNorm_restrict_le_enorm u
    have hS₁ := WspSpace.fracDiffENorm_le_enorm_of_mem_Ioo hs u
    have h : ‖T₀ u‖ₑ ≤ (3 * C : ℝ≥0) * ‖u‖ₑ := by
      refine (WspSpace.enorm_le_of_mem_Ioo hs (T₀ u)).trans ?_
      have hu' : (T₀ u : E → F) =ᵐ[μ.restrict univ] T u := by
        rw [Measure.restrict_univ]; exact hT₀u u
      have e1 : eLpNorm (T₀ u : E → F) p (μ.restrict ((⊤ : Opens E) : Set E)) =
          eLpNorm (T u) p μ := by
        rw [eLpNorm_congr_ae ((htopae _ _).2 (hT₀u u)), restrict_top_eq]
      rw [e1, htop, fracDiffENorm_congr_ae hu']
      calc eLpNorm (T u) p μ + fracDiffENorm μ univ p s (T u)
          ≤ C * eLpNorm (u : E → F) p (μ.restrict Ω) +
              C * (eLpNorm (u : E → F) p (μ.restrict Ω) + fracDiffENorm μ Ω p s u) :=
            add_le_add (hC _ h₁).1 (hC _ h₁).2
        _ ≤ C * ‖u‖ₑ + C * (‖u‖ₑ + ‖u‖ₑ) := by gcongr
        _ = (3 * C : ℝ≥0) * ‖u‖ₑ := by push_cast; ring
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul NNReal.zero_le_coe] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  refine ⟨T₀.mkContinuous (3 * C) hbound, K, hK, fun u => ⟨?_, ?_⟩⟩
  · refine WspSpace.ext (Lp.ext ?_)
    filter_upwards [WspSpace.coeFn_restrict (p := p) (s := s) (F := F) le_top
        (T₀.mkContinuous (3 * C) hbound u), ae_restrict_of_ae (s := (Ω : Set E)) (hT₀u u),
      (ae_restrict_iff' hΩ).2 (Eventually.of_forall fun x hx => hTΩ (u : E → F) x hx)]
      with x h₁ h₂ h₃
    change (WspSpace.restrict p s F le_top (T₀.mkContinuous (3 * C) hbound u) : E → F) x =
      (u : E → F) x
    rw [h₁]
    change (T₀ u : E → F) x = _
    rw [h₂, h₃]
  · filter_upwards [hT₀u u] with x hx hxK
    change (T₀ u : E → F) x = 0
    rw [hx]
    exact notMem_support.1 fun h => hxK (hTK _ h)

end Bundled

/-! ### Corollaries -/

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : ℝ} {Ω : Set E}

/-- **Sobolev embedding `W^{s,p}(Ω) ⊂ L^q(Ω)` on bounded Lipschitz domains**, `p ≤ q ≤ p*_s`
(endpoint included), `1 ≤ p`, `0 < s < 1`, `sp < n`: there is `C` with
`‖f‖_{L^q(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{W^{s,p}(Ω)})` for `f ∈ Lᵖ(Ω)` (Di Nezza–Palatucci–Valdinoci,
Thm 6.7). Via the extension theorem; not sharp in the domain (measure density suffices). -/
theorem HasLipschitzBoundary.exists_eLpNorm_le_of_le_fracSobolevConjugate
    (hL : HasLipschitzBoundary Ω) (hb : IsBounded Ω) (hΩ : MeasurableSet Ω) {p : ℝ≥0}
    (hp : 1 ≤ p) (hs₀ : 0 < s) (hs₁ : s < 1) (hsp : s * p < Module.finrank ℝ E) {q : ℝ≥0∞}
    (hpq : (p : ℝ≥0∞) ≤ q) (hq : q ≤ fracSobolevConjugate (Module.finrank ℝ E) s p) :
    ∃ C : ℝ≥0, ∀ f : E → G, MemLp f p (μ.restrict Ω) →
      eLpNorm f q (μ.restrict Ω) ≤ C * (eLpNorm f p (μ.restrict Ω) + fracDiffENorm μ Ω p s f) := by
  obtain ⟨T, K, -, hTΩ, -, -, hTm, hTb⟩ := hL.exists_extension_fracDiffENorm_le μ G hb hΩ
  obtain ⟨C, hC⟩ := hTb p s (by exact_mod_cast hp) ENNReal.coe_ne_top hs₀ hs₁
  set S := fracSobolevConst μ s p
  refine ⟨C + S * C, fun f hf => ?_⟩
  have hTf : MemLp (T f) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hp).ne')).2
      ((hC f hf.aestronglyMeasurable).1.trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top))
  have heq : eLpNorm f q (μ.restrict Ω) = eLpNorm (T f) q (μ.restrict Ω) :=
    eLpNorm_congr_ae ((ae_restrict_iff' hΩ).2 (Eventually.of_forall fun x hx =>
      (hTΩ f x hx).symm))
  set X := eLpNorm f p (μ.restrict Ω) + fracDiffENorm μ Ω p s f
  rw [heq]
  calc eLpNorm (T f) q (μ.restrict Ω) ≤ eLpNorm (T f) q μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm (T f) p μ + S * fracDiffENorm μ univ p s (T f) :=
        eLpNorm_le_eLpNorm_add_fracSobolevConst_mul_fracDiffENorm hp hs₀ hsp hpq hq hTf
    _ ≤ C * X + S * (C * X) := by
        gcongr
        · exact (hC f hf.aestronglyMeasurable).1.trans (by gcongr; exact le_self_add)
        · exact (hC f hf.aestronglyMeasurable).2
    _ = (C + S * C : ℝ≥0) * X := by push_cast; ring

end Corollaries

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} {Ω : Opens E}

/-- **Density of test functions on bounded Lipschitz domains**: for `1 ≤ p < ∞` and
`0 < s < 1`, the elements of `W^{s,p}(Ω; F)` which are restrictions of test functions on `E` are
dense. Via the extension theorem and the whole-space density `WspSpace.dense_setOf_testFunction`.
Not sharp in the domain (the segment condition or measure density suffice). -/
theorem WspSpace.dense_setOf_testFunction_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    Dense {u : WspSpace μ Ω p s F | ∃ φ : 𝓓((⊤ : Opens E), F), (u : E → F) =ᵐ[μ.restrict Ω] φ} := by
  obtain ⟨T, _, _, hT⟩ :=
    WspSpace.exists_extension_of_hasLipschitzBoundary (μ := μ) (F := F) hL hb hp hs₀ hs₁
  set ρ := WspSpace.restrict (μ := μ) p s F (le_top : Ω ≤ ⊤)
  have hsurj : Function.Surjective ρ := fun u => ⟨T u, (hT u).1⟩
  refine (hsurj.denseRange.dense_image ρ.continuous
    (WspSpace.dense_setOf_testFunction (μ := μ) (s := s) (F := F) hp)).mono ?_
  rintro _ ⟨w, ⟨φ, hφ⟩, rfl⟩
  exact ⟨φ, (WspSpace.coeFn_restrict le_top w).trans (ae_restrict_of_ae hφ)⟩

end Density

end PDEResLib
