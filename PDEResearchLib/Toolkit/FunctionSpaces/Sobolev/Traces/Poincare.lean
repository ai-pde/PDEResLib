import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Traces.Kernel
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Poincare

/-!
# Poincaré inequalities with traces

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`,
`n = dim E ≥ 1`, `1 ≤ p < ∞`, and `Ω ⊆ E` a bounded set with Lipschitz boundary and boundary
measure `σ = boundaryMeasure Ω`. This file proves the Poincaré inequalities involving boundary
values. Statements about `W^{1,p}(Ω; F)` and traces take `E` an inner-product space, as the
bundled Sobolev spaces do.

## Main results

* `PDEResLib.HasLipschitzBoundary.finrank_mul_setIntegral_norm_sq_eq`: the identity
  `n ∫_Ω ‖u‖² = -2 ∫_Ω ⟪u, Du (x - x₀)⟫` for `C¹` functions `u` with values in an inner-product
  space vanishing on `∂Ω` (the divergence of `‖u‖² (x - x₀)` integrates to `0`).
* `PDEResLib.HasLipschitzBoundary.setIntegral_norm_sq_le_of_eq_zero`,
  `PDEResLib.HasLipschitzBoundary.setIntegral_norm_sq_le_of_contDiffOn`: the **Dirichlet Poincaré
  inequality with the constant `4R²/n²`**: `∫_Ω ‖u‖² ≤ (4R²/n²) ∫_Ω ‖Du‖²` for `Ω ⊆ closedBall x₀ R`
  and `u` `C¹` near `closure Ω` vanishing on `∂Ω`;
  `PDEResLib.HasLipschitzBoundary.exists_setIntegral_norm_sq_le_of_contDiffOn`: existence form.
* `PDEResLib.MemWkpZero.eLpNorm_two_le_of_subset_closedBall`: the same constant on
  `W₀^{1,2}(Ω; F)` for every open `Ω ⊆ closedBall x₀ R`, `‖f‖_{L²} ≤ (2R/n) ‖Df‖_{L²}`;
  `PDEResLib.HasLipschitzBoundary.eLpNorm_two_le_of_trace_eq_zero`: for zero trace.
* `PDEResLib.HasLipschitzBoundary.exists_norm_toLp_le_derivLp_add_trace`,
  `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv_add_trace`: the
  **trace Poincaré inequality** `‖u‖_{Lᵖ(Ω)} ≤ C (‖Du‖_{Lᵖ(Ω)} + ‖trace u‖_{Lᵖ(σ)})` on
  `W^{1,p}(Ω; F)`, `F` finite-dimensional, on every bounded Lipschitz domain (connected or not);
  `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_of_contDiffOn`: its form for `C¹` functions.
* `PDEResLib.HasLipschitzBoundary.exists_norm_sq_le_derivLp_sq_add_trace_sq`,
  `PDEResLib.HasLipschitzBoundary.exists_norm_toLp_sq_le_derivLp_sq_add_trace_sq`: the `H¹` forms
  `‖u‖²_{H¹} ≤ C (‖Du‖²_{L²} + ‖trace u‖²_{L²(σ)})` (coercivity for Robin and Neumann problems).
* `PDEResLib.WkpSpace.toLp_eq_zero_of_trace_eq_zero_of_derivLp_eq_zero`: zero trace and zero
  differential force `u = 0` (any Banach space `F`, no connectedness).
* `PDEResLib.HasLipschitzBoundary.exists_eLpNorm_le_of_trace_ae_eq_zero`,
  `PDEResLib.IsTrace.exists_eLpNorm_le_of_ae_eq_zero`: **Poincaré inequality with zero trace on a
  part `Γ` of the boundary** of positive boundary measure, on bounded connected Lipschitz domains.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, decision D4 and wave T2b.
* The Dirichlet constant: `V = ‖u‖² (x - x₀)` is `C¹` and vanishes on `∂Ω`, so `∫_Ω div V = 0`
  by the Gauss–Green inequality (`HasLipschitzBoundary.setIntegral_divergence_eq_zero`), and
  `div V = n ‖u‖² + 2 ⟪u, Du (x - x₀)⟫`; then `2 ab R ≤ (n/2) a² + (2R²/n) b²`. No normal is used.
* The trace Poincaré inequality is proved by compactness (Rellich–Kondrachov on Lipschitz
  domains, so `F` is finite-dimensional): a normalized sequence with `Du → 0` and `trace u → 0`
  has a subsequence converging in `W^{1,p}(Ω)` to some `w` with `Dw = 0` and `trace w = 0`. By
  `W₀^{1,p} = ker trace` (`Traces/Kernel.lean`) the zero extension of `w` has zero weak
  differential on `E`, so it is constant on `E`; it vanishes outside the bounded `Ω`, hence
  `w = 0`. No connectedness of `Ω` is needed.
* The `W₀^{1,2}` form of the Dirichlet constant applies the identity on a ball containing `Ω` to
  test functions of `Ω` and extends by density
  (`MemWkpZero.eLpNorm_le_of_forall_testFunction_fderiv`); no regularity of `∂Ω` is needed.
* The zero-trace Poincaré inequality is the Poincaré inequality on the closed subspace
  `{u | trace u = 0 σ-a.e. on Γ}`
  (`WkpSpace.exists_eLpNorm_le_of_hasLipschitzBoundary_of_isClosed`): a constant in it is `0` by
  the restriction property and `σ(Γ) > 0`.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology TopologicalSpace
  Distributions
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The Dirichlet Poincaré inequality with the constant `4R²/n²` -/

section Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Ω : Set E}


end Dirichlet

/-! ### The trace Poincaré inequality -/

section TracePoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [μ.IsAddHaarMeasure] in
/-- The norm of `W^{1,p}` is at most `‖u‖_{Lᵖ} + ‖Du‖_{Lᵖ}`. -/
private theorem WkpSpace.norm_le_norm_toLp_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (u : WkpSpace μ Ω p 1 F) :
    ‖u‖ ≤ ‖u.toLp‖ + ‖WkpSpace.derivLp 1 le_rfl u‖ := by
  refine (PiLp.norm_le_sum_norm (WkpSpace.toPiLp μ Ω p 1 F u)).trans_eq ?_
  rw [Fin.sum_univ_two, WkpSpace.toPiLp_apply, WkpSpace.toPiLp_apply]
  exact congrArg₂ (· + ·) (WkpSpace.norm_derivLp_zero u) rfl

/-- **A function with zero trace and zero differential vanishes** (bounded Lipschitz `Ω`,
`dim E ≥ 1`, `1 ≤ p < ∞`, any Banach space `F`): its zero extension has zero weak differential
on `E`, so it is constant, and it vanishes outside the bounded set `Ω`. -/
theorem WkpSpace.toLp_eq_zero_of_trace_eq_zero_of_derivLp_eq_zero [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {w : WkpSpace μ Ω p 1 F} (ht : trace μ Ω p F w = 0)
    (hd : WkpSpace.derivLp 1 le_rfl w = 0) : w.toLp = 0 := by
  have hmΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  -- the weak differential vanishes
  have hD : ∀ᵐ x ∂μ.restrict Ω, weakFDeriv μ Ω (w : E → F) x = 0 := by
    filter_upwards [WkpSpace.coeFn_derivLp 1 le_rfl w, Lp.coeFn_zero
      (FrobeniusMultilinear E F 1) p (μ.restrict Ω)] with x h1 h2
    rw [hd, h2] at h1
    have h3 : weakIteratedFDeriv μ Ω 1 (w : E → F) x = 0 := by
      rw [← FrobeniusMultilinear.ofFrobenius_toFrobenius (weakIteratedFDeriv μ Ω 1 _ x), ← h1]
      rfl
    simp [weakFDeriv, h3]
  have h0 : HasWeakFDeriv μ ⊤ ((Ω : Set E).indicator (w : E → F)) 0 := by
    refine (hasWeakFDeriv_indicator_of_trace_eq_zero hΩ hb hp ht).congr_ae
      (ae_eq_refl _) ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' hmΩ).1 hD] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · simp [hxΩ, hx hxΩ]
    · simp [hxΩ]
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_hasWeakFDeriv_zero
    (by simpa using isPreconnected_univ) h0
  rw [Opens.coe_top, Measure.restrict_univ] at hc
  -- the constant is `0`, since `Ωᶜ` has positive measure
  have hc0 : c = 0 := by
    have hpos : μ (Ω : Set E)ᶜ ≠ 0 := fun h0 => by
      have h1 := measure_univ_of_isAddLeftInvariant μ
      have h2 : μ univ ≤ μ (Ω : Set E) + μ (Ω : Set E)ᶜ := by
        rw [← measure_union disjoint_compl_right hmΩ.compl, union_compl_self]
      rw [h0, add_zero, h1] at h2
      exact (hb.measure_lt_top (μ := μ)).ne (top_le_iff.1 h2)
    haveI : (ae (μ.restrict (Ω : Set E)ᶜ)).NeBot := ae_neBot.2 (by simpa using hpos)
    obtain ⟨x, hx1, hx2⟩ := ((ae_restrict_mem hmΩ.compl).and (ae_restrict_of_ae hc)).exists
    rw [indicator_of_notMem hx1] at hx2
    exact hx2.symm
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [ae_restrict_of_ae (s := (Ω : Set E)) hc, ae_restrict_mem hmΩ] with x hx hxΩ
  rw [indicator_of_mem hxΩ, hc0] at hx
  exact hx

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [μ.IsAddHaarMeasure] in
/-- `u ↦ Du`, `W^{1,p}(Ω; F) → Lᵖ(Ω)`, is continuous. -/
private theorem WkpSpace.continuous_derivLp_one :
    Continuous (WkpSpace.derivLp 1 le_rfl : WkpSpace μ Ω p 1 F → _) :=
  AddMonoidHomClass.continuous_of_bound (WkpSpace.derivLpₗ μ Ω p 1 F 1 le_rfl) 1 fun u => by
    simpa using WkpSpace.norm_derivLp_le 1 le_rfl u

/-- **Trace Poincaré inequality** on a bounded Lipschitz domain (connected or not), `dim E ≥ 1`,
`1 ≤ p < ∞`, `F` finite-dimensional: there is `C > 0` with
`‖u‖_{Lᵖ(Ω)} ≤ C (‖Du‖_{Lᵖ(Ω)} + ‖trace u‖_{Lᵖ(∂Ω, σ)})` for every `u ∈ W^{1,p}(Ω; F)`, with `Du`
measured pointwise in the Frobenius norm (as in the norm of `W^{1,p}`). -/
theorem HasLipschitzBoundary.exists_norm_toLp_le_derivLp_add_trace [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω p 1 F,
      ‖u.toLp‖ ≤ C * (‖WkpSpace.derivLp 1 le_rfl u‖ + ‖trace μ Ω p F u‖) := by
  by_contra hcon
  push Not at hcon
  choose u hu using fun n : ℕ => hcon ((n : ℝ) + 1) (by positivity)
  set d : WkpSpace μ Ω p 1 F → ℝ := fun v => ‖WkpSpace.derivLp 1 le_rfl v‖
  set t : WkpSpace μ Ω p 1 F → ℝ := fun v => ‖trace μ Ω p F v‖
  have hapos : ∀ n, 0 < ‖(u n).toLp‖ := fun n =>
    (mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt (hu n)
  -- normalize: `‖vₙ‖_{Lᵖ} = 1` and `‖Dvₙ‖ + ‖trace vₙ‖ < 1 / (n + 1)`
  set v : ℕ → WkpSpace μ Ω p 1 F := fun n => ‖(u n).toLp‖⁻¹ • u n
  have hva : ∀ n, ‖(v n).toLp‖ = 1 := fun n => by
    rw [WkpSpace.toLp_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hapos n).ne']
  have hvdt : ∀ n, d (v n) + t (v n) < 1 / ((n : ℝ) + 1) := fun n => by
    have hd : d (v n) = ‖(u n).toLp‖⁻¹ * d (u n) := by
      simp only [d, v, WkpSpace.derivLp_smul, norm_smul, norm_inv, norm_norm]
    have ht : t (v n) = ‖(u n).toLp‖⁻¹ * t (u n) := by
      simp only [t, v, map_smul, norm_smul, norm_inv, norm_norm]
    rw [hd, ht, ← mul_add, inv_mul_lt_iff₀ (hapos n), mul_one_div,
      lt_div_iff₀ (by positivity)]
    linarith [hu n]
  have hvd : ∀ n, d (v n) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    linarith [hvdt n, norm_nonneg (trace μ Ω p F (v n))]
  have hvt : ∀ n, t (v n) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    linarith [hvdt n, norm_nonneg (WkpSpace.derivLp 1 le_rfl (v n))]
  have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hvb : ∀ n, ‖v n‖ ≤ 2 := fun n =>
    (WkpSpace.norm_le_norm_toLp_add (v n)).trans (by rw [hva n]; linarith [hvd n, hle1 n])
  -- a subsequence converges in `Lᵖ` (Rellich–Kondrachov), hence in `W^{1,p}`
  obtain ⟨φ, a, hφ, ha⟩ := WkpSpace.exists_subseq_tendsto_toLp_of_hasLipschitzBoundary hΩ hb v hvb
  have hsmall : ∀ f : WkpSpace μ Ω p 1 F → ℝ, (∀ n, 0 ≤ f (v n)) →
      (∀ n, f (v n) ≤ 1 / ((n : ℝ) + 1)) → Tendsto (fun k => f (v (φ k))) atTop (𝓝 0) := by
    intro f hf0 hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k => hf0 _) fun k =>
        (hf (φ k)).trans (one_div_le_one_div_of_le (by positivity) ?_)
    gcongr
    exact_mod_cast hφ.id_le k
  have hd0 := hsmall d (fun _ => norm_nonneg _) hvd
  have ht0 := hsmall t (fun _ => norm_nonneg _) hvt
  have hcau : CauchySeq fun k => v (φ k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hd0.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε / 3)))
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖v (φ m) - v (φ n)‖
        ≤ ‖(v (φ m) - v (φ n)).toLp‖ + d (v (φ m) - v (φ n)) :=
          WkpSpace.norm_le_norm_toLp_add _
      _ ≤ dist (v (φ m)).toLp (v (φ n)).toLp + (d (v (φ m)) + d (v (φ n))) := by
          rw [WkpSpace.toLp_sub, ← dist_eq_norm]
          gcongr
          simp only [d, WkpSpace.derivLp_sub]
          exact norm_sub_le _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          gcongr
          · exact hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
          · exact hN₂ m (le_of_max_le_right hm)
          · exact hN₂ n (le_of_max_le_right hn)
      _ = ε := by ring
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit has norm `1`, zero differential and zero trace
  have hwa : ‖w.toLp‖ = 1 := by
    have h := (((WkpSpace.toLpCLM ℝ μ Ω p 1 F).continuous.tendsto w).comp hw).norm
    simp only [Function.comp_def, WkpSpace.toLpCLM_apply, hva] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hwd : WkpSpace.derivLp 1 le_rfl w = 0 := by
    have h := ((WkpSpace.continuous_derivLp_one.tendsto w).comp hw).norm
    exact norm_eq_zero.1 (tendsto_nhds_unique h hd0)
  have hwt : trace μ Ω p F w = 0 := by
    have h := (((trace μ Ω p F).continuous.tendsto w).comp hw).norm
    exact norm_eq_zero.1 (tendsto_nhds_unique h ht0)
  have h0 := WkpSpace.toLp_eq_zero_of_trace_eq_zero_of_derivLp_eq_zero hΩ hb hp hwt hwd
  rw [h0, norm_zero] at hwa
  exact zero_ne_one hwa

/-- **Trace Poincaré inequality in `H¹`**: on a bounded Lipschitz domain, `dim E ≥ 1`, `F`
finite-dimensional, there is `C > 0` with `‖u‖²_{H¹(Ω)} ≤ C (‖Du‖²_{L²(Ω)} + ‖trace u‖²_{L²(σ)})`
for every `u ∈ H¹(Ω; F)` (the coercivity estimate of Robin and Neumann problems). -/
theorem HasLipschitzBoundary.exists_norm_sq_le_derivLp_sq_add_trace_sq [Nontrivial E]
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WkpSpace μ Ω 2 1 F,
      ‖u‖ ^ 2 ≤ C * (‖WkpSpace.derivLp 1 le_rfl u‖ ^ 2 + ‖trace μ Ω 2 F u‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := hΩ.exists_norm_toLp_le_derivLp_add_trace (μ := μ) (F := F) (p := 2) hb
    ENNReal.ofNat_ne_top
  refine ⟨2 * C ^ 2 + 1, by positivity, fun u => ?_⟩
  have hn : ‖u‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖WkpSpace.derivLp 1 le_rfl u‖ ^ 2 := by
    rw [WkpSpace.norm_sq_eq_sum, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (by rw [← WkpSpace.norm_derivLp_zero u]; rfl) rfl
  have ha := h u
  have hd := norm_nonneg (WkpSpace.derivLp 1 le_rfl u)
  have ht := norm_nonneg (trace μ Ω 2 F u)
  have ha0 := norm_nonneg u.toLp
  rw [hn]
  nlinarith [sq_nonneg (‖WkpSpace.derivLp 1 le_rfl u‖ - ‖trace μ Ω 2 F u‖),
    mul_le_mul ha ha ha0 (by positivity)]

end TracePoincare

/-! ### Poincaré inequality with zero trace on a part of the boundary -/

section ZeroTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

end ZeroTrace

/-! ### Zero trace in `H¹` -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

end Hilbert

end PDEResLib
