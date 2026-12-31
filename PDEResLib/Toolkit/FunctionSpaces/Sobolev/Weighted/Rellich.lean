import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# Local compactness (Rellich) for weighted Sobolev spaces

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` open, `w` a continuous weight on `Ω`, `F` a finite-dimensional real normed space and
`1 ≤ p < ∞`. Functions of `W^{k,p}(Ω, w; F)` vanishing outside a fixed compact set `K ⊆ Ω` and
bounded in norm form a relatively compact set in `W^{k',p}(Ω, w; F)` for `k' < k`; consequently
multiplication by a cutoff `ψ ∈ C^k` with compact support in `Ω` is a **compact operator**
`W^{k,p}(Ω, w; F) → W^{k',p}(Ω, w; F)`. This supplies the compact operator in energy inequalities
`Re ⟪A u, u⟫ ≤ -λ ‖u‖² + C ‖ψ u‖²_{H^{k-1}_w}`.

The unweighted ingredient is the Rellich lemma for compactly supported `C¹` functions
(`PDEResLib.totallyBounded_setOf_contDiff_tsupport_subset`): `C¹` functions supported in a fixed
compact set, bounded in `W^{1,p}`, form a totally bounded subset of `Lᵖ(E; F)`.

## Main results

* `PDEResLib.totallyBounded_setOf_contDiff_tsupport_subset` (any `1 ≤ p < ∞`) and its `p = 2`
  integral form `PDEResLib.totallyBounded_setOf_contDiff_integral_sq_le`.
* `PDEResLib.norm_toLp_two_eq_sqrt_integral`, `PDEResLib.integrable_norm_sq_of_hasCompactSupport`:
  `L²` norms as integrals.
* `PDEResLib.WeightedWkpSpace.ae_weakIteratedFDeriv_eq_zero`: the weak differentials of a
  function vanishing outside a closed set `K` vanish outside `K`.
* `PDEResLib.WeightedWkpSpace.totallyBounded_inclusion_image_of_ae_eq_zero`: bounded sets of
  functions vanishing outside a compact `K ⊆ Ω` are totally bounded in `W^{k',p}(Ω, w)`, `k' < k`.
* `PDEResLib.WeightedWkpSpace.isCompactOperator_inclusion_comp_smulCLM` and
  `PDEResLib.WeightedWkpSpace.exists_isCompactOperator_smul` (`𝕜`-linear): **multiplication by a
  compactly supported cutoff is compact**
  `W^{k,p}(Ω, w; F) → W^{k',p}(Ω, w; F)`.
* Helper on totally bounded sets: `PDEResLib.totallyBounded_image_of_dist_le`.

## Implementation notes

The weight is bounded above and below on compact subsets of `Ω`, so on a thickening `V` of `K`
with compact closure in `Ω` the weighted and unweighted `Lᵖ` norms are comparable. For `j < k`
the differential `D^j v` of a function vanishing outside `K` lies in `W₀^{1,p}(V)`, and the
Rellich–Kondrachov theorem on `W₀^{1,p}(V)` (`PDEResLib.totallyBounded_setOf_memWkpZero`, no
regularity of `V` needed) makes each family of differentials totally bounded.
-/

open MeasureTheory TopologicalSpace Filter Metric Module Topology Set
open scoped ENNReal
open L2Convergence (toReal_eLpNorm_two_eq_sqrt_integral_norm_sq)

noncomputable section

namespace PDEResLib

/-! ### Totally bounded images -/

/-- If `dist (Ψ a) (Ψ b) ≤ C dist (Φ a) (Φ b)` on `s` and `Φ '' s` is totally bounded, so is
`Ψ '' s`. -/
theorem totallyBounded_image_of_dist_le {α X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {s : Set α} {Φ : α → X} {Ψ : α → Y} (hΦ : TotallyBounded (Φ '' s))
    (C : ℝ) (h : ∀ a ∈ s, ∀ b ∈ s, dist (Ψ a) (Ψ b) ≤ C * dist (Φ a) (Φ b)) :
    TotallyBounded (Ψ '' s) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨t, hts, htf, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hΦ (ε / (|C| + 1)) (div_pos hε hC)
  have hpre : ∀ y ∈ t, ∃ a ∈ s, Φ a = y := fun y hy ↦ hts hy
  choose pre hpre_s hpre_eq using hpre
  have := htf.to_subtype
  refine ⟨Set.range fun y : t ↦ Ψ (pre y.val y.property), Set.finite_range _, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨y, hy, hay⟩ := Set.mem_iUnion₂.1 (hcov ⟨a, ha, rfl⟩)
  refine Set.mem_iUnion₂.2 ⟨Ψ (pre y hy), ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hay ⊢
  have hd := h a ha _ (hpre_s y hy)
  rw [hpre_eq y hy] at hd
  have h1 : C * dist (Φ a) y ≤ |C| * dist (Φ a) y :=
    mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg
  have h2 : |C| * dist (Φ a) y ≤ |C| * (ε / (|C| + 1)) :=
    mul_le_mul_of_nonneg_left hay.le (abs_nonneg C)
  have h3 : |C| * (ε / (|C| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC]
    nlinarith [abs_nonneg C]
  linarith

/-! ### `L²` norms as integrals -/

section L2

/-- The `L²` norm of `toLp h` as the square root of `∫ ‖h‖²`. -/
theorem norm_toLp_two_eq_sqrt_integral {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {h : α → G} (hh : MemLp h 2 μ) :
    ‖hh.toLp h‖ = Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := by
  rw [Lp.norm_toLp, toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hh]

/-- `‖h‖²` is integrable for continuous compactly supported `h`. -/
theorem integrable_norm_sq_of_hasCompactSupport {α G : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup G] {h : α → G} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable (fun x ↦ ‖h x‖ ^ 2) μ := by
  have h2 : HasCompactSupport (fun x ↦ ‖h x‖ ^ 2) :=
    hs.comp_left (g := fun v : G ↦ ‖v‖ ^ 2) (by simp)
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport h2

end L2

/-! ### Rellich for compactly supported `C¹` functions -/

section CompactSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich lemma for compactly supported functions**: for a compact `K`, `1 ≤ p < ∞` and `F`
finite-dimensional, the `Lᵖ(E)`-classes of the `C¹` functions `g : E → F` supported in `K` with
`‖g‖_{Lᵖ} ≤ M` and `‖Dg‖_{Lᵖ} ≤ M` form a totally bounded subset of `Lᵖ(E; F)`. -/
theorem totallyBounded_setOf_contDiff_tsupport_subset (hp : p ≠ ∞) {K : Set E}
    (hK : IsCompact K) (M : ℝ) :
    TotallyBounded {f : Lp F p μ | ∃ g : E → F, ContDiff ℝ 1 g ∧ tsupport g ⊆ K ∧
      eLpNorm g p μ ≤ ENNReal.ofReal M ∧ eLpNorm (fderiv ℝ g) p μ ≤ ENNReal.ofReal M ∧
      (f : E → F) =ᵐ[μ] g} := by
  set S := {f : Lp F p μ | ∃ g : E → F, ContDiff ℝ 1 g ∧ tsupport g ⊆ K ∧
      eLpNorm g p μ ≤ ENNReal.ofReal M ∧ eLpNorm (fderiv ℝ g) p μ ≤ ENNReal.ofReal M ∧
      (f : E → F) =ᵐ[μ] g}
  have hT := totallyBounded_setOf_contDiffOn (μ := μ) (F := F) hp hK.isBounded
    hK.measurableSet isOpen_univ one_pos (Set.subset_univ _) M
  let Φ : Lp F p μ → Lp F p (μ.restrict K) := fun f ↦ ((Lp.memLp f).restrict K).toLp _
  have hΦ : ∀ f : Lp F p μ, (Φ f : E → F) =ᵐ[μ.restrict K] f := fun f ↦
    ((Lp.memLp f).restrict K).coeFn_toLp
  have h : TotallyBounded (id '' S) := by
    refine totallyBounded_image_of_dist_le (Φ := Φ) (hT.subset ?_) 1 fun a ha b hb ↦ ?_
    · rintro _ ⟨f, ⟨g, hg, hgK, hgM, hDgM, hfg⟩, rfl⟩
      exact ⟨g, hg.contDiffOn, (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgM,
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hDgM,
        (hΦ f).trans (ae_restrict_of_ae hfg)⟩
    obtain ⟨ga, hga, hgaK, -, -, hfa⟩ := ha
    obtain ⟨gb, hgb, hgbK, -, -, hfb⟩ := hb
    have hsupp : Function.support (ga - gb) ⊆ K :=
      (Function.support_sub _ _).trans (Set.union_subset ((subset_tsupport _).trans hgaK)
        ((subset_tsupport _).trans hgbK))
    rw [one_mul, id, id, Lp.dist_def, Lp.dist_def]
    refine le_of_eq (congrArg ENNReal.toReal ?_)
    calc eLpNorm (⇑a - ⇑b) p μ = eLpNorm (ga - gb) p μ := eLpNorm_congr_ae (hfa.sub hfb)
      _ = eLpNorm (ga - gb) p (μ.restrict K) :=
          (eLpNorm_restrict_eq_of_support_subset
            (hga.continuous.sub hgb.continuous).aestronglyMeasurable hsupp).symm
      _ = eLpNorm (⇑(Φ a) - ⇑(Φ b)) p (μ.restrict K) :=
          eLpNorm_congr_ae (((hΦ a).trans (ae_restrict_of_ae hfa)).sub
            ((hΦ b).trans (ae_restrict_of_ae hfb))).symm
  simpa using h

/-- **Rellich lemma for compactly supported functions, `L²` integral form**: the `L²(E)`-classes
of the `C¹` functions `g : E → F` supported in a compact `K` with `∫ ‖g‖² ≤ C` and
`∫ ‖Dg‖² ≤ C` form a totally bounded subset of `L²(E; F)`. -/
theorem totallyBounded_setOf_contDiff_integral_sq_le {K : Set E} (hK : IsCompact K) (C : ℝ) :
    TotallyBounded {f : Lp F 2 μ | ∃ g : E → F, ContDiff ℝ 1 g ∧ tsupport g ⊆ K ∧
      ∫ x, ‖g x‖ ^ 2 ∂μ ≤ C ∧ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ ≤ C ∧ (f : E → F) =ᵐ[μ] g} := by
  refine (totallyBounded_setOf_contDiff_tsupport_subset (μ := μ) (F := F) (p := 2)
    ENNReal.ofNat_ne_top hK (Real.sqrt C)).subset ?_
  rintro f ⟨g, hg, hgK, hg2, hDg, hfg⟩
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  have hgL : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
  have hDL : MemLp (fderiv ℝ g) 2 μ :=
    (hg.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hgc.fderiv (𝕜 := ℝ))
  refine ⟨g, hg, hgK, ?_, ?_, hfg⟩
  · rw [← ENNReal.ofReal_toReal hgL.eLpNorm_ne_top,
      toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hgL]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hg2)
  · rw [← ENNReal.ofReal_toReal hDL.eLpNorm_ne_top,
      toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hDL]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hDg)

end CompactSupport

/-! ### Weighted Sobolev functions vanishing outside a compact set -/

namespace WeightedWkpSpace

section Vanishing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {w : ContinuousWeight Ω}
  {p : ℝ≥0∞} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Weak differentials vanish where the function vanishes**: if `v ∈ W^{k,p}(Ω, w)` vanishes
a.e. outside a closed set `K`, then so do its weak differentials `D^j v`, `j ≤ k`. -/
theorem ae_weakIteratedFDeriv_eq_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : WeightedWkpSpace μ w p k F) {K : Set E}
    (hK : IsClosed K) (hv : ∀ᵐ x ∂w.measure μ, x ∉ K → v x = 0) {j : ℕ} (hj : j ≤ k) :
    ∀ᵐ x ∂μ.restrict Ω, x ∉ K → weakIteratedFDeriv μ Ω j v x = 0 := by
  let U : Opens E := ⟨(Ω : Set E) \ K, Ω.isOpen.sdiff hK⟩
  have hUΩ : U ≤ Ω := fun x hx ↦ hx.1
  have h := v.memWeightedWkp.hasWeakFTaylorSeriesUpTo
  have hv0 : (v : E → F) =ᵐ[μ.restrict U] 0 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ)
      ((w.ae_measure_iff μ).1 hv)
    filter_upwards [h1, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    exact hx hxU.2
  have hz : weakIteratedFDeriv μ U j (0 : E → F) =ᵐ[μ.restrict U] 0 :=
    (HasWeakFTaylorSeriesUpTo.zero (μ := μ) (Ω := U) (k := j) (F := F)).weakIteratedFDeriv_ae_eq
      le_rfl
  have hU : ∀ᵐ x ∂μ.restrict U, weakIteratedFDeriv μ Ω j v x = 0 := by
    filter_upwards [h.weakIteratedFDeriv_mono_set_ae_eq hUΩ hj,
      weakIteratedFDeriv_congr_ae (j := j) hv0, hz] with x h1 h2 h3
    rw [← h1, h2, h3, Pi.zero_apply]
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hU
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hU] with x hx hxΩ hxK using hx ⟨hxΩ, hxK⟩

end Vanishing

section Compact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {w : ContinuousWeight Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k k' : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [μ.IsAddHaarMeasure] in
/-- The `Lᵖ(w μ)` norm of a weak differential of `v` is at most `‖v‖` (operator norm). -/
private theorem eLpNorm_weakIteratedFDeriv_le (v : WeightedWkpSpace μ w p k F) {j : ℕ}
    (hj : j ≤ k) : eLpNorm (weakIteratedFDeriv μ Ω j v) p (w.measure μ) ≤ ENNReal.ofReal ‖v‖ := by
  refine (eLpNorm_mono (v.memWeightedWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
    fun x ↦ FrobeniusMultilinear.norm_le_norm_toFrobenius _).trans ?_
  rw [← eLpNorm_congr_ae (coeFn_derivLp j hj v), ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_derivLp_le j hj v)

/-- **Rellich for weighted Sobolev spaces, functions with a fixed compact support**: for
`1 ≤ p < ∞`, `F` finite-dimensional, `k' < k`, a compact `K ⊆ Ω` and `R : ℝ`, the images in
`W^{k',p}(Ω, w; F)` of the `v ∈ W^{k,p}(Ω, w; F)` with `‖v‖ ≤ R` vanishing outside `K` form a
totally bounded set. -/
theorem totallyBounded_inclusion_image_of_ae_eq_zero (hp : p ≠ ∞) (h : k' < k) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (R : ℝ) :
    TotallyBounded (inclusion ℝ μ w p F h.le '' {v : WeightedWkpSpace μ w p k F |
      ‖v‖ ≤ R ∧ ∀ᵐ x ∂w.measure μ, x ∉ K → v x = 0}) := by
  have hp1 : 1 ≤ p := Fact.out
  set S := {v : WeightedWkpSpace μ w p k F | ‖v‖ ≤ R ∧ ∀ᵐ x ∂w.measure μ, x ∉ K → v x = 0}
  -- a thickening `V` of `K` with compact closure in `Ω`
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  let V : Opens E := ⟨thickening δ K, isOpen_thickening⟩
  have hVΩ : V ≤ Ω := (thickening_subset_cthickening δ K).trans hδΩ
  have hKV : K ⊆ V := self_subset_thickening hδ K
  have hVb : Bornology.IsBounded (V : Set E) := hK.isBounded.thickening
  -- comparison of the measures
  obtain ⟨c, hc, hcle⟩ := w.restrict_le_smul_measure_restrict μ hK.cthickening hδΩ
  obtain ⟨c', hc', hc'le⟩ := w.measure_restrict_le_smul_restrict μ hK hKΩ
  have hVle : μ.restrict V ≤ c • w.measure μ := by
    refine (Measure.restrict_mono (thickening_subset_cthickening δ K) le_rfl).trans
      (hcle.trans (Measure.le_iff'.2 fun s ↦ ?_))
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.le_iff'.1 Measure.restrict_le_self s) (by simp)
  set Cp : ℝ≥0∞ := c ^ (1 / p).toReal
  set C'p : ℝ≥0∞ := c' ^ (1 / p).toReal
  have hCp : Cp ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
  have hC'p : C'p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hc'
  -- weighted Sobolev functions are Sobolev functions on `V`
  have hmem : ∀ v : WeightedWkpSpace μ w p k F, MemWkp μ V p k v := fun v ↦
    memWkp_iff.2 ⟨fun j ↦ weakIteratedFDeriv μ Ω j v,
      v.memWeightedWkp.hasWeakFTaylorSeriesUpTo.mono_set hVΩ, fun j hj ↦
        (v.memWeightedWkp.memLp_weakIteratedFDeriv hj).of_measure_le_smul hc hVle⟩
  have hDV : ∀ (v : WeightedWkpSpace μ w p k F) (j : ℕ), j ≤ k →
      weakIteratedFDeriv μ V j v =ᵐ[μ.restrict V] weakIteratedFDeriv μ Ω j v := fun v j hj ↦
    v.memWeightedWkp.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq hVΩ hj
  have hbound : ∀ (v : WeightedWkpSpace μ w p k F) (j : ℕ), j ≤ k →
      eLpNorm (weakIteratedFDeriv μ V j v) p (μ.restrict V) ≤ Cp * ENNReal.ofReal ‖v‖ := by
    intro v j hj
    rw [eLpNorm_congr_ae (hDV v j hj)]
    refine (eLpNorm_le_of_measure_le_smul hVle).trans ?_
    rw [smul_eq_mul]
    gcongr
    exact eLpNorm_weakIteratedFDeriv_le v hj
  -- the differentials of order `j ≤ k'` on `V`, as elements of `Lᵖ(V)`
  let Φ : (j : Fin (k' + 1)) → WeightedWkpSpace μ w p k F →
      Lp (E [×(j : ℕ)]→L[ℝ] F) p (μ.restrict V) := fun j v ↦
    ((hmem v).memLp_weakIteratedFDeriv (by have := j.isLt; omega)).toLp _
  have hΦ : ∀ (j : Fin (k' + 1)) v, (Φ j v : E → E [×(j : ℕ)]→L[ℝ] F) =ᵐ[μ.restrict V]
      weakIteratedFDeriv μ V j v := fun j v ↦ MemLp.coeFn_toLp _
  have hR : ∀ v ∈ S, Cp * ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (Cp.toReal * R) := by
    intro v hv
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCp]
    gcongr
    exact hv.1
  have hTB : ∀ j, TotallyBounded (Φ j '' S) := by
    intro j
    have hjk : (j : ℕ) < k := by have := j.isLt; omega
    refine (totallyBounded_setOf_memWkpZero (μ := μ) (F := E [×(j : ℕ)]→L[ℝ] F) hp hVb
      (Cp.toReal * R)).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    have hvan : ∀ᵐ x ∂μ.restrict V, x ∉ K → weakIteratedFDeriv μ V j v x = 0 := by
      filter_upwards [hDV v j hjk.le, ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 hVΩ) (ae_weakIteratedFDeriv_eq_zero v hK.isClosed hv.2 hjk.le)]
        with x h1 h2 hxK
      rw [h1, h2 hxK]
    refine ⟨_, ((hmem v).weakIteratedFDeriv_memWkp (k := 1) (by omega)).memWkpZero_of_ae_eq_zero
      hp1 hp hK hKV hvan, (hbound v j hjk.le).trans (hR v hv), ?_, hΦ j v⟩
    rw [(hmem v).eLpNorm_weakIteratedFDeriv_one_weakIteratedFDeriv hjk]
    exact (hbound v (j + 1) hjk).trans (hR v hv)
  -- the weighted distance is controlled by the distances in `Lᵖ(V)`
  set n : ℕ := finrank ℝ E
  set Cd : ℝ := ∑ j : Fin (k' + 1), √((n : ℝ) ^ (j : ℕ)) * C'p.toReal
  have hpi : TotallyBounded ((fun a j ↦ Φ j a) '' S) :=
    totallyBounded_pi_of_forall fun j ↦ by simpa only [Set.image_image] using hTB j
  refine totallyBounded_image_of_dist_le hpi Cd fun a ha b hb ↦ ?_
  have hsub : ((a - b : WeightedWkpSpace μ w p k F) : E → F) =ᵐ[w.measure μ] ⇑a - ⇑b :=
    Lp.coeFn_sub a.toLp b.toLp
  have hzK : ∀ᵐ x ∂w.measure μ, x ∉ K → (a - b : WeightedWkpSpace μ w p k F) x = 0 := by
    filter_upwards [hsub, ha.2, hb.2] with x h1 h2 h3 hxK
    rw [h1, Pi.sub_apply, h2 hxK, h3 hxK, sub_zero]
  have hcomp : ∀ j : Fin (k' + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt)
      (inclusion ℝ μ w p F h.le (a - b))‖ ≤ √((n : ℝ) ^ (j : ℕ)) * C'p.toReal *
        dist (Φ j a) (Φ j b) := by
    intro j
    have hjk : (j : ℕ) ≤ k := by have := j.isLt; omega
    -- the pointwise norms of the differential of `a - b`
    set G : E → ℝ := fun x ↦
      ‖weakIteratedFDeriv μ Ω j (a - b : WeightedWkpSpace μ w p k F) x‖ with hGdef
    -- vanishing outside `K`
    have hgK : G =ᵐ[w.measure μ] K.indicator G := by
      filter_upwards [(w.ae_measure_iff μ).2 (ae_weakIteratedFDeriv_eq_zero (a - b) hK.isClosed
        hzK hjk)] with x hx
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
      · rw [Set.indicator_of_notMem hxK, hGdef]
        simp only [hx hxK, norm_zero]
    -- the difference of the classes in `Lᵖ(V)`
    have hgV : G =ᵐ[μ.restrict V] fun x ↦ ‖(Φ j a - Φ j b) x‖ := by
      filter_upwards [hDV (a - b) j hjk, weakIteratedFDeriv_congr_ae (j := j)
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ)
          ((w.ae_measure_iff μ).1 hsub)), (hmem a).weakIteratedFDeriv_sub (hmem b) hjk,
        hΦ j a, hΦ j b, Lp.coeFn_sub (Φ j a) (Φ j b)] with x h1 h2 h3 h4 h5 h6
      rw [hGdef]
      simp only
      rw [← h1, h2, h3, h6]
      simp only [Pi.sub_apply]
      rw [h4, h5]
    have he : eLpNorm G p (w.measure μ) ≤ C'p * edist (Φ j a) (Φ j b) := by
      rw [eLpNorm_congr_ae hgK,
        eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet,
        Lp.edist_def, ← eLpNorm_norm (⇑(Φ j a) - ⇑(Φ j b))
          ((Lp.aestronglyMeasurable (Φ j a)).sub (Lp.aestronglyMeasurable (Φ j b)))]
      refine (eLpNorm_le_of_measure_le_smul hc'le).trans ?_
      rw [smul_eq_mul]
      gcongr
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hKV le_rfl)).trans_eq ?_
      refine eLpNorm_congr_ae (hgV.trans ?_)
      filter_upwards [Lp.coeFn_sub (Φ j a) (Φ j b)] with x hx
      rw [hx]
    have hfrob : ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) (inclusion ℝ μ w p F h.le (a - b))‖ₑ ≤
        ENNReal.ofReal √((n : ℝ) ^ (j : ℕ)) * eLpNorm G p (w.measure μ) := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_derivLp _ _ _)]
      have hm := ((inclusion ℝ μ w p F h.le (a - b)).memWeightedWkp.memLp_weakIteratedFDeriv
        (Nat.lt_succ_iff.1 j.isLt)).aestronglyMeasurable
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x ↦
        FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv μ Ω j
          (inclusion ℝ μ w p F h.le (a - b)) x)) (g := G)
        ((FrobeniusMultilinear.continuous_toFrobenius.comp_aestronglyMeasurable hm))
        (Eventually.of_forall fun x ↦ by
        rw [hGdef, norm_norm]
        exact FrobeniusMultilinear.norm_toFrobenius_le _) p
    have htot := hfrob.trans (mul_le_mul_of_nonneg_left he (by simp))
    have hfin : ENNReal.ofReal √((n : ℝ) ^ (j : ℕ)) * (C'p * edist (Φ j a) (Φ j b)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC'p (edist_ne_top _ _))
    rw [← toReal_eNorm, dist_edist]
    refine (ENNReal.toReal_mono hfin htot).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      mul_assoc]
  calc dist (inclusion ℝ μ w p F h.le a) (inclusion ℝ μ w p F h.le b)
      = ‖inclusion ℝ μ w p F h.le (a - b)‖ := by rw [dist_eq_norm, map_sub]
    _ ≤ ∑ j : Fin (k' + 1), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt)
          (inclusion ℝ μ w p F h.le (a - b))‖ := by
        rw [norm_def]
        refine (PiLp.norm_le_sum_norm _).trans_eq ?_
        simp only [toPiLp_apply]
    _ ≤ ∑ j : Fin (k' + 1), √((n : ℝ) ^ (j : ℕ)) * C'p.toReal *
          dist (fun c ↦ Φ c a) (fun c ↦ Φ c b) := by
        gcongr with j
        have hd : dist (Φ j a) (Φ j b) ≤ dist (fun c ↦ Φ c a) (fun c ↦ Φ c b) :=
          dist_le_pi_dist (fun c ↦ Φ c a) (fun c ↦ Φ c b) j
        exact (hcomp j).trans (by gcongr)
    _ = Cd * dist (fun c ↦ Φ c a) (fun c ↦ Φ c b) := by rw [Finset.sum_mul]

/-- **Multiplication by a compactly supported cutoff is compact**: for `1 ≤ p < ∞`, `F`
finite-dimensional, `k' < k` and `ψ ∈ C^k(Ω)` with bounded derivatives and compact support in
`Ω`, the map `u ↦ ψ • u`, `W^{k,p}(Ω, w; F) → W^{k',p}(Ω, w; F)`, is a compact operator. -/
theorem isCompactOperator_inclusion_comp_smulCLM (hp : p ≠ ∞) (h : k' < k) {ψ : E → ℝ} {M : ℝ}
    (hψ : ContDiffOn ℝ k ψ Ω) (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    IsCompactOperator ((inclusion ℝ μ w p F h.le).comp (smulCLM ℝ μ w p k F hψ hM)) := by
  set A := smulCLM ℝ μ w p k F hψ hM
  have hTB := totallyBounded_inclusion_image_of_ae_eq_zero (μ := μ) (w := w) (F := F) hp h hψc
    hψΩ ‖A‖
  refine ⟨_, hTB.closure.isCompact_of_isClosed isClosed_closure,
    Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun u hu ↦ ?_⟩
  refine subset_closure ⟨A u, ⟨?_, ?_⟩, rfl⟩
  · rw [mem_closedBall_zero_iff] at hu
    exact (A.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  · filter_upwards [coeFn_smulCLM (𝕜 := ℝ) hψ hM u] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul]

/-- **Rellich for weighted Sobolev spaces**: for `1 ≤ p < ∞`, `F` finite-dimensional, `k' < k`
and a cutoff `ψ ∈ C^k(E)` with compact support in `Ω`, there is a compact operator
`T : W^{k,p}(Ω, w; F) → W^{k',p}(Ω, w; F)` with `T u = ψ • u`, `𝕜`-linear for any nontrivially
normed field `𝕜` acting on `F` (`𝕜 = ℝ`, or `ℂ` for complex-valued functions). -/
theorem exists_isCompactOperator_smul (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (hp : p ≠ ∞) (h : k' < k) {ψ : E → ℝ}
    (hψ : ContDiff ℝ k ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    ∃ T : WeightedWkpSpace μ w p k F →L[𝕜] WeightedWkpSpace μ w p k' F, IsCompactOperator T ∧
      ∀ u, (T u : E → F) =ᵐ[w.measure μ] fun x ↦ ψ x • u x := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv (k := k) (S := (Ω : Set E)) (ψ := ψ)
    fun i hi ↦ ⟨_, fun x _ ↦ ((hψ.continuous_iteratedFDeriv (by exact_mod_cast hi))
      |>.bounded_above_of_compact_support (hψc.iteratedFDeriv i)).choose_spec x⟩
  exact ⟨(inclusion 𝕜 μ w p F h.le).comp (smulCLM 𝕜 μ w p k F hψ.contDiffOn hM),
    isCompactOperator_inclusion_comp_smulCLM hp h hψ.contDiffOn hM hψc hψΩ,
    fun u ↦ coeFn_smulCLM (𝕜 := 𝕜) hψ.contDiffOn hM u⟩

end Compact

end WeightedWkpSpace

end PDEResLib
