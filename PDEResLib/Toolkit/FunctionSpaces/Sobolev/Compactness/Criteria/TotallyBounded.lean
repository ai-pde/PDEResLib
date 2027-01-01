import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing

/-!
# Totally bounded families in `Lᵖ`

This file proves the compactness criterion behind the Rellich–Kondrachov theorems of
`Sobolev/Compactness/`: on a bounded set `Ω` of a finite-dimensional real normed space `E`
with an additive Haar measure `μ`, a family of functions which are `C¹` near `Ω` with uniformly
bounded `Lᵖ` norms of the function and of its differential is totally bounded in `Lᵖ(Ω; F)`,
for `1 ≤ p < ∞` and `F` finite-dimensional.

## Main results

* `PDEResLib.totallyBounded_of_forall_exists_dist_lt`: a subset of a pseudometric space which is
  approximated to every precision by totally bounded sets is totally bounded.
* `PDEResLib.totallyBounded_pi_of_forall`: a subset of a product of complete uniform spaces is
  totally bounded if its coordinate projections are.
* `PDEResLib.totallyBounded_of_forall_exists_finite_code`: a subset of a pseudometric space is
  totally bounded if, for every `ε > 0`, it has a coding into a finite type such that points with
  the same code are `ε`-close.
* `PDEResLib.totallyBounded_of_forall_exists_equicontinuousOn`: **a piecewise discrete
  Arzelà–Ascoli lemma in `Lᵖ`**. Let `Ω` have finite measure and be covered by finitely many
  totally bounded measurable pieces `Bᵢ ⊆ Ω`. A set `S ⊆ Lᵖ(Ω; F)`, `F` proper, is totally
  bounded if for every `ε > 0` each `u ∈ S` is `ε`-close in every `Lᵖ(Bᵢ)` to a function `aᵢ`,
  where the `aᵢ` are uniformly bounded and uniformly equicontinuous on `Bᵢ` (with bounds and
  moduli independent of `u`). The approximants need not agree on the overlaps of the pieces.
* `PDEResLib.totallyBounded_setOf_ae_eq_of_lipschitzOn`: **discrete Arzelà–Ascoli**. On a totally
  bounded set `Ω` of finite measure, the `Lᵖ(Ω)`-classes of a family of functions which are
  uniformly bounded and uniformly Lipschitz on `Ω`, with values in a proper space, form a totally
  bounded set.
* `PDEResLib.totallyBounded_setOf_contDiffOn`: **the compactness criterion**. For `Ω` bounded and
  measurable, `U ⊇ cthickening r₀ Ω` open and `F` finite-dimensional, the `Lᵖ(Ω)`-classes of the
  functions `ψ ∈ C¹(U; F)` with `‖ψ‖_{Lᵖ(K)} ≤ M` and `‖Dψ‖_{Lᵖ(K)} ≤ M`, `K = cthickening r₀ Ω`,
  form a totally bounded subset of `Lᵖ(Ω; F)`, `1 ≤ p < ∞`.

## Implementation notes

* The criterion is proved by mollification: by the local smoothing estimate
  (`PDEResLib.eLpNorm_normed_convolution_indicator_sub_le`) every member is within `r M` of its
  mollification at scale `r`, and the mollifications at a fixed scale are uniformly bounded and
  uniformly Lipschitz (`PDEResLib.norm_normed_convolution_le`,
  `PDEResLib.dist_normed_convolution_le_of_lipschitzWith`), hence totally bounded by the discrete
  Arzelà–Ascoli lemma. No basis of `E` and no extension operator is used.
* The Arzelà–Ascoli step is proved directly with
  `PDEResLib.totallyBounded_of_forall_exists_finite_code` (finite nets of `Ω` and of a closed ball
  of `F`) rather than through spaces of continuous functions on a compact set, so it applies to the
  a.e. classes in `Lᵖ(Ω)` without restricting functions to `closure Ω`.
* The piecewise lemma avoids gluing the approximants of different pieces into one function: two
  elements of `S` with the same discrete code are close in each `Lᵖ(Bᵢ)`, and the `Lᵖ(Ω)` norm is
  at most the sum of these (`PDEResLib.eLpNorm_restrict_le_sum`).
* Finite-dimensionality of `F` is necessary: for infinite-dimensional `F`, the constant functions
  with values in the unit sphere of `F` are bounded in `C¹` and not totally bounded in `Lᵖ(Ω; F)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

/-! ### Approximation by totally bounded sets and finite codings -/

/-- A subset of a pseudometric space which is approximated to every precision `ε > 0` by a
totally bounded set (every point of `s` is `ε`-close to a point of `t`) is totally bounded. -/
theorem totallyBounded_of_forall_exists_dist_lt {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (h : ∀ ε > 0, ∃ t : Set X, TotallyBounded t ∧ ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, ht, hst⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨u, hu, hut⟩ := Metric.totallyBounded_iff.1 ht (ε / 2) (half_pos hε)
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hst x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hut hy)
  refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
  rw [mem_ball] at hyz ⊢
  linarith [dist_triangle x y z]

/-- **Approximation in `Lᵖ` by totally bounded sets**: `S ⊆ Lᵖ` is totally bounded if, for every
`ε > 0`, every `u ∈ S` is `ε`-close in `Lᵖ` to a function whose class lies in a totally bounded set
depending only on `ε`. -/
theorem totallyBounded_of_forall_exists_toLp_mem {α F : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set (Lp F p ν)}
    (h : ∀ ε > 0, ∃ T : Set (Lp F p ν), TotallyBounded T ∧ ∀ u ∈ S, ∃ (g : α → F)
      (hg : MemLp g p ν), hg.toLp g ∈ T ∧ eLpNorm (⇑u - g) p ν ≤ ENNReal.ofReal ε) :
    TotallyBounded S := by
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε ↦ ?_
  obtain ⟨T, hT, hS⟩ := h (ε / 2) (half_pos hε)
  refine ⟨T, hT, fun u hu ↦ ?_⟩
  obtain ⟨g, hg, hgT, hug⟩ := hS u hu
  refine ⟨_, hgT, ?_⟩
  rw [Lp.dist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub hg.coeFn_toLp)]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hug).trans_lt (half_lt_self hε)

/-- **Total boundedness in a product**: a subset of a product of complete uniform spaces whose
coordinate projections are totally bounded is totally bounded (Tychonoff). -/
theorem totallyBounded_pi_of_forall {ι : Type*} {X : ι → Type*} [∀ i, UniformSpace (X i)]
    [∀ i, CompleteSpace (X i)] {S : Set (∀ i, X i)}
    (h : ∀ i, TotallyBounded ((fun x ↦ x i) '' S)) : TotallyBounded S :=
  (isCompact_univ_pi fun i ↦ (h i).closure.isCompact_of_isClosed isClosed_closure
    ).totallyBounded.subset fun _ hx ↦
      mem_univ_pi.2 fun i ↦ subset_closure (mem_image_of_mem (fun x ↦ x i) hx)

/-- **Total boundedness from finite codings**: a subset `s` of a pseudometric space is totally
bounded if, for every `ε > 0`, there is a map from `s` to a finite type such that points of `s`
with the same image are at distance `< ε`. -/
theorem totallyBounded_of_forall_exists_finite_code {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (h : ∀ ε > 0, ∃ (β : Type*) (_ : Finite β) (c : s → β),
      ∀ x y : s, c x = c y → dist (x : X) y < ε) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨β, hβ, c, hc⟩ := h ε hε
  have hrep : ∀ b : range c, ∃ x : s, c x = b := fun b ↦ b.property
  choose rep hrep using hrep
  refine ⟨range fun b : range c ↦ (rep b : X), finite_range _, fun x hx ↦ ?_⟩
  refine mem_iUnion₂.2 ⟨_, mem_range_self ⟨c ⟨x, hx⟩, mem_range_self _⟩, ?_⟩
  rw [mem_ball]
  exact hc ⟨x, hx⟩ _ (hrep ⟨c ⟨x, hx⟩, mem_range_self _⟩).symm

/-! ### A discrete Arzelà–Ascoli lemma in `Lᵖ` -/

section Discretization

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  {F : Type*} [NormedAddCommGroup F] [ProperSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [PseudoMetricSpace α] [ProperSpace F] in
/-- If `a` and `b` differ by at most `C` on `B`, then
`‖u - v‖_{Lᵖ(B)} ≤ ‖u - a‖_{Lᵖ(B)} + μ(B)^{1/p} C + ‖v - b‖_{Lᵖ(B)}`. -/
theorem eLpNorm_restrict_sub_le_of_norm_sub_le {B : Set α} (hB : MeasurableSet B) {u v a b : α → F}
    (ha : AEStronglyMeasurable a (μ.restrict B)) (hb : AEStronglyMeasurable b (μ.restrict B))
    {C : ℝ} (h : ∀ x ∈ B, ‖a x - b x‖ ≤ C) :
    eLpNorm (u - v) p (μ.restrict B) ≤ eLpNorm (u - a) p (μ.restrict B) +
      μ B ^ p.toReal⁻¹ * ENNReal.ofReal C + eLpNorm (v - b) p (μ.restrict B) := by
  have hp1 : 1 ≤ p := Fact.out
  have hab := eLpNorm_le_of_ae_bound (p := p) (ha.sub hb) (ae_restrict_of_forall_mem hB h)
  rw [Measure.restrict_apply_univ] at hab
  rw [eLpNorm_sub_comm v b]
  calc eLpNorm (u - v) p (μ.restrict B)
      = eLpNorm ((u - a) + (a - b) + (b - v)) p (μ.restrict B) := by
        rw [sub_add_sub_cancel, sub_add_sub_cancel]
    _ ≤ _ := (eLpNorm_add_le hp1).trans
        (add_le_add_left ((eLpNorm_add_le hp1).trans (add_le_add_right hab _)) _)

/-- **Piecewise discrete Arzelà–Ascoli in `Lᵖ`**: let `μ Ω < ∞`, and let `Ω` be covered by
finitely many measurable totally bounded pieces `B i ⊆ Ω`, `i ∈ s`. A set `S ⊆ Lᵖ(Ω; F)`, `F`
proper, `1 ≤ p`, is totally bounded if for every `ε > 0` there are `K` and `δ > 0` such that each
`u ∈ S` admits functions `a i`, `i ∈ s`, which are a.e. strongly measurable on `B i`, bounded by
`K` on `B i`, satisfy `dist (a i x) (a i y) ≤ ε` for `x, y ∈ B i` with `dist x y < δ`, and
`‖u - a i‖_{Lᵖ(B i)} ≤ ε`. -/
theorem totallyBounded_of_forall_exists_equicontinuousOn {ι : Type*} {Ω : Set α}
    (hμ : μ Ω ≠ ∞) (s : Finset ι) {B : ι → Set α} (hBm : ∀ i ∈ s, MeasurableSet (B i))
    (hBt : ∀ i ∈ s, TotallyBounded (B i)) (hBΩ : ∀ i ∈ s, B i ⊆ Ω)
    (hΩB : Ω ⊆ ⋃ i ∈ s, B i) {S : Set (Lp F p (μ.restrict Ω))}
    (h : ∀ ε > 0, ∃ K δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∃ a : ι → α → F, ∀ i ∈ s,
      AEStronglyMeasurable (a i) (μ.restrict (B i)) ∧ (∀ x ∈ B i, ‖a i x‖ ≤ K) ∧
      (∀ x ∈ B i, ∀ y ∈ B i, dist x y < δ → dist (a i x) (a i y) ≤ ε) ∧
      eLpNorm (⇑u - a i) p (μ.restrict (B i)) ≤ ENNReal.ofReal ε) :
    TotallyBounded S := by
  refine totallyBounded_of_forall_exists_finite_code fun ε₀ hε₀ ↦ ?_
  have hmt : μ Ω ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hμ
  have hlim : Tendsto (fun ε ↦ (s.card : ℝ≥0∞) * (ENNReal.ofReal ε +
      μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (4 * ε) + ENNReal.ofReal ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.continuous_const_mul hmt
    have h2 := ENNReal.continuous_const_mul (ENNReal.natCast_ne_top s.card)
    have := (h2.comp ((ENNReal.continuous_ofReal.add (h1.comp (ENNReal.continuous_ofReal.comp
      (continuous_const_mul 4)))).add ENNReal.continuous_ofReal)).tendsto 0
    simpa [Function.comp_def] using this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεε₀, hε⟩ := ((hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε₀))).and
    self_mem_nhdsWithin).exists
  obtain ⟨K, δ, hδ, hS⟩ := h ε hε
  -- finite `δ`-nets of the pieces and an `ε`-net of `closedBall 0 K`
  choose t htB htf hcov using fun i : s ↦
    finite_approx_of_totallyBounded (hBt i i.property) δ hδ
  obtain ⟨tF, -, htFf, hFcov⟩ :=
    finite_approx_of_totallyBounded (isCompact_closedBall (0 : F) K).totallyBounded ε hε
  choose a ha using fun u : S ↦ hS u u.property
  have hcode (u : S) (i : s) (y : t i) : ∃ b : tF, dist (a u i y) b < ε := by
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hFcov (mem_closedBall_zero_iff.2
      ((ha u i i.property).2.1 y (htB i y.property))))
    exact ⟨⟨b, hb⟩, hab⟩
  choose code hcode using hcode
  have (i : s) : Finite (t i) := (htf i).to_subtype
  have := htFf.to_subtype
  refine ⟨(i : s) → t i → tF, inferInstance, code, fun u v huv ↦ ?_⟩
  -- two elements with the same code are close on every piece
  have hclose (i) (hi : i ∈ s) (x) (hx : x ∈ B i) : ‖a u i x - a v i x‖ ≤ 4 * ε := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨i, hi⟩ hx)
    have hyB : y ∈ B i := htB ⟨i, hi⟩ hy
    have h3 := hcode u ⟨i, hi⟩ ⟨y, hy⟩
    rw [huv] at h3
    rw [← dist_eq_norm]
    linarith [dist_triangle4 (a u i x) (a u i y) (a v i y) (a v i x),
      dist_triangle_right (a u i y) (a v i y) (code v ⟨i, hi⟩ ⟨y, hy⟩ : F),
      hcode v ⟨i, hi⟩ ⟨y, hy⟩, dist_comm (a v i y) (a v i x),
      (ha u i hi).2.2.1 x hx y hyB hxy, (ha v i hi).2.2.1 x hx y hyB hxy]
  rw [Lp.dist_def]
  refine ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt ?_ hεε₀)
  refine (eLpNorm_restrict_le_sum (ν := μ) s B hΩB _ Fact.out).trans
    ((Finset.sum_le_card_nsmul s _ _ fun i hi ↦ ?_).trans_eq (nsmul_eq_mul _ _))
  refine (eLpNorm_restrict_sub_le_of_norm_sub_le (hBm i hi) (ha u i hi).1 (ha v i hi).1
    (hclose i hi)).trans ?_
  gcongr
  exacts [(ha u i hi).2.2.2, hBΩ i hi, (ha v i hi).2.2.2]

/-- **Discrete Arzelà–Ascoli in `Lᵖ`**: on a totally bounded set `Ω` of finite measure, the
`Lᵖ(Ω)`-classes of a family `S` of functions with values in a proper space which are uniformly
bounded (`‖h x‖ ≤ B`) and uniformly Lipschitz (`dist (h x) (h y) ≤ L dist x y`) on `Ω` form a
totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_ae_eq_of_lipschitzOn {Ω : Set α} (hΩ : TotallyBounded Ω)
    (hΩm : MeasurableSet Ω) (hμ : μ Ω ≠ ∞) {B L : ℝ} (S : Set (α → F))
    (hB : ∀ h ∈ S, ∀ x ∈ Ω, ‖h x‖ ≤ B)
    (hL : ∀ h ∈ S, ∀ x ∈ Ω, ∀ y ∈ Ω, dist (h x) (h y) ≤ L * dist x y) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ h ∈ S, u =ᵐ[μ.restrict Ω] h} := by
  refine totallyBounded_of_forall_exists_equicontinuousOn hμ {()} (B := fun _ ↦ Ω)
    (fun _ _ ↦ hΩm) (fun _ _ ↦ hΩ) (fun _ _ ↦ subset_rfl)
    (fun _ hx ↦ mem_biUnion (Finset.mem_singleton_self ()) hx) fun ε hε ↦
    ⟨B, ε / (|L| + 1), by positivity, ?_⟩
  rintro u ⟨h, hS, hu⟩
  refine ⟨fun _ ↦ h, fun _ _ ↦ ⟨(Lp.aestronglyMeasurable u).congr hu, hB h hS,
    fun x hx y hy hxy ↦ (hL h hS x hx y hy).trans ?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)] at hxy
    nlinarith [le_abs_self L, dist_nonneg (x := x) (y := y)]
  · rw [eLpNorm_congr_ae (hu.sub .rfl)]
    simp

end Discretization

/-! ### The compactness criterion -/

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Compactness criterion in `Lᵖ`**: let `Ω ⊆ E` be bounded and measurable, `r₀ > 0`, and `U` an
open set containing `K = cthickening r₀ Ω`. For `1 ≤ p < ∞`, `F` finite-dimensional and `M : ℝ`,
the `Lᵖ(Ω)`-classes of the functions `ψ ∈ C¹(U; F)` with `‖ψ‖_{Lᵖ(K)} ≤ M` and
`‖Dψ‖_{Lᵖ(K)} ≤ M` (operator norm) form a totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_contDiffOn (hp : p ≠ ∞) {Ω U : Set E}
    (hΩ : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hU : IsOpen U) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hΩU : cthickening r₀ Ω ⊆ U) (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ ψ : E → F, ContDiffOn ℝ 1 ψ U ∧
      eLpNorm ψ p (μ.restrict (cthickening r₀ Ω)) ≤ ENNReal.ofReal M ∧
      eLpNorm (fderiv ℝ ψ) p (μ.restrict (cthickening r₀ Ω)) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] ψ} := by
  set K := cthickening r₀ Ω
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_cthickening hΩ.cthickening
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hμΩ : μ Ω ≠ ∞ := hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hμΩ
  have hp1 : 1 ≤ p := Fact.out
  -- the `L¹` bound of `1_K ψ`
  have hCt : ENNReal.ofReal M * μ K ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2
      (div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp hp1) ENNReal.toReal_nonneg))
        hK.measure_lt_top.ne)
  set C₁ : ℝ := (ENNReal.ofReal M * μ K ^ (1 - 1 / p.toReal)).toReal
  have hL1 (ψ : E → F) (hψ : ContDiffOn ℝ 1 ψ U)
      (hψM : eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M) :
      Integrable (K.indicator ψ) μ ∧ ∫ y, ‖K.indicator ψ y‖ ∂μ ≤ C₁ := by
    have hψc : ContinuousOn ψ K := (hψ.mono hΩU).continuousOn
    have hint : Integrable (K.indicator ψ) μ :=
      (integrable_indicator_iff hKm).2 (hψc.integrableOn_compact hK)
    refine ⟨hint, ?_⟩
    rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict K) hp1
      (hψc.aestronglyMeasurable hKm)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h
    exact ENNReal.toReal_mono hCt (h.trans (by gcongr))
  refine totallyBounded_of_forall_exists_toLp_mem fun ε hε ↦ ?_
  -- mollification at a scale `r ≤ r₀` with `r M ≤ ε`
  obtain ⟨c, hc, hcM⟩ := exists_pos_mul_lt hε |M|
  have hr : 0 < min r₀ c := lt_min hr₀ hc
  let φ : ContDiffBump (0 : E) := ⟨min r₀ c / 2, min r₀ c, half_pos hr, half_lt_self hr⟩
  obtain ⟨Cρ, hCρ⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous
    (φ.continuous_normed (μ := μ))
  have hCρ0 : 0 ≤ Cρ := (norm_nonneg _).trans (hCρ 0)
  obtain ⟨Lρ, hLρ⟩ := (φ.contDiff_normed (μ := μ) (n := 1)).lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport_normed one_ne_zero
  let J (ψ : E → F) : E → F := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ
  have hJ (ψ : E → F) (hψ : ContDiffOn ℝ 1 ψ U)
      (hψM : eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M) (x : E) : ‖J ψ x‖ ≤ Cρ * C₁ :=
    (norm_normed_convolution_le φ (hL1 ψ hψ hψM).1 (fun y ↦ (le_abs_self _).trans (hCρ y)) x).trans
      (mul_le_mul_of_nonneg_left (hL1 ψ hψ hψM).2 hCρ0)
  refine ⟨_, totallyBounded_setOf_ae_eq_of_lipschitzOn (p := p) (μ := μ) (L := Lρ * C₁)
    (hΩ.isCompact_closure.totallyBounded.subset subset_closure) hΩm hμΩ
    (J '' {ψ | ContDiffOn ℝ 1 ψ U ∧ eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M})
    (forall_mem_image.2 fun ψ hψ x _ ↦ hJ ψ hψ.1 hψ.2 x)
    (forall_mem_image.2 fun ψ hψ x _ y _ ↦ ?_), fun u ⟨ψ, hψ, hψM, hDψM, hu⟩ ↦ ?_⟩
  · refine (dist_normed_convolution_le_of_lipschitzWith φ (hL1 ψ hψ.1 hψ.2).1 hLρ x y).trans ?_
    rw [mul_right_comm]
    gcongr
    exact (hL1 ψ hψ.1 hψ.2).2
  have hJm : MemLp (J ψ) p (μ.restrict Ω) := MemLp.of_bound
    (φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
      (hL1 ψ hψ hψM).1.locallyIntegrable).aestronglyMeasurable _ (.of_forall (hJ ψ hψ hψM))
  refine ⟨J ψ, hJm, ⟨_, mem_image_of_mem J ⟨hψ, hψM⟩, hJm.coeFn_toLp⟩, ?_⟩
  rw [eLpNorm_congr_ae (hu.sub .rfl), eLpNorm_sub_comm]
  calc eLpNorm (J ψ - ψ) p (μ.restrict Ω)
      ≤ ENNReal.ofReal (min r₀ c) * eLpNorm (fderiv ℝ ψ) p (μ.restrict K) :=
        eLpNorm_normed_convolution_indicator_sub_le φ hp1 hp hΩm hK
          (cthickening_mono (min_le_left _ _) Ω) hU hΩU hψ
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal |M| := by
        gcongr
        exacts [min_le_right _ _, hDψM.trans (ENNReal.ofReal_le_ofReal (le_abs_self M))]
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hc.le, mul_comm]
        exact ENNReal.ofReal_le_ofReal hcM.le

end Criterion

end PDEResLib
