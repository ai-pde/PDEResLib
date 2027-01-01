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
  have hp1 : 1 ≤ p := Fact.out
  refine totallyBounded_of_forall_exists_finite_code fun ε₀ hε₀ ↦ ?_
  set m : ℝ := (μ Ω ^ p.toReal⁻¹).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hmt : μ Ω ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hμ
  set N : ℝ := (s.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := ε₀ / (2 * (N * (2 + 4 * m) + 1))
  have hε : 0 < ε := by positivity
  have hNε : N * (2 * ε + 4 * ε * m) < ε₀ := by
    have e : N * (2 * ε + 4 * ε * m) = ε₀ * (N * (2 + 4 * m)) / (2 * (N * (2 + 4 * m) + 1)) := by
      simp only [ε]; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hN (by positivity : (0 : ℝ) ≤ 2 + 4 * m)]
  obtain ⟨K, δ, hδ, hS⟩ := h ε hε
  -- finite `δ`-nets of the pieces and an `ε`-net of `closedBall 0 K`
  have hnet : ∀ i : s, ∃ t ⊆ B i, t.Finite ∧ B i ⊆ ⋃ y ∈ t, ball y δ := fun i ↦
    finite_approx_of_totallyBounded (hBt i i.property) δ hδ
  choose t htB htf hcov using hnet
  obtain ⟨tF, -, htFf, hFcov⟩ :=
    finite_approx_of_totallyBounded (isCompact_closedBall (0 : F) K).totallyBounded ε hε
  choose a ha using fun u : S ↦ hS u u.property
  have hcode : ∀ (u : S) (i : s) (y : t i), ∃ b : tF, dist (a u i y) b < ε := by
    intro u i y
    have hm : a u i y ∈ closedBall (0 : F) K :=
      mem_closedBall_zero_iff.2 ((ha u i i.property).2.1 y (htB i y.property))
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hFcov hm)
    exact ⟨⟨b, hb⟩, hab⟩
  choose code hcode using hcode
  have : ∀ i : s, Finite (t i) := fun i ↦ (htf i).to_subtype
  have := htFf.to_subtype
  refine ⟨(i : s) → t i → tF, inferInstance, code, fun u v huv ↦ ?_⟩
  -- two elements with the same code are close on every piece
  have hclose : ∀ i ∈ s, ∀ x ∈ B i, ‖a u i x - a v i x‖ ≤ 4 * ε := by
    intro i hi x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov ⟨i, hi⟩ hx)
    rw [mem_ball] at hxy
    have hyB : y ∈ B i := htB ⟨i, hi⟩ hy
    have h1 := (ha u i hi).2.2.1 x hx y hyB hxy
    have h2 := (ha v i hi).2.2.1 x hx y hyB hxy
    have h3 := hcode u ⟨i, hi⟩ ⟨y, hy⟩
    have h4 := hcode v ⟨i, hi⟩ ⟨y, hy⟩
    rw [huv] at h3
    rw [← dist_eq_norm]
    calc dist (a u i x) (a v i x)
        ≤ dist (a u i x) (a u i y) + dist (a u i y) (code v ⟨i, hi⟩ ⟨y, hy⟩) +
            dist ((code v ⟨i, hi⟩ ⟨y, hy⟩ : tF) : F) (a v i y) + dist (a v i y) (a v i x) := by
          linarith [dist_triangle (a u i x) (a u i y) (code v ⟨i, hi⟩ ⟨y, hy⟩),
            dist_triangle (a u i x) (code v ⟨i, hi⟩ ⟨y, hy⟩ : F) (a v i y),
            dist_triangle (a u i x) (a v i y) (a v i x)]
      _ ≤ ε + ε + ε + ε := by
          rw [dist_comm ((code v ⟨i, hi⟩ ⟨y, hy⟩ : tF) : F), dist_comm (a v i y) (a v i x)]
          linarith
      _ = 4 * ε := by ring
  set T : ℝ≥0∞ := ENNReal.ofReal ε + μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (4 * ε) +
    ENNReal.ofReal ε
  have hpiece : ∀ i ∈ s, eLpNorm (⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω))) p
      (μ.restrict (B i)) ≤ T := by
    intro i hi
    have hle : μ.restrict (B i) ≤ μ.restrict Ω := Measure.restrict_mono (hBΩ i hi) le_rfl
    have hau := (ha u i hi).1
    have hav := (ha v i hi).1
    have e : ⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω)) =
        (⇑(u : Lp F p (μ.restrict Ω)) - a u i) + ((a u i - a v i) +
          (a v i - ⇑(v : Lp F p (μ.restrict Ω)))) := by abel
    have hmid : eLpNorm (a u i - a v i) p (μ.restrict (B i)) ≤
        μ Ω ^ p.toReal⁻¹ * ENNReal.ofReal (4 * ε) := by
      refine (eLpNorm_le_of_ae_bound (hau.sub hav) (ae_restrict_of_forall_mem (hBm i hi) fun x hx ↦
        hclose i hi x hx)).trans ?_
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono (μ := μ) (hBΩ i hi))
        (inv_nonneg.2 ENNReal.toReal_nonneg)) le_rfl
    have hlast : eLpNorm (a v i - ⇑(v : Lp F p (μ.restrict Ω))) p (μ.restrict (B i)) ≤
        ENNReal.ofReal ε := by
      rw [eLpNorm_sub_comm]; exact (ha v i hi).2.2.2
    rw [e]
    refine (eLpNorm_add_le (μ := μ.restrict (B i)) hp1).trans ?_
    refine (add_le_add (ha u i hi).2.2.2
      (eLpNorm_add_le (μ := μ.restrict (B i)) hp1)).trans ?_
    rw [← add_assoc]
    exact add_le_add (add_le_add le_rfl hmid) hlast
  have hsum := eLpNorm_restrict_le_sum (ν := μ) s B hΩB
    (⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω))) hp1
  have htot := hsum.trans (Finset.sum_le_sum fun i hi ↦
    (hpiece i hi))
  rw [Finset.sum_const, nsmul_eq_mul] at htot
  have hTt : T ≠ ∞ := by finiteness
  rw [Lp.dist_def]
  calc (eLpNorm (⇑(u : Lp F p (μ.restrict Ω)) - ⇑(v : Lp F p (μ.restrict Ω))) p
        (μ.restrict Ω)).toReal
      ≤ ((s.card : ℝ≥0∞) * T).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hTt) htot
    _ = N * (2 * ε + 4 * ε * m) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
        simp only [T]
        rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
          ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity)]
        ring
    _ < ε₀ := hNε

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
  have hμK : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hμΩ : μ Ω ≠ ∞ := (measure_mono (self_subset_cthickening Ω)).trans_lt hK.measure_lt_top |>.ne
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hμΩ
  have hp1 : 1 ≤ p := Fact.out
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε ↦ ?_
  -- the mollification scale
  set r : ℝ := min r₀ (ε / (2 * (|M| + 1)))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrM : r * |M| < ε := by
    have h1 : r * |M| ≤ r * (|M| + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h2 : r * (|M| + 1) ≤ ε / (2 * (|M| + 1)) * (|M| + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 : ε / (2 * (|M| + 1)) * (|M| + 1) = ε / 2 := by field_simp
    linarith
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφr : φ.rOut = r := rfl
  obtain ⟨Cρ, hCρ⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous
    (φ.continuous_normed (μ := μ))
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport_normed (μ := μ))
    (φ.contDiff_normed (n := 1)) one_ne_zero
  -- the `L¹` bound of `1_K ψ`
  set C₁ : ℝ := (ENNReal.ofReal M * μ K ^ (1 - 1 / p.toReal)).toReal
  have hL1 : ∀ ψ : E → F, ContDiffOn ℝ 1 ψ U →
      eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M →
      Integrable (K.indicator ψ) μ ∧ ∫ y, ‖K.indicator ψ y‖ ∂μ ≤ C₁ := by
    intro ψ hψ hψM
    have hψc : ContinuousOn ψ K := (hψ.mono hΩU).continuousOn
    have hint : Integrable (K.indicator ψ) μ :=
      (integrable_indicator_iff hKm).2 (hψc.integrableOn_compact hK)
    refine ⟨hint, ?_⟩
    rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by
        have := ENNReal.toReal_mono hp hp1
        simp only [ENNReal.toReal_one] at this
        rw [sub_nonneg, div_le_one (by linarith)]
        exact this) hμK)) ?_
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict K) hp1
      (hψc.aestronglyMeasurable hKm)
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.toReal_one, div_one] at h
    exact h.trans (by gcongr)
  -- the totally bounded family of mollifications
  set S : Set (E → F) := {h | ∃ ψ : E → F, ContDiffOn ℝ 1 ψ U ∧
    eLpNorm ψ p (μ.restrict K) ≤ ENNReal.ofReal M ∧
    h = φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ}
  have hCρ0 : 0 ≤ Cρ := (norm_nonneg _).trans (hCρ 0)
  have hC₁ : 0 ≤ C₁ := ENNReal.toReal_nonneg
  have hT := totallyBounded_setOf_ae_eq_of_lipschitzOn (p := p) (μ := μ)
    (hΩ.isCompact_closure.totallyBounded.subset subset_closure) hΩm hμΩ S (B := Cρ * C₁)
    (L := Lρ * C₁)
    (fun h ⟨ψ, hψ, hψM, hh⟩ x _ ↦ by
      obtain ⟨hint, hle⟩ := hL1 ψ hψ hψM
      rw [hh]
      exact (norm_normed_convolution_le φ hint (fun y ↦ (le_abs_self _).trans (hCρ y)) x).trans
        (mul_le_mul_of_nonneg_left hle hCρ0))
    (fun h ⟨ψ, hψ, hψM, hh⟩ x _ y _ ↦ by
      obtain ⟨hint, hle⟩ := hL1 ψ hψ hψM
      rw [hh]
      refine (dist_normed_convolution_le_of_lipschitzWith φ hint hLρ x y).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle Lρ.val_nonneg) dist_nonneg)
  refine ⟨_, hT, fun u ⟨ψ, hψ, hψM, hDψM, hu⟩ ↦ ?_⟩
  obtain ⟨hint, -⟩ := hL1 ψ hψ hψM
  set h := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator ψ
  have hhc : Continuous h :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
      hint.locallyIntegrable
  have hhm : MemLp h p (μ.restrict Ω) :=
    MemLp.of_bound hhc.aestronglyMeasurable (Cρ * C₁) (Eventually.of_forall fun x ↦
      (norm_normed_convolution_le φ hint (fun y ↦ (le_abs_self _).trans (hCρ y)) x).trans
        (mul_le_mul_of_nonneg_left (hL1 ψ hψ hψM).2 hCρ0))
  refine ⟨hhm.toLp h, ⟨h, ⟨ψ, hψ, hψM, rfl⟩, hhm.coeFn_toLp⟩, ?_⟩
  have hae : ⇑u - ⇑(hhm.toLp h) =ᵐ[μ.restrict Ω] ψ - h := by
    filter_upwards [hu, hhm.coeFn_toLp] with x h1 h2
    rw [Pi.sub_apply, h1, h2, Pi.sub_apply]
  have hsmooth := eLpNorm_normed_convolution_indicator_sub_le (μ := μ) φ hp1 hp hΩm hK
    (cthickening_mono (min_le_left _ _) Ω) hU hΩU hψ
  rw [hφr] at hsmooth
  rw [Lp.dist_def, eLpNorm_congr_ae hae, eLpNorm_sub_comm]
  calc (eLpNorm (h - ψ) p (μ.restrict Ω)).toReal
      ≤ (ENNReal.ofReal r * ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (hsmooth.trans (by gcongr))
    _ ≤ r * |M| := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal']
        exact mul_le_mul_of_nonneg_left (max_le (le_abs_self M) (abs_nonneg M)) hr.le
    _ < ε := hrM

end Criterion

end PDEResLib
