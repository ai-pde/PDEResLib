import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.TotallyBounded
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Zero

/-!
# The Rellich–Kondrachov theorem on `W₀^{1,p}(Ω; F)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set, `F` a finite-dimensional real normed space and `1 ≤ p < ∞`. Bounded subsets of
`W₀^{1,p}(Ω; F)` are relatively compact in `Lᵖ(Ω; F)`: the inclusion `W₀^{1,p}(Ω; F) → Lᵖ(Ω; F)`
is a compact operator. No regularity of `∂Ω` is needed.

## Main results

* `PDEResLib.totallyBounded_setOf_memWkpZero`: the `Lᵖ(Ω)`-classes of the `f ∈ W₀^{1,p}(Ω; F)` with
  `‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset of `Lᵖ(Ω; F)`.
* `PDEResLib.exists_subseq_tendsto_eLpNorm_of_totallyBounded`: a sequence of functions whose
  `Lᵖ` classes lie in a totally bounded set has a subsequence converging in `Lᵖ`.
* **Sequence form**: `PDEResLib.MemWkpZero.exists_subseq_tendsto_eLpNorm`: a sequence bounded in
  `W₀^{1,p}(Ω; F)` has a subsequence converging in `Lᵖ(Ω; F)`;
  `PDEResLib.MemWkpZero.exists_subseq_tendsto_eLpNorm_of_eLpNorm_le` (for `E` nontrivial): the
  same if only `‖Df‖_{Lᵖ(Ω)}` is bounded (by the Poincaré inequality).
* `PDEResLib.tendsto_of_totallyBounded_of_forall_dual`: in a totally bounded set, weak
  convergence implies norm convergence; hence `PDEResLib.WkpZero.tendsto_toLp_of_forall_dual`: a
  bounded sequence of `W₀^{1,p}(Ω; F)` converging weakly in `Lᵖ(Ω; F)` converges strongly.
* **Operator form** (inner-product space `E`, bundled spaces):
  `PDEResLib.WkpZero.isCompactOperator_toLp`: the inclusion `W₀^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a
  compact operator; `PDEResLib.WkpZero.exists_subseq_tendsto_toLp`: its sequence form; and
  `PDEResLib.HkZero.isCompactOperator_toLpCLM`: the inclusion `H¹₀(Ω; F) → L²(Ω; F)` is compact
  (finite-dimensional inner-product space `F`).

## Implementation notes

* **Proof route.** Test functions are dense in `W₀^{1,p}` by definition (`MemWkpZero`), so it
  suffices that test functions bounded in `W^{1,p}` form a totally bounded subset of `Lᵖ(Ω)`. This
  is the compactness criterion `PDEResLib.totallyBounded_setOf_contDiffOn` (mollification and a
  discrete Arzelà–Ascoli lemma). This route works for every `1 ≤ p < ∞` at once, including
  `p = 1` where `W^{1,p}` is not reflexive and the weak-subsequence route available for `p = 2`
  fails; it uses neither inner products nor coordinates.
* **Finite-dimensional values.** The hypothesis `FiniteDimensional ℝ F` cannot be dropped: for
  infinite-dimensional `F` and an orthonormal (or merely `1`-separated) sequence `eₙ` of `F` and
  `χ ∈ 𝓓(Ω)`, the functions `χ eₙ` are bounded in `W₀^{1,p}(Ω; F)` with no subsequence converging
  in `Lᵖ(Ω; F)`.
* `p = ∞` is excluded, as in the classical theorem (`W₀^{1,∞} ↪ L^∞` is not compact).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Subsequences from total boundedness -/

section Subseq

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : Type*} [NormedAddCommGroup F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A sequence of functions whose `Lᵖ` classes lie in a totally bounded set `S` has a subsequence
converging in `Lᵖ` to some `g ∈ Lᵖ`. -/
theorem exists_subseq_tendsto_eLpNorm_of_totallyBounded [CompleteSpace F]
    {S : Set (Lp F p ν)} (hS : TotallyBounded S) {f : ℕ → α → F} (hf : ∀ n, MemLp (f n) p ν)
    (hfS : ∀ n, (hf n).toLp (f n) ∈ S) :
    ∃ (g : α → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p ν ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p ν) atTop (𝓝 0) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := (hS.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    fun n => subset_closure (hfS n)
  refine ⟨a, φ, hφ, Lp.memLp a, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hf (φ n)).coeFn_toLp] with x hx
  simp [Function.comp_apply, hx]

/-- **Weak and strong convergence in a totally bounded set**: in a real Banach space, a sequence
lying in a totally bounded set and converging to `a` against every continuous linear functional
converges to `a` in norm. -/
theorem tendsto_of_totallyBounded_of_forall_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : Set X} (hS : TotallyBounded S) {u : ℕ → X}
    (hu : ∀ n, u n ∈ S) {a : X}
    (hweak : ∀ ℓ : StrongDual ℝ X, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ a))) :
    Tendsto u atTop (𝓝 a) := by
  have hK : IsCompact (closure S) := hS.closure.isCompact_of_isClosed isClosed_closure
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨b, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n => subset_closure (hu (ns n))
  refine ⟨φ, ?_⟩
  have hb : b = a := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ =>
    tendsto_nhds_unique ((ℓ.continuous.tendsto b).comp hlim)
      ((hweak ℓ).comp (hns.comp hφ.tendsto_atTop))
  rwa [hb] at hlim

end Subseq

/-! ### Total boundedness of bounded subsets of `W₀^{1,p}` -/

section Unbundled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich–Kondrachov on `W₀^{1,p}`, total boundedness**: for `Ω` bounded open, `1 ≤ p < ∞`,
`F` finite-dimensional and `M : ℝ`, the `Lᵖ(Ω)`-classes of the `f ∈ W₀^{1,p}(Ω; F)` with
`‖f‖_{Lᵖ(Ω)} ≤ M` and `‖Df‖_{Lᵖ(Ω)} ≤ M` form a totally bounded subset of `Lᵖ(Ω; F)`. -/
theorem totallyBounded_setOf_memWkpZero (hp : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    (M : ℝ) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkpZero μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f} := by
  have hp1 : 1 ≤ p := Fact.out
  set M' : ℝ := |M| + 1
  have hMM' : ENNReal.ofReal 1 + ENNReal.ofReal M ≤ ENNReal.ofReal M' :=
    calc ENNReal.ofReal 1 + ENNReal.ofReal M ≤ ENNReal.ofReal 1 + ENNReal.ofReal |M| := by
          gcongr; exact le_abs_self M
      _ = ENNReal.ofReal M' := by rw [← ENNReal.ofReal_add zero_le_one (abs_nonneg M), add_comm]
  have hT := totallyBounded_setOf_contDiffOn (μ := μ) (F := F) hp hΩ Ω.isOpen.measurableSet
    isOpen_univ one_pos (subset_univ _) M'
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε => ⟨_, hT, ?_⟩
  rintro u ⟨f, ⟨hW, φ, hφ⟩, hfM, hDfM, hu⟩
  -- convergence of the values and of the differentials of the approximating test functions
  have h0 : Tendsto (fun n => eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_zero_of_ae_le_mul_of_aestronglyMeasurable 1
      (fun n => (φ n).contDiff.continuous.aestronglyMeasurable.sub hW.aestronglyMeasurable)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_iteratedFDeriv_zero_sub_weakIteratedFDeriv_zero, one_mul])
      (hφ 0 (Nat.zero_le 1))
  have h1 := hφ 1 le_rfl
  obtain ⟨n, hn0, hn1⟩ := ((ENNReal.tendsto_nhds_zero.1 h0 (ENNReal.ofReal (min (ε / 2) 1))
    (by simpa using lt_min (half_pos hε) one_pos)).and
    (ENNReal.tendsto_nhds_zero.1 h1 (ENNReal.ofReal 1)
    (by simp))).exists
  have hφc : Continuous (φ n) := (φ n).continuous
  have hsupp : Function.support (φ n) ⊆ Ω := (subset_tsupport _).trans (φ n).tsupport_subset
  have hsupp' : Function.support (fderiv ℝ (φ n)) ⊆ Ω :=
    (support_fderiv_subset ℝ).trans (φ n).tsupport_subset
  have hsK : (Ω : Set E) ⊆ cthickening 1 Ω := self_subset_cthickening _
  have hmem : MemLp (φ n) p (μ.restrict Ω) :=
    hφc.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  refine ⟨hmem.toLp _, ⟨φ n, ((φ n).contDiff.of_le (by simp)).contDiffOn, ?_, ?_,
    hmem.coeFn_toLp⟩, ?_⟩
  · -- the `Lᵖ` bound of `φ n`
    have hm := (φ n).contDiff.continuous.aestronglyMeasurable (μ := μ)
    rw [eLpNorm_restrict_eq_of_support_subset hm (hsupp.trans hsK),
      ← eLpNorm_restrict_eq_of_support_subset hm hsupp]
    calc eLpNorm (φ n) p (μ.restrict Ω)
        = eLpNorm ((fun x => φ n x - f x) + f) p (μ.restrict Ω) := by
          congr 1; funext x; simp
      _ ≤ eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω) + eLpNorm f p (μ.restrict Ω) :=
          eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal M := by
          gcongr
          exact hn0.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      _ ≤ _ := hMM'
  · -- the `Lᵖ` bound of `D (φ n)`
    have hm := ((φ n).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable (μ := μ)
    rw [eLpNorm_restrict_eq_of_support_subset hm (hsupp'.trans hsK),
      ← eLpNorm_restrict_eq_of_support_subset hm hsupp']
    have hD := (hW.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    have hDφ : AEStronglyMeasurable (iteratedFDeriv ℝ 1 (φ n)) (μ.restrict Ω) :=
      ((φ n).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    calc eLpNorm (fderiv ℝ (φ n)) p (μ.restrict Ω)
        = eLpNorm (iteratedFDeriv ℝ 1 (φ n)) p (μ.restrict Ω) :=
          eLpNorm_congr_norm_ae (hm.mono_measure Measure.restrict_le_self) hDφ
            (Eventually.of_forall fun x => (norm_iteratedFDeriv_one _).symm)
      _ ≤ eLpNorm (iteratedFDeriv ℝ 1 (φ n) - weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) +
            eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
          eLpNorm_le_eLpNorm_sub_add hDφ hD hp1
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal M := add_le_add hn1 hDfM
      _ ≤ _ := hMM'
  · -- the distance
    have hae : ⇑u - ⇑(hmem.toLp (φ n)) =ᵐ[μ.restrict Ω] -fun x => φ n x - f x := by
      filter_upwards [hu, hmem.coeFn_toLp] with x h1 h2
      rw [Pi.sub_apply, h1, h2, Pi.neg_apply, neg_sub]
    rw [Lp.dist_def, eLpNorm_congr_ae hae, eLpNorm_neg]
    calc (eLpNorm (fun x => φ n x - f x) p (μ.restrict Ω)).toReal
        ≤ (ENNReal.ofReal (min (ε / 2) 1)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn0
      _ < ε := by
          rw [ENNReal.toReal_ofReal (le_min (half_pos hε).le zero_le_one)]
          linarith [min_le_left (ε / 2) 1]

/-- **Rellich–Kondrachov on `W₀^{1,p}`, sequence form**: for `Ω` bounded open, `1 ≤ p < ∞` and `F`
finite-dimensional, a sequence `fₙ ∈ W₀^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and
`‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)`. -/
theorem MemWkpZero.exists_subseq_tendsto_eLpNorm (hp : p ≠ ∞)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F} (hf : ∀ n, MemWkpZero μ Ω p 1 (f n))
    {M : ℝ} (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ M) (fun n => (hf n).memLp)
    fun n => ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

/-- **Rellich–Kondrachov on `W₀^{1,p}`, sequence form with a gradient bound**: for `E` nontrivial,
`Ω` bounded open, `1 ≤ p < ∞` and `F` finite-dimensional, a sequence `fₙ ∈ W₀^{1,p}(Ω; F)` with
`‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)` (the Poincaré inequality bounds
`‖fₙ‖_{Lᵖ(Ω)}`). -/
theorem MemWkpZero.exists_subseq_tendsto_eLpNorm_of_eLpNorm_le [Nontrivial E] (hp : p ≠ ∞)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F} (hf : ∀ n, MemWkpZero μ Ω p 1 (f n))
    {M : ℝ} (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hP⟩ := exists_eLpNorm_le_of_isBounded (μ := μ) (F := F) hΩ
  set M' := max M (C * M)
  refine MemWkpZero.exists_subseq_tendsto_eLpNorm hp hΩ hf (M := M') (fun n => ?_)
    (fun n => (hDfM n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine (hP p (f n) Fact.out (hf n)).trans ?_
  calc ENNReal.ofReal C * eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω)
      ≤ ENNReal.ofReal C * ENNReal.ofReal M := by gcongr; exact hDfM n
    _ = ENNReal.ofReal (C * M) := (ENNReal.ofReal_mul hC.le).symm
    _ ≤ ENNReal.ofReal M' := ENNReal.ofReal_le_ofReal (le_max_right _ _)

end Unbundled

/-! ### The bundled spaces -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [μ.IsAddHaarMeasure] in
/-- The image of the ball of radius `R` of `W₀^{1,p}(Ω; F)` in `Lᵖ(Ω; F)` lies in the set of
`Lᵖ(Ω)`-classes of the `f ∈ W₀^{1,p}(Ω; F)` with `‖f‖_{Lᵖ}, ‖Df‖_{Lᵖ} ≤ R`. -/
theorem WkpZero.toLp_mem_setOf_memWkpZero {R : ℝ} {u : WkpZero μ Ω p 1 F} (hu : ‖u‖ ≤ R) :
    (u : WkpSpace μ Ω p 1 F).toLp ∈ {v : Lp F p (μ.restrict Ω) | ∃ f : E → F,
      MemWkpZero μ Ω p 1 f ∧ eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal R ∧
      v =ᵐ[μ.restrict Ω] f} := by
  set w : WkpSpace μ Ω p 1 F := u.1
  have hw : ‖w‖ ≤ R := hu
  refine ⟨w, mem_WkpZero_iff.1 u.2, ?_, ?_, EventuallyEq.rfl⟩
  · rw [WkpSpace.coeFn_def, ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_toLp_le w).trans hw)
  · calc eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω)
        ≤ ‖WkpSpace.derivLp 1 le_rfl w‖ₑ := by
          rw [WkpSpace.enorm_derivLp]
          exact eLpNorm_mono (w.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
            fun x => FrobeniusMultilinear.norm_le_norm_toFrobenius _
      _ ≤ ENNReal.ofReal R := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_derivLp_le 1 le_rfl w).trans hw)

/-- **Rellich–Kondrachov on `W₀^{1,p}`, operator form**: for `Ω` bounded open, `1 ≤ p < ∞` and `F`
finite-dimensional, the inclusion `W₀^{1,p}(Ω; F) → Lᵖ(Ω; F)` is a compact operator. -/
theorem WkpZero.isCompactOperator_toLp (hp : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator ((WkpSpace.toLpCLM ℝ μ Ω p 1 F).comp (WkpZero μ Ω p 1 F).subtypeL) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    ((WkpSpace.toLpCLM ℝ μ Ω p 1 F).comp (WkpZero μ Ω p 1 F).subtypeL).toLinearMap one_pos).2 ?_
  refine ((totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ 1).subset ?_).closure
    |>.isCompact_of_isClosed isClosed_closure
  rintro _ ⟨u, hu, rfl⟩
  exact WkpZero.toLp_mem_setOf_memWkpZero (mem_closedBall_zero_iff.1 hu)

/-- **Rellich–Kondrachov on `W₀^{1,p}`, bundled sequence form**: for `Ω` bounded open,
`1 ≤ p < ∞` and `F` finite-dimensional, every bounded sequence of `W₀^{1,p}(Ω; F)` has a
subsequence whose classes converge in `Lᵖ(Ω; F)`. -/
theorem WkpZero.exists_subseq_tendsto_toLp (hp : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpZero μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (a : Lp F p (μ.restrict Ω)), StrictMono φ ∧
      Tendsto (fun n => (u (φ n) : WkpSpace μ Ω p 1 F).toLp) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (((totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ C).closure).isCompact_of_isClosed
      isClosed_closure).tendsto_subseq
      fun n => subset_closure (WkpZero.toLp_mem_setOf_memWkpZero (hC n))
  exact ⟨φ, a, hφ, hlim⟩

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W₀^{1,p}` is strong**: for `Ω` bounded
open, `1 ≤ p < ∞` and `F` finite-dimensional, a bounded sequence of `W₀^{1,p}(Ω; F)` whose classes
converge to `a` weakly in `Lᵖ(Ω; F)` (against every continuous linear functional) converges to `a`
in `Lᵖ(Ω; F)`. -/
theorem WkpZero.tendsto_toLp_of_forall_dual (hp : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpZero μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n => ℓ (u n : WkpSpace μ Ω p 1 F).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n => (u n : WkpSpace μ Ω p 1 F).toLp) atTop (𝓝 a) :=
  tendsto_of_totallyBounded_of_forall_dual
    (totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ C)
    (fun n => WkpZero.toLp_mem_setOf_memWkpZero (hC n)) hweak

end Bundled

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- **Rellich–Kondrachov on `H¹₀`**: for `Ω` bounded open and `F` a finite-dimensional
inner-product space, the inclusion `H¹₀(Ω; F) → L²(Ω; F)` is a compact operator. -/
theorem HkZero.isCompactOperator_toLpCLM (hΩ : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (HkZero.toLpCLM ℝ μ Ω 1 F) :=
  WkpZero.isCompactOperator_toLp (p := 2) ENNReal.ofNat_ne_top hΩ

end Hilbert

end PDEResLib
