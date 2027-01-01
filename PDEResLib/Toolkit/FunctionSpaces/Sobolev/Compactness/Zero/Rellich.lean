import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Criteria.TotallyBounded
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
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
* **Without boundary conditions**: `PDEResLib.totallyBounded_of_memWkp_of_tight` (sets bounded in
  `W^{1,p}(Ω; F)` whose `Lᵖ` mass does not concentrate at `∂Ω`) and
  `PDEResLib.totallyBounded_setOf_memWkp_of_eLpNorm_le` (sets bounded in `W^{1,p}(Ω; F)` and in
  `L^q(Ω; F)`, `q > p`).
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
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p ν) atTop (𝓝 0) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := (hS.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    fun n ↦ subset_closure (hfS n)
  refine ⟨a, φ, hφ, Lp.memLp a, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(hf (φ n)).coeFn_toLp] with x hx
  simp [Function.comp_apply, hx]

/-- **Weak and strong convergence in a totally bounded set**: in a real Banach space, a sequence
lying in a totally bounded set and converging to `a` against every continuous linear functional
converges to `a` in norm. -/
theorem tendsto_of_totallyBounded_of_forall_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : Set X} (hS : TotallyBounded S) {u : ℕ → X}
    (hu : ∀ n, u n ∈ S) {a : X}
    (hweak : ∀ ℓ : StrongDual ℝ X, Tendsto (fun n ↦ ℓ (u n)) atTop (𝓝 (ℓ a))) :
    Tendsto u atTop (𝓝 a) := by
  have hK : IsCompact (closure S) := hS.closure.isCompact_of_isClosed isClosed_closure
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨b, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n ↦ subset_closure (hu (ns n))
  refine ⟨φ, ?_⟩
  have hb : b = a := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦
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
  have hM : ENNReal.ofReal (1 + ENNReal.ofReal M).toReal = 1 + ENNReal.ofReal M :=
    ENNReal.ofReal_toReal (by finiteness)
  refine totallyBounded_of_forall_exists_toLp_mem fun ε hε ↦
    ⟨_, totallyBounded_setOf_contDiffOn (μ := μ) (F := F) hp hΩ Ω.isOpen.measurableSet isOpen_univ
      one_pos (subset_univ _) (1 + ENNReal.ofReal M).toReal, ?_⟩
  rintro u ⟨f, ⟨hW, φ, hφ⟩, hfM, hDfM, hu⟩
  -- a test function close to `f` in `W^{1,p}(Ω)`
  have h0 := hφ 0 (Nat.zero_le 1)
  have h1 := hφ 1 le_rfl
  simp only [eLpNorm_iteratedFDeriv_zero_sub] at h0
  simp only [eLpNorm_iteratedFDeriv_one_sub] at h1
  obtain ⟨n, hnε, hn0, hn1⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 h0 _ (ENNReal.ofReal_pos.2 hε)).and
      ((ENNReal.tendsto_nhds_zero.1 h0 1 one_pos).and
        (ENNReal.tendsto_nhds_zero.1 h1 1 one_pos))).exists
  have hΩK : (Ω : Set E) ⊆ cthickening 1 Ω := self_subset_cthickening _
  have hφΩ := (φ n).tsupport_subset
  have hmem : MemLp (φ n) p (μ.restrict Ω) :=
    (φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  refine ⟨φ n, hmem, ⟨φ n, ((φ n).contDiff.of_le (by simp)).contDiffOn, ?_, ?_,
    hmem.coeFn_toLp⟩, ?_⟩
  · have hm := (φ n).continuous.aestronglyMeasurable (μ := μ)
    rw [hM, eLpNorm_restrict_eq_of_support_subset hm ((subset_tsupport _).trans (hφΩ.trans hΩK)),
      ← eLpNorm_restrict_eq_of_support_subset hm ((subset_tsupport _).trans hφΩ)]
    exact (eLpNorm_le_eLpNorm_sub_add hp1).trans (add_le_add hn0 hfM)
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [hM, ← eLpNorm_fderiv_restrict_eq_of_tsupport_subset hφΩ]
    exact (eLpNorm_le_eLpNorm_sub_add hp1).trans
      (add_le_add hn1 ((eLpNorm_weakFDeriv f p _).trans_le hDfM))
  · rwa [eLpNorm_congr_ae (hu.sub .rfl), eLpNorm_sub_comm]

/-- **Rellich–Kondrachov from tightness at the boundary**: let `Ω` be bounded and open,
`1 ≤ p < ∞` and `F` finite-dimensional. A set `S ⊆ Lᵖ(Ω; F)` of classes of functions bounded in
`W^{1,p}(Ω; F)` is totally bounded if, for every `ε > 0`, there is a compact `K ⊆ Ω` with
`‖u‖_{Lᵖ(Ω \ K)} ≤ ε` for all `u ∈ S`. No regularity of `∂Ω` is needed. -/
theorem totallyBounded_of_memWkp_of_tight (hp : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    (M : ℝ) {S : Set (Lp F p (μ.restrict Ω))}
    (hS : ∀ u ∈ S, ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f)
    (htight : ∀ ε > 0, ∃ K ⊆ (Ω : Set E), IsCompact K ∧
      ∀ u ∈ S, eLpNorm u p (μ.restrict (Ω \ K)) ≤ ENNReal.ofReal ε) :
    TotallyBounded S := by
  have hp1 : 1 ≤ p := Fact.out
  have hΩm := Ω.isOpen.measurableSet
  refine totallyBounded_of_forall_exists_toLp_mem fun ε hε ↦ ?_
  obtain ⟨K, hKΩ, hK, hKε⟩ := htight ε hε
  -- cut off outside `K`; the products `χ • f` are bounded in `W₀^{1,p}(Ω)`
  obtain ⟨χ, hχ, hχc, hχΩ, hχK, hχI⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK Ω.isOpen hKΩ
  have hχ1 : ContDiffOn ℝ (1 : ℕ) χ Ω := (hχ.of_le (by simp)).contDiffOn
  obtain ⟨A, hA⟩ := exists_bound_iteratedFDeriv (ψ := χ) (k := 1) (S := Ω) fun i _ ↦
    ((hχ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv i)).imp fun _ h x _ ↦ h x
  set M' := ENNReal.ofReal M + ENNReal.ofReal A * ∑ _s : Finset (Fin 1), ENNReal.ofReal M
  have hM' : ENNReal.ofReal M'.toReal = M' := ENNReal.ofReal_toReal <| ENNReal.add_ne_top.2
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top)⟩
  refine ⟨_, totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ M'.toReal, fun u hu ↦ ?_⟩
  obtain ⟨f, hf, hfM, hDfM, huf⟩ := hS u hu
  have hχf := hf.memWkpZero_contDiffOn_smul hp1 hp hχ1 hχc hχΩ
  refine ⟨_, hχf.memLp, ⟨_, hχf, ?_, ?_, hχf.memLp.coeFn_toLp⟩, ?_⟩
  · refine (eLpNorm_mono hχf.memLp.aestronglyMeasurable fun x ↦ ?_).trans
      (hfM.trans (le_self_add.trans hM'.ge))
    rw [norm_smul, Real.norm_of_nonneg (hχI x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
  · refine (hf.eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le hp1 hχ1 hA le_rfl).trans
      (le_trans ?_ (le_add_self.trans hM'.ge))
    gcongr with s
    have hj := card_finset_fin_le sᶜ
    interval_cases (sᶜ).card
    · rw [weakIteratedFDeriv_zero]
      exact (eLpNorm_linearIsometryEquiv_comp
        (continuousMultilinearCurryFin0 ℝ E F).symm _).trans_le hfM
    · exact hDfM
  · calc eLpNorm (⇑u - fun x ↦ χ x • f x) p (μ.restrict Ω)
        ≤ eLpNorm (((Ω : Set E) \ K).indicator u) p (μ.restrict Ω) := by
          refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).sub
            hχf.memLp.aestronglyMeasurable) ?_
          filter_upwards [huf, ae_restrict_mem hΩm] with x hx hxΩ
          rw [Pi.sub_apply, hx]
          by_cases hxK : x ∈ K
          · simp [hxK, hχK hxK]
          · have hsm : f x - χ x • f x = (1 - χ x) • f x := by rw [sub_smul, one_smul]
            rw [indicator_of_mem (⟨hxΩ, hxK⟩ : x ∈ (Ω : Set E) \ K), hx, hsm, norm_smul,
              Real.norm_of_nonneg (sub_nonneg.2 (hχI x).2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχI x).1)
      _ = eLpNorm u p (μ.restrict (Ω \ K)) := by
          have hm := hΩm.diff hK.measurableSet
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,
            Measure.restrict_restrict_of_subset sdiff_subset]
      _ ≤ ENNReal.ofReal ε := hKε u hu

/-- **Rellich–Kondrachov from higher integrability**: for `Ω` bounded and open, `1 ≤ p < ∞`, `F`
finite-dimensional, `q > p` and `C < ∞`, the `Lᵖ(Ω)`-classes of the functions bounded by `M` in
`W^{1,p}(Ω; F)` and by `C` in `L^q(Ω; F)` form a totally bounded subset of `Lᵖ(Ω; F)`. No
regularity of `∂Ω` is needed. -/
theorem totallyBounded_setOf_memWkp_of_eLpNorm_le (hp : p ≠ ∞)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (M : ℝ) {q : ℝ≥0∞} (hpq : p < q) {C : ℝ≥0∞}
    (hC : C ≠ ∞) :
    TotallyBounded {u : Lp F p (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω p 1 f ∧
      eLpNorm f p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm f q (μ.restrict Ω) ≤ C ∧ u =ᵐ[μ.restrict Ω] f} := by
  refine totallyBounded_of_memWkp_of_tight hp hΩ M
    (fun u ⟨f, hf, h1, h2, _, hu⟩ ↦ ⟨f, hf, h1, h2, hu⟩) fun ε hε ↦ ?_
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  set a := 1 / p.toReal - 1 / q.toReal
  have ha : 0 < a := by
    rcases eq_or_ne q ∞ with rfl | hq
    · simpa [a] using hp0
    · exact sub_pos.2 (one_div_lt_one_div_of_lt hp0 ((ENNReal.toReal_lt_toReal hp hq).2 hpq))
  -- by Hölder, the `Lᵖ` norm on `Ω \ K` is at most `C μ(Ω \ K)^a`
  have hlim : Tendsto (fun t : ℝ≥0∞ ↦ C * t ^ a) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos ha] using
      ((ENNReal.continuous_const_mul hC).comp (ENNReal.continuous_rpow_const (y := a))).tendsto 0
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis.eventually_iff.1
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
  obtain ⟨K, hKΩ, hK, hKδ⟩ := Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt (μ := μ)
    hΩ.measure_lt_top.ne hδ.ne'
  refine ⟨K, hKΩ, hK, fun u ⟨f, hf, _, _, hq, hu⟩ ↦ ?_⟩
  have hsub : μ.restrict (Ω \ K) ≤ μ.restrict Ω := Measure.restrict_mono sdiff_subset le_rfl
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le
    (hf.memLp.aestronglyMeasurable.mono_measure hsub)
  rw [Measure.restrict_apply_univ] at h
  rw [eLpNorm_congr_ae (hu.filter_mono (ae_mono hsub))]
  exact h.trans ((mul_le_mul_left ((eLpNorm_mono_measure f hsub).trans hq) _).trans (hδε hKδ).le)

/-- **Rellich–Kondrachov on `W₀^{1,p}`, sequence form**: for `Ω` bounded open, `1 ≤ p < ∞` and `F`
finite-dimensional, a sequence `fₙ ∈ W₀^{1,p}(Ω; F)` with `‖fₙ‖_{Lᵖ(Ω)} ≤ M` and
`‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)`. -/
theorem MemWkpZero.exists_subseq_tendsto_eLpNorm (hp : p ≠ ∞)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F} (hf : ∀ n, MemWkpZero μ Ω p 1 (f n))
    {M : ℝ} (hfM : ∀ n, eLpNorm (f n) p (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_of_totallyBounded
    (totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ M) (fun n ↦ (hf n).memLp)
    fun n ↦ ⟨f n, hf n, hfM n, hDfM n, (hf n).memLp.coeFn_toLp⟩

/-- **Rellich–Kondrachov on `W₀^{1,p}`, sequence form with a gradient bound**: for `E` nontrivial,
`Ω` bounded open, `1 ≤ p < ∞` and `F` finite-dimensional, a sequence `fₙ ∈ W₀^{1,p}(Ω; F)` with
`‖Dfₙ‖_{Lᵖ(Ω)} ≤ M` has a subsequence converging in `Lᵖ(Ω; F)` (the Poincaré inequality bounds
`‖fₙ‖_{Lᵖ(Ω)}`). -/
theorem MemWkpZero.exists_subseq_tendsto_eLpNorm_of_eLpNorm_le [Nontrivial E] (hp : p ≠ ∞)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {f : ℕ → E → F} (hf : ∀ n, MemWkpZero μ Ω p 1 (f n))
    {M : ℝ} (hDfM : ∀ n, eLpNorm (weakIteratedFDeriv μ Ω 1 (f n)) p (μ.restrict Ω) ≤
      ENNReal.ofReal M) :
    ∃ (g : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemLp g p (μ.restrict Ω) ∧
      Tendsto (fun n ↦ eLpNorm (f (φ n) - g) p (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hP⟩ := exists_eLpNorm_le_of_isBounded (μ := μ) (F := F) hΩ
  set M' := max M (C * M)
  refine MemWkpZero.exists_subseq_tendsto_eLpNorm hp hΩ hf (M := M') (fun n ↦ ?_)
    (fun n ↦ (hDfM n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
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
  set w : WkpSpace μ Ω p 1 F := u.val
  have hw : ‖w‖ ≤ R := hu
  refine ⟨w, mem_WkpZero_iff.1 u.property, ?_, ?_, EventuallyEq.rfl⟩
  · rw [WkpSpace.coeFn_def, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((WkpSpace.norm_toLp_le w).trans hw)
  · calc eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω)
        ≤ ‖WkpSpace.derivLp 1 le_rfl w‖ₑ := by
          rw [WkpSpace.enorm_derivLp]
          exact eLpNorm_mono (w.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
            fun x ↦ FrobeniusMultilinear.norm_le_norm_toFrobenius _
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
      Tendsto (fun n ↦ (u (φ n) : WkpSpace μ Ω p 1 F).toLp) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (((totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ C).closure).isCompact_of_isClosed
      isClosed_closure).tendsto_subseq
      fun n ↦ subset_closure (WkpZero.toLp_mem_setOf_memWkpZero (hC n))
  exact ⟨φ, a, hφ, hlim⟩

/-- **Weak convergence in `Lᵖ` of a bounded sequence of `W₀^{1,p}` is strong**: for `Ω` bounded
open, `1 ≤ p < ∞` and `F` finite-dimensional, a bounded sequence of `W₀^{1,p}(Ω; F)` whose classes
converge to `a` weakly in `Lᵖ(Ω; F)` (against every continuous linear functional) converges to `a`
in `Lᵖ(Ω; F)`. -/
theorem WkpZero.tendsto_toLp_of_forall_dual (hp : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : ℕ → WkpZero μ Ω p 1 F) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) (a : Lp F p (μ.restrict Ω))
    (hweak : ∀ ℓ : StrongDual ℝ (Lp F p (μ.restrict Ω)),
      Tendsto (fun n ↦ ℓ (u n : WkpSpace μ Ω p 1 F).toLp) atTop (𝓝 (ℓ a))) :
    Tendsto (fun n ↦ (u n : WkpSpace μ Ω p 1 F).toLp) atTop (𝓝 a) :=
  tendsto_of_totallyBounded_of_forall_dual
    (totallyBounded_setOf_memWkpZero (μ := μ) (F := F) hp hΩ C)
    (fun n ↦ WkpZero.toLp_mem_setOf_memWkpZero (hC n)) hweak

end Bundled

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- **Rellich–Kondrachov on `H¹₀`**: for `Ω` bounded open and `F` a finite-dimensional
inner-product space, the inclusion `H¹₀(Ω; F) → L²(Ω; F)` is a compact operator. -/
theorem HkZero.isCompactOperator_toLpCLM (hΩ : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (HkZero.toLpCLM ℝ μ Ω 1 F) :=
  WkpZero.isCompactOperator_toLp (p := 2) ENNReal.ofNat_ne_top hΩ

end Hilbert

end PDEResLib
