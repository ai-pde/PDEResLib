import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Smooth
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Lipschitz.Rellich
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.Rellich

/-!
# Compactness of `BV` in `L¹`

Let `Ω` be a bounded open set which has Lipschitz boundary or is convex, and `F`
finite-dimensional. Then bounded subsets of `BV(Ω; F)` are relatively compact in `L¹(Ω; F)`
(Evans–Gariepy §5.2, Theorem 4).

## Main results

* `PDEResLib.totallyBounded_setOf_memBV_of_memWkp`: on **any** open set `Ω` for which bounded
  subsets of `W^{1,1}(Ω; F)` are totally bounded in `L¹(Ω; F)`, so are bounded subsets of
  `BV(Ω; F)`.
* `PDEResLib.totallyBounded_setOf_memBV_of_hasLipschitzBoundary`,
  `PDEResLib.totallyBounded_setOf_memBV_of_convex`: total boundedness on the two classes of domains.
* `PDEResLib.MemBV.exists_subseq_tendsto_of_hasLipschitzBoundary`,
  `PDEResLib.MemBV.exists_subseq_tendsto_of_convex`: **sequence form**. The limit is in `BV(Ω; F)`,
  with the same bound on the variation.
* `PDEResLib.BVSpace.isCompactOperator_toLpL_of_hasLipschitzBoundary`,
  `PDEResLib.BVSpace.isCompactOperator_toLpL_of_convex`: **operator form**: the inclusion
  `BV(Ω; F) → L¹(Ω; F)` is a compact operator.

## Proof

By smooth approximation with convergence of the variation (`Approximation/Smooth.lean`), every
`u ∈ BV(Ω; F)` is a limit in `L¹(Ω)` of functions of `W^{1,1}(Ω; F)` whose norms are at most that of
`u`, up to a small error. So the bounded set of `BV` is approximated in `L¹` to every precision by a
bounded set of `W^{1,1}`, which is totally bounded by the Rellich–Kondrachov theorem.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- For `g ∈ W^{1,1}(Ω)`, the `L¹` norm of the weak differential in the operator norm is at most the
variation. -/
theorem MemWkp.eLpNorm_weakIteratedFDeriv_one_le_variation {g : E → F} (hg : MemWkp μ Ω 1 1 g) :
    eLpNorm (weakIteratedFDeriv μ Ω 1 g) 1 (μ.restrict Ω) ≤ variation μ Ω g := by
  have hD := hg.hasWeakFDeriv_weakFDeriv le_rfl
  rw [← eLpNorm_weakFDeriv, eLpNorm_one_eq_lintegral_eNorm
    (hg.memLp_weakFDeriv le_rfl).aestronglyMeasurable, hD.variation_eq]
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
  simpa using HSHom.norm_eval_le v (HSHom.ofCLM E F (weakFDeriv μ Ω g x))

/-! ### The general criterion -/

/-- **Compactness of `BV` from compactness of `W^{1,1}`**: if bounded subsets of `W^{1,1}(Ω; F)` are
totally bounded in `L¹(Ω; F)`, so are bounded subsets of `BV(Ω; F)`. -/
theorem totallyBounded_setOf_memBV_of_memWkp
    (h : ∀ M : ℝ, TotallyBounded {u : Lp F 1 (μ.restrict Ω) | ∃ f : E → F, MemWkp μ Ω 1 1 f ∧
      eLpNorm f 1 (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      eLpNorm (weakIteratedFDeriv μ Ω 1 f) 1 (μ.restrict Ω) ≤ ENNReal.ofReal M ∧
      u =ᵐ[μ.restrict Ω] f}) (M : ℝ) :
    TotallyBounded {u : Lp F 1 (μ.restrict Ω) | MemBV μ Ω u ∧
      eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal M ∧ variation μ Ω u ≤ ENNReal.ofReal M} := by
  refine totallyBounded_of_forall_exists_dist_lt fun ε hε ↦ ⟨_, h (max M 0 + 1), ?_⟩
  rintro u ⟨hu, hu1, huV⟩
  obtain ⟨g, -, hgW, hg1, hgV⟩ := hu.exists_memWkp_tendsto_variation
  have hM : ENNReal.ofReal M < ENNReal.ofReal (max M 0 + 1) :=
    (ENNReal.ofReal_le_ofReal (le_max_left M 0)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨n, hn1, hnV⟩ := ((hg1.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).and
    (hgV.eventually_lt_const (huV.trans_lt hM))).exists
  have hgn := (hgW n).memLp
  refine ⟨hgn.toLp (g n), ⟨g n, hgW n, ?_,
    (hgW n).eLpNorm_weakIteratedFDeriv_one_le_variation.trans hnV.le, hgn.coeFn_toLp⟩, ?_⟩
  · calc eLpNorm (g n) 1 (μ.restrict Ω)
        = eLpNorm ((g n - (u : E → F)) + (u : E → F)) 1 (μ.restrict Ω) := by rw [sub_add_cancel]
      _ ≤ eLpNorm (g n - (u : E → F)) 1 (μ.restrict Ω) + eLpNorm u 1 (μ.restrict Ω) :=
          eLpNorm_add_le le_rfl
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (max M 0) := add_le_add
          (hn1.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
          (hu1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = ENNReal.ofReal (max M 0 + 1) := by
          rw [← ENNReal.ofReal_add zero_le_one (le_max_right _ _), add_comm]
  · rw [dist_comm, Lp.dist_def]
    have e : eLpNorm (hgn.toLp (g n) - u : E → F) 1 (μ.restrict Ω) =
        eLpNorm (g n - (u : E → F)) 1 (μ.restrict Ω) :=
      eLpNorm_congr_ae (hgn.coeFn_toLp.sub (EventuallyEq.refl _ _))
    rw [e]
    exact (ENNReal.toReal_lt_of_lt_ofReal hn1).trans_le (min_le_left _ _)

omit [μ.IsAddHaarMeasure] in
/-- Sequence form of the criterion: a sequence bounded in `BV(Ω; F)` has a subsequence converging in
`L¹(Ω; F)` to a function of `BV(Ω; F)`, with the same bound on the variation. -/
theorem MemBV.exists_subseq_tendsto_of_totallyBounded {M : ℝ}
    (h : TotallyBounded {u : Lp F 1 (μ.restrict Ω) | MemBV μ Ω u ∧
      eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal M ∧ variation μ Ω u ≤ ENNReal.ofReal M})
    {w : ℕ → E → F} (hw : ∀ n, MemBV μ Ω (w n))
    (hw1 : ∀ n, eLpNorm (w n) 1 (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hwV : ∀ n, variation μ Ω (w n) ≤ ENNReal.ofReal M) :
    ∃ (u : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemBV μ Ω u ∧
      variation μ Ω u ≤ ENNReal.ofReal M ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨u, φ, hφ, hu, hlim⟩ := exists_subseq_tendsto_eLpNorm_of_totallyBounded h
    (fun n ↦ (hw n).memLp) fun n ↦ by
      have e := (hw n).memLp.coeFn_toLp
      exact ⟨(hw n).congr_ae e.symm, (eLpNorm_congr_ae e).trans_le (hw1 n),
        (variation_congr_ae e).trans_le (hwV n)⟩
  obtain ⟨h1, h2⟩ := MemBV.of_tendsto ENNReal.ofReal_ne_top (fun n ↦ hw (φ n))
    (.of_forall fun n ↦ hwV (φ n)) hu hlim
  exact ⟨u, φ, hφ, h1, h2, hlim⟩

omit [μ.IsAddHaarMeasure] in
/-- Operator form of the criterion: the inclusion `BV(Ω; F) → L¹(Ω; F)` is compact. -/
theorem BVSpace.isCompactOperator_toLpL_of_totallyBounded
    (h : TotallyBounded {u : Lp F 1 (μ.restrict Ω) | MemBV μ Ω u ∧
      eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal 1 ∧ variation μ Ω u ≤ ENNReal.ofReal 1}) :
    IsCompactOperator (BVSpace.toLpL μ Ω F) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ one_pos,
    (h.subset ?_).closure.isCompact_of_isClosed isClosed_closure⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := by simpa using hf
  refine ⟨f.memBV, ?_, (f.variation_le_ofReal_norm).trans (ENNReal.ofReal_le_ofReal hf1)⟩
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (BVSpace.toLpL μ Ω F f))]
  exact ENNReal.ofReal_le_ofReal ((BVSpace.norm_toLpₗ_le f).trans hf1)

/-! ### Bounded Lipschitz domains -/

/-- **Bounded subsets of `BV(Ω; F)` are totally bounded in `L¹(Ω; F)`**, for `Ω` bounded with
Lipschitz boundary. -/
theorem totallyBounded_setOf_memBV_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F 1 (μ.restrict Ω) | MemBV μ Ω u ∧
      eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal M ∧ variation μ Ω u ≤ ENNReal.ofReal M} :=
  totallyBounded_setOf_memBV_of_memWkp
    (totallyBounded_setOf_memWkp_of_hasLipschitzBoundary hL hΩb) M

/-- **Compactness of `BV` on bounded Lipschitz domains**: a sequence with `‖wₙ‖_{L¹(Ω)} ≤ M` and
`|Dwₙ|(Ω) ≤ M` has a subsequence converging in `L¹(Ω; F)` to some `u ∈ BV(Ω; F)` with
`|Du|(Ω) ≤ M`. -/
theorem MemBV.exists_subseq_tendsto_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E))
    {w : ℕ → E → F} (hw : ∀ n, MemBV μ Ω (w n)) {M : ℝ}
    (hw1 : ∀ n, eLpNorm (w n) 1 (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hwV : ∀ n, variation μ Ω (w n) ≤ ENNReal.ofReal M) :
    ∃ (u : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemBV μ Ω u ∧
      variation μ Ω u ≤ ENNReal.ofReal M ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0) :=
  MemBV.exists_subseq_tendsto_of_totallyBounded
    (totallyBounded_setOf_memBV_of_hasLipschitzBoundary hL hΩb M) hw hw1 hwV

/-- **The inclusion `BV(Ω; F) → L¹(Ω; F)` is compact** for `Ω` bounded with Lipschitz boundary. -/
theorem BVSpace.isCompactOperator_toLpL_of_hasLipschitzBoundary
    (hL : HasLipschitzBoundary (Ω : Set E)) (hΩb : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (BVSpace.toLpL μ Ω F) :=
  BVSpace.isCompactOperator_toLpL_of_totallyBounded
    (totallyBounded_setOf_memBV_of_hasLipschitzBoundary hL hΩb 1)

/-! ### Bounded convex domains -/

/-- Bounded subsets of `BV(Ω; F)` are totally bounded in `L¹(Ω; F)`, for `Ω` bounded and convex. -/
theorem totallyBounded_setOf_memBV_of_convex (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) (M : ℝ) :
    TotallyBounded {u : Lp F 1 (μ.restrict Ω) | MemBV μ Ω u ∧
      eLpNorm u 1 (μ.restrict Ω) ≤ ENNReal.ofReal M ∧ variation μ Ω u ≤ ENNReal.ofReal M} :=
  totallyBounded_setOf_memBV_of_memWkp
    (totallyBounded_setOf_memWkp_of_convex ENNReal.one_ne_top hΩc hΩb) M

/-- **Compactness of `BV` on bounded convex domains**, sequence form. -/
theorem MemBV.exists_subseq_tendsto_of_convex (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) {w : ℕ → E → F} (hw : ∀ n, MemBV μ Ω (w n)) {M : ℝ}
    (hw1 : ∀ n, eLpNorm (w n) 1 (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hwV : ∀ n, variation μ Ω (w n) ≤ ENNReal.ofReal M) :
    ∃ (u : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ MemBV μ Ω u ∧
      variation μ Ω u ≤ ENNReal.ofReal M ∧
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0) :=
  MemBV.exists_subseq_tendsto_of_totallyBounded
    (totallyBounded_setOf_memBV_of_convex hΩc hΩb M) hw hw1 hwV

/-- The inclusion `BV(Ω; F) → L¹(Ω; F)` is compact for `Ω` bounded and convex. -/
theorem BVSpace.isCompactOperator_toLpL_of_convex (hΩc : Convex ℝ (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) : IsCompactOperator (BVSpace.toLpL μ Ω F) :=
  BVSpace.isCompactOperator_toLpL_of_totallyBounded
    (totallyBounded_setOf_memBV_of_convex hΩc hΩb 1)

end PDEResLib
