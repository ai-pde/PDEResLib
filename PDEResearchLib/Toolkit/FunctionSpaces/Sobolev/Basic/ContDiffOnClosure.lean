import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp

/-!
# Functions of class `Cⁿ(Ū)`

Let `U` be an open subset of a real normed space `E` and `u` a function of class `Cⁿ` on a compact
set `K ⊇ U`, typically `K = Ū` (Evans's `Cⁿ(Ū)`: `u` is `Cⁿ` on `U` and its derivatives up to
order `n` extend continuously to `Ū`; nothing is assumed off `K`). Then the classical derivatives
of `u` up to order `n` are bounded on `U`, and `u ∈ W^{n,p}(U)` for every `p`.

## Main results

* `PDEResLib.exists_norm_iteratedFDeriv_le_of_contDiffOn_of_isCompact` and
  `PDEResLib.exists_norm_iteratedFDeriv_le_of_contDiffOn_closure`: `‖D^k u‖ ≤ M` on `U` for every
  `k ≤ n`.
* `PDEResLib.memWkp_of_contDiffOn_closure`: `u ∈ Cⁿ(Ū)` with `Ū` compact lies in `W^{n,p}(U)` for
  every `p` (for an additive Haar measure), with weak
  differentials the classical ones (`PDEResLib.weakIteratedFDeriv_ae_eq_iteratedFDeriv`).

## Implementation notes

* `ContDiffOn ℝ n u K` only constrains `u` on `K`; the derivatives `iteratedFDeriv ℝ k u` are the
  derivatives of `u` at interior points, so the bounds are stated on the open set `U`. Near a
  point `x ∈ K` the Taylor series given by `ContDiffWithinAt` is continuous, hence bounded, and it
  agrees with `iteratedFDeriv ℝ k u` on `U`; compactness of `K` makes the local bounds uniform.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ContDiff

noncomputable section

namespace PDEResLib

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Derivatives of a `Cⁿ` function on a compact set are bounded**: if `u` is `Cⁿ` on a compact
set `K` containing the open set `U`, then `iteratedFDeriv ℝ k u` is bounded on `U` for every
`k ≤ n`. -/
theorem exists_norm_iteratedFDeriv_le_of_contDiffOn_of_isCompact {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hUK : U ⊆ K) {u : E → F} {n : ℕ} (hu : ContDiffOn ℝ n u K) {k : ℕ}
    (hk : k ≤ n) : ∃ M : ℝ, ∀ x ∈ U, ‖iteratedFDeriv ℝ k u x‖ ≤ M := by
  have key : ∀ x ∈ K, ∃ t ∈ 𝓝[K] x, ∃ M : ℝ, ∀ y ∈ t ∩ U, ‖iteratedFDeriv ℝ k u y‖ ≤ M := by
    intro x hx
    obtain ⟨w, hw, p, hp⟩ := contDiffWithinAt_nat.mp (hu x hx)
    rw [insert_eq_of_mem hx] at hw
    have hxw : x ∈ w := mem_of_mem_nhdsWithin hx hw
    have hcont : ContinuousWithinAt (fun y => p y k) w x :=
      hp.cont k (by exact_mod_cast hk) x hxw
    have hev : ∀ᶠ y in 𝓝[w] x, ‖p y k‖ < ‖p x k‖ + 1 :=
      hcont.norm.eventually (gt_mem_nhds (lt_add_one _))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hev
    obtain ⟨W, hWo, hxW, hWw⟩ := mem_nhdsWithin.mp hw
    refine ⟨V ∩ W, mem_nhdsWithin_of_mem_nhds ((hVo.inter hWo).mem_nhds ⟨hxV, hxW⟩),
      ‖p x k‖ + 1, fun y hy => ?_⟩
    have hyw : y ∈ w := hWw ⟨hy.1.2, hUK hy.2⟩
    have hO : IsOpen (V ∩ W ∩ U) := (hVo.inter hWo).inter hU
    have hOw : V ∩ W ∩ U ⊆ w := fun z hz => hWw ⟨hz.1.2, hUK hz.2⟩
    have heq : p y k = iteratedFDeriv ℝ k u y := by
      rw [(hp.mono hOw).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk)
        hO.uniqueDiffOn hy, iteratedFDerivWithin_of_isOpen k hO hy]
    rw [← heq]
    exact (hVsub hy.1.1 hyw).le
  obtain ⟨M, hM⟩ := hK.induction_on
    (p := fun t => ∃ M : ℝ, ∀ y ∈ t ∩ U, ‖iteratedFDeriv ℝ k u y‖ ≤ M)
    ⟨0, fun y hy => absurd hy.1 (notMem_empty y)⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun y hy => hM y ⟨hst hy.1, hy.2⟩⟩)
    (fun s t ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ => ⟨max M₁ M₂, fun y hy => by
      rcases hy.1 with h | h
      · exact (h₁ y ⟨h, hy.2⟩).trans (le_max_left _ _)
      · exact (h₂ y ⟨h, hy.2⟩).trans (le_max_right _ _)⟩)
    key
  exact ⟨M, fun x hx => hM x ⟨hUK hx, hx⟩⟩

/-- **Derivatives of `u ∈ Cⁿ(Ū)` are bounded on `U`**: if `U` is open, `Ū` is compact and `u` is
`Cⁿ` on `Ū`, then `iteratedFDeriv ℝ k u` is bounded on `U` for every `k ≤ n`. -/
theorem exists_norm_iteratedFDeriv_le_of_contDiffOn_closure {U : Set E} (hU : IsOpen U)
    (hc : IsCompact (closure U)) {u : E → F} {n : ℕ} (hu : ContDiffOn ℝ n u (closure U)) {k : ℕ}
    (hk : k ≤ n) : ∃ M : ℝ, ∀ x ∈ U, ‖iteratedFDeriv ℝ k u x‖ ≤ M :=
  exists_norm_iteratedFDeriv_le_of_contDiffOn_of_isCompact hU hc subset_closure hu hk

end Bounded

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **`Cⁿ(Ū) ⊆ W^{n,p}(U)`**: if `u` is `Cⁿ` on a compact set `K ⊇ U` (e.g. `K = Ū`), then
`u ∈ W^{n,p}(U)` for every `p`. -/
theorem memWkp_of_contDiffOn_of_isCompact_superset {U : Opens E} {K : Set E} (hK : IsCompact K)
    (hUK : (U : Set E) ⊆ K) {u : E → F} {n : ℕ} (hu : ContDiffOn ℝ n u K) {p : ℝ≥0∞} :
    MemWkp μ U p n u := by
  have hUfin : μ U ≠ ⊤ := (measure_mono hUK).trans_lt hK.measure_lt_top |>.ne
  haveI : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUfin
  refine memWkp_of_contDiffOn (hu.mono hUK) fun j hj => ?_
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_le_of_contDiffOn_of_isCompact U.isOpen hK hUK hu hj
  exact MemLp.of_bound ((ContinuousOn.continuousOn_iteratedFDeriv (hu.mono hUK) U.isOpen
    (by exact_mod_cast hj)).aestronglyMeasurable U.isOpen.measurableSet) M
    (ae_restrict_of_forall_mem U.isOpen.measurableSet hM)

/-- **`Cⁿ(Ū) ⊆ W^{n,p}(U)`** for `Ū` compact, every `p`; the weak differentials are the classical
ones (`weakIteratedFDeriv_ae_eq_iteratedFDeriv`). -/
theorem memWkp_of_contDiffOn_closure {U : Opens E} (hc : IsCompact (closure (U : Set E)))
    {u : E → F} {n : ℕ} (hu : ContDiffOn ℝ n u (closure U)) {p : ℝ≥0∞} : MemWkp μ U p n u :=
  memWkp_of_contDiffOn_of_isCompact_superset hc subset_closure hu

end Sobolev

end PDEResLib
