import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp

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
  obtain ⟨M, hM⟩ := hK.induction_on
    (p := fun t ↦ BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k u y‖) '' (t ∩ U))) (by simp)
    (fun s t hst h ↦ h.mono (image_mono (inter_subset_inter_left U hst)))
    (fun s t hs ht ↦ by rw [union_inter_distrib_right, image_union]; exact hs.union ht)
    fun x hx ↦ by
      obtain ⟨w, hw, p, hp⟩ := contDiffWithinAt_nat.mp (hu x hx)
      rw [insert_eq_of_mem hx] at hw
      have hev := (hp.cont k (by exact_mod_cast hk) x
        (mem_of_mem_nhdsWithin hx hw)).norm.eventually_lt_const (lt_add_one _)
      refine ⟨_, (eventually_eventually_nhdsWithin.2 hw).and (nhdsWithin_le_of_mem hw hev),
        ‖p x k‖ + 1, forall_mem_image.2 fun y ⟨⟨hyw, hy⟩, hyU⟩ ↦ ?_⟩
      have hyw : y ∈ interior w := mem_interior_iff_mem_nhds.2 <| by
        rwa [nhdsWithin_eq_nhds.2 (mem_of_superset (hU.mem_nhds hyU) hUK)] at hyw
      rw [← iteratedFDerivWithin_of_isOpen k isOpen_interior hyw,
        ← (hp.mono interior_subset).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk)
          isOpen_interior.uniqueDiffOn hyw]
      exact hy.le
  exact ⟨M, fun x hx ↦ hM (mem_image_of_mem _ ⟨hUK hx, hx⟩)⟩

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
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUfin
  refine memWkp_of_contDiffOn (hu.mono hUK) fun j hj ↦ ?_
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
