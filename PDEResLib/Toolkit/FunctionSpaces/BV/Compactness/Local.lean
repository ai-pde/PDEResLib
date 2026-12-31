import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Rellich

/-!
# Local compactness of `BV` on an arbitrary open set

Let `Ω` be any open set and `wₙ` a sequence which is bounded in `BV(V; F)` for every open `V` with
compact closure in `Ω`. Then a subsequence converges in `L¹_loc(Ω; F)`
(`PDEResLib.exists_subseq_tendsto_of_forall_variation_le`). This is Helly's selection theorem in
several variables. By lower semicontinuity the limit satisfies `|Du|(V) ≤ lim inf |Dwₙ|(V)` for
every open `V ⊆ Ω`.

## Proof

Cover `Ω` by countably many balls `B j` with closure in `Ω`. On each ball the sequence lies in a
compact subset of `L¹(B j; F)`, so the sequence of all restrictions lies in a compact subset of the
countable product of the spaces `L¹(B j; F)`, and one subsequence converges on all balls. The limits
agree a.e. on the overlaps, and a compact subset of `Ω` is covered by finitely many balls.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Metric
open scoped ENNReal

noncomputable section

namespace PDEResLib

section Glue

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F]

/-- The `L¹` seminorm on a finite union is at most the sum of the `L¹` seminorms. -/
private theorem eLpNorm_one_restrict_biUnion_le {ι : Type*} (s : Finset ι) (B : ι → Set α)
    (f : α → F) : eLpNorm f 1 (ν.restrict (⋃ j ∈ s, B j)) ≤
      ∑ j ∈ s, eLpNorm f 1 (ν.restrict (B j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    refine (eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)).trans ?_
    rw [eLpNorm_one_add_measure]
    gcongr

/-- Two limits in `L¹` of the same sequence on sets `A` and `B` agree a.e. on `A ∩ B`. -/
private theorem ae_eq_of_tendsto_eLpNorm {A B : Set α} {w : ℕ → α → F} {f g : α → F}
    (hf : Tendsto (fun n ↦ eLpNorm (w n - f) 1 (ν.restrict A)) atTop (𝓝 0))
    (hg : Tendsto (fun n ↦ eLpNorm (w n - g) 1 (ν.restrict B)) atTop (𝓝 0)) :
    f =ᵐ[ν.restrict (A ∩ B)] g := by
  have h0 : eLpNorm (f - g) 1 (ν.restrict (A ∩ B)) ≤ 0 := by
    refine ge_of_tendsto' (by simpa using hf.add hg) fun n ↦ ?_
    have e : f - g = (f - w n) + (w n - g) := by abel
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_sub_comm]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    · exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).1 (le_antisymm h0 zero_le)] with x hx
  exact sub_eq_zero.1 hx

/-- **Gluing** of `L¹` limits along a countable family of sets. -/
private theorem exists_glue {B : ℕ → Set α} (hB : ∀ j, MeasurableSet (B j)) {w : ℕ → α → F}
    {g : ℕ → α → F}
    (hg : ∀ j, Tendsto (fun n ↦ eLpNorm (w n - g j) 1 (ν.restrict (B j))) atTop (𝓝 0)) :
    ∃ u : α → F, ∀ j, u =ᵐ[ν.restrict (B j)] g j := by
  classical
  refine ⟨fun x ↦ if h : ∃ j, x ∈ B j then g (Nat.find h) x else 0, fun j ↦ ?_⟩
  have hall : ∀ᵐ x ∂ν.restrict (B j), ∀ i, x ∈ B i → g i x = g j x := by
    refine ae_all_iff.2 fun i ↦ ?_
    have := ae_eq_of_tendsto_eLpNorm (hg i) (hg j)
    rw [EventuallyEq, ← Measure.restrict_restrict (hB i), ae_restrict_iff' (hB i)] at this
    exact this
  filter_upwards [hall, ae_restrict_mem (hB j)] with x hx hxj
  have h : ∃ j, x ∈ B j := ⟨j, hxj⟩
  rw [dite_eq_left h]
  exact hx _ (Nat.find_spec h)

end Glue

/-- An open set is covered by countably many bounded convex open sets with closure in it. -/
private theorem exists_countable_cover_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) :
    ∃ B : ℕ → Opens E, (∀ j, closure (B j : Set E) ⊆ Ω) ∧
      (∀ j, Bornology.IsBounded (B j : Set E)) ∧ (∀ j, Convex ℝ (B j : Set E)) ∧
      (Ω : Set E) ⊆ ⋃ j, B j := by
  rcases (Ω : Set E).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨fun _ ↦ ⊥, by simp, by simp, fun _ ↦ by simpa using convex_empty, by simp [h0]⟩
  have hr : ∀ x : E, ∃ r > 0, x ∈ Ω → closedBall x r ⊆ Ω := fun x ↦ by
    by_cases hx : x ∈ Ω
    · obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
      exact ⟨r, hr, fun _ ↦ h⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose r hr0 hr using hr
  obtain ⟨t, htΩ, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := (Ω : Set E)) (f := fun x ↦ ball x (r x)) fun x _ ↦
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr0 x))
  have htn : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht hx₀)
    exact ⟨y, hy⟩
  obtain ⟨c, rfl⟩ := htc.exists_eq_range htn
  refine ⟨fun j ↦ ⟨ball (c j) (r (c j)), isOpen_ball⟩, fun j ↦ ?_, fun j ↦ isBounded_ball,
    fun j ↦ convex_ball _ _, fun x hx ↦ ?_⟩
  · exact closure_ball_subset_closedBall.trans (hr _ (htΩ (mem_range_self j)))
  · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨j, hj⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Local compactness of `BV`** (Helly's selection theorem in several variables): let `Ω` be an
arbitrary open set and `wₙ` a sequence of functions, bounded in `BV(V; F)` for every open `V` with
compact closure in `Ω`. Then a subsequence converges in `L¹(K; F)` for every compact `K ⊆ Ω` to a
function `u` locally integrable on `Ω`, and `|Du|(V) ≤ lim inf |Dw_{φ n}|(V)` for every open
`V ⊆ Ω`. -/
theorem exists_subseq_tendsto_of_forall_variation_le {w : ℕ → E → F}
    (hw : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      ∃ M : ℝ, ∀ n, MemBV μ V (w n) ∧ eLpNorm (w n) 1 (μ.restrict V) ≤ ENNReal.ofReal M ∧
        variation μ V (w n) ≤ ENNReal.ofReal M) :
    ∃ (u : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ LocallyIntegrableOn u Ω μ ∧
      (∀ K ⊆ (Ω : Set E), IsCompact K →
        Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict K)) atTop (𝓝 0)) ∧
      ∀ V ≤ Ω, variation μ V u ≤ liminf (fun n ↦ variation μ V (w (φ n))) atTop := by
  obtain ⟨B, hBΩ, hBb, hBc, hB⟩ := exists_countable_cover_convex Ω
  have hBm : ∀ j, MeasurableSet (B j : Set E) := fun j ↦ (B j).isOpen.measurableSet
  choose M hM using fun j ↦ hw (B j) (hBb j).isCompact_closure (hBΩ j)
  -- one subsequence converges on all balls
  set C : ∀ j, Set (Lp F 1 (μ.restrict (B j))) := fun j ↦ closure {u | MemBV μ (B j) u ∧
    eLpNorm u 1 (μ.restrict (B j)) ≤ ENNReal.ofReal (M j) ∧
    variation μ (B j) u ≤ ENNReal.ofReal (M j)}
  have hC : IsCompact (univ.pi C) := isCompact_univ_pi fun j ↦
    (totallyBounded_setOf_memBV_of_convex (hBc j) (hBb j) (M j)).closure.isCompact_of_isClosed
      isClosed_closure
  have hmem : ∀ n, (fun j ↦ (hM j n).1.memLp.toLp (w n)) ∈ univ.pi C := fun n j _ ↦ by
    have e := (hM j n).1.memLp.coeFn_toLp
    exact subset_closure ⟨(hM j n).1.congr_ae e.symm, (eLpNorm_congr_ae e).trans_le (hM j n).2.1,
      (variation_congr_ae e).trans_le (hM j n).2.2⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hC.tendsto_subseq hmem
  have ha : ∀ j, Tendsto (fun n ↦ eLpNorm (w (φ n) - (a j : E → F)) 1 (μ.restrict (B j))) atTop
      (𝓝 0) :=
    fun j ↦ by
      have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (tendsto_pi_nhds.1 hlim j)
      refine this.congr fun n ↦ eLpNorm_congr_ae ?_
      exact (hM j (φ n)).1.memLp.coeFn_toLp.sub (EventuallyEq.refl _ _)
  obtain ⟨u, hu⟩ := exists_glue hBm (w := fun n ↦ w (φ n)) ha
  have huB : ∀ j, Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict (B j))) atTop (𝓝 0) :=
    fun j ↦ (ha j).congr fun n ↦ eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub (hu j).symm)
  have huloc : LocallyIntegrableOn u Ω μ := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hB hx)
    refine ⟨B j, mem_nhdsWithin_of_mem_nhds ((B j).isOpen.mem_nhds hj), ?_⟩
    exact (memLp_one_iff_integrable.1 (Lp.memLp (a j))).congr (hu j).symm
  have hK : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict K)) atTop (𝓝 0) := fun K hKΩ hK ↦ by
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun j ↦ (B j : Set E)) (fun j ↦ (B j).isOpen)
      (hKΩ.trans hB)
    have h0 : Tendsto (fun n ↦ ∑ j ∈ s, eLpNorm (w (φ n) - u) 1 (μ.restrict (B j))) atTop
        (𝓝 0) := by simpa using tendsto_finsetSum s fun j _ ↦ huB j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun n ↦ ?_
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)).trans
      (eLpNorm_one_restrict_biUnion_le s _ _)
  have hwloc : ∀ n, LocallyIntegrableOn (w n) Ω μ := fun n x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hB hx)
    exact ⟨B j, mem_nhdsWithin_of_mem_nhds ((B j).isOpen.mem_nhds hj), (hM j n).1.integrableOn⟩
  exact ⟨u, φ, hφ, huloc, hK, fun V hV ↦ variation_le_liminf
    (fun n ↦ (hwloc (φ n)).mono_set hV) (huloc.mono_set hV) fun K hKV ↦ hK K (hKV.trans hV)⟩

end PDEResLib
