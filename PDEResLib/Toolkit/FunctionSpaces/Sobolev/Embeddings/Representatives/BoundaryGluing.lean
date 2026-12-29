import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Smooth
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.PartitionOfUnity
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# Gluing local `Cᵐ` representatives up to the boundary

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `Ω ⊆ E` a
bounded open set. If `u` agrees a.e. on `Ω` with a function of class `Cᵐ` on `Ω`, and near every
boundary point `x` it agrees a.e. on `Ω ∩ V` with a function of class `Cᵐ` on an open
neighbourhood `V` of `x`, then `u` agrees a.e. on `Ω` with a function of class `Cᵐ` on the whole
space (a smooth partition of unity on `closure Ω` glues the pieces). For Sobolev functions the
interior piece is automatic: `⋂ₖ W^{k,p}(Ω) ⊆ C^∞(Ω)` (`p ≥ 2`).

## Main results

* `PDEResLib.exists_contDiff_ae_eq_of_local_frontier`: the gluing, for any function with an
  interior `Cᵐ` representative.
* `PDEResLib.exists_contDiff_ae_eq_of_forall_memWkp_of_local_frontier`: for
  `u ∈ ⋂ₖ W^{k,p}(Ω; F)`, `p ≥ 2`, with local `Cᵐ` representatives at the boundary points, a
  representative of class `Cᵐ` on `E`; `PDEResLib.exists_contDiffOn_nhds_ae_eq_of_forall_memWkp`:
  the same, stated on an open neighbourhood of `closure Ω`.
-/

open MeasureTheory TopologicalSpace Filter Set Bornology Module
open scoped ContDiff Topology

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- **Gluing local `Cᵐ` representatives up to the boundary**: let `Ω` be bounded and open, `u`
agree a.e. on `Ω` with a function of class `Cᵐ` on `Ω`, and let every boundary point `x` have an
open neighbourhood `V` and a function `g` of class `Cᵐ` on `V` with `u = g` a.e. on `Ω ∩ V`. Then
`u` agrees a.e. on `Ω` with a function of class `Cᵐ` on `E`. -/
theorem exists_contDiff_ae_eq_of_local_frontier {m : ℕ∞} {Ω : Opens E}
    (hb : IsBounded (Ω : Set E)) {u : E → G}
    (h₀ : ∃ g₀ : E → G, ContDiffOn ℝ m g₀ Ω ∧ u =ᵐ[μ.restrict Ω] g₀)
    (hloc : ∀ x ∈ frontier (Ω : Set E), ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∃ g : E → G, ContDiffOn ℝ m g V ∧ u =ᵐ[μ.restrict ((Ω : Set E) ∩ V)] g) :
    ∃ ũ : E → G, ContDiff ℝ m ũ ∧ u =ᵐ[μ.restrict Ω] ũ := by
  classical
  obtain ⟨g₀, hg₀, hug₀⟩ := h₀
  choose! V hVo hxV g hg hgu using hloc
  have hfc : IsCompact (frontier (Ω : Set E)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  obtain ⟨t, ht⟩ := hfc.elim_finite_subcover (fun x : frontier (Ω : Set E) ↦ V x)
    (fun x ↦ hVo x x.property) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
  obtain ⟨ψ, hψd, -, -, hψ1, hψ0, hψi⟩ := exists_smooth_partition_of_frontier_subset hb
    (fun i : t ↦ V (i : frontier (Ω : Set E))) (fun i ↦ hVo _ i.val.property)
    fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hψm : ∀ o, ContDiff ℝ m (ψ o) := fun o ↦ (hψd o).of_le (by exact_mod_cast le_top)
  have hΩi : interior (Ω : Set E) = Ω := Ω.isOpen.interior_eq
  set w : Option t → E → G := fun o ↦ o.elim g₀ fun i ↦ g (i : frontier (Ω : Set E))
  refine ⟨fun y ↦ ∑ o, ψ o y • w o y, ContDiff.sum fun o _ ↦ ?_, ?_⟩
  · rcases o with _ | i
    · exact contDiff_smul_of_tsupport_subset (hψm none) Ω.isOpen (hψ0.trans hΩi.subset) hg₀
    · exact contDiff_smul_of_tsupport_subset (hψm (some i)) (hVo _ i.val.property) (hψi i)
        (hg _ i.val.property)
  · have hterm : ∀ o, ∀ᵐ y ∂μ.restrict Ω, ψ o y • u y = ψ o y • w o y := by
      rintro (_ | i)
      · filter_upwards [hug₀] with y hy
        rw [hy]
        rfl
      · set x := ((i : frontier (Ω : Set E)) : E)
        have hVm : MeasurableSet ((Ω : Set E) ∩ V x) :=
          (Ω.isOpen.inter (hVo x i.val.property)).measurableSet
        have h1 := (ae_restrict_iff' hVm).1 (hgu x i.val.property)
        rw [ae_restrict_iff' Ω.isOpen.measurableSet]
        filter_upwards [h1] with y hy hyΩ
        by_cases hyV : y ∈ V x
        · simp only [w, Option.elim_some]
          rw [hy ⟨hyΩ, hyV⟩]
        · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hyV (hψi i h), zero_smul, zero_smul]
    filter_upwards [ae_all_iff.2 hterm, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    calc u y = (∑ o, ψ o y) • u y := by rw [hψ1 y (subset_closure hyΩ), one_smul]
      _ = ∑ o, ψ o y • w o y := by rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun o _ ↦ hy o

variable [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **`Cᵐ` representatives up to the boundary from local boundary representatives**: let `Ω` be
bounded and open, `p ≥ 2`, `u ∈ W^{k,p}(Ω; F)` for every `k`, and let every boundary point `x`
have an open neighbourhood `V` and a function `g` of class `Cᵐ` on `V` with `u = g` a.e. on
`Ω ∩ V`. Then `u` agrees a.e. on `Ω` with a function of class `Cᵐ` on `E`. -/
theorem exists_contDiff_ae_eq_of_forall_memWkp_of_local_frontier {m : ℕ∞} {Ω : Opens E}
    (hb : IsBounded (Ω : Set E)) {p : ENNReal} (hp : 2 ≤ p) {u : E → F}
    (hu : ∀ k, MemWkp μ Ω p k u)
    (hloc : ∀ x ∈ frontier (Ω : Set E), ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∃ g : E → F, ContDiffOn ℝ m g V ∧ u =ᵐ[μ.restrict ((Ω : Set E) ∩ V)] g) :
    ∃ ũ : E → F, ContDiff ℝ m ũ ∧ u =ᵐ[μ.restrict Ω] ũ := by
  refine exists_contDiff_ae_eq_of_local_frontier hb ?_ hloc
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hn
  · have : Subsingleton E := Module.finrank_zero_iff.1 h0
    refine ⟨u, ?_, ae_eq_refl _⟩
    have e : u = fun _ ↦ u 0 := funext fun x ↦ congrArg u (Subsingleton.elim x 0)
    rw [e]
    exact contDiffOn_const
  · obtain ⟨g, hg, hug⟩ := exists_contDiffOn_infty_ae_eq hu hp hn
    exact ⟨g, hg.of_le (by exact_mod_cast le_top), hug⟩

/-- The neighbourhood form of `exists_contDiff_ae_eq_of_forall_memWkp_of_local_frontier`: `u` has
a representative of class `Cᵐ` on an open neighbourhood of `closure Ω`. -/
theorem exists_contDiffOn_nhds_ae_eq_of_forall_memWkp {m : ℕ∞} {Ω : Opens E}
    (hb : IsBounded (Ω : Set E)) {p : ENNReal} (hp : 2 ≤ p) {u : E → F}
    (hu : ∀ k, MemWkp μ Ω p k u)
    (hloc : ∀ x ∈ frontier (Ω : Set E), ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∃ g : E → F, ContDiffOn ℝ m g V ∧ u =ᵐ[μ.restrict ((Ω : Set E) ∩ V)] g) :
    ∃ ũ : E → F, (∃ O : Set E, IsOpen O ∧ closure (Ω : Set E) ⊆ O ∧ ContDiffOn ℝ m ũ O) ∧
      u =ᵐ[μ.restrict Ω] ũ := by
  obtain ⟨ũ, hũ, hũu⟩ := exists_contDiff_ae_eq_of_forall_memWkp_of_local_frontier hb hp hu hloc
  exact ⟨ũ, ⟨univ, isOpen_univ, subset_univ _, hũ.contDiffOn⟩, hũu⟩

end PDEResLib
