import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Smooth
import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Exhaustion
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Lattice.MinMax

/-!
# Submodularity of the variation and of the perimeter

For real functions `u`, `v`, locally integrable on an open set `Ω`,

  `|D min(u, v)|(Ω) + |D max(u, v)|(Ω) ≤ |Du|(Ω) + |Dv|(Ω)`

(`PDEResLib.variation_min_add_variation_max_le`). For indicator functions this is

  `P(A ∩ B; Ω) + P(A ∪ B; Ω) ≤ P(A; Ω) + P(B; Ω)`

(`PDEResLib.perimeter_inter_add_perimeter_union_le`). So the sets of finite perimeter are closed
under finite unions, intersections and differences.

For weakly differentiable functions equality holds, since `{D min(u, v), D max(u, v)} = {Du, Dv}`
a.e. The general case follows by approximation, first in `L¹(Ω)` and then along an exhaustion.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-! ### Functions -/

/-- For `g, h ∈ W^{1,1}(Ω)`, `|D min(g, h)|(Ω) + |D max(g, h)|(Ω) = |Dg|(Ω) + |Dh|(Ω)`. -/
theorem MemWkp.variation_min_add_variation_max {g h : E → ℝ} (hg : MemWkp μ Ω 1 1 g)
    (hh : MemWkp μ Ω 1 1 h) :
    variation μ Ω (fun x ↦ Min.min (g x) (h x)) + variation μ Ω (fun x ↦ Max.max (g x) (h x)) =
      variation μ Ω g + variation μ Ω h := by
  have hv : ∀ {w : E → ℝ}, MemWkp μ Ω 1 1 w →
      variation μ Ω w = ∫⁻ x in Ω, ‖weakFDeriv μ Ω w x‖ₑ ∂μ := fun hw ↦
    (hw.hasWeakFDeriv_weakFDeriv le_rfl).variation_eq_real
  have hm : ∀ {w : E → ℝ}, MemWkp μ Ω 1 1 w →
      AEMeasurable (fun x ↦ ‖weakFDeriv μ Ω w x‖ₑ) (μ.restrict Ω) := fun hw ↦
    (hw.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm
  rw [hv (hg.min hh), hv (hg.max hh), hv hg, hv hh, ← lintegral_add_left' (hm (hg.min hh)),
    ← lintegral_add_left' (hm hg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hg.ae_weakFDeriv_min hh, hg.ae_weakFDeriv_max hh] with x h1 h2
  rcases le_total (g x) (h x) with hx | hx
  · rw [h1.1 hx, h2.2 hx]
  · rw [h1.2 hx, h2.1 hx, add_comm]

/-- The submodularity of the variation, for functions in `L¹(Ω)`. -/
private theorem variation_min_add_variation_max_le_of_memLp {u v : E → ℝ}
    (hu : MemLp u 1 (μ.restrict Ω)) (hv : MemLp v 1 (μ.restrict Ω)) :
    variation μ Ω (fun x ↦ min (u x) (v x)) + variation μ Ω (fun x ↦ max (u x) (v x)) ≤
      variation μ Ω u + variation μ Ω v := by
  rcases eq_or_ne (variation μ Ω u) ⊤ with hut | hut
  · simp [hut]
  rcases eq_or_ne (variation μ Ω v) ⊤ with hvt | hvt
  · simp [hvt]
  obtain ⟨g, -, hgW, hg1, hgV⟩ :=
    MemBV.exists_memWkp_tendsto_variation (μ := μ) (Ω := Ω) ⟨hu, hut.lt_top⟩
  obtain ⟨h, -, hhW, hh1, hhV⟩ :=
    MemBV.exists_memWkp_tendsto_variation (μ := μ) (Ω := Ω) ⟨hv, hvt.lt_top⟩
  have hsum : Tendsto (fun n ↦ eLpNorm (g n - u) 1 (μ.restrict Ω) +
      eLpNorm (h n - v) 1 (μ.restrict Ω)) atTop (𝓝 0) := by simpa using hg1.add hh1
  -- a lattice operation which is nonexpansive passes to the limit
  have key : ∀ op : ℝ → ℝ → ℝ, (∀ a b c d, |op a b - op c d| ≤ |a - c| + |b - d|) →
      (∀ n, MemLp (fun x ↦ op (g n x) (h n x)) 1 (μ.restrict Ω)) →
      MemLp (fun x ↦ op (u x) (v x)) 1 (μ.restrict Ω) →
      variation μ Ω (fun x ↦ op (u x) (v x)) ≤
        liminf (fun n ↦ variation μ Ω fun x ↦ op (g n x) (h n x)) atTop := by
    intro op hop hgh huv
    have hloc : ∀ {w : E → ℝ}, MemLp w 1 (μ.restrict Ω) → LocallyIntegrableOn w Ω μ := fun hw ↦
      IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hw)
    refine variation_le_liminf (fun n ↦ hloc (hgh n)) (hloc huv) fun K hK _ ↦ ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun n ↦ ?_
    have h1 := (hgW n).memLp.sub hu
    have h2 := (hhW n).memLp.sub hv
    calc eLpNorm ((fun x ↦ op (g n x) (h n x)) - fun x ↦ op (u x) (v x)) 1 (μ.restrict K)
        ≤ eLpNorm ((fun x ↦ op (g n x) (h n x)) - fun x ↦ op (u x) (v x)) 1 (μ.restrict Ω) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)
      _ ≤ eLpNorm (fun x ↦ ‖(g n - u) x‖ + ‖(h n - v) x‖) 1 (μ.restrict Ω) :=
          eLpNorm_mono_real ((hgh n).sub huv).aestronglyMeasurable fun x ↦ hop _ _ _ _
      _ ≤ eLpNorm (fun x ↦ ‖(g n - u) x‖) 1 (μ.restrict Ω) +
            eLpNorm (fun x ↦ ‖(h n - v) x‖) 1 (μ.restrict Ω) := eLpNorm_add_le le_rfl
      _ = _ := by
          rw [eLpNorm_congr_norm_ae h1.aestronglyMeasurable.norm h1.aestronglyMeasurable
              (.of_forall fun x ↦ norm_norm _),
            eLpNorm_congr_norm_ae h2.aestronglyMeasurable.norm h2.aestronglyMeasurable
              (.of_forall fun x ↦ norm_norm _)]
  have hmin := key min (fun a b c d ↦ (abs_min_sub_min_le_max a b c d).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))
    (fun n ↦ ((hgW n).min (hhW n)).memLp) (hu.inf hv)
  have hmax := key max (fun a b c d ↦ (abs_max_sub_max_le_max a b c d).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)))
    (fun n ↦ ((hgW n).max (hhW n)).memLp) (hu.sup hv)
  refine (add_le_add hmin hmax).trans ((ENNReal.le_liminf_add _ _).trans ?_)
  rw [← (hgV.add hhV).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦
    ((hgW n).variation_min_add_variation_max (hhW n)).le)

/-- **Submodularity of the variation**: for `u`, `v` real-valued and locally integrable on `Ω`,
`|D min(u, v)|(Ω) + |D max(u, v)|(Ω) ≤ |Du|(Ω) + |Dv|(Ω)`. -/
theorem variation_min_add_variation_max_le {u v : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    (hv : LocallyIntegrableOn v Ω μ) :
    variation μ Ω (fun x ↦ min (u x) (v x)) + variation μ Ω (fun x ↦ max (u x) (v x)) ≤
      variation μ Ω u + variation μ Ω v := by
  obtain ⟨U, hUm, hUc, hUΩ, hUK⟩ := exists_opens_exhaustion Ω
  have hle : ∀ k, U k ≤ Ω := fun k ↦ subset_closure.trans (hUΩ k)
  rw [variation_eq_iSup_of_exhaustion hle hUK fun x ↦ min (u x) (v x),
    variation_eq_iSup_of_exhaustion hle hUK fun x ↦ max (u x) (v x),
    ENNReal.iSup_add_iSup_of_monotone (fun i j hij ↦ variation_mono (hUm hij))
      fun i j hij ↦ variation_mono (hUm hij)]
  refine iSup_le fun k ↦ ?_
  have hLp : ∀ {w : E → ℝ}, LocallyIntegrableOn w Ω μ → MemLp w 1 (μ.restrict (U k)) := fun hw ↦
    memLp_one_iff_integrable.2
      ((hw.integrableOn_compact_subset (hUΩ k) (hUc k)).mono_set subset_closure)
  exact (variation_min_add_variation_max_le_of_memLp (hLp hu) (hLp hv)).trans
    (add_le_add (variation_mono (hle k)) (variation_mono (hle k)))

/-- Truncation from above does not increase the variation: `|D min(u, c)|(Ω) ≤ |Du|(Ω)`. -/
theorem variation_min_const_le {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) (c : ℝ) :
    variation μ Ω (fun x ↦ min (u x) c) ≤ variation μ Ω u := by
  have h := variation_min_add_variation_max_le hu
    ((locallyIntegrable_const (μ := μ) c).locallyIntegrableOn _)
  rw [variation_const, add_zero] at h
  exact le_self_add.trans h

/-- Truncation from below does not increase the variation: `|D max(u, c)|(Ω) ≤ |Du|(Ω)`. In
particular `|Du⁺|(Ω) ≤ |Du|(Ω)`. -/
theorem variation_max_const_le {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ) (c : ℝ) :
    variation μ Ω (fun x ↦ max (u x) c) ≤ variation μ Ω u := by
  have h := variation_min_add_variation_max_le hu
    ((locallyIntegrable_const (μ := μ) c).locallyIntegrableOn _)
  rw [variation_const, add_zero] at h
  exact le_add_self.trans h

/-- `min(u, v) ∈ BV(Ω)` for `u, v ∈ BV(Ω)` real-valued. -/
theorem MemBV.min {u v : E → ℝ} (hu : MemBV μ Ω u) (hv : MemBV μ Ω v) :
    MemBV μ Ω fun x ↦ Min.min (u x) (v x) :=
  ⟨hu.1.inf hv.1, (le_self_add.trans (variation_min_add_variation_max_le hu.locallyIntegrableOn
    hv.locallyIntegrableOn)).trans_lt (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩

/-- `max(u, v) ∈ BV(Ω)` for `u, v ∈ BV(Ω)` real-valued. -/
theorem MemBV.max {u v : E → ℝ} (hu : MemBV μ Ω u) (hv : MemBV μ Ω v) :
    MemBV μ Ω fun x ↦ Max.max (u x) (v x) :=
  ⟨hu.1.sup hv.1, (le_add_self.trans (variation_min_add_variation_max_le hu.locallyIntegrableOn
    hv.locallyIntegrableOn)).trans_lt (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩

/-! ### Sets -/

variable {A B : Set E}

/-- **Submodularity of the perimeter**: `P(A ∩ B; Ω) + P(A ∪ B; Ω) ≤ P(A; Ω) + P(B; Ω)`. -/
theorem perimeter_inter_add_perimeter_union_le (hA : NullMeasurableSet A (μ.restrict Ω))
    (hB : NullMeasurableSet B (μ.restrict Ω)) :
    perimeter μ Ω (A ∩ B) + perimeter μ Ω (A ∪ B) ≤ perimeter μ Ω A + perimeter μ Ω B := by
  have h := variation_min_add_variation_max_le (locallyIntegrableOn_indicator_one hA)
    (locallyIntegrableOn_indicator_one hB)
  have e1 : (fun x ↦ min (A.indicator (fun _ ↦ (1 : ℝ)) x) (B.indicator (fun _ ↦ (1 : ℝ)) x)) =
      (A ∩ B).indicator fun _ ↦ (1 : ℝ) := funext fun x ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy]
  have e2 : (fun x ↦ max (A.indicator (fun _ ↦ (1 : ℝ)) x) (B.indicator (fun _ ↦ (1 : ℝ)) x)) =
      (A ∪ B).indicator fun _ ↦ (1 : ℝ) := funext fun x ↦ by
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy]
  rw [e1, e2] at h
  exact h

/-- `P(A ∪ B; Ω) ≤ P(A; Ω) + P(B; Ω)`. -/
theorem perimeter_union_le (hA : NullMeasurableSet A (μ.restrict Ω))
    (hB : NullMeasurableSet B (μ.restrict Ω)) :
    perimeter μ Ω (A ∪ B) ≤ perimeter μ Ω A + perimeter μ Ω B :=
  le_add_self.trans (perimeter_inter_add_perimeter_union_le hA hB)

/-- `P(A ∩ B; Ω) ≤ P(A; Ω) + P(B; Ω)`. -/
theorem perimeter_inter_le (hA : NullMeasurableSet A (μ.restrict Ω))
    (hB : NullMeasurableSet B (μ.restrict Ω)) :
    perimeter μ Ω (A ∩ B) ≤ perimeter μ Ω A + perimeter μ Ω B :=
  le_self_add.trans (perimeter_inter_add_perimeter_union_le hA hB)

/-- `P(A \ B; Ω) ≤ P(A; Ω) + P(B; Ω)`. -/
theorem perimeter_diff_le (hA : NullMeasurableSet A (μ.restrict Ω))
    (hB : NullMeasurableSet B (μ.restrict Ω)) :
    perimeter μ Ω (A \ B) ≤ perimeter μ Ω A + perimeter μ Ω B := by
  rw [Set.sdiff_eq, ← perimeter_compl hB]
  exact perimeter_inter_le hA hB.compl

end PDEResLib
