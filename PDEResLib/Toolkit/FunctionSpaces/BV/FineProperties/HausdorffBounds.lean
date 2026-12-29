import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.DensityEstimates
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Coarea
import PDEResLib.Toolkit.MeasureTheory.HausdorffMeasure.Density

/-!
# The perimeter measure and the Hausdorff measure

Let `n = dim E ≥ 2`. For a set `A` of finite perimeter in `Ω`, the measure `|D1_A|` is comparable
with the restriction of the Hausdorff measure `μH[n - 1]` to the reduced boundary, with constants
depending only on `E` and `μ`. Consequently the reduced boundary has finite `(n-1)`-dimensional
measure, and `|Du|` vanishes on `μH[n - 1]`-null sets for every function `u` of bounded variation
(Ambrosio–Fusco–Pallara, Lemma 3.76).

De Giorgi's theorem says more: the reduced boundary is rectifiable and `|D1_A|` is *equal* to the
Hausdorff measure on it. That is not proved here.

## Main results

* `PDEResLib.exists_perimeterMeasure_le_hausdorffMeasure`: `|D1_A|(S) ≤ C μH[n - 1](S ∩ ∂*A)`.
* `PDEResLib.exists_hausdorffMeasure_le_perimeterMeasure`: `μH[n - 1](S ∩ ∂*A) ≤ C |D1_A|(S)`.
* `PDEResLib.hausdorffMeasure_reducedBoundary_lt_top`.
* `PDEResLib.MemBV.variationMeasure_absolutelyContinuous_hausdorffMeasure`: `|Du| ≪ μH[n - 1]`.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A : Set E}

variable (μ) in
/-- **The perimeter measure is bounded by the Hausdorff measure of the reduced boundary.** -/
theorem exists_perimeterMeasure_le_hausdorffMeasure (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Ω : Opens E) (A : Set E), MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) →
      ∀ S : Set E, perimeterMeasure μ Ω A S ≤
        C * μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ reducedBoundary μ Ω A) := by
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hn0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have hC0 : 0 < 2 * (finrank ℝ E * μ.real (ball (0 : E) 1)) := by positivity
  set C : ℝ := 2 * (finrank ℝ E * μ.real (ball (0 : E) 1))
  refine ⟨C.toNNReal, Real.toNNReal_pos.2 hC0, fun Ω A hu S ↦ ?_⟩
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have h1 : perimeterMeasure μ Ω A S ≤ perimeterMeasure μ Ω A (S ∩ reducedBoundary μ Ω A) := by
    refine (measure_mono (t := S ∩ reducedBoundary μ Ω A ∪ (reducedBoundary μ Ω A)ᶜ)
      fun y hy ↦ ?_).trans ((measure_union_le _ _).trans ?_)
    · by_cases h : y ∈ reducedBoundary μ Ω A
      · exact .inl ⟨hy, h⟩
      · exact .inr h
    · rw [perimeterMeasure_compl_reducedBoundary hu, add_zero]
  refine h1.trans (measure_le_mul_hausdorffMeasure (C := (C.toNNReal : ℝ≥0∞))
    (by simpa using hC0) ENNReal.coe_ne_top fun x ⟨_, hxΩ, ν, hν⟩ ↦ ?_)
  filter_upwards [hν.eventually_perimeterMeasure_le hxΩ hu, self_mem_nhdsWithin] with r hr hr0
  have hr0' : 0 < r := hr0
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr0'.le,
    show ((C.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C from rfl, ← ENNReal.ofReal_mul hC0.le,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
  refine hr.trans (le_of_eq ?_)
  ring

variable (μ) in
/-- **The Hausdorff measure of the reduced boundary is bounded by the perimeter measure.** -/
theorem exists_hausdorffMeasure_le_perimeterMeasure (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Ω : Opens E) (A : Set E), NullMeasurableSet A (μ.restrict Ω) →
      MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) → ∀ S : Set E,
        μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ reducedBoundary μ Ω A) ≤
          C * perimeterMeasure μ Ω A S := by
  obtain ⟨c, hc0, hc⟩ := exists_density_estimates μ hn
  have hs : (0 : ℝ) < ((finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < finrank ℝ E - 1)
  have hK : (10 : ℝ≥0∞) ^ ((finrank ℝ E - 1 : ℕ) : ℝ) * (ENNReal.ofReal c)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs.le (by norm_num))
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc0).ne')
  have hK0 : (10 : ℝ≥0∞) ^ ((finrank ℝ E - 1 : ℕ) : ℝ) * (ENNReal.ofReal c)⁻¹ ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  refine ⟨_, ENNReal.toNNReal_pos hK0 hK, fun Ω A hA hu S ↦ ?_⟩
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  rw [ENNReal.coe_toNNReal hK]
  refine (hausdorffMeasure_le_mul_measure (μ := perimeterMeasure μ Ω A) hs.le
    (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top fun x hx ↦ ?_).trans
      (mul_le_mul_right (measure_mono inter_subset_left) _)
  refine Eventually.frequently ?_
  filter_upwards [hc Ω A hA hu x hx.2, self_mem_nhdsWithin] with r hr hr0
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (le_of_lt hr0), ← ENNReal.ofReal_mul hc0.le]
  exact ENNReal.ofReal_le_of_le_toReal hr.2.2

/-- The reduced boundary has finite `(n - 1)`-dimensional measure. -/
theorem hausdorffMeasure_reducedBoundary_lt_top (hn : 2 ≤ finrank ℝ E)
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (reducedBoundary μ Ω A) < ⊤ := by
  obtain ⟨C, -, hC⟩ := exists_hausdorffMeasure_le_perimeterMeasure μ hn
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have h := hC Ω A hA hu univ
  rw [univ_inter] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))

/-! ### Functions of bounded variation -/

omit [μ.IsAddHaarMeasure] in
/-- The variation is at most the sum of the variations of the components. -/
theorem variation_le_sum_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {u : E → F} (hu : LocallyIntegrableOn u Ω μ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ F) :
    variation μ Ω u ≤ ∑ i, variation μ Ω fun x ↦ ⟪b i, u x⟫ := by
  let w : ι → E → F := fun i x ↦ (ContinuousLinearMap.toSpanSingleton ℝ (b i)) ⟪b i, u x⟫
  have e : (fun x ↦ ∑ i, w i x) = u := funext fun x ↦ b.sum_repr' (u x)
  have hi (i : ι) : LocallyIntegrableOn (w i) Ω μ := fun x hx ↦ by
    obtain ⟨V, hV, hV'⟩ := hu x hx
    exact ⟨V, hV, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).integrable_comp
      (hV'.const_inner (b i))⟩
  have h1 := variation_finset_sum_le (μ := μ) (Ω := Ω) Finset.univ (w := w) fun i _ ↦ hi i
  rw [e] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h2 := variation_clm_comp_le (μ := μ) (Ω := Ω)
    (ContinuousLinearMap.toSpanSingleton ℝ (b i)) fun x ↦ ⟪b i, u x⟫
  rwa [← ofReal_norm, ContinuousLinearMap.norm_toSpanSingleton, b.norm_eq_one, ENNReal.ofReal_one,
    one_mul] at h2

omit [μ.IsAddHaarMeasure] in
/-- The measure `|Du|` is at most the sum of the measures `|Duᵢ|` of the components. -/
theorem MemBV.variationMeasure_le_sum_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {u : E → F} (hu : MemBV μ Ω u) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ F) :
    variationMeasure μ Ω u ≤ ∑ i, variationMeasure μ Ω fun x ↦ ⟪b i, u x⟫ := by
  have hi (i : ι) : MemBV μ Ω fun x ↦ ⟪b i, u x⟫ := hu.clm_comp (innerSL ℝ (b i))
  have hf (i : ι) := (hi i).isFiniteMeasure_variationMeasure
  refine measure_le_of_forall_isOpen fun V hV ↦ ?_
  have h1 := variationMeasure_apply_of_isOpen hu.locallyIntegrableOn ⟨V, hV⟩
  have h2 (i : ι) := variationMeasure_apply_of_isOpen (hi i).locallyIntegrableOn ⟨V, hV⟩
  simp only [Opens.coe_mk] at h1 h2
  rw [_root_.sum_apply, h1]
  simp only [h2]
  exact variation_le_sum_inner (hu.mono inf_le_right).locallyIntegrableOn b

/-- The perimeter measure vanishes on `μH[n - 1]`-null sets. -/
theorem perimeterMeasure_absolutelyContinuous_hausdorffMeasure (hn : 2 ≤ finrank ℝ E)
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    perimeterMeasure μ Ω A ≪ μH[((finrank ℝ E - 1 : ℕ) : ℝ)] := by
  obtain ⟨C, -, hC⟩ := exists_perimeterMeasure_le_hausdorffMeasure μ hn
  refine fun S hS ↦ le_antisymm ((hC Ω A hu S).trans ?_) zero_le
  rw [measure_mono_null inter_subset_left hS, mul_zero]

/-- The scalar case on a set of finite measure. -/
private theorem absolutelyContinuous_aux (hn : 2 ≤ finrank ℝ E) (hΩ : μ Ω < ⊤) {u : E → ℝ}
    (hu : MemBV μ Ω u) : variationMeasure μ Ω u ≪ μH[((finrank ℝ E - 1 : ℕ) : ℝ)] := by
  refine Measure.AbsolutelyContinuous.mk fun S hSm hS ↦ ?_
  refine hu.variationMeasure_eq_zero_of_forall hSm ?_
  filter_upwards [hu.ae_perimeter_superlevel_lt_top] with t ht
  have hm : NullMeasurableSet {x | t < u x} (μ.restrict Ω) :=
    nullMeasurableSet_lt aemeasurable_const hu.1.aestronglyMeasurable.aemeasurable
  exact perimeterMeasure_absolutelyContinuous_hausdorffMeasure hn
    ((memBV_indicator_iff hm).2 ⟨(measure_mono (subset_univ _)).trans_lt
      (by rwa [Measure.restrict_apply_univ]), ht⟩) hS

/-- **The gradient of a function of bounded variation vanishes on `μH[n - 1]`-null sets.** -/
theorem MemBV.variationMeasure_absolutelyContinuous_hausdorffMeasure {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {u : E → F}
    (hn : 2 ≤ finrank ℝ E) (hu : MemBV μ Ω u) :
    variationMeasure μ Ω u ≪ μH[((finrank ℝ E - 1 : ℕ) : ℝ)] := by
  intro S hS
  have b := stdOrthonormalBasis ℝ F
  refine measure_mono_null (t := (S ∩ Ω) ∪ (Ω : Set E)ᶜ) (fun x hx ↦ ?_)
    (measure_union_null ?_ variationMeasure_compl)
  · by_cases h : x ∈ (Ω : Set E)
    · exact .inl ⟨hx, h⟩
    · exact .inr h
  -- localisation to balls
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨r, hr, hb⟩ := nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hx.2)
  refine ⟨ball x r ∩ S, inter_mem ?_ ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)
  · exact mem_of_superset self_mem_nhdsWithin inter_subset_left
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hB : MemBV μ B u := hu.mono hb
  have h1 : variationMeasure μ B u S = 0 := by
    refine le_antisymm ((hB.variationMeasure_le_sum_inner b S).trans (le_of_eq ?_)) zero_le
    rw [_root_.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ absolutelyContinuous_aux hn measure_ball_lt_top
      (hB.clm_comp (innerSL ℝ (b i))) hS
  rw [← variationMeasure_restrict hu (show B ≤ Ω from hb), Opens.coe_mk,
    Measure.restrict_apply' measurableSet_ball] at h1
  rwa [inter_comm]

end PDEResLib
