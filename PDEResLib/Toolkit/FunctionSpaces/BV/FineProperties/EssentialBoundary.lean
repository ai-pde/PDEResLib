import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.HausdorffBounds

/-!
# Federer's theorem on the essential boundary

The **essential boundary** of a set `A` consists of the points at which neither `A` nor its
complement has density `0`. For a set of finite perimeter in `Ω`, it contains the reduced boundary,
and the two differ in `Ω` by a set of `(n-1)`-dimensional Hausdorff measure zero (Federer;
Ambrosio–Fusco–Pallara, Theorem 3.61; Evans–Gariepy, Section 5.8, Lemma 5.5).

## Main definitions

* `PDEResLib.essentialBoundary μ A`.

## Main results

* `PDEResLib.exists_frequently_density_mem_Icc`: at a point of the essential boundary, the volume
  fraction of `A` is in some interval `[δ, 1 - δ]`, `δ > 0`, for arbitrarily small radii.
* `PDEResLib.reducedBoundary_subset_essentialBoundary`.
* `PDEResLib.hausdorffMeasure_essentialBoundary_diff_reducedBoundary`: **Federer's theorem**.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {A : Set E} {x : E}

/-- The **essential boundary** of `A`: the points at which neither `A` nor its complement has
density `0`. -/
def essentialBoundary (μ : Measure E) (A : Set E) : Set E :=
  {x | ¬ Tendsto (fun r ↦ μ.real (A ∩ closedBall x r) / μ.real (closedBall x r)) (𝓝[>] (0 : ℝ))
      (𝓝 0) ∧
    ¬ Tendsto (fun r ↦ μ.real (closedBall x r \ A) / μ.real (closedBall x r)) (𝓝[>] (0 : ℝ))
      (𝓝 0)}

variable [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The volume of `A ∩ B_r(x)` is a continuous function of `r > 0`. -/
theorem continuousOn_measureReal_inter_closedBall [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Set E) (x : E) :
    ContinuousOn (fun r ↦ μ.real (A ∩ closedBall x r)) (Ioi 0) := by
  have hfin (r : ℝ) : μ (A ∩ closedBall x r) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have hle {r s : ℝ} (hrs : r ≤ s) : |μ.real (A ∩ closedBall x s) - μ.real (A ∩ closedBall x r)| ≤
      |μ.real (closedBall x s) - μ.real (closedBall x r)| := by
    have hsub := closedBall_subset_closedBall (x := x) hrs
    rw [abs_of_nonneg (sub_nonneg.2 (measureReal_mono (inter_subset_inter_right _ hsub) (hfin s))),
      abs_of_nonneg (sub_nonneg.2 (measureReal_mono hsub measure_closedBall_lt_top.ne)),
      ← measureReal_sdiff hsub measurableSet_closedBall measure_closedBall_lt_top.ne,
      sub_le_iff_le_add']
    refine (measureReal_mono (fun y hy ↦ ?_) (measure_union_lt_top (hfin r).lt_top
      (measure_lt_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)).ne).trans
      (measureReal_union_le _ _)
    by_cases h : y ∈ closedBall x r
    · exact .inl ⟨hy.1, h⟩
    · exact .inr ⟨hy.2, h⟩
  have hle' (r s : ℝ) : |μ.real (A ∩ closedBall x s) - μ.real (A ∩ closedBall x r)| ≤
      |μ.real (closedBall x s) - μ.real (closedBall x r)| := by
    rcases le_total r s with h | h
    · exact hle h
    · rw [abs_sub_comm, abs_sub_comm (μ.real (closedBall x s))]
      exact hle h
  have hV : ContinuousOn (fun r ↦ μ.real (closedBall x r)) (Ioi 0) := by
    refine ContinuousOn.congr (f := fun r ↦ r ^ finrank ℝ E * μ.real (ball (0 : E) 1))
      (by fun_prop) fun r hr ↦ Measure.addHaar_real_closedBall μ x (le_of_lt hr)
  intro r hr
  have h0 := (tendsto_iff_dist_tendsto_zero.1 (hV r hr))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦ ?_) h0)
  exact hle' r s

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- At a point of the essential boundary the volume fraction of `A` in the balls `B_r(x)` is in some
interval `[δ, 1 - δ]`, `δ > 0`, for arbitrarily small `r`. -/
theorem exists_frequently_density_mem_Icc [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hx : x ∈ Ω)
    (h : x ∈ essentialBoundary μ A) : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ),
      δ * μ.real (closedBall x r) ≤ μ.real (A ∩ closedBall x r) ∧
        δ * μ.real (closedBall x r) ≤ μ.real (closedBall x r \ A) := by
  set f : ℝ → ℝ := fun r ↦ μ.real (A ∩ closedBall x r) / μ.real (closedBall x r) with hf
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  have hV {r : ℝ} (hr : 0 < r) : 0 < μ.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne
  -- the fractions of `A` and of the complement add up to one
  have hadd {r : ℝ} (hr : r ∈ Ioo 0 ρ) :
      μ.real (closedBall x r \ A) / μ.real (closedBall x r) = 1 - f r := by
    have hAr : NullMeasurableSet A (μ.restrict (closedBall x r)) := NullMeasurableSet.mono hA
      (Measure.restrict_mono ((closedBall_subset_closedBall hr.2.le).trans hb) le_rfl)
    have h1 := measure_add_measure_compl₀ hAr
    rw [Measure.restrict_apply₀ hAr, Measure.restrict_apply₀ hAr.compl,
      Measure.restrict_apply_univ, inter_comm Aᶜ, ← sdiff_eq] at h1
    have h2 : μ.real (A ∩ closedBall x r) + μ.real (closedBall x r \ A) =
        μ.real (closedBall x r) := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← h1, ENNReal.toReal_add
        (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
        (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)]
    rw [hf, eq_sub_iff_add_eq, ← add_div, add_comm, h2, div_self (hV hr.1).ne']
  have hfc : ContinuousOn f (Ioi 0) := (continuousOn_measureReal_inter_closedBall A x).div (by
    refine ContinuousOn.congr (f := fun r ↦ r ^ finrank ℝ E * μ.real (ball (0 : E) 1))
      (by fun_prop) fun r hr ↦ Measure.addHaar_real_closedBall μ x (le_of_lt hr))
    fun r hr ↦ (hV hr).ne'
  have hf0 (r : ℝ) : 0 ≤ f r := div_nonneg measureReal_nonneg measureReal_nonneg
  by_contra! hcon
  -- the fraction is eventually near `0` or near `1`
  have hdich : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ), f r < δ ∨ 1 - f r < δ := by
    intro δ hδ
    filter_upwards [hcon δ hδ, Ioo_mem_nhdsGT hρ] with r hr hrρ
    by_contra! h1
    have h2 := hr ((le_div_iff₀ (hV hrρ.1)).1 h1.1)
    rw [← div_lt_iff₀ (hV hrρ.1), hadd hrρ] at h2
    linarith [h1.2]
  have key {g : ℝ → ℝ} (hg0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ g r)
      (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), g r < 1 / 4)
      (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ), g r < δ ∨ 1 - g r < δ) :
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hg0, hg, hd (min ε (1 / 4)) (by positivity)] with r h1 h2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
    exact h3.elim (·.trans_le (min_le_left _ _)) fun h4 ↦ by linarith [min_le_right ε (1 / 4)]
  obtain ⟨r₀, hr₀, h0⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hdich (1 / 4) (by norm_num))
  have hr₀' := Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ from hr₀)
  rcases (isPreconnected_Ioo.image f (hfc.mono fun r hr ↦ hr.1)).subset_or_subset
    (isOpen_Iio (a := 1 / 4)) (isOpen_Ioi (a := 3 / 4))
    (disjoint_left.2 fun t h1 h2 ↦ by rw [mem_Iio] at h1; rw [mem_Ioi] at h2; linarith)
    (image_subset_iff.2 fun r hr ↦ (h0 hr).imp id fun h1 ↦ mem_Ioi.2 (by linarith)) with hs | hs
  · exact h.1 (key (.of_forall hf0) (mem_of_superset hr₀' (image_subset_iff.1 hs)) hdich)
  · refine h.2 ((key (g := fun r ↦ 1 - f r) ?_ ?_ fun δ hδ ↦ ?_).congr' ?_)
    · filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
      exact hadd hr ▸ div_nonneg measureReal_nonneg measureReal_nonneg
    · filter_upwards [hr₀'] with r hr
      have h1 : 3 / 4 < f r := image_subset_iff.1 hs hr
      linarith
    · filter_upwards [hdich δ hδ] with r hr
      rwa [sub_sub_cancel, or_comm]
    · filter_upwards [Ioo_mem_nhdsGT hρ] with r hr using (hadd hr).symm

/-- **The reduced boundary is contained in the essential boundary.** -/
theorem reducedBoundary_subset_essentialBoundary (hn : 2 ≤ finrank ℝ E)
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    reducedBoundary μ Ω A ⊆ essentialBoundary μ A := by
  obtain ⟨c, hc0, hc⟩ := exists_density_estimates μ hn
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  intro x hx
  have key (m : ℝ → ℝ) (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ finrank ℝ E ≤ m r) :
      ¬ Tendsto (fun r ↦ m r / μ.real (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro h
    have h1 : c / μ.real (ball (0 : E) 1) ≤ 0 := by
      refine ge_of_tendsto h ?_
      filter_upwards [hm, self_mem_nhdsWithin] with r hr hr0
      have hr0' : 0 < r := hr0
      rw [Measure.addHaar_real_closedBall μ x hr0'.le, div_le_div_iff₀ hω (by positivity)]
      nlinarith
    exact (div_pos hc0 hω).not_ge h1
  exact ⟨key _ ((hc Ω A hA hu x hx).mono fun r hr ↦ hr.1),
    key _ ((hc Ω A hA hu x hx).mono fun r hr ↦ hr.2.1)⟩

/-- **Federer's theorem**: for a set of finite perimeter in `Ω`, the points of the essential
boundary in `Ω` which are not in the reduced boundary form a set of `(n-1)`-dimensional Hausdorff
measure zero. -/
theorem hausdorffMeasure_essentialBoundary_diff_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    μH[((finrank ℝ E - 1 : ℕ) : ℝ)] ((essentialBoundary μ A ∩ Ω) \ reducedBoundary μ Ω A) = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_pow_le_perimeterMeasure μ hn
  have hω : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  refine hausdorffMeasure_eq_zero_of_frequently_le (μ := perimeterMeasure μ Ω A)
    (by exact_mod_cast (by omega : 0 < finrank ℝ E - 1))
    (measure_mono_null (fun y hy ↦ hy.2) (perimeterMeasure_compl_reducedBoundary hu))
    fun x ⟨⟨hxe, hxΩ⟩, _⟩ ↦ ?_
  obtain ⟨δ, hδ, hfr⟩ := exists_frequently_density_mem_Icc hA hxΩ hxe
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hxΩ)
  set κ : ℝ := (δ * μ.real (ball (0 : E) 1)) ^ (1 - 1 / (finrank ℝ E : ℝ)) / C
  have hκ : 0 < κ := by positivity
  refine ⟨ENNReal.ofReal κ, (ENNReal.ofReal_pos.2 hκ).ne',
    (hfr.and_eventually (Ioo_mem_nhdsGT hρ)).mono fun r ⟨⟨h1, h2⟩, hr⟩ ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  rw [Measure.addHaar_real_closedBall μ x hr0.le, mul_left_comm, mul_comm] at h1 h2
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul hκ.le]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [← measureReal_def, div_mul_eq_mul_div, div_le_iff₀' hC0]
  exact hC Ω A hA hu x r hr0 ((ball_subset_ball hr.2.le).trans hb) _ (by positivity) h1 h2

end PDEResLib
