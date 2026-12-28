import PDE.FunctionSpaces.SobolevSpace.MollificationConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Density of test functions in `Lᵖ(U)`

For an open set `U ⊆ ℝᵈ` and `1 ≤ p < ∞`, the test functions `C_c^∞(U)` are dense in `Lᵖ(U)`:
`exists_test_eLpNorm_sub_le` produces, for every `g ∈ Lᵖ(U)` and `η > 0`, some `ψ ∈ C_c^∞(U)`
with `‖g − ψ‖_{Lᵖ(U)} ≤ η`.

The proof truncates `g` to a compact exhaustion `Kₘ ⊆ U` (`exhaustK`; dominated convergence) and
mollifies the truncation with a bump of radius smaller than `dist(Kₘ, ∂U)`
(`tendsto_eLpNorm_convolution_normed_sub`), which yields a smooth function compactly supported in
`U`.
-/

open MeasureTheory ENNReal Filter Topology Metric
open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The compact exhaustion `Kₘ = closedBall 0 m ∖ thickening (1/(m+1)) Uᶜ` of an open set `U`. -/
noncomputable def exhaustK (U : Set (Fin d → ℝ)) (m : ℕ) : Set (Fin d → ℝ) :=
  closedBall (0 : Fin d → ℝ) m ∩ (thickening (1 / ((m : ℝ) + 1)) Uᶜ)ᶜ

theorem isCompact_exhaustK (m : ℕ) : IsCompact (exhaustK U m) :=
  (isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl

theorem exhaustK_subset (m : ℕ) : exhaustK U m ⊆ U := by
  intro x hx
  by_contra h
  exact hx.2 (self_subset_thickening (by positivity) _ h)

theorem exhaustK_mono : Monotone (exhaustK U) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  intro x hx
  refine ⟨closedBall_subset_closedBall (by push_cast; linarith) hx.1, fun h ↦ hx.2 ?_⟩
  refine thickening_mono ?_ _ h
  rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
  push_cast; linarith

theorem exists_mem_exhaustK (hU : IsOpen U) {x : Fin d → ℝ} (hx : x ∈ U) :
    ∃ m : ℕ, x ∈ exhaustK U m := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (1 / r))
  refine ⟨m, mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)),
    fun h ↦ ?_⟩
  rw [mem_thickening_iff] at h
  obtain ⟨z, hz, hxz⟩ := h
  have h1 : 1 / ((m : ℝ) + 1) < r := by
    have h2 : 1 / r < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
    rwa [div_lt_iff₀ hr, ← div_lt_iff₀' (by positivity)] at h2
  exact hz (hrU (mem_ball.mpr (by rw [dist_comm]; exact lt_trans hxz h1)))

theorem eventually_mem_exhaustK (hU : IsOpen U) {x : Fin d → ℝ} (hx : x ∈ U) :
    ∀ᶠ m in atTop, x ∈ exhaustK U m := by
  obtain ⟨m, hm⟩ := exists_mem_exhaustK hU hx
  exact eventually_atTop.2 ⟨m, fun n hn ↦ exhaustK_mono hn hm⟩

/-- Truncation to the exhaustion converges in `Lᵖ(U)`. -/
theorem tendsto_eLpNorm_indicator_exhaustK_sub (hU : IsOpen U) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p (μU d U)) :
    Tendsto (fun m ↦ eLpNorm (fun x ↦ g x - (exhaustK U m).indicator g x) p (μU d U)) atTop
      (𝓝 0) := by
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hlint : Tendsto (fun m ↦ ∫⁻ x, ‖g x - (exhaustK U m).indicator g x‖ₑ ^ p.toReal ∂(μU d U))
      atTop (𝓝 0) := by
    have h0 : (∫⁻ (x : Fin d → ℝ), ‖(0 : ℝ)‖ₑ ^ p.toReal ∂(μU d U)) = 0 := by
      simp [ENNReal.zero_rpow_of_pos hpR]
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖g x‖ₑ ^ p.toReal) ?_ ?_ ?_ ?_
    · intro m
      have hm : AEMeasurable (fun x ↦ ‖g x - (exhaustK U m).indicator g x‖ₑ ^ p.toReal)
          (μU d U) :=
        (hg.aestronglyMeasurable.sub (hg.aestronglyMeasurable.indicator (isCompact_exhaustK (U := U) m).measurableSet)).aemeasurable.enorm.pow_const _
      exact hm
    · intro m
      refine ae_of_all _ fun x ↦ ?_
      refine ENNReal.rpow_le_rpow ?_ hpR.le
      by_cases hx : x ∈ exhaustK U m
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · have := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg.aestronglyMeasurable] at this
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp this |>.ne
    · have hmem : ∀ᵐ x ∂(μU d U), x ∈ U := by unfold μU; exact ae_restrict_mem hU.measurableSet
      filter_upwards [hmem] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_exhaustK hU hx] with m hm
      simp [Set.indicator_of_mem hm, ENNReal.zero_rpow_of_pos hpR]
  have heq : ∀ m, eLpNorm (fun x ↦ g x - (exhaustK U m).indicator g x) p (μU d U)
      = (∫⁻ x, ‖g x - (exhaustK U m).indicator g x‖ₑ ^ p.toReal ∂(μU d U)) ^ (1 / p.toReal) :=
    fun m ↦ eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hg.aestronglyMeasurable.sub
      (hg.aestronglyMeasurable.indicator (isCompact_exhaustK (U := U) m).measurableSet))
  simp_rw [heq]
  have h0 : (0 : ℝ≥0∞) = 0 ^ (1 / p.toReal) := by
    rw [ENNReal.zero_rpow_of_pos (by positivity)]
  rw [h0]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp hlint

/-- The convolution of a function supported in a compact `K` with a bump of radius `≤ δ` is
supported in the closed `δ`-thickening of `K`. -/
theorem tsupport_convolution_normed_subset {K : Set (Fin d → ℝ)} {h : (Fin d → ℝ) → ℝ}
    (hh : Function.support h ⊆ K) (φ : ContDiffBump (0 : Fin d → ℝ)) {δ : ℝ} (hδ : φ.rOut ≤ δ) :
    tsupport (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) ⊆ cthickening δ K := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := h) (g := φ.normed volume) hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsub
  rw [φ.support_normed_eq] at hb
  refine mem_cthickening_of_dist_le x a δ _ (hh ha) ?_
  rw [← hab, dist_eq_norm, add_sub_cancel_left]
  exact le_trans (le_of_lt (mem_ball_zero_iff.mp hb)) hδ

/-- **Density of `C_c^∞(U)` in `Lᵖ(U)`**, `1 ≤ p < ∞`. -/
theorem exists_test_eLpNorm_sub_le (hU : IsOpen U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g p (μU d U)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ ψ ∈ Cc_inftyU d U, eLpNorm (fun x ↦ g x - ψ x) p (μU d U) ≤ η := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hη2 : η / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hη]
  -- truncation
  have htr := tendsto_eLpNorm_indicator_exhaustK_sub hU hp0 hpt hg
  rw [ENNReal.tendsto_nhds_zero] at htr
  obtain ⟨m, hm⟩ := eventually_atTop.1 (htr (η / 2) (pos_iff_ne_zero.mpr hη2))
  set K := exhaustK U m with hKdef
  have hK : IsCompact K := isCompact_exhaustK m
  have hKU : K ⊆ U := exhaustK_subset m
  set h : (Fin d → ℝ) → ℝ := K.indicator g with hhdef
  have hh : MemLp h p volume := by
    rw [hhdef, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
    exact hg.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable hp1
  have hh_supp : Function.support h ⊆ K := Set.support_indicator_subset
  -- mollification radius
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  have hconv := tendsto_eLpNorm_convolution_normed_sub hp1 hpt hh
  rw [ENNReal.tendsto_nhds_zero] at hconv
  have hr := (Mollifier.tendsto_stdBumpSeq_rOut (d := d)).eventually (gt_mem_nhds hδ)
  obtain ⟨n, hn1, hn2⟩ := ((hconv (η / 2) (pos_iff_ne_zero.mpr hη2)).and hr).exists
  set φ := Mollifier.stdBumpSeq (d := d) n with hφ
  set ψ := h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume with hψ
  have hψ_supp : tsupport ψ ⊆ cthickening δ K :=
    tsupport_convolution_normed_subset hh_supp φ hn2.le
  have hψ_mem : ψ ∈ Cc_inftyU d U := by
    refine ⟨?_, hψ_supp.trans hKδ, ?_⟩
    · exact HasCompactSupport.of_support_subset_isCompact hK.cthickening
        ((subset_tsupport _).trans hψ_supp)
    · exact HasCompactSupport.contDiff_convolution_right _ φ.hasCompactSupport_normed hh_loc
        (φ.contDiff_normed (n := ⊤))
  refine ⟨ψ, hψ_mem, ?_⟩
  have hψ_cont : Continuous ψ :=
    φ.hasCompactSupport_normed.continuous_convolution_right _ hh_loc φ.continuous_normed
  have hsplit : (fun x ↦ g x - ψ x) = fun x ↦ (g x - h x) + (h x - ψ x) := by
    funext x; ring
  have hm1 : AEStronglyMeasurable (fun x ↦ g x - h x) (μU d U) :=
    hg.aestronglyMeasurable.sub (hg.aestronglyMeasurable.indicator hK.measurableSet)
  have hm2 : AEStronglyMeasurable (fun x ↦ h x - ψ x) (μU d U) :=
    ((hg.aestronglyMeasurable.indicator hK.measurableSet).sub hψ_cont.aestronglyMeasurable)
  calc eLpNorm (fun x ↦ g x - ψ x) p (μU d U)
      = eLpNorm (fun x ↦ (g x - h x) + (h x - ψ x)) p (μU d U) := by rw [hsplit]
    _ ≤ eLpNorm (fun x ↦ g x - h x) p (μU d U) + eLpNorm (fun x ↦ h x - ψ x) p (μU d U) :=
        eLpNorm_add_le hp1
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add (hm m le_rfl) ?_
        calc eLpNorm (fun x ↦ h x - ψ x) p (μU d U)
            ≤ eLpNorm (fun x ↦ h x - ψ x) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
          _ = eLpNorm (fun x ↦ ψ x - h x) p volume := by
              have : (fun x ↦ h x - ψ x) = h - ψ := rfl
              rw [this, eLpNorm_sub_comm]; rfl
          _ ≤ η / 2 := hn1
    _ = η := ENNReal.add_halves η

/-! ## Cauchy–Schwarz for the `L²` pairing -/

/-- **Cauchy–Schwarz**: `|∫ f g| ≤ ‖f‖_{L²} ‖g‖_{L²}` for `f, g ∈ L²(μ)`. -/
theorem abs_integral_mul_le_eLpNorm_mul {μ : Measure (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h1 : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  have h2 := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [h1, Lp.norm_toLp, Lp.norm_toLp] at h2
  exact h2

end Sobolev
