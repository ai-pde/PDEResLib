import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.AnnularCutoffMultiplier

/-!
# Pointwise limit of truncated multipliers as the cutoff is removed

For the smooth radial cutoff `Ψ_ε = AnnularCutoff.cutoff η ε` (equal to `1` on `ε < |ω| < ε⁻¹`),
a bounded measurable real symbol `g` and an integrable `h`,

  `𝓕⁻ (Ψ_ε g h)(x) → 𝓕⁻ (g h)(x)` as `ε → 0⁺`

(`AnnularCutoff.tendsto_fourierInv_cutoff_mul`), by dominated convergence: the integrand is
dominated by `B |h|` and converges pointwise off the origin since `Ψ_ε(ω) = 1` as soon as
`ε < min(|ω|, |ω|⁻¹)`.
-/

open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → ℝ}

/-- `v ↦ 𝐞(⟪v, x⟫) • F v` is integrable for integrable `F`. -/
theorem integrable_fourierChar_smul {F : V → ℂ} (hF : Integrable F) (x : V) :
    Integrable fun v : V ↦ (𝐞 ⟪v, x⟫ : Circle) • F v := by
  have hcont : Continuous fun w : V ↦ ((𝐞 ⟪w, x⟫ : Circle) : ℂ) :=
    continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  refine hF.norm.mono' (hcont.aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]

omit [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] [MeasurableSpace V] in
/-- `Ψ_ε(w) = 1` for all sufficiently small `ε > 0`, when `w ≠ 0`. -/
theorem eventually_cutoff_eq_one (hη : IsProfile η) {w : V} (hw : w ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cutoff η ε w = 1 := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hδ : 0 < min ‖w‖ ‖w‖⁻¹ := lt_min hw' (inv_pos.2 hw')
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have h1 : ε < ‖w‖ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have h2 : ε < ‖w‖⁻¹ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  refine cutoff_eq_one hη hε.1 h1 ?_
  rw [← inv_inv ‖w‖]
  exact (inv_lt_inv₀ (inv_pos.2 hw') hε.1).2 h2

/-- **Removing the cutoff**: `𝓕⁻ (Ψ_ε g h)(x) → 𝓕⁻ (g h)(x)` as `ε → 0⁺`, for a bounded
measurable real symbol `g` and an integrable `h`. -/
theorem tendsto_fourierInv_cutoff_mul [Nontrivial V] (hη : IsProfile η) {g : V → ℝ}
    (hgm : Measurable g)
    {B : ℝ} (hgB : ∀ w, |g w| ≤ B) {h : V → ℂ} (hh : Integrable h) (x : V) :
    Tendsto (fun ε : ℝ ↦ 𝓕⁻ (fun w ↦ ((cutoff η ε w * g w : ℝ) : ℂ) * h w) x) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun w ↦ ((g w : ℝ) : ℂ) * h w) x)) := by
  obtain ⟨Bc, hBc1, hBc⟩ := abs_cutoff_le (V := V) hη
  simp only [Real.fourierInv_eq]
  have hcont : Continuous fun w : V ↦ ((𝐞 ⟪w, x⟫ : Circle) : ℂ) :=
    continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  have hmeas_cut : ∀ ε : ℝ, Measurable fun w : V ↦ cutoff η ε w := by
    intro ε
    unfold cutoff
    exact (hη.smooth.continuous.measurable.comp (measurable_norm.div_const ε)).mul
      (hη.smooth.continuous.measurable.comp
      (measurable_const.div (measurable_const.mul measurable_norm)))
  refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ Bc * B * ‖h w‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    refine hcont.aestronglyMeasurable.smul (AEStronglyMeasurable.mul ?_ hh.aestronglyMeasurable)
    exact (Complex.continuous_ofReal.measurable.comp ((hmeas_cut ε).mul hgm)).aestronglyMeasurable
  · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun w ↦ ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    gcongr
    · exact hBc ε w
    · exact hgB w
  · exact hh.norm.const_mul _
  · have h0 : ∀ᵐ w : V ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one hη hw] with ε hε
    rw [hε, one_mul]

end AnnularCutoff

end
