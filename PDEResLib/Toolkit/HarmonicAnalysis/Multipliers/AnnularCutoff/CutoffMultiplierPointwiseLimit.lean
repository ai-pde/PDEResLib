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

noncomputable section

namespace AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → ℝ}

omit [FiniteDimensional ℝ V] [BorelSpace V] [InnerProductSpace ℝ V] [MeasurableSpace V] in
/-- `Ψ_ε(w) = 1` for all sufficiently small `ε > 0`, when `w ≠ 0`. -/
theorem eventually_cutoff_eq_one (hη : IsProfile η) {w : V} (hw : w ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cutoff η ε w = 1 := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  filter_upwards [Ioo_mem_nhdsGT (lt_min hw' (inv_pos.2 hw'))] with ε hε
  exact cutoff_eq_one hη hε.1 (hε.2.trans_le (min_le_left _ _))
    ((le_inv_comm₀ hw' hε.1).2 (hε.2.le.trans (min_le_right _ _)))

/-- **Removing the cutoff**: `𝓕⁻ (Ψ_ε g h)(x) → 𝓕⁻ (g h)(x)` as `ε → 0⁺`, for a bounded
measurable real symbol `g` and an integrable `h`. -/
theorem tendsto_fourierInv_cutoff_mul [Nontrivial V] (hη : IsProfile η) {g : V → ℝ}
    (hgm : Measurable g)
    {B : ℝ} (hgB : ∀ w, |g w| ≤ B) {h : V → ℂ} (hh : Integrable h) (x : V) :
    Tendsto (fun ε : ℝ ↦ 𝓕⁻ (fun w ↦ ((cutoff η ε w * g w : ℝ) : ℂ) * h w) x) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun w ↦ ((g w : ℝ) : ℂ) * h w) x)) := by
  obtain ⟨Bc, hBc1, hBc⟩ := abs_cutoff_le (V := V) hη
  simp only [Real.fourierInv_eq]
  have hm := hη.smooth.continuous.measurable
  refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ Bc * B * ‖h w‖)
    (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ Eventually.of_forall fun w ↦ ?_)
    (hh.norm.const_mul _) ?_
  · unfold cutoff
    fun_prop
  · rw [Circle.norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    gcongr
    exacts [hBc ε w, hgB w]
  · filter_upwards [Measure.ae_ne volume 0] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutoff_eq_one hη hw] with ε hε
    rw [hε, one_mul]

end AnnularCutoff

end
