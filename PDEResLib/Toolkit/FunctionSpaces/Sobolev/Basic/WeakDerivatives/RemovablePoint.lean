import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# Removable points for weak differentials

Let `f` be `C¹` on `Ω \ {x₀}` with `f` and its classical differential locally integrable on `Ω`.

* `PDEResLib.hasWeakFDeriv_of_contDiffOn_diff_singleton`: if `r⁻¹ ∫_{B(x₀, r)} |f| → 0` as `r → 0`,
  the classical differential is a weak differential of `f` on all of `Ω`.
* `PDEResLib.hasWeakFDeriv_of_contDiffOn_of_norm_le_rpow`: this holds at `x₀ = 0` if
  `‖f x‖ ≤ C ‖x‖^β` near `0` with `β > 1 - dim E`.

The point is removed with cutoffs `ζₖ`, equal to `1` near `x₀` and supported in `B(x₀, rₖ)`, `rₖ →
0`: `f - ζₖ f → f` and `D(f - ζₖ f) → Df` in `L¹(K)` for compact `K ⊆ Ω`, since the term with `Dζₖ`
is bounded by `M rₖ⁻¹ ∫_{B(x₀, rₖ)} |f|`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- `∫_{K ∩ B(x₀, rₖ)} |g| → 0` as `rₖ → 0` for `g ∈ L¹(K)`. -/
private theorem tendsto_setLIntegral_indicator_ball (x₀ : E) {K : Set E} {g : E → F}
    (hg : IntegrableOn g K μ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun k ↦ ∫⁻ x in K, (ball x₀ (r k)).indicator (‖g ·‖ₑ) x ∂μ) atTop (𝓝 0) := by
  simpa only [lintegral_indicator measurableSet_ball] using tendsto_setLIntegral_zero hg.2.ne
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_measure_ball_nhdsGT_zero μ x₀).comp hr) (fun _ ↦ zero_le)
        fun _ ↦ Measure.restrict_le_self _)

/-- **Removable points**: if `f` is `C¹` on `Ω \ {x₀}`, `f` and its classical differential are
locally integrable on `Ω`, and `r⁻¹ ∫_{B(x₀, r)} |f| → 0` as `r → 0⁺`, then the classical
differential is a weak differential of `f` on all of `Ω`. -/
theorem hasWeakFDeriv_of_contDiffOn_diff_singleton {f : E → F} {x₀ : E}
    (hf : ContDiffOn ℝ 1 f ((Ω : Set E) \ {x₀})) (hfi : LocallyIntegrableOn f Ω μ)
    (hDfi : LocallyIntegrableOn (fderiv ℝ f) Ω μ)
    (hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ * ∫⁻ x in ball x₀ r, ‖f x‖ₑ ∂μ) (𝓝[>] 0)
      (𝓝 0)) :
    HasWeakFDeriv μ Ω f (fderiv ℝ f) := by
  refine hasWeakFDeriv_of_tendsto_lintegral hfi hDfi fun K hK hKΩ ↦ ?_
  obtain ⟨M, hM0, hM⟩ := exists_cutoff_half_ball E
  have hr (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hr0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hr⟩
  choose ζ hζ hζI hζ1 hζ0 hDζ using fun k ↦ hM x₀ (hr k)
  have hfx (x) (hx : x ∈ Ω) (hne : x ≠ x₀) : ContDiffAt ℝ 1 f x :=
    hf.contDiffAt ((Ω.isOpen.sdiff isClosed_singleton).mem_nhds ⟨hx, hne⟩)
  have hζe (k x) {t : ℝ≥0∞} : ‖ζ k x‖ₑ * t ≤
      (ball x₀ (1 / ((k : ℝ) + 1))).indicator (fun _ ↦ t) x := by
    by_cases hx : x ∈ ball x₀ (1 / ((k : ℝ) + 1))
    · rw [indicator_of_mem hx, ← ofReal_norm, Real.norm_of_nonneg (hζI k x).1]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (hζI k x).2)
    · simp [hζ0 k x hx]
  refine ⟨Ω, fun k x ↦ f x - ζ k x • f x, fun k ↦ fderiv ℝ fun x ↦ f x - ζ k x • f x, hKΩ,
    .of_forall fun k ↦ hasWeakFDeriv_of_contDiffOn fun x hx ↦ ContDiffAt.contDiffWithinAt ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_indicator_ball x₀ (hfi.integrableOn_compact_subset hKΩ hK) hr0)
      (fun _ ↦ zero_le) fun k ↦ lintegral_mono fun x ↦ ?_, ?_⟩
  · rcases eq_or_ne x x₀ with rfl | hne
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds x (half_pos (hr k))] with y hy
      rw [hζ1 k y hy, one_smul, sub_self]
    · exact (hfx x hx hne).sub (((hζ k).of_le (by simp)).contDiffAt.smul (hfx x hx hne))
  · rw [sub_sub_cancel_left, eNorm_neg, eNorm_smul]
    exact hζe k x
  have hB := (tendsto_setLIntegral_indicator_ball x₀
    (hDfi.integrableOn_compact_subset hKΩ hK) hr0).add
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (hlim.comp hr0)
    (.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ ↦ zero_le)
    fun k ↦ ?_
  have hne : ∀ᵐ x ∂μ.restrict K, x ≠ x₀ :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton x₀))
  calc _ ≤ ∫⁻ x in K, (ball x₀ (1 / ((k : ℝ) + 1))).indicator (‖fderiv ℝ f ·‖ₑ) x +
        (ball x₀ (1 / ((k : ℝ) + 1))).indicator
          (fun x ↦ ENNReal.ofReal M * ENNReal.ofReal (1 / ((k : ℝ) + 1))⁻¹ * ‖f x‖ₑ) x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne, ae_restrict_mem hK.measurableSet] with x hx hxK
        have hfd := (hfx x (hKΩ hxK) hx).differentiableAt one_ne_zero
        have hζd := (hζ k).differentiable (by simp) x
        rw [fderiv_fun_sub hfd (hζd.fun_smul hfd), fderiv_fun_smul hζd hfd, sub_sub_cancel_left,
          eNorm_neg]
        refine (eNorm_add_le (E := E →L[ℝ] F) _ _).trans (add_le_add ?_ ?_)
        · rw [eNorm_smul]; exact hζe k x
        · rw [← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply,
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (f x)]
          by_cases hx' : x ∈ ball x₀ (1 / ((k : ℝ) + 1))
          · rw [indicator_of_mem hx', ← ENNReal.ofReal_mul hM0]
            gcongr
            exact hDζ k x
          · have h0 : fderiv ℝ (ζ k) x = 0 := IsLocalMin.fderiv_eq_zero
              (.of_forall fun y ↦ (hζ0 k x hx').trans_le (hζI k y).1)
            simp [h0]
    _ ≤ _ := by
        rw [lintegral_add_left' ((hDfi.integrableOn_compact_subset hKΩ hK).1.eNorm.indicator
          measurableSet_ball)]
        refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans_eq ?_)
        rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ (by finiteness),
          mul_assoc, Function.comp_apply]

/-- **Removable points with a power bound**: if `f` is `C¹` on `Ω \ {0}`, `f, Df ∈ L¹_loc(Ω)` and
`‖f x‖ ≤ C ‖x‖^β` near `0` with `β > 1 - dim E`, then the classical differential is a weak
differential of `f` on `Ω`. -/
theorem hasWeakFDeriv_of_contDiffOn_of_norm_le_rpow {f : E → F}
    (hf : ContDiffOn ℝ 1 f ((Ω : Set E) \ {0})) (hfi : LocallyIntegrableOn f Ω μ)
    (hDfi : LocallyIntegrableOn (fderiv ℝ f) Ω μ) {C β ρ : ℝ} (hβ : 1 - finrank ℝ E < β)
    (hρ : 0 < ρ) (hb : ∀ x, x ≠ 0 → ‖x‖ < ρ → ‖f x‖ ≤ C * ‖x‖ ^ β) :
    HasWeakFDeriv μ Ω f (fderiv ℝ f) := by
  refine hasWeakFDeriv_of_contDiffOn_diff_singleton hf hfi hDfi ?_
  have hβ' : 0 < finrank ℝ E + β - 1 := by linarith
  set A := ENNReal.ofReal C * (ENNReal.ofReal (finrank ℝ E / (finrank ℝ E + β)) * μ (ball 0 1))
  have hA : A ≠ ⊤ := by finiteness [(measure_ball_lt_top (μ := μ) (x := (0 : E)) (r := 1)).ne]
  have hlim : Tendsto (fun r : ℝ ↦ A * ENNReal.ofReal (r ^ (finrank ℝ E + β - 1))) (𝓝[>] 0)
      (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 _ (.inr hβ'.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow hβ'.ne'] at h
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h) (.inr hA)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have h1 : ∫⁻ x in ball 0 r, ‖f x‖ₑ ∂μ ≤ ∫⁻ x in ball 0 r, ENNReal.ofReal C * ‖x‖ₑ ^ β ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : E)))] with x hx hx0
    rw [← ofReal_norm, ← ofReal_norm x, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx0),
      ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hb x hx0 ((mem_ball_zero_iff.1 hx).trans hr.2))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_norm_rpow μ (by linarith) hr.1,
    mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _)
      (by linarith))] at h1
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [Real.rpow_sub_one hr.1.ne', div_eq_inv_mul (r ^ _), ENNReal.ofReal_mul (inv_nonneg.2 hr.1.le)]
  ring

end PDEResLib
