import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimateTop
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInequality

/-!
# Nash's inequality

For `f ∈ L¹(E) ∩ W^{1,2}(E)` on a Euclidean space of dimension `n ≥ 1`,
`‖f‖₂^{1+2/n} ≤ C ‖∇f‖₂ ‖f‖₁^{2/n}`.

## Main results

* `eLpNorm_two_le_mul_add`: the inequality `‖f‖₂ ≤ r ‖∇f‖₂ + |B_r|^{−1/2} ‖f‖₁` for every `r > 0`.
* `eLpNorm_two_rpow_le_nash`: **Nash's inequality**.

## Implementation notes

The mean over balls of radius `r` differs from `f` by at most `r ‖∇f‖₂` in `L²`, and Young's
inequality bounds it by `|B_r|^{−1/2} ‖f‖₁`. Nash's inequality follows by the choice of `r`. The
proof holds in all dimensions.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, American Journal of
  Mathematics 80 (1958), 931–954.
-/

open MeasureTheory Set Metric Module Filter
open scoped ENNReal Convolution Topology

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-- **Nash's inequality with a parameter**: `‖f‖₂ ≤ r ‖∇f‖₂ + |B_r|^{−1/2} ‖f‖₁` for every
`r > 0`. -/
theorem eLpNorm_two_le_mul_add (hf : MemWkp volume ⊤ 2 1 f) {r : ℝ} (hr : 0 < r) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal r * eLpNorm (weakFDeriv volume ⊤ f) 2 volume +
      volume (ball (0 : E) r) ^ (-(1 / 2) : ℝ) * eLpNorm f 1 volume := by
  have hf2 : MemLp f 2 volume := by simpa using hf.memLp
  have hV0 : volume (ball (0 : E) r) ≠ 0 := (measure_ball_pos volume _ hr).ne'
  have hVt : volume (ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  set V := volume.real (ball (0 : E) r) with hV
  have hVp : 0 < V := ENNReal.toReal_pos hV0 hVt
  set K : E → ℝ := (ball (0 : E) r).indicator fun _ ↦ V⁻¹ with hK
  have hKi : Integrable K volume :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const hVt)
  have hK1 : ∫ t, K t = 1 := by
    rw [hK, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hVp.ne'
  have hKn : ∫⁻ t, ‖K t‖ₑ = 1 := by
    have h0 : ∀ t, 0 ≤ K t := fun t ↦ indicator_nonneg (fun _ _ ↦ by positivity) t
    simp_rw [Real.eNorm_of_nonneg (h0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (.of_forall h0), hK1, ENNReal.ofReal_one]
  have hK2 : eLpNorm K 2 volume = volume (ball (0 : E) r) ^ (-(1 / 2) : ℝ) := by
    have h1 : ‖V⁻¹‖ₑ = (volume (ball (0 : E) r))⁻¹ := by
      rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hVp, hV,
        ofReal_measureReal hVt]
    rw [hK, eLpNorm_indicator_const (measurableSet_ball (x := (0 : E))).nullMeasurableSet
      two_ne_zero ENNReal.ofNat_ne_top, h1,
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hV0 hVt]
    norm_num
  have h1 : eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) 2 volume ≤
      ENNReal.ofReal r * eLpNorm (weakFDeriv volume ⊤ f) 2 volume := by
    refine (eLpNorm_convolution_sub_le_lintegral hKi hK1 hf2 one_le_two).trans ?_
    calc ∫⁻ t, ‖K t‖ₑ * eLpNorm (fun x ↦ f (x - t) - f x) 2 volume
        ≤ ∫⁻ t, ‖K t‖ₑ * (ENNReal.ofReal r * eLpNorm (weakFDeriv volume ⊤ f) 2 volume) := by
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : t ∈ ball (0 : E) r
          · refine mul_le_mul' le_rfl ?_
            have h2 := hf.eLpNorm_sub_comp_add_le_of_one_le one_le_two (A := univ) (h := -t)
              fun _ _ _ _ ↦ trivial
            simp only [← sub_eq_add_neg, Measure.restrict_univ, eNorm_neg] at h2
            refine h2.trans (mul_le_mul' ?_ (by simp))
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 ht).le
          · simp [hK, indicator_of_notMem ht]
      _ = _ := by rw [lintegral_mul_const'' _ hKi.aestronglyMeasurable.eNorm, hKn, one_mul]
  have h2 := YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv volume hKi.aestronglyMeasurable
    hf2.aestronglyMeasurable (p := 1) (r := 2) (q := 2) le_rfl one_le_two (by simp)
  rw [hK2] at h2
  have h3 : f = K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f -
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) := by simp
  have hcm : AEStronglyMeasurable (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) volume :=
    hKi.aestronglyMeasurable.convolution _ hf2.aestronglyMeasurable
  calc eLpNorm f 2 volume = eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f -
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f)) 2 volume := by rw [← h3]
    _ ≤ _ := (eLpNorm_sub_le one_le_two).trans
        ((add_comm _ _).trans_le (add_le_add h1 h2))

/-- The optimization in the parameter, for real numbers. -/
private theorem rpow_le_of_forall_le_mul_add {A G M β n : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hM : 0 ≤ M) (hβ : 0 < β) (hn : 0 < n)
    (h : ∀ r : ℝ, 0 < r → A ≤ r * G + (r ^ n * β) ^ (-(1 / 2) : ℝ) * M) :
    A ^ (1 + 2 / n) ≤ 2 ^ (1 + 2 / n) * β ^ (-(1 / n)) * (G * M ^ (2 / n)) := by
  rcases hA.eq_or_lt with rfl | hA
  · rw [Real.zero_rpow (by positivity)]
    positivity
  -- the inequality for every larger number in place of `G`
  have key (G' : ℝ) (hG' : G < G') :
      A ^ (1 + 2 / n) ≤ 2 ^ (1 + 2 / n) * β ^ (-(1 / n)) * (G' * M ^ (2 / n)) := by
    have hG0 : 0 < G' := hG.trans_lt hG'
    set r := A / (2 * G') with hr
    have hr0 : 0 < r := by positivity
    have h1 : r * G ≤ A / 2 := by
      calc r * G ≤ r * G' := by gcongr
        _ = A / 2 := by
            rw [hr]
            field_simp
    have h2 : A / 2 ≤ (r ^ n * β) ^ (-(1 / 2) : ℝ) * M := by linarith [h r hr0]
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 2 / n)
    have e1 : -(1 / 2 : ℝ) * (2 / n) = -(1 / n) := by
      field_simp
    have e2 : n * -(1 / n) = -1 := by
      field_simp
    rw [Real.mul_rpow (by positivity) hM, ← Real.rpow_mul (by positivity), e1,
      Real.mul_rpow (by positivity) hβ.le, ← Real.rpow_mul hr0.le, e2, Real.rpow_neg_one,
      Real.div_rpow hA.le zero_le_two, div_le_iff₀ (by positivity)] at h3
    rw [Real.rpow_add hA, Real.rpow_one, Real.rpow_add two_pos, Real.rpow_one]
    calc A * A ^ (2 / n) ≤ A * (r⁻¹ * β ^ (-(1 / n)) * M ^ (2 / n) * 2 ^ (2 / n)) := by gcongr
      _ = _ := by
          rw [hr]
          field_simp
  have hlim : Tendsto (fun G' ↦ 2 ^ (1 + 2 / n) * β ^ (-(1 / n)) * (G' * M ^ (2 / n))) (𝓝[>] G)
      (𝓝 (2 ^ (1 + 2 / n) * β ^ (-(1 / n)) * (G * M ^ (2 / n)))) :=
    ((continuous_id.mul_const _).const_mul _).continuousWithinAt
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- **Nash's inequality**: `‖f‖₂^{1+2/n} ≤ 2^{1+2/n} |B₁|^{−1/n} ‖∇f‖₂ ‖f‖₁^{2/n}` in dimension
`n ≥ 1`. -/
theorem eLpNorm_two_rpow_le_nash [Nontrivial E] (hf : MemWkp volume ⊤ 2 1 f)
    (hf1 : MemLp f 1 volume) :
    (eLpNorm f 2 volume).toReal ^ (1 + 2 / (finrank ℝ E : ℝ)) ≤
      2 ^ (1 + 2 / (finrank ℝ E : ℝ)) * volume.real (ball (0 : E) 1) ^ (-(1 / (finrank ℝ E : ℝ))) *
        ((eLpNorm (weakFDeriv volume ⊤ f) 2 volume).toReal *
          (eLpNorm f 1 volume).toReal ^ (2 / (finrank ℝ E : ℝ))) := by
  have hD : eLpNorm (weakFDeriv volume ⊤ f) 2 volume ≠ ⊤ := by
    simpa using (hf.memLp_weakFDeriv le_rfl).eLpNorm_ne_top
  have hB : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hβ : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' hB
  refine rpow_le_of_forall_le_mul_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hβ (by exact_mod_cast finrank_pos) fun r hr ↦ ?_
  have h1 := eLpNorm_two_le_mul_add hf hr
  have hX : 0 < r ^ (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) := by positivity
  have h2 : volume (ball (0 : E) r) =
      ENNReal.ofReal (r ^ (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos volume _ hr, ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal hB, Real.rpow_natCast]
  rw [h2, ENNReal.ofReal_rpow_of_pos hX, ← ENNReal.ofReal_toReal hD,
    ← ENNReal.ofReal_toReal hf1.eLpNorm_ne_top, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    at h1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

end PDEResLib
