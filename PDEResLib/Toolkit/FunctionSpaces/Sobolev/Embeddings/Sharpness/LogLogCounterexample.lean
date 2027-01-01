import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.RemovablePoint
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.MeasureTheory.Lp.EssentiallyUnbounded

/-!
# The endpoint embedding `W^{1,n} ⊆ L^∞` fails: `log log (1/|x|)`

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 2` with an additive
Haar measure `μ`. On the ball `Ω = B(0, e⁻¹)`, the function `u(x) = log log (1/|x|)` belongs to
`W^{1,n}(Ω)` but is not essentially bounded, so the endpoint case `p = n` of the Sobolev embedding
`W^{1,p} ⊆ L^∞` fails, and no estimate `‖v‖_{L^∞} ≤ C ‖v‖_{W^{1,n}}` holds (UMD PDE qualifying
exam, January 2011, Problem 2).

## Main results

* `PDEResLib.integrableOn_inv_mul_neg_log_rpow`: `∫₀^{1/e} dr / (r (log 1/r)^s) < ∞`, `s > 1`.
* `PDEResLib.memLp_log_neg_log_norm`, `PDEResLib.memLp_fderiv_log_neg_log_norm`: `u, Du ∈ Lⁿ(Ω)`.
* `PDEResLib.hasWeakFDeriv_log_neg_log_norm`, `PDEResLib.weakFDeriv_log_neg_log_norm_ae_eq`: the
  weak differential of `u` is its classical differential.
* `PDEResLib.memWkp_log_neg_log_norm`: `u ∈ W^{1,n}(Ω)`.
* `PDEResLib.eLpNorm_log_neg_log_norm_top`, `PDEResLib.not_memLp_top_log_neg_log_norm`:
  `u ∉ L^∞(Ω)`.
* `PDEResLib.not_exists_eLpNorm_top_le`: there is no `C < ∞` with
  `‖v‖_{L^∞(Ω)} ≤ C (‖v‖_{Lⁿ(Ω)} + ‖Dv‖_{Lⁿ(Ω)})` for all `v ∈ W^{1,n}(Ω)`.

## Implementation notes

* The radial integrals use `PDEResLib.lintegral_ball_norm_rpow`
  (`MeasureTheory/Integrals/RadialIntegrals.lean`) and Mathlib's polar-coordinate criterion
  `integrableOn_fun_norm_addHaar`; no coordinates are used. Off the origin
  `|Du(x)| = 1 / (|x| log(1/|x|))`, from `u = log (-(1/2) log |x|²)`.
* The origin is removable (`PDEResLib.hasWeakFDeriv_of_contDiffOn_of_norm_le_rpow`), since
  `|u| ≤ 2 |x|^{-1/2}` and `-1/2 > 1 - n`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

/-! ### Radial calculus -/

/-- `∫₀^{1/e} dy / (y (log(1/y))ⁿ) < ∞` for `n > 1` (antiderivative `(log(1/y))^{1-n}/(n-1)`). -/
theorem integrableOn_inv_mul_neg_log_rpow {n : ℝ} (hn : 1 < n) :
    IntegrableOn (fun y : ℝ ↦ y⁻¹ * (-Real.log y) ^ (-n)) (Ioo 0 (Real.exp (-1))) := by
  set F : ℝ → ℝ := fun y ↦ (-Real.log y) ^ (1 - n) / (n - 1)
  have hn1 : 0 < n - 1 := by linarith
  have hneg : ∀ y ∈ Ioc (0 : ℝ) (Real.exp (-1)), 0 < -Real.log y := fun y hy ↦ by
    have : Real.log y ≤ -1 := by
      calc Real.log y ≤ Real.log (Real.exp (-1)) := Real.log_le_log hy.1 hy.2
        _ = -1 := Real.log_exp _
    linarith
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      HasDerivAt F (y⁻¹ * (-Real.log y) ^ (-n)) y := fun y hy ↦ by
    have hL : 0 < -Real.log y := hneg y ⟨hy.1, hy.2.le⟩
    have h1 : HasDerivAt (fun y ↦ -Real.log y) (-(y⁻¹)) y := (Real.hasDerivAt_log hy.1.ne').neg
    refine ((h1.rpow_const (p := 1 - n) (Or.inl hL.ne')).div_const (n - 1)).congr_deriv ?_
    rw [show 1 - n - 1 = -n by ring]
    field_simp
    ring
  have hcont : ContinuousOn F (Icc 0 (Real.exp (-1))) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h0 | h0
    · subst h0
      have hF0 : F 0 = 0 := by
        simp only [F, Real.log_zero, neg_zero]
        rw [Real.zero_rpow (by linarith), zero_div]
      have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] 0) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        have h3 := ((tendsto_rpow_neg_atTop hn1).comp h1).div_const (n - 1)
        rw [zero_div] at h3
        refine h3.congr fun y ↦ ?_
        simp only [F, Function.comp_apply]
        congr 2; ring
      have h4 : ContinuousWithinAt F (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hF0]; exact hlim
      exact (continuousWithinAt_Ioi_iff_Ici.mp h4).mono Icc_subset_Ici_self
    · have hL : 0 < -Real.log y := hneg y ⟨h0, hy.2⟩
      exact ((((Real.continuousAt_log h0.ne').neg).rpow_const (Or.inl hL.ne')).div_const
        (n - 1)).continuousWithinAt
  have hnonneg : ∀ y ∈ Ioo (0 : ℝ) (Real.exp (-1)), 0 ≤ y⁻¹ * (-Real.log y) ^ (-n) :=
    fun y hy ↦ mul_nonneg (inv_nonneg.mpr hy.1.le)
      (Real.rpow_nonneg (hneg y ⟨hy.1, hy.2.le⟩).le _)
  exact (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg).mono_set
    Ioo_subset_Ioc_self

/-! ### The function `log log (1/|x|)` -/

section LogLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `0 < ‖x‖ < e⁻¹`, `log (1/‖x‖) > 1`. -/
private theorem one_lt_neg_log_norm {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ < Real.exp (-1)) :
    1 < -Real.log ‖x‖ := by
  have := Real.log_lt_log (norm_pos_iff.2 hx0) hx
  rw [Real.log_exp] at this
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `log log (1/‖x‖) ≤ log (1/‖x‖) ≤ 2 ‖x‖^{-1/2}` on `0 < ‖x‖ < e⁻¹`. -/
private theorem abs_log_neg_log_norm_le {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ < Real.exp (-1)) :
    |Real.log (-Real.log ‖x‖)| ≤ 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  have hL := one_lt_neg_log_norm hx0 hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [abs_of_pos (Real.log_pos hL)]
  have h1 : Real.log (-Real.log ‖x‖) ≤ -Real.log ‖x‖ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h2 : -Real.log ‖x‖ = 2 * Real.log (‖x‖ ^ (-(1 / 2 : ℝ))) := by
    rw [Real.log_rpow hpos]; ring
  have h3 : Real.log (‖x‖ ^ (-(1 / 2 : ℝ))) ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos _)).trans (by linarith)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `u = log log (1/‖x‖)` off the origin: `|Du(x)| = 1 / (‖x‖ log(1/‖x‖))`. -/
private theorem hasFDerivAt_log_neg_log_norm {x : E} (hx0 : x ≠ 0)
    (hx : ‖x‖ < Real.exp (-1)) :
    HasFDerivAt (fun y : E ↦ Real.log (-Real.log ‖y‖))
      ((-Real.log ‖x‖)⁻¹ • -((‖x‖ ^ 2)⁻¹ • innerSL ℝ x)) x := by
  have hL := one_lt_neg_log_norm hx0 hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have e : (fun y : E ↦ Real.log (-Real.log ‖y‖)) =
      fun y ↦ Real.log (-(1 / 2 * Real.log (‖y‖ ^ 2))) := by
    funext y; rw [Real.log_pow]; push_cast; ring_nf
  rw [e]
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.log (by positivity)
  have h2 := (h1.const_mul (1 / 2)).fun_neg.log
    (show -(1 / 2 * Real.log (‖x‖ ^ 2)) ≠ 0 by rw [Real.log_pow]; push_cast; linarith)
  convert h2 using 1
  ext v
  rw [Real.log_pow]
  simp only [smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply]
  push_cast
  ring

variable [Nontrivial E]

/-- **`log log (1/|x|) ∈ Lⁿ(B(0, e⁻¹))`**. -/
theorem memLp_log_neg_log_norm :
    MemLp (fun x : E ↦ Real.log (-Real.log ‖x‖)) (finrank ℝ E)
      (μ.restrict (ball 0 (Real.exp (-1)))) := by
  set R := Real.exp (-1)
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn0 : 1 ≤ finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hn : (1 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn0
  have hm : AEStronglyMeasurable (fun x : E ↦ Real.log (-Real.log ‖x‖))
      (μ.restrict (ball 0 R)) :=
    (Real.measurable_log.comp (Real.measurable_log.comp measurable_norm).neg).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by exact_mod_cast (by omega : finrank ℝ E ≠ 0)) (by simp),
    ENNReal.toReal_natCast]
  have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  -- the dominating radial function
  have hdom : IntegrableOn (fun x : E ↦ 2 ^ n * ‖x‖ ^ (-(n / 2))) (ball 0 R) μ := by
    refine (integrableOn_fun_norm_addHaar μ (f := fun y : ℝ ↦ 2 ^ n * y ^ (-(n / 2)))).2 ?_
    have h1 : IntegrableOn (fun y : ℝ ↦ 2 ^ n * y ^ (n / 2 - 1)) (Ioo 0 R) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (Real.exp_pos _)).2
        (by linarith)).const_mul _
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast, Nat.cast_sub hn0, Nat.cast_one]
    rw [mul_left_comm, ← Real.rpow_add hy.1]
    congr 2; simp only [n]; ring
  refine hdom.integrable.mono' (hm.norm.aemeasurable.pow_const n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hx0
  rw [mem_ball_zero_iff] at hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  calc |Real.log (-Real.log ‖x‖)| ^ n ≤ (2 * ‖x‖ ^ (-(1 / 2 : ℝ))) ^ n :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_log_neg_log_norm_le hx0 hx) (by linarith)
    _ = 2 ^ n * ‖x‖ ^ (-(n / 2)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (norm_nonneg _)]
        congr 2; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- `|Du(x)| = 1 / (‖x‖ log(1/‖x‖))` on `0 < ‖x‖ < e⁻¹`. -/
private theorem norm_fderiv_log_neg_log_norm {x : E} (hx0 : x ≠ 0)
    (hx : ‖x‖ < Real.exp (-1)) :
    ‖fderiv ℝ (fun y : E ↦ Real.log (-Real.log ‖y‖)) x‖ = (‖x‖ * (-Real.log ‖x‖))⁻¹ := by
  have hL := one_lt_neg_log_norm hx0 hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [(hasFDerivAt_log_neg_log_norm hx0 hx).fderiv, norm_smul, norm_neg, norm_smul,
    innerSL_apply_norm, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **`D log log (1/|x|) ∈ Lⁿ(B(0, e⁻¹))`** for `n = dim E ≥ 2`: `|Du| = 1/(|x| log(1/|x|))`
and `∫₀^{1/e} dr / (r (log 1/r)ⁿ) < ∞`. -/
theorem memLp_fderiv_log_neg_log_norm (hn : 2 ≤ finrank ℝ E) :
    MemLp (fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖)) (finrank ℝ E)
      (μ.restrict (ball 0 (Real.exp (-1)))) := by
  set R := Real.exp (-1)
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn1 : 1 < n := by simp only [n]; exact_mod_cast hn
  have hm := (measurable_fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖)).aestronglyMeasurable
    (μ := μ.restrict (ball 0 R))
  rw [← integrable_norm_rpow_iff hm (by exact_mod_cast (by omega : finrank ℝ E ≠ 0)) (by simp),
    ENNReal.toReal_natCast]
  have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have hrad : IntegrableOn (fun x : E ↦ (‖x‖ * (-Real.log ‖x‖))⁻¹ ^ n) (ball 0 R) μ := by
    refine (integrableOn_fun_norm_addHaar μ
      (f := fun y : ℝ ↦ (y * (-Real.log y))⁻¹ ^ n)).2 ?_
    refine (integrableOn_inv_mul_neg_log_rpow hn1).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hL : 0 < -Real.log y := by
      have := Real.log_lt_log hy.1 hy.2
      rw [Real.log_exp] at this; linarith
    simp only [smul_eq_mul]
    rw [Real.inv_rpow (mul_pos hy.1 hL).le, Real.mul_rpow hy.1.le hL.le, mul_inv,
      ← Real.rpow_neg hy.1.le, ← Real.rpow_neg hL.le, ← mul_assoc, ← Real.rpow_natCast,
      Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_add hy.1,
      show (finrank ℝ E : ℝ) - 1 + -n = -1 by simp only [n]; ring, Real.rpow_neg_one]
  refine hrad.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hx0
  rw [mem_ball_zero_iff] at hx
  rw [norm_fderiv_log_neg_log_norm hx0 hx]

/-- **`log log (1/|x|)` has the weak differential `Du` on `B(0, e⁻¹)`** for `dim E ≥ 2`: the
origin is a removable point. -/
theorem hasWeakFDeriv_log_neg_log_norm (hn : 2 ≤ finrank ℝ E) :
    HasWeakFDeriv μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩
      (fun x : E ↦ Real.log (-Real.log ‖x‖)) (fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖)) := by
  have hn2 : (2 : ℝ) ≤ finrank ℝ E := Nat.ofNat_le_cast.2 hn
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) (Real.exp (-1)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
  refine hasWeakFDeriv_of_contDiffOn_of_norm_le_rpow (fun x hx ↦ ?_)
    (IntegrableOn.locallyIntegrableOn (memLp_log_neg_log_norm.integrable hp1))
    (IntegrableOn.locallyIntegrableOn ((memLp_fderiv_log_neg_log_norm hn).integrable hp1))
    (by linarith) (Real.exp_pos (-1)) fun x ↦ abs_log_neg_log_norm_le
  have hL := one_lt_neg_log_norm hx.2 (mem_ball_zero_iff.1 hx.1)
  exact ((((contDiffAt_norm ℝ hx.2).log (norm_ne_zero_iff.2 hx.2)).neg).log
    (by linarith)).contDiffWithinAt

/-- **`log log (1/|x|) ∈ W^{1,n}(B(0, e⁻¹))`** for `n = dim E ≥ 2`. -/
theorem memWkp_log_neg_log_norm (hn : 2 ≤ finrank ℝ E) :
    MemWkp μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ (finrank ℝ E) 1
      (fun x : E ↦ Real.log (-Real.log ‖x‖)) :=
  memWkp_one_iff.2 ⟨memLp_log_neg_log_norm, _, hasWeakFDeriv_log_neg_log_norm hn,
    memLp_fderiv_log_neg_log_norm hn⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- **`log log (1/|x|) ∉ L^∞(B(0, e⁻¹))`**. -/
theorem eLpNorm_log_neg_log_norm_top [μ.IsOpenPosMeasure] [NormedSpace ℝ E] :
    eLpNorm (fun x : E ↦ Real.log (-Real.log ‖x‖)) ⊤ (μ.restrict (ball 0 (Real.exp (-1)))) =
      ⊤ := by
  have := Module.punctured_nhds_neBot ℝ E 0
  exact eLpNorm_top_eq_top_of_tendsto_norm_atTop (ball_mem_nhds 0 (Real.exp_pos _))
    (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero))))

/-- The weak differential of `log log (1/|x|)` on `B(0, e⁻¹)` is its classical differential off
the origin, a.e. (`dim E ≥ 2`). -/
theorem weakFDeriv_log_neg_log_norm_ae_eq (hn : 2 ≤ finrank ℝ E) :
    weakFDeriv μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ (fun x : E ↦ Real.log (-Real.log ‖x‖))
      =ᵐ[μ.restrict (ball 0 (Real.exp (-1)))]
        fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖) :=
  (hasWeakFDeriv_log_neg_log_norm hn).weakFDeriv_ae_eq

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- `log log (1/|x|)` is not essentially bounded on `B(0, e⁻¹)`. -/
theorem not_memLp_top_log_neg_log_norm [μ.IsOpenPosMeasure] [NormedSpace ℝ E] :
    ¬ MemLp (fun x : E ↦ Real.log (-Real.log ‖x‖)) ⊤ (μ.restrict (ball 0 (Real.exp (-1)))) :=
  fun h ↦ h.eLpNorm_ne_top eLpNorm_log_neg_log_norm_top

/-- **The endpoint Sobolev inequality fails**: for `n = dim E ≥ 2` there is no estimate
`‖v‖_{L^∞(Ω)} ≤ C (‖v‖_{Lⁿ(Ω)} + ‖Dv‖_{Lⁿ(Ω)})` on `W^{1,n}(Ω)`, `Ω = B(0, e⁻¹)`. -/
theorem not_exists_eLpNorm_top_le (hn : 2 ≤ finrank ℝ E) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : E → ℝ,
      MemWkp μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ (finrank ℝ E) 1 v →
        eLpNorm v ⊤ (μ.restrict (ball 0 (Real.exp (-1)))) ≤
          C * (eLpNorm v (finrank ℝ E) (μ.restrict (ball 0 (Real.exp (-1)))) +
            eLpNorm (weakFDeriv μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ v) (finrank ℝ E)
              (μ.restrict (ball 0 (Real.exp (-1))))) := by
  rintro ⟨C, hC, hbound⟩
  have hu := memWkp_log_neg_log_norm (μ := μ) hn
  have h := hbound _ hu
  rw [eLpNorm_log_neg_log_norm_top] at h
  exact (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2 ⟨hu.memLp.eLpNorm_lt_top,
    (hu.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩)).ne (top_le_iff.1 h)

end LogLog

end PDEResLib
