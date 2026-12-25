import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp

/-!
# The weak-type endpoint of the Hardy–Littlewood–Sobolev inequality

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 1` with an additive Haar measure
`μ`, `ω = μ(B(0,1))` and `0 < α < n`. The Riesz potential `I_α` (`PDEResLib.rieszPotential`) is
not bounded from `L¹` to `L^{n/(n-α)}`, but it is of **weak type `(1, n/(n-α))`**:
`t^{n/(n-α)} μ{I_α f > t} ≤ (n ω / α) (2 ‖f‖_{L¹})^{n/(n-α)}`
(`PDEResLib.rpow_mul_measure_lt_rieszPotential_le`).

## Implementation notes

The kernel is split at the radius `R` with `R^{α-n} ‖f‖_{L¹} = t/2`: the far part is then
`≤ t/2` everywhere, and the near part has `L¹` norm `≤ (n R^α ω / α) ‖f‖_{L¹}` (Tonelli), so
Chebyshev's inequality bounds the measure of `{near part ≥ t/2}`.
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The `L¹` norm of the near part of the Riesz potential:
`∫∫_{‖x-y‖<R} ‖x-y‖^{α-n} f(y) dμ(y) dμ(x) = (n R^α ω / α) ∫ f` for measurable `f`. -/
theorem lintegral_setLIntegral_ball_rpow_mul [Nontrivial E] {α : ℝ} (hα0 : 0 < α) {R : ℝ}
    (hR : 0 < R) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * ∫⁻ y, f y ∂μ := by
  set S : Set (E × E) := {q | dist q.2 q.1 < R}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  set G : E × E → ℝ≥0∞ := S.indicator fun q => ‖q.1 - q.2‖ₑ ^ (α - finrank ℝ E) * f q.2
  have hG : Measurable G :=
    (((measurable_fst.sub measurable_snd).enorm.pow_const _).mul (hf.comp measurable_snd)).indicator
      hS
  have h1 : ∀ x, ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ = ∫⁻ y, G (x, y) ∂μ :=
    fun x => by
      rw [← lintegral_indicator measurableSet_ball]
      rfl
  have h2 : ∀ y, ∫⁻ x, G (x, y) ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * f y := fun y => by
    have : (fun x => G (x, y)) = (ball y R).indicator
        fun x => ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y := by
      ext x; simp [G, S, indicator, mem_ball, dist_comm]
    have h3 := setLIntegral_ball_norm_sub μ (fun z => ‖z‖ₑ ^ (α - finrank ℝ E)) y R
    rw [this, lintegral_indicator measurableSet_ball, lintegral_mul_const _ (by fun_prop), h3,
      lintegral_ball_norm_rpow μ (by linarith) hR, add_sub_cancel]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun x y => G (x, y)) hG.aemeasurable]
  simp_rw [h2]
  rw [lintegral_const_mul _ hf]

/-- **Weak type `(1, n/(n-α))` of the Riesz potential**: for `0 < α < n`, a.e.-measurable
`f : E → ℝ≥0∞` and every `t`,
`t^{n/(n-α)} μ{I_α f > t} ≤ (n ω / α) (2 ∫ f)^{n/(n-α)}`, `ω = μ(B(0,1))`. -/
theorem rpow_mul_measure_lt_rieszPotential_le {α : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (t : ℝ≥0∞) :
    t ^ ((finrank ℝ E : ℝ) / (finrank ℝ E - α)) * μ {x | t < rieszPotential μ α f x} ≤
      ENNReal.ofReal (finrank ℝ E / α) * μ (ball (0 : E) 1) *
        (2 * ∫⁻ y, f y ∂μ) ^ ((finrank ℝ E : ℝ) / (finrank ℝ E - α)) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn : 0 < n := hα0.trans hα
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hn_def] at hn; exact_mod_cast hn)
  have hnα : 0 < n - α := by linarith
  set r : ℝ := n / (n - α)
  have hr : 0 < r := div_pos hn hnα
  rw [rieszPotential_congr_ae hf.ae_eq_mk, lintegral_congr_ae hf.ae_eq_mk]
  set g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  set N := ∫⁻ y, g y ∂μ
  set ω := μ (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  -- degenerate cases
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [ENNReal.zero_rpow_of_pos hr]
  rcases eq_or_ne t ⊤ with rfl | htt
  · simp
  rcases eq_or_ne N 0 with hN | hN
  · have hg0 : g =ᵐ[μ] 0 := (lintegral_eq_zero_iff hg).1 hN
    simp [rieszPotential_eq_zero_of_ae_eq_zero hg0]
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rw [hNt, ENNReal.mul_top two_ne_zero, ENNReal.top_rpow_of_pos hr, ENNReal.mul_top
      (mul_ne_zero (ENNReal.ofReal_pos.2 (div_pos hn hα0)).ne' hω0)]
    exact le_top
  -- the radius
  set τ := t.toReal
  set ν := N.toReal
  have hτ : 0 < τ := ENNReal.toReal_pos ht0 htt
  have hν : 0 < ν := ENNReal.toReal_pos hN hNt
  have htτ : t = ENNReal.ofReal τ := (ENNReal.ofReal_toReal htt).symm
  have hNν : N = ENNReal.ofReal ν := (ENNReal.ofReal_toReal hNt).symm
  set R : ℝ := (2 * ν / τ) ^ (1 / (n - α))
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hRαn : R ^ (α - n) * ν = τ / 2 := by
    rw [← Real.rpow_mul (by positivity), show 1 / (n - α) * (α - n) = -1 by field_simp; ring,
      Real.rpow_neg_one]
    field_simp
  -- the far part is at most `t / 2`
  have hfar : ∀ x, ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (α - n) * g y ∂μ ≤ t / 2 := fun x => by
    calc ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (α - n) * g y ∂μ
        ≤ ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (R ^ (α - n)) * g y ∂μ := by
          refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
          have hy' : R ≤ ‖x - y‖ := by
            simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
          gcongr
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hR.trans_le hy')]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hy' (by linarith))
      _ ≤ ENNReal.ofReal (R ^ (α - n)) * N := by
          rw [lintegral_const_mul _ hg]
          gcongr
          exact setLIntegral_le_lintegral _ _
      _ = t / 2 := by
          rw [hNν, ← ENNReal.ofReal_mul (by positivity), hRαn, htτ,
            ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  -- the near part
  set near : E → ℝ≥0∞ := fun x => ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - n) * g y ∂μ
  have hnear_m : Measurable near := by
    have h : near = fun x => ∫⁻ y, {q : E × E | dist q.2 q.1 < R}.indicator
        (fun q => ‖q.1 - q.2‖ₑ ^ (α - n) * g q.2) (x, y) ∂μ := by
      ext x
      simp only [near]
      rw [← lintegral_indicator measurableSet_ball]
      rfl
    rw [h]
    exact Measurable.lintegral_prod_right' ((((measurable_fst.sub measurable_snd).enorm.pow_const
      _).mul (hg.comp measurable_snd)).indicator (isOpen_lt (continuous_snd.dist continuous_fst)
        continuous_const).measurableSet)
  have hsub : {x | t < rieszPotential μ α g x} ⊆ {x | t / 2 ≤ near x} := by
    intro x hx
    simp only [mem_setOf_eq] at hx ⊢
    by_contra hlt
    push Not at hlt
    have hsplit := (lintegral_add_compl (μ := μ) (fun y => ‖x - y‖ₑ ^ (α - n) * g y)
      (measurableSet_ball (x := x) (ε := R))).symm
    have : rieszPotential μ α g x < t := by
      calc rieszPotential μ α g x = near x + ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (α - n) * g y ∂μ :=
            hsplit
        _ < t / 2 + t / 2 := ENNReal.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top (ENNReal.div_ne_top htt two_ne_zero) (hfar x)) hlt (hfar x)
        _ = t := ENNReal.add_halves t
    exact absurd hx (not_lt.2 this.le)
  have hmeas : μ {x | t < rieszPotential μ α g x} ≤
      ENNReal.ofReal (n * R ^ α / α * ν / (τ / 2)) * ω := by
    refine (measure_mono hsub).trans ?_
    refine (meas_ge_le_lintegral_div hnear_m.aemeasurable (by simp [ht0])
      (ENNReal.div_ne_top htt two_ne_zero)).trans (le_of_eq ?_)
    rw [lintegral_setLIntegral_ball_rpow_mul hα0 hR hg, ← hn_def,
      show ∫⁻ y, g y ∂μ = ENNReal.ofReal ν from hNν, htτ,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv _ (τ / 2),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  -- the arithmetic
  have hX : τ ^ r * (n * R ^ α / α * ν / (τ / 2)) = n / α * (2 * ν) ^ r := by
    have hra : r = 1 + α / (n - α) := by simp only [r]; field_simp; ring
    rw [show R ^ α = (2 * ν / τ) ^ (α / (n - α)) by
        rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp,
      Real.div_rpow (by positivity) hτ.le, hra, Real.rpow_add hτ, Real.rpow_add (by positivity),
      Real.rpow_one, Real.rpow_one]
    field_simp
  calc t ^ r * μ {x | t < rieszPotential μ α g x}
      ≤ t ^ r * (ENNReal.ofReal (n * R ^ α / α * ν / (τ / 2)) * ω) := by gcongr
    _ = ENNReal.ofReal (τ ^ r * (n * R ^ α / α * ν / (τ / 2))) * ω := by
        rw [htτ, ENNReal.ofReal_rpow_of_pos hτ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        have h2ν : 2 * ENNReal.ofReal ν = ENNReal.ofReal (2 * ν) := by
          rw [ENNReal.ofReal_mul zero_le_two]; simp
        rw [hX, hNν, h2ν, ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        ring

end PDEResLib
