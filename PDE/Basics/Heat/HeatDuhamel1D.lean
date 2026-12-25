import PDE.Basics.Heat.HeatReflection1D
import PDE.Background.CalculusMeasureTheory.FubiniTriangle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duhamel's principle for the one-dimensional heat equation

For a source `f(x,t)` the **Duhamel integral**

  `u(x,t) = ∫₀ᵗ (K_α(·,t−s) ∗ f(·,s))(x) ds = ∫₀ᵗ ∫_ℝ K_α(x−y,t−s) f(y,s) dy ds`   (`Heat.duhamel`)

solves the forced heat equation `u_t = α u_xx + f` on `ℝ × (0,∞)` with `u(x,0) = 0`.

## Regularity chosen

We assume `f` is **jointly continuous and bounded**, and **`C¹` in `x` with bounded `∂ₓf`**
(`hf`, `hfB`, `hfx`, `hfxB` below). Boundedness and continuity alone do *not* give a classical
solution in general (the second `x`-derivative of the Duhamel integral need not exist for merely
continuous `f`; some Hölder or `C¹` regularity in `x` is needed). With `f ∈ C¹_x` one derivative is
moved onto `f` by integration by parts (`integral_HKxx_mul_eq`), so that only *first* derivatives of
the kernel are estimated: `|∫ ∂ₓₓK(x−y,τ) f(y,s) dy| ≤ ‖∂ₓf‖_∞ / √(π α τ)`, an integrable
singularity in `τ`.

## Method

* `x`-derivatives: differentiation under the (interval) integral with the `τ^{-1/2}` majorant
  (`hasDerivAt_x_duhamel`, `hasDerivAt_xx_duhamel`).
* `t`-derivative: instead of a Leibniz rule with a singular integrand we prove the *integrated*
  identity `u(x,t) = ∫₀ᵗ f(x,s) ds + α ∫₀ᵗ u_xx(x,σ) dσ` (`duhamel_eq_integral_add`) — by the
  fundamental theorem of calculus on each slice `σ ↦ (K ∗ f(·,s))(x, σ−s)` (which is continuous
  up to `σ = s` by the initial-trace theorem) and Fubini on the triangle `{0 < s < σ < t}` — and
  then differentiate by the FTC, using the continuity of `σ ↦ u_xx(x,σ)`
  (`continuousOn_duhamelXX`, a parametric integral with an integrable singularity).

## Half-line (Dirichlet) problem

For a source on `x > 0` vanishing at `x = 0`, the odd extension `oddExtX f` produces the solution
of `u_t = α u_xx + f` on `(0,∞) × (0,∞)`, `u(x,0) = 0`, `u(0,t) = 0`
(`duhamelDirichlet`, `isSolution_duhamelDirichlet`), with the explicit kernel formula
`u(x,t) = ∫₀ᵗ ∫₀^∞ (K(x−y,t−s) − K(x+y,t−s)) f(y,s) dy ds` (`duhamelDirichlet_eq`).
-/

open MeasureTheory Filter Topology Set intervalIntegral SingularIntervalIntegral
open scoped Interval ContDiff

namespace Heat

variable {α B B' : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

/-! ### Spatial derivatives of the kernel as a family -/

/-- `∂ₓʲ K_α(z, τ)`. -/
noncomputable def kernelDeriv (α : ℝ) (j : ℕ) (z τ : ℝ) : ℝ :=
  iteratedDeriv j (fun ξ => heatKernel α ξ τ) z

theorem kernelDeriv_zero (z τ : ℝ) : kernelDeriv α 0 z τ = heatKernel α z τ := by
  simp [kernelDeriv]

theorem kernelDeriv_one (z τ : ℝ) : kernelDeriv α 1 z τ = HKx α z τ := by
  rw [kernelDeriv, iteratedDeriv_one]; rfl

theorem kernelDeriv_two (z τ : ℝ) : kernelDeriv α 2 z τ = HKxx α z τ := by
  rw [kernelDeriv, iteratedDeriv_succ, iteratedDeriv_one]; rfl

theorem heatKernel_time_zero (z : ℝ) : heatKernel α z 0 = 0 := by simp [heatKernel]

theorem continuousOn_kernelDeriv (hα : 0 < α) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => kernelDeriv α j p.1 p.2) {p | 0 < p.2} :=
  (contDiffOn_iteratedDeriv_x_heatKernel hα j).continuousOn

theorem kernelDeriv_gaussian_bound (hα : 0 < α) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z τ : ℝ, δ₀ < τ →
      |kernelDeriv α j z τ| ≤ C * Real.exp (-z ^ 2 / (8 * α * τ)) := by
  obtain ⟨C, hC0, hC⟩ := heatKernel_mixed_deriv_bound hα hδ₀ j 0
  refine ⟨C, hC0, fun z τ hτ => ?_⟩
  have h := hC z τ hτ
  simpa [kernelDeriv, iteratedDeriv_zero] using h

/-! ### Joint continuity of `(x, τ, s) ↦ ∫ ∂ₓʲK(x−y,τ) f(y,s) dy` -/

/-- For bounded jointly continuous `f`, the parametric integral
`(x, τ, s) ↦ ∫ ∂ₓʲK_α(x−y,τ) f(y,s) dy` is continuous on `{τ > 0}`. -/
theorem continuousOn_integral_kernelDeriv_mul (hα : 0 < α) (j : ℕ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hfB : ∀ y s, |f y s| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => ∫ y, kernelDeriv α j (p.1 - y) p.2.1 * f y p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
  rintro ⟨x₀, τ₀, s₀⟩ hp₀
  have hτ₀ : 0 < τ₀ := hp₀
  apply ContinuousAt.continuousWithinAt
  obtain ⟨C, hC0, hC⟩ := kernelDeriv_gaussian_bound hα (half_pos hτ₀) j
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hfB 0 0)
  have hα' : α ≠ 0 := hα.ne'
  have hτ₀' : τ₀ ≠ 0 := hτ₀.ne'
  set U : Set (ℝ × ℝ × ℝ) := Metric.ball x₀ 1 ×ˢ (Ioo (τ₀ / 2) (2 * τ₀) ×ˢ univ) with hU
  have hU_nhds : U ∈ 𝓝 (x₀, τ₀, s₀) := by
    apply prod_mem_nhds (Metric.ball_mem_nhds _ one_pos)
    exact prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
  set bound : ℝ → ℝ := fun y =>
    B * C * Real.exp (1 / (16 * α * τ₀)) * Real.exp (-(x₀ - y) ^ 2 / (32 * α * τ₀)) with hbound
  have hbound_int : Integrable bound := by
    have h1 : Integrable (fun y : ℝ => Real.exp (-(1 / (32 * α * τ₀)) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    have h2 := (h1.comp_sub_left x₀).const_mul (B * C * Real.exp (1 / (16 * α * τ₀)))
    refine h2.congr (Eventually.of_forall fun y => ?_)
    simp only [bound]
    congr 2
    field_simp
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [hU_nhds] with p hp
    obtain ⟨x, τ, s⟩ := p
    have hτ : 0 < τ := lt_trans (half_pos hτ₀) hp.2.1.1
    have hK : Continuous (fun y => kernelDeriv α j (x - y) τ) :=
      (continuousOn_kernelDeriv hα j).comp_continuous
        ((continuous_const.sub continuous_id).prodMk continuous_const) (fun _ => hτ)
    exact (hK.mul (hf.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · filter_upwards [hU_nhds] with p hp
    obtain ⟨x, τ, s⟩ := p
    refine Eventually.of_forall fun y => ?_
    have hx : |x - x₀| < 1 := by
      have := hp.1; rwa [Metric.mem_ball, Real.dist_eq] at this
    have hτ1 : τ₀ / 2 < τ := hp.2.1.1
    have hτ2 : τ < 2 * τ₀ := hp.2.1.2
    have hτ : 0 < τ := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    have hexp : Real.exp (-(x - y) ^ 2 / (8 * α * τ)) ≤
        Real.exp (1 / (16 * α * τ₀)) * Real.exp (-(x₀ - y) ^ 2 / (32 * α * τ₀)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -(x - y) ^ 2 / (8 * α * τ) ≤ -(x - y) ^ 2 / (16 * α * τ₀) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      have hsq : (x - x₀) ^ 2 < 1 := by
        rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hx (by norm_num)
      have hkey : (x₀ - y) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (x - x₀) ^ 2 := by
        nlinarith [sq_nonneg (x - y + (x - x₀)), sq_nonneg (x - y - (x - x₀))]
      have e1 : -(x - y) ^ 2 / (16 * α * τ₀) = (-2 * (x - y) ^ 2) / (32 * α * τ₀) := by
        field_simp; ring
      have e2 : 1 / (16 * α * τ₀) + -(x₀ - y) ^ 2 / (32 * α * τ₀) =
          (2 - (x₀ - y) ^ 2) / (32 * α * τ₀) := by
        field_simp; ring
      have h2 : -(x - y) ^ 2 / (16 * α * τ₀) ≤ 1 / (16 * α * τ₀) + -(x₀ - y) ^ 2 / (32 * α * τ₀) := by
        rw [e1, e2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      linarith
    calc |kernelDeriv α j (x - y) τ| * |f y s|
        ≤ (C * Real.exp (-(x - y) ^ 2 / (8 * α * τ))) * B :=
          mul_le_mul (hC _ _ hτ1) (hfB y s) (abs_nonneg _) (by positivity)
      _ ≤ (C * (Real.exp (1 / (16 * α * τ₀)) * Real.exp (-(x₀ - y) ^ 2 / (32 * α * τ₀)))) * B := by
          gcongr
      _ = bound y := by simp only [bound]; ring
  · refine Eventually.of_forall fun y => ?_
    have hKc : ContinuousAt (fun p : ℝ × ℝ × ℝ => kernelDeriv α j (p.1 - y) p.2.1) (x₀, τ₀, s₀) := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ => kernelDeriv α j q.1 q.2) (x₀ - y, τ₀) :=
        (continuousOn_kernelDeriv hα j).continuousAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hτ₀)
      have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (p.1 - y, p.2.1)) (x₀, τ₀, s₀) :=
        ((continuous_fst.sub continuous_const).prodMk (continuous_fst.comp continuous_snd)).continuousAt
      exact ContinuousAt.comp (g := fun q : ℝ × ℝ => kernelDeriv α j q.1 q.2)
        (f := fun p : ℝ × ℝ × ℝ => (p.1 - y, p.2.1)) h1 h2
    have hfc : ContinuousAt (fun p : ℝ × ℝ × ℝ => f y p.2.2) (x₀, τ₀, s₀) :=
      (hf.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))).continuousAt
    exact hKc.mul hfc

/-- Continuity in `s` (for `s < t`) of `s ↦ ∫ ∂ₓʲK(x−y,t−s) f(y,s) dy`. -/
theorem continuousOn_inner_Iio (hα : 0 < α) (j : ℕ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hfB : ∀ y s, |f y s| ≤ B) (x t : ℝ) :
    ContinuousOn (fun s => ∫ y, kernelDeriv α j (x - y) (t - s) * f y s) (Iio t) := by
  have h := continuousOn_integral_kernelDeriv_mul hα j hf hfB
  exact h.comp (f := fun s => (x, t - s, s))
    (continuous_const.prodMk ((continuous_const.sub continuous_id).prodMk continuous_id)).continuousOn
    (fun s hs => by simp only [mem_setOf_eq]; exact sub_pos.mpr hs)

/-! ### Bounds for the inner integrals -/

/-- `|∫ ∂ₓK(x−y,τ) g(y) dy| ≤ B / √(π α τ)`. -/
theorem abs_integral_HKx_mul_le (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : ℝ) :
    |∫ y, HKx α (x - y) τ * g y| ≤ B / Real.sqrt (Real.pi * α * τ) := by
  have h := abs_deriv_x_heatConvolutionHK_le hα hτ hg hB (x := x)
  rwa [(hasDerivAt_x_heatConvolutionHK_of_bounded hα hτ hg hB).deriv] at h

/-- **Integration by parts**: `∫ ∂ₓₓK(x−y,τ) g(y) dy = ∫ ∂ₓK(x−y,τ) g'(y) dy` for `C¹` data `g` with
`g`, `g'` bounded. -/
theorem integral_HKxx_mul_eq (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) (hg : ContDiff ℝ 1 g)
    (hB : ∀ y, |g y| ≤ B) (hB' : ∀ y, |deriv g y| ≤ B') (x : ℝ) :
    ∫ y, HKxx α (x - y) τ * g y = ∫ y, HKx α (x - y) τ * deriv g y := by
  have hg_meas : AEStronglyMeasurable g := hg.continuous.aestronglyMeasurable
  have hg'_meas : AEStronglyMeasurable (deriv g) := (measurable_deriv g).aestronglyMeasurable
  have h1 : HasDerivAt (fun x' => ∫ y, HKx α (x' - y) τ * g y) (∫ y, HKxx α (x - y) τ * g y) x :=
    hasDerivAt_xx_heatConvolutionHK_of_bounded hα hτ hg_meas hB
  have hfun : (fun x' => ∫ y, HKx α (x' - y) τ * g y) =
      fun x' => heatConvolutionHK α (deriv g) x' τ :=
    funext fun x' => integral_HKx_mul_eq_integral_heatKernel_mul_deriv hα hτ hg hB hB'
  rw [hfun] at h1
  have h2 : HasDerivAt (fun x' => heatConvolutionHK α (deriv g) x' τ)
      (∫ y, HKx α (x - y) τ * deriv g y) x :=
    hasDerivAt_x_heatConvolutionHK_of_bounded hα hτ hg'_meas hB'
  exact h1.unique h2

/-- `|∫ ∂ₓₓK(x−y,τ) g(y) dy| ≤ B' / √(π α τ)` for `C¹` data with `|g'| ≤ B'`. -/
theorem abs_integral_HKxx_mul_le (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) (hg : ContDiff ℝ 1 g)
    (hB : ∀ y, |g y| ≤ B) (hB' : ∀ y, |deriv g y| ≤ B') (x : ℝ) :
    |∫ y, HKxx α (x - y) τ * g y| ≤ B' / Real.sqrt (Real.pi * α * τ) := by
  rw [integral_HKxx_mul_eq hα hτ hg hB hB']
  exact abs_integral_HKx_mul_le hα hτ (measurable_deriv g).aestronglyMeasurable hB' x

/-- `∫ ∂ₜK(x−y,τ) g(y) dy = α ∫ ∂ₓₓK(x−y,τ) g(y) dy` (kernel heat equation). -/
theorem integral_HKt_mul_eq (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) (g : ℝ → ℝ) (x : ℝ) :
    ∫ y, HKt α (x - y) τ * g y = α * ∫ y, HKxx α (x - y) τ * g y := by
  rw [← MeasureTheory.integral_const_mul]
  congr 1; ext y
  have h : HKt α (x - y) τ = α * HKxx α (x - y) τ :=
    heatKernel_solves_heat_eq (hα := hα) (ht := hτ) (x := x - y)
  rw [h]; ring

/-! ### The Duhamel integral -/

/-- **Duhamel integral** `u(x,t) = ∫₀ᵗ (K_α(·,t−s) ∗ f(·,s))(x) ds`. -/
noncomputable def duhamel (α : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, heatConvolutionHK α (fun y => f y s) x (t - s)

theorem duhamel_eq (x t : ℝ) :
    duhamel α f x t = ∫ s in (0:ℝ)..t, ∫ y, heatKernel α (x - y) (t - s) * f y s := rfl

/-- Zero initial data. -/
@[simp] theorem duhamel_zero (x : ℝ) : duhamel α f x 0 = 0 := intervalIntegral.integral_same

/-- Substitution `τ = t − s`. -/
theorem integral_sub_comm (F : ℝ → ℝ → ℝ) (t : ℝ) :
    ∫ s in (0:ℝ)..t, F (t - s) s = ∫ τ in (0:ℝ)..t, F τ (t - τ) := by
  have h := intervalIntegral.integral_comp_sub_left (fun τ => F τ (t - τ)) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  exact h

/-- `|u(x,t)| ≤ B t` for `t ≥ 0`. -/
theorem abs_duhamel_le (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |duhamel α f x t| ≤ B * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B)
    (f := fun s => heatConvolutionHK α (fun y => f y s) x (t - s)) ?_
  · rwa [sub_zero, abs_of_nonneg ht] at h
  intro s hs
  rw [uIoc_of_le ht] at hs
  rw [Real.norm_eq_abs]
  rcases lt_or_eq_of_le hs.2 with hst | hst
  · exact heat_maximum_principle x hα (sub_pos.mpr hst)
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun y => hfB y s)
  · subst hst
    have h0 : heatConvolutionHK α (fun y => f y s) x (s - s) = 0 := by
      unfold heatConvolutionHK; simp [heatKernel_time_zero]
    rw [h0, abs_zero]; exact (abs_nonneg _).trans (hfB 0 0)

/-! ### Differentiation in `x` -/

/-- Generic differentiation under the Duhamel integral: from kernel order `j` to `j+1`. -/
theorem hasDerivAt_x_duhamel_aux (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) {j : ℕ} {C : ℝ}
    (hbound : ∀ x' τ, 0 < τ → ∀ s,
      |∫ y, kernelDeriv α (j+1) (x' - y) τ * f y s| ≤ C / Real.sqrt (Real.pi * α * τ))
    (hderiv : ∀ x' τ, 0 < τ → ∀ s, HasDerivAt (fun x'' => ∫ y, kernelDeriv α j (x'' - y) τ * f y s)
      (∫ y, kernelDeriv α (j+1) (x' - y) τ * f y s) x')
    {t : ℝ} (ht : 0 < t) (x : ℝ)
    (hint : IntervalIntegrable (fun s => ∫ y, kernelDeriv α j (x - y) (t - s) * f y s) volume 0 t) :
    HasDerivAt (fun x' => ∫ s in (0:ℝ)..t, ∫ y, kernelDeriv α j (x' - y) (t - s) * f y s)
      (∫ s in (0:ℝ)..t, ∫ y, kernelDeriv α (j+1) (x - y) (t - s) * f y s) x := by
  set bound : ℝ → ℝ := fun s => C / Real.sqrt (Real.pi * α) * (t - s) ^ (-(1/2:ℝ)) with hbd
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
  have hcont : ∀ x' k, ContinuousOn (fun s => ∫ y, kernelDeriv α k (x' - y) (t - s) * f y s) (Iio t) :=
    fun x' k => continuousOn_inner_Iio hα k hf hfB x' t
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x' s => ∫ y, kernelDeriv α j (x' - y) (t - s) * f y s)
    (F' := fun x' s => ∫ y, kernelDeriv α (j+1) (x' - y) (t - s) * f y s)
    (a := 0) (b := t) (s := univ) (bound := bound) univ_mem ?_ hint ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x' =>
      aestronglyMeasurable_uIoc_of_continuousOn_Ioo ht.le ((hcont x' j).mono Ioo_subset_Iio_self)
  · exact aestronglyMeasurable_uIoc_of_continuousOn_Ioo ht.le
      ((hcont x (j+1)).mono Ioo_subset_Iio_self)
  · filter_upwards [hne] with s hs
    intro hs' x' _
    rw [uIoc_of_le ht.le] at hs'
    have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs'.2 hs)
    rw [Real.norm_eq_abs]
    calc |∫ y, kernelDeriv α (j+1) (x' - y) (t - s) * f y s|
        ≤ C / Real.sqrt (Real.pi * α * (t - s)) := hbound x' (t - s) hτ s
      _ = bound s := div_sqrt_mul_eq (by positivity) hτ
  · exact (intervalIntegrable_sub_rpow_neg_half 0 t).const_mul _
  · filter_upwards [hne] with s hs
    intro hs' x' _
    rw [uIoc_of_le ht.le] at hs'
    have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs'.2 hs)
    exact hderiv x' (t - s) hτ s

/-- The Duhamel integrand is interval integrable in `s`. -/
theorem intervalIntegrable_duhamel_integrand (hα : 0 < α)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hfB : ∀ y s, |f y s| ≤ B) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    IntervalIntegrable (fun s => ∫ y, kernelDeriv α 0 (x - y) (t - s) * f y s) volume 0 t := by
  refine intervalIntegrable_of_bound_Ioo ht.le
    ((continuousOn_inner_Iio hα 0 hf hfB x t).mono Ioo_subset_Iio_self)
    (intervalIntegrable_const (c := B)) (fun s hs => ?_)
  simp only [kernelDeriv_zero]
  exact heat_maximum_principle x hα (sub_pos.mpr hs.2)
    (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun y => hfB y s)

/-- `∂ₓ u = ∫₀ᵗ ∫ ∂ₓK(x−y,t−s) f(y,s) dy ds`. -/
theorem hasDerivAt_x_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x' => duhamel α f x' t)
      (∫ s in (0:ℝ)..t, ∫ y, HKx α (x - y) (t - s) * f y s) x := by
  have h := hasDerivAt_x_duhamel_aux hα hf hfB (j := 0) (C := B) ?_ ?_ ht x
    (intervalIntegrable_duhamel_integrand hα hf hfB x ht)
  · have h' : HasDerivAt (fun x' => ∫ s in (0:ℝ)..t, ∫ y, kernelDeriv α 0 (x' - y) (t - s) * f y s)
        (∫ s in (0:ℝ)..t, ∫ y, kernelDeriv α 1 (x - y) (t - s) * f y s) x := h
    simp only [kernelDeriv_zero, kernelDeriv_one] at h'
    exact h'
  · intro x' τ hτ s
    rw [show (0:ℕ) + 1 = 1 from rfl]
    simp only [kernelDeriv_one]
    exact abs_integral_HKx_mul_le hα hτ
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun y => hfB y s) x'
  · intro x' τ hτ s
    rw [show (0:ℕ) + 1 = 1 from rfl]
    simp only [kernelDeriv_zero, kernelDeriv_one]
    exact hasDerivAt_x_heatConvolutionHK_of_bounded hα hτ
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun y => hfB y s)

/-- `∂ₓ (∫₀ᵗ ∫ ∂ₓK f) = ∫₀ᵗ ∫ ∂ₓₓK(x−y,t−s) f(y,s) dy ds` for `f ∈ C¹_x` with bounded `∂ₓf`. -/
theorem hasDerivAt_xx_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x' => ∫ s in (0:ℝ)..t, ∫ y, HKx α (x' - y) (t - s) * f y s)
      (∫ s in (0:ℝ)..t, ∫ y, HKxx α (x - y) (t - s) * f y s) x := by
  have hint : IntervalIntegrable (fun s => ∫ y, kernelDeriv α 1 (x - y) (t - s) * f y s) volume 0 t := by
    refine intervalIntegrable_of_bound_Ioo ht.le
      ((continuousOn_inner_Iio hα 1 hf hfB x t).mono Ioo_subset_Iio_self)
      ((intervalIntegrable_sub_rpow_neg_half 0 t).const_mul (B / Real.sqrt (Real.pi * α)))
      (fun s hs => ?_)
    simp only [kernelDeriv_one]
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    calc |∫ y, HKx α (x - y) (t - s) * f y s| ≤ B / Real.sqrt (Real.pi * α * (t - s)) :=
          abs_integral_HKx_mul_le hα hτ
            (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
            (fun y => hfB y s) x
      _ = _ := div_sqrt_mul_eq (by positivity) hτ
  have h := hasDerivAt_x_duhamel_aux hα hf hfB (j := 1) (C := B') ?_ ?_ ht x hint
  · have h' : HasDerivAt (fun x' => ∫ s in (0:ℝ)..t, ∫ y, kernelDeriv α 1 (x' - y) (t - s) * f y s)
        (∫ s in (0:ℝ)..t, ∫ y, kernelDeriv α 2 (x - y) (t - s) * f y s) x := h
    simp only [kernelDeriv_one, kernelDeriv_two] at h'
    exact h'
  · intro x' τ hτ s
    rw [show (1:ℕ) + 1 = 2 from rfl]
    simp only [kernelDeriv_two]
    exact abs_integral_HKxx_mul_le hα hτ (hfx s) (fun y => hfB y s) (fun y => hfxB y s) x'
  · intro x' τ hτ s
    rw [show (1:ℕ) + 1 = 2 from rfl]
    simp only [kernelDeriv_one, kernelDeriv_two]
    exact hasDerivAt_xx_heatConvolutionHK_of_bounded hα hτ
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun y => hfB y s)

theorem deriv_x_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) {t : ℝ} (ht : 0 < t) :
    deriv (fun x' => duhamel α f x' t) =
      fun x => ∫ s in (0:ℝ)..t, ∫ y, HKx α (x - y) (t - s) * f y s :=
  funext fun x => (hasDerivAt_x_duhamel hα hf hfB ht x).deriv

theorem deriv_xx_duhamel' (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun x' => deriv (fun x'' => duhamel α f x'' t) x') x =
      ∫ s in (0:ℝ)..t, ∫ y, HKxx α (x - y) (t - s) * f y s := by
  rw [deriv_x_duhamel hα hf hfB ht]
  exact (hasDerivAt_xx_duhamel hα hf hfB hfx hfxB ht x).deriv

/-! ### Continuity of the singular parametric integrals -/

/-- `(x,t) ↦ ∫₀ᵗ ∫ ∂ₓʲK(x−y,t−s) f(y,s) dy ds` is continuous on `ℝ × (0,∞)` whenever the inner
integral is dominated by an integrable `bnd(τ)`, `τ = t − s`, continuous on `(0,∞)`. -/
theorem continuousOn_duhamelDeriv (hα : 0 < α) (j : ℕ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hfB : ∀ y s, |f y s| ≤ B) {bnd : ℝ → ℝ}
    (hbnd : ∀ x τ s, 0 < τ → |∫ y, kernelDeriv α j (x - y) τ * f y s| ≤ bnd τ)
    (hbnd_cont : ContinuousOn bnd (Ioi 0))
    (hbnd_int : ∀ M, 0 < M → IntervalIntegrable bnd volume 0 M) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in (0:ℝ)..p.2, ∫ y, kernelDeriv α j (p.1 - y) (p.2 - s) * f y s)
      (univ ×ˢ Ioi 0) := by
  set H : ℝ × ℝ → ℝ → ℝ := fun p τ => ∫ y, kernelDeriv α j (p.1 - y) τ * f y (p.2 - τ) with hH
  have hfun : (fun p : ℝ × ℝ => ∫ s in (0:ℝ)..p.2, ∫ y, kernelDeriv α j (p.1 - y) (p.2 - s) * f y s)
      = fun p => ∫ τ in (0:ℝ)..p.2, H p τ := by
    ext p
    exact integral_sub_comm (fun τ s => ∫ y, kernelDeriv α j (p.1 - y) τ * f y s) p.2
  rw [hfun]
  rintro ⟨x₀, t₀⟩ hp₀
  have ht₀ : 0 < t₀ := hp₀.2
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_intervalIntegral_singular (X := ℝ × ℝ) (H := H) (e := Prod.snd) (bnd := bnd)
    ?_ ?_ hbnd_cont hbnd_int continuous_snd ht₀
  · have h := continuousOn_integral_kernelDeriv_mul hα j hf hfB
    exact h.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2 - q.2))
      ((continuous_fst.fst).prodMk (continuous_snd.prodMk (continuous_fst.snd.sub continuous_snd))).continuousOn
      (fun q hq => hq)
  · intro p τ hτ
    exact hbnd p.1 τ (p.2 - τ) hτ

/-- `V(x,σ) = ∫₀^σ ∫ ∂ₓₓK(x−y,σ−s) f(y,s) dy ds`; this is `u_xx(x,σ)` for `u = duhamel α f`
(`deriv_xx_duhamel`). -/
noncomputable def duhamelXX (α : ℝ) (f : ℝ → ℝ → ℝ) (x σ : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..σ, ∫ y, HKxx α (x - y) (σ - s) * f y s

/-- `V = duhamelXX α f` is jointly continuous on `ℝ × (0,∞)`. -/
theorem continuousOn_duhamelXX (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') :
    ContinuousOn (fun p : ℝ × ℝ => duhamelXX α f p.1 p.2) (univ ×ˢ Ioi 0) := by
  show ContinuousOn (fun p : ℝ × ℝ => ∫ s in (0:ℝ)..p.2, ∫ y, HKxx α (p.1 - y) (p.2 - s) * f y s)
    (univ ×ˢ Ioi 0)
  have h := continuousOn_duhamelDeriv hα 2 hf hfB
    (bnd := fun τ => B' / Real.sqrt (Real.pi * α) * τ ^ (-(1/2:ℝ))) ?_ ?_ ?_
  · simpa only [kernelDeriv_two] using h
  · intro x τ s hτ
    simp only [kernelDeriv_two]
    rw [← div_sqrt_mul_eq (by positivity) hτ]
    exact abs_integral_HKxx_mul_le hα hτ (hfx s) (fun y => hfB y s) (fun y => hfxB y s) x
  · exact continuousOn_const.mul continuousOn_rpow_neg_half
  · intro M _; exact (intervalIntegrable_rpow_neg_half 0 M).const_mul _

/-- `u = duhamel α f` is jointly continuous on `ℝ × (0,∞)`. -/
theorem continuousOn_duhamel_pos (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ => duhamel α f p.1 p.2) (univ ×ˢ Ioi 0) := by
  have h := continuousOn_duhamelDeriv hα 0 hf hfB (bnd := fun _ => B) ?_ continuousOn_const
    (fun M _ => intervalIntegrable_const)
  · simpa only [kernelDeriv_zero, duhamel_eq] using h
  · intro x τ s hτ
    simp only [kernelDeriv_zero]
    exact heat_maximum_principle x hα hτ
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (fun y => hfB y s)

/-- `u = duhamel α f` is continuous on `ℝ × [0,∞)` (with `u(x,0) = 0`). -/
theorem continuousOn_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ => duhamel α f p.1 p.2) (univ ×ˢ Ici 0) := by
  rintro ⟨x₀, t₀⟩ hp₀
  have ht₀ : 0 ≤ t₀ := hp₀.2
  rcases lt_or_eq_of_le ht₀ with ht₀ | ht₀
  · exact ((continuousOn_duhamel_pos hα hf hfB).continuousAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        (show (x₀, t₀) ∈ univ ×ˢ Ioi 0 from ⟨mem_univ _, ht₀⟩))).continuousWithinAt
  · subst ht₀
    rw [ContinuousWithinAt, duhamel_zero]
    have hbd : ∀ᶠ p : ℝ × ℝ in 𝓝[univ ×ˢ Ici 0] (x₀, 0), ‖duhamel α f p.1 p.2‖ ≤ B * p.2 := by
      apply eventually_nhdsWithin_of_forall
      rintro ⟨x, t⟩ hp
      rw [Real.norm_eq_abs]
      exact abs_duhamel_le hα hf hfB x hp.2
    have hlim : Tendsto (fun p : ℝ × ℝ => B * p.2) (𝓝[univ ×ˢ Ici 0] (x₀, 0)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ => B * p.2) := continuous_const.mul continuous_snd
      have h := hc.tendsto ((x₀, (0:ℝ)))
      simp only [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbd hlim

/-- `u_xx(x,t) = duhamelXX α f x t`. -/
theorem deriv_xx_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun x' => deriv (fun x'' => duhamel α f x'' t) x') x = duhamelXX α f x t :=
  deriv_xx_duhamel' hα hf hfB hfx hfxB ht x

/-- `u(·,t)` is `C²` for `t > 0`. -/
theorem contDiff_x_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun ξ => duhamel α f ξ t) := by
  rw [show (2 : ℕ∞ω) = ↑(1 : ℕ) + 1 from by norm_cast, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_x_duhamel hα hf hfB ht x).differentiableAt,
    fun h => absurd h (by decide), ?_⟩
  rw [deriv_x_duhamel hα hf hfB ht, Nat.cast_one, contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_xx_duhamel hα hf hfB hfx hfxB ht x).differentiableAt, ?_⟩
  have hd : deriv (fun x => ∫ s in (0:ℝ)..t, ∫ y, HKx α (x - y) (t - s) * f y s) =
      fun x => duhamelXX α f x t :=
    funext fun x => (hasDerivAt_xx_duhamel hα hf hfB hfx hfxB ht x).deriv
  rw [hd]
  exact (continuousOn_duhamelXX hα hf hfB hfx hfxB).comp_continuous
    (continuous_id.prodMk continuous_const) (fun x => ⟨mem_univ _, ht⟩)

/-- `|V(x,σ)| ≤ (B'/√(πα)) · 2√σ`. -/
theorem abs_duhamelXX_le (hα : 0 < α)
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') (x : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    |duhamelXX α f x σ| ≤ B' / Real.sqrt (Real.pi * α) * (2 * Real.sqrt σ) := by
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ σ := by rw [ae_iff]; simp
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hσ
    (f := fun s => ∫ y, HKxx α (x - y) (σ - s) * f y s)
    (g := fun s => B' / Real.sqrt (Real.pi * α) * (σ - s) ^ (-(1/2:ℝ))) ?_
    ((intervalIntegrable_sub_rpow_neg_half 0 σ).const_mul _)
  · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_sub_rpow_neg_half hσ,
      sub_zero] at h
    exact h
  · filter_upwards [hne] with s hs hs'
    have hτ : 0 < σ - s := sub_pos.mpr (lt_of_le_of_ne hs'.2 hs)
    rw [Real.norm_eq_abs]
    calc |∫ y, HKxx α (x - y) (σ - s) * f y s|
        ≤ B' / Real.sqrt (Real.pi * α * (σ - s)) :=
          abs_integral_HKxx_mul_le hα hτ (hfx s) (fun y => hfB y s) (fun y => hfxB y s) x
      _ = B' / Real.sqrt (Real.pi * α) * (σ - s) ^ (-(1/2:ℝ)) := div_sqrt_mul_eq (by positivity) hτ

/-! ### The time derivative via the integrated identity -/

/-- **Slice identity**: for bounded `C¹` data `g` with bounded derivative and `s < t`,
`(K ∗ g)(x, t−s) = g(x) + ∫ₛᵗ α (∫ ∂ₓₓK(x−y,σ−s) g(y) dy) dσ`. -/
theorem heatConvolutionHK_sub_eq_add_integral (hα : 0 < α) (hg : Continuous g)
    (hB : ∀ y, |g y| ≤ B) (hg1 : ContDiff ℝ 1 g) (hB' : ∀ y, |deriv g y| ≤ B') {s t : ℝ}
    (hst : s < t) (x : ℝ) :
    heatConvolutionHK α g x (t - s) = g x + ∫ σ in s..t, α * ∫ y, HKxx α (x - y) (σ - s) * g y := by
  set φ : ℝ → ℝ := fun σ => heatExt α g x (σ - s) with hφ
  have hg_meas : AEStronglyMeasurable g := hg.aestronglyMeasurable
  -- continuity on the closed interval (initial trace at `σ = s`)
  have hcont : ContinuousOn φ (Icc s t) := by
    have h := continuousOn_heatExt hα hg hB
    exact h.comp (f := fun σ => (x, σ - s))
      (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousOn
      (fun σ hσ => ⟨mem_univ _, sub_nonneg.mpr hσ.1⟩)
  -- derivative for `σ > s`
  have hderiv : ∀ σ ∈ Ioo s t,
      HasDerivAt φ (α * ∫ y, HKxx α (x - y) (σ - s) * g y) σ := by
    intro σ hσ
    have hτ : 0 < σ - s := sub_pos.mpr hσ.1
    have hev : φ =ᶠ[𝓝 σ] fun σ' => heatConvolutionHK α g x (σ' - s) := by
      filter_upwards [Ioi_mem_nhds hσ.1] with σ' hσ'
      exact heatExt_of_pos (sub_pos.mpr hσ') x
    have h1 : HasDerivAt (fun τ => heatConvolutionHK α g x τ) (∫ y, HKt α (x - y) (σ - s) * g y)
        (σ - s) := hasDerivAt_t_heatConvolutionHK_of_bounded hα hτ hg_meas hB
    have h2 : HasDerivAt (fun σ' => σ' - s) 1 σ := (hasDerivAt_id σ).sub_const s
    have h3 := h1.comp σ h2
    rw [mul_one, integral_HKt_mul_eq hα hτ] at h3
    exact h3.congr_of_eventuallyEq hev
  -- interval integrability of the derivative
  have hint : IntervalIntegrable (fun σ => α * ∫ y, HKxx α (x - y) (σ - s) * g y) volume s t := by
    have hc : ContinuousOn (fun σ => ∫ y, HKxx α (x - y) (σ - s) * g y) (Ioo s t) := by
      have h := continuousOn_integral_kernelDeriv_mul hα 2 (f := fun y _ => g y)
        (hg.comp continuous_fst) (fun y _ => hB y)
      have h' := h.comp (f := fun σ : ℝ => (x, σ - s, (0:ℝ)))
        (continuous_const.prodMk ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn
        (fun σ (hσ : σ ∈ Ioo s t) => by simp only [mem_setOf_eq]; exact sub_pos.mpr hσ.1)
      have h'' : ContinuousOn (fun σ => ∫ y, kernelDeriv α 2 (x - y) (σ - s) * g y) (Ioo s t) := h'
      simpa only [kernelDeriv_two] using h''
    refine intervalIntegrable_of_bound_Ioo hst.le (continuousOn_const.mul hc)
      ((intervalIntegrable_rpow_neg_half_sub s t).const_mul (α * B' / Real.sqrt (Real.pi * α)))
      (fun σ hσ => ?_)
    have hτ : 0 < σ - s := sub_pos.mpr hσ.1
    rw [abs_mul, abs_of_pos hα]
    calc α * |∫ y, HKxx α (x - y) (σ - s) * g y|
        ≤ α * (B' / Real.sqrt (Real.pi * α * (σ - s))) := by
          gcongr; exact abs_integral_HKxx_mul_le hα hτ hg1 hB hB' x
      _ = α * B' / Real.sqrt (Real.pi * α) * (σ - s) ^ (-(1/2:ℝ)) := by
          rw [div_sqrt_mul_eq (by positivity) hτ]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hcont hderiv hint
  have hφt : φ t = heatConvolutionHK α g x (t - s) := heatExt_of_pos (sub_pos.mpr hst) x
  have hφs : φ s = g x := by simp only [φ, sub_self]; exact heatExt_zero x
  rw [hφt, hφs] at hFTC
  linarith

/-- **Integrated identity**: for `t > 0`,
`u(x,t) = ∫₀ᵗ f(x,s) ds + ∫₀ᵗ α V(x,σ) dσ` where `V = duhamelXX α f` (`= u_xx`). -/
theorem duhamel_eq_integral_add (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') (x : ℝ) {t : ℝ} (ht : 0 < t) :
    duhamel α f x t = (∫ s in (0:ℝ)..t, f x s) + ∫ σ in (0:ℝ)..t, α * duhamelXX α f x σ := by
  set W : ℝ → ℝ → ℝ := fun σ s => α * ∫ y, HKxx α (x - y) (σ - s) * f y s with hW
  have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hfxB 0 0)
  have hfs : ∀ s, Continuous (fun y => f y s) :=
    fun s => hf.comp (continuous_id.prodMk continuous_const)
  have hfx_cont : Continuous (fun s => f x s) := hf.comp (continuous_const.prodMk continuous_id)
  have hint0 : IntervalIntegrable (fun s => heatConvolutionHK α (fun y => f y s) x (t - s))
      volume 0 t := by
    have h := intervalIntegrable_duhamel_integrand hα hf hfB x ht
    simp only [kernelDeriv_zero] at h
    exact h
  have hintf : IntervalIntegrable (fun s => f x s) volume 0 t := hfx_cont.intervalIntegrable 0 t
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
  -- a.e. slice identity
  have hae : ∫ s in (0:ℝ)..t, (heatConvolutionHK α (fun y => f y s) x (t - s) - f x s) =
      ∫ s in (0:ℝ)..t, ∫ σ in s..t, W σ s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with s hs hs'
    rw [uIoc_of_le ht.le] at hs'
    have hst : s < t := lt_of_le_of_ne hs'.2 hs
    rw [heatConvolutionHK_sub_eq_add_integral hα (hfs s) (fun y => hfB y s) (hfx s)
      (fun y => hfxB y s) hst x]
    ring
  -- Fubini on the triangle
  have hW_cont : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) {p | p.2 < p.1} := by
    have h := continuousOn_integral_kernelDeriv_mul hα 2 hf hfB
    have h' := h.comp (f := fun p : ℝ × ℝ => (x, p.1 - p.2, p.2))
      (continuous_const.prodMk ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).continuousOn
      (fun p (hp : p ∈ {p : ℝ × ℝ | p.2 < p.1}) => by
        simp only [mem_setOf_eq]; exact sub_pos.mpr hp)
    have h'' : ContinuousOn (fun p : ℝ × ℝ => ∫ y, kernelDeriv α 2 (x - y) (p.1 - p.2) * f y p.2)
        {p | p.2 < p.1} := h'
    simp only [kernelDeriv_two] at h''
    exact continuousOn_const.mul h''
  have hW_bound : ∀ σ s, s < σ →
      |W σ s| ≤ (α * B' / Real.sqrt (Real.pi * α)) * (σ - s) ^ (-(1/2:ℝ)) := by
    intro σ s hs
    have hτ : 0 < σ - s := sub_pos.mpr hs
    simp only [W]
    rw [abs_mul, abs_of_pos hα]
    calc α * |∫ y, HKxx α (x - y) (σ - s) * f y s|
        ≤ α * (B' / Real.sqrt (Real.pi * α * (σ - s))) := by
          gcongr
          exact abs_integral_HKxx_mul_le hα hτ (hfx s) (fun y => hfB y s) (fun y => hfxB y s) x
      _ = _ := by rw [div_sqrt_mul_eq (by positivity) hτ]; ring
  have hC0 : 0 ≤ α * B' / Real.sqrt (Real.pi * α) :=
    div_nonneg (mul_nonneg hα.le hB'0) (Real.sqrt_nonneg _)
  have hfub := FubiniTriangle.integral_integral_swap_triangle ht.le
    (FubiniTriangle.integrableOn_triangle_of_bound ht hC0 hW_cont hW_bound)
  have h1 : duhamel α f x t - ∫ s in (0:ℝ)..t, f x s = ∫ s in (0:ℝ)..t, ∫ σ in s..t, W σ s := by
    rw [← hae, intervalIntegral.integral_sub hint0 hintf]; rfl
  have h2 : ∫ σ in (0:ℝ)..t, ∫ s in (0:ℝ)..σ, W σ s =
      ∫ σ in (0:ℝ)..t, α * duhamelXX α f x σ := by
    congr 1; ext σ
    simp only [W, duhamelXX]
    rw [intervalIntegral.integral_const_mul]
  linarith [h1, hfub, h2]

/-- **Time derivative**: `u_t = α V + f` with `V = duhamelXX α f = u_xx`. -/
theorem hasDerivAt_t_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => duhamel α f x τ) (α * duhamelXX α f x t + f x t) t := by
  have hVcont : ContinuousOn (fun σ => duhamelXX α f x σ) (Ioi 0) := by
    have h := continuousOn_duhamelXX hα hf hfB hfx hfxB
    exact h.comp (f := fun σ => (x, σ)) (continuous_const.prodMk continuous_id).continuousOn
      (fun σ hσ => ⟨mem_univ _, hσ⟩)
  have hfx_cont : Continuous (fun s => f x s) := hf.comp (continuous_const.prodMk continuous_id)
  have hΦcont : ContinuousOn (fun s => α * duhamelXX α f x s + f x s) (Ioi 0) :=
    (continuousOn_const.mul hVcont).add hfx_cont.continuousOn
  have hVint : ∀ τ, 0 < τ → IntervalIntegrable (fun s => α * duhamelXX α f x s) volume 0 τ := by
    intro τ hτ
    refine intervalIntegrable_of_bound_Ioo hτ.le
      (continuousOn_const.mul (hVcont.mono Ioo_subset_Ioi_self))
      (intervalIntegrable_const (c := α * (B' / Real.sqrt (Real.pi * α) * (2 * Real.sqrt τ))))
      (fun σ hσ => ?_)
    rw [abs_mul, abs_of_pos hα]
    have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hfxB 0 0)
    have hle : Real.sqrt σ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hσ.2.le
    calc α * |duhamelXX α f x σ|
        ≤ α * (B' / Real.sqrt (Real.pi * α) * (2 * Real.sqrt σ)) := by
          gcongr; exact abs_duhamelXX_le hα hfB hfx hfxB x hσ.1.le
      _ ≤ α * (B' / Real.sqrt (Real.pi * α) * (2 * Real.sqrt τ)) := by gcongr
  have hΦint : IntervalIntegrable (fun s => α * duhamelXX α f x s + f x s) volume 0 t :=
    (hVint t ht).add (hfx_cont.intervalIntegrable 0 t)
  have hG : HasDerivAt (fun τ => ∫ s in (0:ℝ)..τ, (α * duhamelXX α f x s + f x s))
      (α * duhamelXX α f x t + f x t) t :=
    intervalIntegral.integral_hasDerivAt_right hΦint
      (hΦcont.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hΦcont.continuousAt (Ioi_mem_nhds ht))
  have hev : (fun τ => duhamel α f x τ) =ᶠ[𝓝 t]
      fun τ => ∫ s in (0:ℝ)..τ, (α * duhamelXX α f x s + f x s) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [duhamel_eq_integral_add hα hf hfB hfx hfxB x hτ, add_comm,
      ← intervalIntegral.integral_add (hVint τ hτ) (hfx_cont.intervalIntegrable 0 τ)]
  exact hG.congr_of_eventuallyEq hev

/-- **Duhamel's principle**: `u = duhamel α f` satisfies `u_t = α u_xx + f` on `ℝ × (0,∞)`. -/
theorem duhamel_heat_eq (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ => duhamel α f x τ) t =
      α * deriv (fun ξ => deriv (fun ξ' => duhamel α f ξ' t) ξ) x + f x t := by
  rw [(hasDerivAt_t_duhamel hα hf hfB hfx hfxB x ht).deriv, deriv_xx_duhamel hα hf hfB hfx hfxB ht x]

/-- **Classical solution** of the forced heat equation `u_t = α u_xx + f` on `ℝ × (0,∞)` with zero
initial data, continuous on `ℝ × [0,∞)`. -/
structure IsSolutionHeatSource1D (α : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)
  initial : ∀ x, u x 0 = 0
  space : ∀ x t, 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  time : ∀ x t, 0 < t →
    HasDerivAt (u x) (α * deriv (fun y => deriv (fun y' => u y' t) y) x + f x t) t

/-- **Duhamel's principle** for the heat equation: the Duhamel integral is a classical solution of
`u_t = α u_xx + f`, `u(·,0) = 0`, for bounded jointly continuous `f` which is `C¹` in `x` with
bounded `∂ₓf`. -/
theorem isSolution_duhamel (hα : 0 < α) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfB : ∀ y s, |f y s| ≤ B) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') :
    IsSolutionHeatSource1D α f (duhamel α f) where
  cont := continuousOn_duhamel hα hf hfB
  initial := duhamel_zero
  space := fun _ t ht => (contDiff_x_duhamel hα hf hfB hfx hfxB ht).contDiffAt
  time := fun x t ht => by
    have h := hasDerivAt_t_duhamel hα hf hfB hfx hfxB x ht
    rw [← deriv_xx_duhamel hα hf hfB hfx hfxB ht x] at h
    exact h

/-! ### Half-line Dirichlet problem via odd reflection -/

/-- Odd extension in `x` of a source `f(x,s)` given for `x > 0`. -/
noncomputable def oddExtX (f : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ := oddExt (fun y => f y s) y

theorem oddExtX_of_pos {y : ℝ} (hy : 0 < y) (s : ℝ) : oddExtX f y s = f y s := oddExt_of_pos hy

theorem oddExtX_neg (y s : ℝ) : oddExtX f (-y) s = -oddExtX f y s := oddExt_neg y

theorem abs_oddExtX_le (hfB : ∀ y s, |f y s| ≤ B) (y s : ℝ) : |oddExtX f y s| ≤ B :=
  abs_oddExt_le (fun y => hfB y s) y

/-- Joint continuity of the odd extension of a source continuous on `[0,∞) × ℝ` and vanishing
at `x = 0` (the compatibility condition). -/
theorem continuous_oddExtX (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ univ))
    (h0 : ∀ s, f 0 s = 0) : Continuous (fun p : ℝ × ℝ => oddExtX f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, s₀⟩
  rcases lt_trichotomy 0 y₀ with hy | hy | hy
  · have hev : (fun p : ℝ × ℝ => oddExtX f p.1 p.2) =ᶠ[𝓝 (y₀, s₀)] fun p => f p.1 p.2 := by
      filter_upwards [prod_mem_nhds (Ioi_mem_nhds hy) (univ_mem (α := ℝ))] with p hp
      exact oddExtX_of_pos hp.1 p.2
    exact (hf.continuousAt (prod_mem_nhds (Ici_mem_nhds hy) univ_mem)).congr hev.symm
  · subst hy
    have hF : ContinuousWithinAt (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ univ) (0, s₀) :=
      hf (0, s₀) ⟨show (0:ℝ) ≤ 0 from le_refl 0, mem_univ _⟩
    have hφ : Tendsto (fun p : ℝ × ℝ => (|p.1|, p.2)) (𝓝 (0, s₀)) (𝓝[Ici 0 ×ˢ univ] (0, s₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun p => ⟨show (0:ℝ) ≤ |p.1| from abs_nonneg _, mem_univ _⟩⟩
      have hc : Continuous (fun p : ℝ × ℝ => (|p.1|, p.2)) := (continuous_fst.abs).prodMk continuous_snd
      have h := hc.tendsto (0, s₀)
      simpa using h
    have hlim : Tendsto (fun p : ℝ × ℝ => |f |p.1| p.2|) (𝓝 (0, s₀)) (𝓝 0) := by
      have h := (hF.tendsto.comp hφ).abs
      simp only [Function.comp_def, h0, abs_zero] at h
      exact h
    have h00 : oddExtX f 0 s₀ = 0 := oddExt_zero
    rw [ContinuousAt, h00, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) hlim
    rw [Real.norm_eq_abs]
    exact abs_oddExt_le_abs (g := fun y => f y p.2) p.1
  · have hev : (fun p : ℝ × ℝ => oddExtX f p.1 p.2) =ᶠ[𝓝 (y₀, s₀)] fun p => -f (-p.1) p.2 := by
      filter_upwards [prod_mem_nhds (Iio_mem_nhds hy) (univ_mem (α := ℝ))] with p hp
      exact oddExt_of_neg hp.1
    have hc : ContinuousAt (fun p : ℝ × ℝ => -f (-p.1) p.2) (y₀, s₀) := by
      have h1 : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (-y₀, s₀) :=
        hf.continuousAt (prod_mem_nhds (Ici_mem_nhds (neg_pos.mpr hy)) univ_mem)
      have h2 : ContinuousAt (fun p : ℝ × ℝ => (-p.1, p.2)) (y₀, s₀) :=
        (continuous_fst.neg.prodMk continuous_snd).continuousAt
      exact (ContinuousAt.comp (g := fun p : ℝ × ℝ => f p.1 p.2)
        (f := fun p : ℝ × ℝ => (-p.1, p.2)) h1 h2).neg
    exact hc.congr hev.symm

theorem contDiff_x_oddExtX (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s)) (h0 : ∀ s, f 0 s = 0) (s : ℝ) :
    ContDiff ℝ 1 (fun y => oddExtX f y s) := contDiff_oddExt (hfx s) (h0 s)

theorem abs_deriv_x_oddExtX_le (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s)) (h0 : ∀ s, f 0 s = 0)
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') (y s : ℝ) :
    |deriv (fun y => oddExtX f y s) y| ≤ B' :=
  abs_deriv_oddExt_le (hfx s) (h0 s) (fun y => hfxB y s) y

/-- **Half-line Dirichlet Duhamel solution**: the Duhamel integral of the odd extension of `f`. -/
noncomputable def duhamelDirichlet (α : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  duhamel α (oddExtX f) x t

@[simp] theorem duhamelDirichlet_initial (x : ℝ) : duhamelDirichlet α f x 0 = 0 := duhamel_zero x

/-- Dirichlet boundary condition `u(0,t) = 0` (oddness in `x`). -/
theorem duhamelDirichlet_boundary (t : ℝ) : duhamelDirichlet α f 0 t = 0 := by
  unfold duhamelDirichlet duhamel
  have h : ∀ s, heatConvolutionHK α (fun y => oddExtX f y s) 0 (t - s) = 0 :=
    fun s => heatConvolutionHK_zero_of_odd (fun y => oddExtX_neg y s) (t - s)
  simp [h]

theorem duhamelDirichlet_neg (x t : ℝ) : duhamelDirichlet α f (-x) t = -duhamelDirichlet α f x t := by
  unfold duhamelDirichlet duhamel
  rw [← intervalIntegral.integral_neg]
  congr 1; ext s
  exact heatConvolutionHK_neg_of_odd (fun y => oddExtX_neg y s) x (t - s)

/-- **Explicit half-line formula**:
`u(x,t) = ∫₀ᵗ ∫₀^∞ (K(x−y,t−s) − K(x+y,t−s)) f(y,s) dy ds`. -/
theorem duhamelDirichlet_eq (hα : 0 < α)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ univ)) (hfB : ∀ y s, |f y s| ≤ B)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhamelDirichlet α f x t = ∫ s in (0:ℝ)..t, ∫ y in Ioi 0,
      (heatKernel α (x - y) (t - s) - heatKernel α (x + y) (t - s)) * f y s := by
  unfold duhamelDirichlet duhamel
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
  filter_upwards [hne] with s hs hs'
  rw [uIoc_of_le ht] at hs'
  have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs'.2 hs)
  have hgs : ContinuousOn (fun y => f y s) (Ioi 0) :=
    hf.comp (f := fun y => (y, s)) (continuous_id.prodMk continuous_const).continuousOn
      (fun y (hy : y ∈ Ioi 0) => ⟨show (0:ℝ) ≤ y from le_of_lt hy, mem_univ _⟩)
  exact heatConvolutionHK_oddExt_eq hα hτ hgs (fun y => hfB y s) x

/-- **Classical solution** of the half-line Dirichlet problem
`u_t = α u_xx + f` (`x > 0`, `t > 0`), `u(x,0) = 0` (`x > 0`), `u(0,t) = 0` (`t > 0`),
continuous on `[0,∞) × [0,∞)`. -/
structure IsSolutionHeatSourceDirichletHalfLine1D (α : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Ici 0 ×ˢ Ici 0)
  initial : ∀ x, 0 < x → u x 0 = 0
  boundary : ∀ t, 0 < t → u 0 t = 0
  space : ∀ x t, 0 < x → 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  time : ∀ x t, 0 < x → 0 < t →
    HasDerivAt (u x) (α * deriv (fun y => deriv (fun y' => u y' t) y) x + f x t) t

/-- **Duhamel + odd reflection** solves the half-line Dirichlet problem with source, for a bounded
source `f` continuous on `[0,∞) × ℝ`, vanishing at `x = 0`, `C¹` in `x` with bounded `∂ₓf`. -/
theorem isSolution_duhamelDirichlet (hα : 0 < α)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ici 0 ×ˢ univ)) (hfB : ∀ y s, |f y s| ≤ B)
    (h0 : ∀ s, f 0 s = 0) (hfx : ∀ s, ContDiff ℝ 1 (fun y => f y s))
    (hfxB : ∀ y s, |deriv (fun y => f y s) y| ≤ B') :
    IsSolutionHeatSourceDirichletHalfLine1D α f (duhamelDirichlet α f) := by
  have hF := continuous_oddExtX hf h0
  have hFB := abs_oddExtX_le (f := f) hfB
  have hFx := contDiff_x_oddExtX hfx h0
  have hFxB := abs_deriv_x_oddExtX_le hfx h0 hfxB
  have hsol := isSolution_duhamel hα hF hFB hFx hFxB
  refine ⟨hsol.cont.mono (prod_mono (subset_univ _) le_rfl), fun x _ => hsol.initial x,
    fun t _ => duhamelDirichlet_boundary t, fun x t _ ht => hsol.space x t ht, fun x t hx ht => ?_⟩
  have h := hsol.time x t ht
  unfold duhamelDirichlet
  rwa [oddExtX_of_pos hx] at h

end Heat
