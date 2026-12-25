import PDE.Basics.Heat.HeatBoundedDataInitialTrace1D
import PDE.Basics.Heat.HeatKernelGaussianCDF1D
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Reflection (odd/even extension) for the heat equation on the half-line

For data `g` on `(0,∞)` we form the odd extension `oddExt g` and the even extension `evenExt g`
to `ℝ`. Convolution with the whole-line heat kernel `K_α` then produces

* the **Dirichlet** half-line solution
  `u(x,t) = ∫₀^∞ (K_α(x−y,t) − K_α(x+y,t)) g(y) dy`, which is odd in `x` and vanishes at `x = 0`
  (`heatConvolutionHK_oddExt_eq`, `heatConvolutionHK_zero_of_odd`);
* the **Neumann** half-line solution
  `u(x,t) = ∫₀^∞ (K_α(x−y,t) + K_α(x+y,t)) g(y) dy`, which is even in `x` and has `u_x(0,t) = 0`
  (`heatConvolutionHK_evenExt_eq`, `deriv_x_heatConvolutionHK_zero_of_even`).

We also record the regularity of the extensions (`continuous_oddExt`, `contDiff_oddExt`,
`hasDerivAt_oddExt`: the odd extension of a `C¹` function vanishing at `0` is `C¹` with derivative
`g'(|y|)`), and a **localized initial trace**: if two bounded data agree on `(a,∞)` then their
heat evolutions have the same limit at `(x₀, 0⁺)` for every `x₀ > a`
(`tendsto_heatConvolutionHK_sub_of_eqOn_Ioi`, `tendsto_heatConvolutionHK_of_eqOn_Ioi`). This gives
the initial condition `u(x,t) → g(x)` (`x > 0`) for the reflected solutions even when the
compatibility condition `g(0) = 0` fails and the extension is discontinuous at the origin.

Finally, for data prescribed (and bounded) only on `[0,∞)` we provide half-line-bound versions
(`heatConvolutionHK_oddExt_eq_of_Ici`, `tendsto_heatConvolutionHK_oddExt_of_Ici`,
`integrableOn_heatKernel_sub_mul_Ioi`) via `oddExt (evenExt g) = oddExt g`, and the **corner
compatibility** statements: `g(0) = 0` is sufficient (`tendsto_heatConvolutionHK_oddExt_of_zero`)
and necessary (`corner_compat_of_tendsto`) for a joint limit of the Dirichlet solution at `(0,0)`.
-/

open MeasureTheory Filter Topology Set

namespace Heat

variable {α t x B : ℝ} {g : ℝ → ℝ}

/-! ### Odd and even extensions -/

/-- Odd extension to `ℝ` of a function given on `(0,∞)` (value `0` at the origin). -/
noncomputable def oddExt (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then g y else if y < 0 then -g (-y) else 0

/-- Even extension to `ℝ` of a function given on `[0,∞)`. -/
noncomputable def evenExt (g : ℝ → ℝ) (y : ℝ) : ℝ := g |y|

theorem oddExt_of_pos {y : ℝ} (hy : 0 < y) : oddExt g y = g y := if_pos hy

theorem oddExt_of_neg {y : ℝ} (hy : y < 0) : oddExt g y = -g (-y) := by
  unfold oddExt; rw [if_neg (not_lt.mpr hy.le), if_pos hy]

@[simp] theorem oddExt_zero : oddExt g 0 = 0 := by
  unfold oddExt; simp

theorem oddExt_neg (y : ℝ) : oddExt g (-y) = -oddExt g y := by
  rcases lt_trichotomy 0 y with hy | hy | hy
  · rw [oddExt_of_pos hy, oddExt_of_neg (neg_lt_zero.mpr hy), neg_neg]
  · subst hy; simp
  · rw [oddExt_of_neg hy, oddExt_of_pos (neg_pos.mpr hy), neg_neg]

theorem evenExt_neg (y : ℝ) : evenExt g (-y) = evenExt g y := by
  unfold evenExt; rw [abs_neg]

theorem evenExt_of_nonneg {y : ℝ} (hy : 0 ≤ y) : evenExt g y = g y := by
  unfold evenExt; rw [abs_of_nonneg hy]

theorem abs_oddExt_le_abs (y : ℝ) : |oddExt g y| ≤ |g (|y|)| := by
  rcases lt_trichotomy 0 y with hy | hy | hy
  · rw [oddExt_of_pos hy, abs_of_pos hy]
  · subst hy; simp
  · rw [oddExt_of_neg hy, abs_neg, abs_of_neg hy]

theorem abs_oddExt_le (hB : ∀ y, |g y| ≤ B) (y : ℝ) : |oddExt g y| ≤ B :=
  (abs_oddExt_le_abs y).trans (hB _)

theorem abs_evenExt_le (hB : ∀ y, |g y| ≤ B) (y : ℝ) : |evenExt g y| ≤ B := hB _

theorem oddExt_eq_indicator_add (g : ℝ → ℝ) :
    oddExt g = (Ioi 0).indicator g + (Iio 0).indicator (fun y => -g (-y)) := by
  ext y
  rcases lt_trichotomy 0 y with hy | hy | hy
  · rw [oddExt_of_pos hy, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hy),
      indicator_of_notMem (show y ∉ Iio 0 from not_lt.mpr hy.le), add_zero]
  · subst hy; simp
  · rw [oddExt_of_neg hy, Pi.add_apply, indicator_of_notMem (show y ∉ Ioi 0 from not_lt.mpr hy.le),
      indicator_of_mem (mem_Iio.mpr hy), zero_add]

/-- The odd extension of a function continuous on `(0,∞)` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_oddExt (hg : ContinuousOn g (Ioi 0)) :
    AEStronglyMeasurable (oddExt g) volume := by
  rw [oddExt_eq_indicator_add]
  refine AEStronglyMeasurable.add ?_ ?_
  · exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      (hg.aestronglyMeasurable measurableSet_Ioi)
  · refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iio
    refine ContinuousOn.neg ?_
    exact hg.comp continuousOn_neg (fun y hy => by simpa using hy)

theorem aestronglyMeasurable_evenExt (hg : ContinuousOn g (Ici 0)) :
    AEStronglyMeasurable (evenExt g) volume :=
  (hg.comp_continuous continuous_abs (fun y => abs_nonneg y)).aestronglyMeasurable

theorem continuous_evenExt (hg : ContinuousOn g (Ici 0)) : Continuous (evenExt g) :=
  hg.comp_continuous continuous_abs (fun y => abs_nonneg y)

/-- The odd extension of a continuous function vanishing at `0` is continuous. -/
theorem continuous_oddExt (hg : ContinuousOn g (Ici 0)) (h0 : g 0 = 0) :
    Continuous (oddExt g) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases lt_trichotomy 0 y₀ with hy | hy | hy
  · have hev : oddExt g =ᶠ[𝓝 y₀] g :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) (fun y hy' => oddExt_of_pos hy')
    exact (hg.continuousAt (Ici_mem_nhds hy)).congr hev.symm
  · subst hy
    have hlim : Tendsto (fun y => |g (|y|)|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun y => |g (|y|)| :=
        (continuous_evenExt hg).abs
      have := hc.tendsto 0
      simpa [h0] using this
    rw [ContinuousAt, oddExt_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun y => norm_nonneg _) (fun y => abs_oddExt_le_abs y) hlim
  · have hev : oddExt g =ᶠ[𝓝 y₀] fun y => -g (-y) :=
      Filter.eventually_of_mem (Iio_mem_nhds hy) (fun y hy' => oddExt_of_neg hy')
    have hc : ContinuousAt (fun y => -g (-y)) y₀ := by
      have h1 : ContinuousAt g (-y₀) := hg.continuousAt (Ici_mem_nhds (neg_pos.mpr hy))
      exact (h1.comp (continuous_neg.continuousAt)).neg
    exact hc.congr hev.symm

/-- Derivative of the odd extension of a `C¹` function with `g 0 = 0`: `(oddExt g)' y = g'(|y|)`. -/
theorem hasDerivAt_oddExt (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (y : ℝ) :
    HasDerivAt (oddExt g) (deriv g |y|) y := by
  have hdiff : ∀ z, HasDerivAt g (deriv g z) z :=
    fun z => (hg.differentiable one_ne_zero z).hasDerivAt
  have hne : ∀ y ≠ (0:ℝ), HasDerivAt (oddExt g) (deriv g |y|) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hev : oddExt g =ᶠ[𝓝 y] fun z => -g (-z) :=
        Filter.eventually_of_mem (Iio_mem_nhds hy) (fun z hz => oddExt_of_neg hz)
      have h1 : HasDerivAt (fun z => -g (-z)) (-(deriv g (-y) * -1)) y :=
        ((hdiff (-y)).comp y (hasDerivAt_neg y)).neg
      rw [abs_of_neg hy]
      exact (h1.congr_deriv (by ring)).congr_of_eventuallyEq hev
    · have hev : oddExt g =ᶠ[𝓝 y] g :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy) (fun z hz => oddExt_of_pos hz)
      rw [abs_of_pos hy]
      exact (hdiff y).congr_of_eventuallyEq hev
  have hcont : ContinuousAt (oddExt g) 0 :=
    (continuous_oddExt hg.continuous.continuousOn h0).continuousAt
  have hcont' : ContinuousAt (fun y => deriv g |y|) 0 :=
    ((hg.continuous_deriv le_rfl).comp continuous_abs).continuousAt
  exact hasDerivAt_of_hasDerivAt_of_ne' hne hcont hcont' y

theorem deriv_oddExt (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (y : ℝ) :
    deriv (oddExt g) y = deriv g |y| := (hasDerivAt_oddExt hg h0 y).deriv

/-- The odd extension of a `C¹` function with `g 0 = 0` is `C¹`. -/
theorem contDiff_oddExt (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) : ContDiff ℝ 1 (oddExt g) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_oddExt hg h0 y).differentiableAt, ?_⟩
  rw [show deriv (oddExt g) = fun y => deriv g |y| from funext (deriv_oddExt hg h0)]
  exact (hg.continuous_deriv le_rfl).comp continuous_abs

theorem abs_deriv_oddExt_le (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) {B' : ℝ}
    (hB' : ∀ y, |deriv g y| ≤ B') (y : ℝ) : |deriv (oddExt g) y| ≤ B' := by
  rw [deriv_oddExt hg h0]; exact hB' _

/-! ### Symmetry of the heat evolution -/

/-- Heat evolution of odd data is odd in `x`. -/
theorem heatConvolutionHK_neg_of_odd (hodd : ∀ y, g (-y) = -g y) (x t : ℝ) :
    heatConvolutionHK α g (-x) t = -heatConvolutionHK α g x t := by
  unfold heatConvolutionHK
  rw [← integral_neg_eq_self (fun y => heatKernel α (-x - y) t * g y) volume, ← integral_neg]
  congr 1; ext y
  rw [hodd, show -x - -y = -(x - y) by ring, heatKernel_even]; ring

/-- Heat evolution of odd data vanishes at `x = 0`. -/
theorem heatConvolutionHK_zero_of_odd (hodd : ∀ y, g (-y) = -g y) (t : ℝ) :
    heatConvolutionHK α g 0 t = 0 := by
  have h := heatConvolutionHK_neg_of_odd (α := α) hodd 0 t
  rw [neg_zero] at h; linarith

/-- Heat evolution of even data is even in `x`. -/
theorem heatConvolutionHK_neg_of_even (heven : ∀ y, g (-y) = g y) (x t : ℝ) :
    heatConvolutionHK α g (-x) t = heatConvolutionHK α g x t := by
  unfold heatConvolutionHK
  rw [← integral_neg_eq_self (fun y => heatKernel α (-x - y) t * g y) volume]
  congr 1; ext y
  rw [heven, show -x - -y = -(x - y) by ring, heatKernel_even]

/-- Heat evolution of bounded even data has vanishing `x`-derivative at `x = 0` (Neumann
condition). -/
theorem deriv_x_heatConvolutionHK_zero_of_even (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (heven : ∀ y, g (-y) = g y) :
    deriv (fun x => heatConvolutionHK α g x t) 0 = 0 := by
  set u : ℝ → ℝ := fun x => heatConvolutionHK α g x t with hu
  have hd : HasDerivAt u (deriv u 0) 0 :=
    (hasDerivAt_x_heatConvolutionHK_of_bounded hα ht hg hB).differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun x => u (-x)) (deriv u 0 * -1) 0 := by
    have hd0 : HasDerivAt u (deriv u 0) (-(0:ℝ)) := by rw [neg_zero]; exact hd
    exact hd0.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have hfun : (fun x => u (-x)) = u := funext fun x => heatConvolutionHK_neg_of_even heven x t
  rw [hfun] at hd'
  have := hd.unique hd'
  linarith

theorem oddExt_odd (g : ℝ → ℝ) : ∀ y, oddExt g (-y) = -oddExt g y := oddExt_neg

theorem evenExt_even (g : ℝ → ℝ) : ∀ y, evenExt g (-y) = evenExt g y := evenExt_neg

/-! ### Half-line formulas -/

/-- `y ↦ K_α(x−y,t) g(y)` is integrable for bounded measurable `g`. -/
theorem integrable_heatKernel_mul_of_bounded (hα : 0 < α) (ht : 0 < t) (x : ℝ)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => heatKernel α (x - y) t * g y) := by
  have hK : ∀ z, 0 ≤ heatKernel α z t := fun z => (heatKernel_pos α t hα ht).le
  refine ((integrable_heatKernel_slice hα ht x).mul_const B).mono'
    (cont_heatKernel.aestronglyMeasurable.mul hg) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK _)]
  exact mul_le_mul_of_nonneg_left (hB y) (hK _)

theorem integrable_heatKernel_add_mul_of_bounded (hα : 0 < α) (ht : 0 < t) (x : ℝ)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => heatKernel α (x + y) t * g y) := by
  have h := integrable_heatKernel_mul_of_bounded hα ht (-x) hg hB
  refine h.congr (Eventually.of_forall fun y => ?_)
  show heatKernel α (-x - y) t * g y = heatKernel α (x + y) t * g y
  rw [show -x - y = -(x + y) by ring, heatKernel_even]

/-- **Dirichlet half-line kernel**: for the odd extension of bounded `g` continuous on `(0,∞)`,
`(K ∗ oddExt g)(x,t) = ∫₀^∞ (K(x−y,t) − K(x+y,t)) g(y) dy`. -/
theorem heatConvolutionHK_oddExt_eq (hα : 0 < α) (ht : 0 < t) (hg : ContinuousOn g (Ioi 0))
    (hB : ∀ y, |g y| ≤ B) (x : ℝ) :
    heatConvolutionHK α (oddExt g) x t =
      ∫ y in Ioi 0, (heatKernel α (x - y) t - heatKernel α (x + y) t) * g y := by
  have hmeas : AEStronglyMeasurable (oddExt g) volume := aestronglyMeasurable_oddExt hg
  have hBo : ∀ y, |oddExt g y| ≤ B := abs_oddExt_le hB
  have hint : Integrable (fun y => heatKernel α (x - y) t * oddExt g y) :=
    integrable_heatKernel_mul_of_bounded hα ht x hmeas hBo
  have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    hg.aestronglyMeasurable measurableSet_Ioi
  have hint1 : IntegrableOn (fun y => heatKernel α (x - y) t * g y) (Ioi 0) := by
    refine ((integrable_heatKernel_slice hα ht x).mul_const B).integrableOn.mono'
      (cont_heatKernel.aestronglyMeasurable.restrict.mul hmeas_g) (Eventually.of_forall fun y => ?_)
    have hK : 0 ≤ heatKernel α (x - y) t := (heatKernel_pos α t hα ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (hB y) hK
  have hint2 : IntegrableOn (fun y => heatKernel α (x + y) t * g y) (Ioi 0) := by
    have hslice : Integrable (fun y => heatKernel α (x + y) t) := by
      refine (integrable_heatKernel_slice hα ht (-x)).congr (Eventually.of_forall fun y => ?_)
      show heatKernel α (-x - y) t = heatKernel α (x + y) t
      rw [show -x - y = -(x + y) by ring, heatKernel_even]
    have hc : Continuous (fun y => heatKernel α (x + y) t) := by unfold heatKernel; fun_prop
    refine (hslice.mul_const B).integrableOn.mono'
      (hc.aestronglyMeasurable.restrict.mul hmeas_g) (Eventually.of_forall fun y => ?_)
    have hK : 0 ≤ heatKernel α (x + y) t := (heatKernel_pos α t hα ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (hB y) hK
  unfold heatConvolutionHK
  rw [← intervalIntegral.integral_Iio_add_Ici hint.integrableOn hint.integrableOn,
    integral_Ici_eq_integral_Ioi]
  have hpos : ∫ y in Ioi 0, heatKernel α (x - y) t * oddExt g y =
      ∫ y in Ioi 0, heatKernel α (x - y) t * g y :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [oddExt_of_pos hy])
  have hneg : ∫ y in Iio 0, heatKernel α (x - y) t * oddExt g y =
      -∫ y in Ioi 0, heatKernel α (x + y) t * g y := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_comp_neg_Iic (0:ℝ) (fun z => heatKernel α (x + z) t * oddExt g (-z))
    rw [neg_zero] at h
    rw [← integral_neg]
    have hfun : (fun y => heatKernel α (x - y) t * oddExt g y) =
        fun y => heatKernel α (x + -y) t * oddExt g (-(-y)) := by
      ext y; rw [neg_neg, sub_eq_add_neg]
    rw [hfun, h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
    rw [oddExt_neg, oddExt_of_pos hz]; ring
  rw [hpos, hneg, neg_add_eq_sub, ← integral_sub hint1 hint2]
  congr 1; ext y; ring

/-- **Neumann half-line kernel**: for the even extension of bounded `g` continuous on `[0,∞)`,
`(K ∗ evenExt g)(x,t) = ∫₀^∞ (K(x−y,t) + K(x+y,t)) g(y) dy`. -/
theorem heatConvolutionHK_evenExt_eq (hα : 0 < α) (ht : 0 < t) (hg : ContinuousOn g (Ici 0))
    (hB : ∀ y, |g y| ≤ B) (x : ℝ) :
    heatConvolutionHK α (evenExt g) x t =
      ∫ y in Ioi 0, (heatKernel α (x - y) t + heatKernel α (x + y) t) * g y := by
  have hmeas : AEStronglyMeasurable (evenExt g) volume := aestronglyMeasurable_evenExt hg
  have hBo : ∀ y, |evenExt g y| ≤ B := abs_evenExt_le hB
  have hint : Integrable (fun y => heatKernel α (x - y) t * evenExt g y) :=
    integrable_heatKernel_mul_of_bounded hα ht x hmeas hBo
  have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint1 : IntegrableOn (fun y => heatKernel α (x - y) t * g y) (Ioi 0) := by
    refine ((integrable_heatKernel_slice hα ht x).mul_const B).integrableOn.mono'
      (cont_heatKernel.aestronglyMeasurable.restrict.mul hmeas_g) (Eventually.of_forall fun y => ?_)
    have hK : 0 ≤ heatKernel α (x - y) t := (heatKernel_pos α t hα ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (hB y) hK
  have hint2 : IntegrableOn (fun y => heatKernel α (x + y) t * g y) (Ioi 0) := by
    have hslice : Integrable (fun y => heatKernel α (x + y) t) := by
      refine (integrable_heatKernel_slice hα ht (-x)).congr (Eventually.of_forall fun y => ?_)
      show heatKernel α (-x - y) t = heatKernel α (x + y) t
      rw [show -x - y = -(x + y) by ring, heatKernel_even]
    have hc : Continuous (fun y => heatKernel α (x + y) t) := by unfold heatKernel; fun_prop
    refine (hslice.mul_const B).integrableOn.mono'
      (hc.aestronglyMeasurable.restrict.mul hmeas_g) (Eventually.of_forall fun y => ?_)
    have hK : 0 ≤ heatKernel α (x + y) t := (heatKernel_pos α t hα ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (hB y) hK
  unfold heatConvolutionHK
  rw [← intervalIntegral.integral_Iio_add_Ici hint.integrableOn hint.integrableOn,
    integral_Ici_eq_integral_Ioi]
  have hpos : ∫ y in Ioi 0, heatKernel α (x - y) t * evenExt g y =
      ∫ y in Ioi 0, heatKernel α (x - y) t * g y :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [evenExt_of_nonneg (le_of_lt hy)])
  have hneg : ∫ y in Iio 0, heatKernel α (x - y) t * evenExt g y =
      ∫ y in Ioi 0, heatKernel α (x + y) t * g y := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_comp_neg_Iic (0:ℝ) (fun z => heatKernel α (x + z) t * evenExt g (-z))
    rw [neg_zero] at h
    have hfun : (fun y => heatKernel α (x - y) t * evenExt g y) =
        fun y => heatKernel α (x + -y) t * evenExt g (-(-y)) := by
      ext y; rw [neg_neg, sub_eq_add_neg]
    rw [hfun, h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
    rw [evenExt_neg, evenExt_of_nonneg (le_of_lt hz)]
  rw [hpos, hneg, add_comm, ← integral_add hint1 hint2]
  congr 1; ext y; ring

/-! ### Localized initial trace -/

/-- `Φ₀((a − x)/(2√(αt))) → 0` as `(x,t) → (x₀, 0⁺)` when `x₀ > a`. -/
theorem tendsto_gaussCDF_boundary (hα : 0 < α) {a x₀ : ℝ} (hx₀ : a < x₀) :
    Tendsto (fun p : ℝ × ℝ => gaussCDF ((a - p.1) / (2 * Real.sqrt (α * p.2))))
      (𝓝[univ ×ˢ Ioi 0] (x₀, 0)) (𝓝 0) := by
  refine tendsto_gaussCDF_atBot.comp ?_
  have h1 : Tendsto (fun p : ℝ × ℝ => a - p.1) (𝓝[univ ×ˢ Ioi 0] (x₀, 0)) (𝓝 (a - x₀)) :=
    ((continuous_const.sub continuous_fst).tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ × ℝ => (2 * Real.sqrt (α * p.2))⁻¹)
      (𝓝[univ ×ˢ Ioi 0] (x₀, 0)) atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun p : ℝ × ℝ => 2 * Real.sqrt (α * p.2)) := by fun_prop
      have h := (hc.tendsto (x₀, 0)).mono_left (nhdsWithin_le_nhds (s := univ ×ˢ Ioi 0))
      simpa using h
    · refine eventually_nhdsWithin_of_forall fun p hp => ?_
      have : 0 < p.2 := hp.2
      show 0 < 2 * Real.sqrt (α * p.2)
      positivity
  have h3 := h1.neg_mul_atTop (by linarith : a - x₀ < 0) h2
  refine h3.congr' (Eventually.of_forall fun p => ?_)
  simp [div_eq_mul_inv]

/-- **Localization of the initial trace**: if bounded measurable `g₁, g₂` agree on `(a,∞)`, then
`(K ∗ g₁)(x,t) − (K ∗ g₂)(x,t) → 0` as `(x,t) → (x₀, 0⁺)` for every `x₀ > a`. -/
theorem tendsto_heatConvolutionHK_sub_of_eqOn_Ioi (hα : 0 < α) {g₁ g₂ : ℝ → ℝ}
    (h₁ : AEStronglyMeasurable g₁) (h₂ : AEStronglyMeasurable g₂)
    (hB₁ : ∀ y, |g₁ y| ≤ B) (hB₂ : ∀ y, |g₂ y| ≤ B) {a x₀ : ℝ} (heq : EqOn g₁ g₂ (Ioi a))
    (hx₀ : a < x₀) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α g₁ p.1 p.2 - heatConvolutionHK α g₂ p.1 p.2)
      (𝓝[univ ×ˢ Ioi 0] (x₀, 0)) (𝓝 0) := by
  have hbd : ∀ᶠ p : ℝ × ℝ in 𝓝[univ ×ˢ Ioi 0] (x₀, 0),
      ‖heatConvolutionHK α g₁ p.1 p.2 - heatConvolutionHK α g₂ p.1 p.2‖ ≤
        2 * B * gaussCDF ((a - p.1) / (2 * Real.sqrt (α * p.2))) := by
    apply eventually_nhdsWithin_of_forall
    rintro ⟨x, t⟩ hp
    have ht : 0 < t := hp.2
    show ‖heatConvolutionHK α g₁ x t - heatConvolutionHK α g₂ x t‖ ≤
      2 * B * gaussCDF ((a - x) / (2 * Real.sqrt (α * t)))
    unfold heatConvolutionHK
    rw [← integral_sub (integrable_heatKernel_mul_of_bounded hα ht x h₁ hB₁)
      (integrable_heatKernel_mul_of_bounded hα ht x h₂ hB₂)]
    have hK : ∀ z, 0 ≤ heatKernel α z t := fun z => (heatKernel_pos α t hα ht).le
    have hint : Integrable (fun y => heatKernel α (x - y) t) := integrable_heatKernel_slice hα ht x
    calc ‖∫ y, heatKernel α (x - y) t * g₁ y - heatKernel α (x - y) t * g₂ y‖
        ≤ ∫ y, (Iic a).indicator (fun y => heatKernel α (x - y) t * (2 * B)) y := by
          apply norm_integral_le_of_norm_le ((hint.mul_const (2 * B)).indicator measurableSet_Iic)
          refine Eventually.of_forall fun y => ?_
          by_cases hy : y ∈ Iic a
          · rw [indicator_of_mem hy, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK _)]
            apply mul_le_mul_of_nonneg_left _ (hK _)
            calc |g₁ y - g₂ y| ≤ |g₁ y| + |g₂ y| := abs_sub _ _
              _ ≤ B + B := add_le_add (hB₁ y) (hB₂ y)
              _ = 2 * B := by ring
          · rw [indicator_of_notMem hy]
            have hy' : y ∈ Ioi a := show a < y from lt_of_not_ge hy
            rw [heq hy', sub_self, norm_zero]
      _ = 2 * B * gaussCDF ((a - x) / (2 * Real.sqrt (α * t))) := by
          rw [integral_indicator measurableSet_Iic, integral_mul_const,
            setIntegral_heatKernel_Iic hα ht x a]
          ring
  have hlim : Tendsto (fun p : ℝ × ℝ => 2 * B * gaussCDF ((a - p.1) / (2 * Real.sqrt (α * p.2))))
      (𝓝[univ ×ˢ Ioi 0] (x₀, 0)) (𝓝 0) := by
    have h := (tendsto_gaussCDF_boundary hα hx₀).const_mul (2 * B)
    simpa using h
  exact squeeze_zero_norm' hbd hlim

/-- **Initial trace at continuity points, by localization**: if bounded measurable `g` agrees on
`(a,∞)` with a bounded continuous `g₀`, then `(K ∗ g)(x,t) → g₀(x₀)` as `(x,t) → (x₀, 0⁺)` for
every `x₀ > a`. -/
theorem tendsto_heatConvolutionHK_of_eqOn_Ioi (hα : 0 < α) (hg : AEStronglyMeasurable g)
    (hB : ∀ y, |g y| ≤ B) {g₀ : ℝ → ℝ} (hg₀ : Continuous g₀) (hB₀ : ∀ y, |g₀ y| ≤ B) {a x₀ : ℝ}
    (heq : EqOn g g₀ (Ioi a)) (hx₀ : a < x₀) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α g p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g₀ x₀)) := by
  have h1 := tendsto_heatConvolutionHK_sub_of_eqOn_Ioi hα hg hg₀.aestronglyMeasurable hB hB₀ heq hx₀
  have h2 := tendsto_heatConvolutionHK_of_bounded_continuous hα hg₀ hB₀ x₀
  have h := h1.add h2
  simp only [zero_add, sub_add_cancel] at h
  exact h

/-- **Odd reflection, initial trace**: for bounded `g` continuous on `[0,∞)`, the reflected
solution `K ∗ oddExt g` tends to `g(x₀)` at `(x₀, 0⁺)` for every `x₀ > 0` — with no compatibility
condition `g(0) = 0` needed. -/
theorem tendsto_heatConvolutionHK_oddExt (hα : 0 < α) (hg : ContinuousOn g (Ici 0))
    (hB : ∀ y, |g y| ≤ B) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α (oddExt g) p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g x₀)) := by
  set g₀ : ℝ → ℝ := fun y => g (max y (x₀ / 2)) with hg₀
  have hg₀c : Continuous g₀ :=
    hg.comp_continuous (continuous_id.max continuous_const)
      (fun y => show (0:ℝ) ≤ max y (x₀ / 2) from le_max_of_le_right (by positivity))
  have hB₀ : ∀ y, |g₀ y| ≤ B := fun y => hB _
  have heq : EqOn (oddExt g) g₀ (Ioi (x₀ / 2)) := by
    intro y hy
    have hy' : x₀ / 2 < y := hy
    rw [oddExt_of_pos (by linarith), hg₀]
    simp only
    rw [max_eq_left hy'.le]
  have h := tendsto_heatConvolutionHK_of_eqOn_Ioi hα
    (aestronglyMeasurable_oddExt (hg.mono Ioi_subset_Ici_self)) (abs_oddExt_le hB) hg₀c hB₀ heq
    (by linarith : x₀ / 2 < x₀)
  have h0 : g₀ x₀ = g x₀ := by simp only [g₀]; rw [max_eq_left (by linarith)]
  rwa [h0] at h

/-- **Even reflection, initial trace**: for bounded `g` continuous on `[0,∞)`, `K ∗ evenExt g`
tends to `g(x₀)` at `(x₀, 0⁺)` for every `x₀ ≥ 0`. -/
theorem tendsto_heatConvolutionHK_evenExt (hα : 0 < α) (hg : ContinuousOn g (Ici 0))
    (hB : ∀ y, |g y| ≤ B) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α (evenExt g) p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g x₀)) := by
  have h := tendsto_heatConvolutionHK_of_bounded_continuous hα (continuous_evenExt hg)
    (abs_evenExt_le hB) x₀
  rwa [evenExt_of_nonneg hx₀] at h

/-! ### Data given (and bounded) on the half-line only

The half-line problems only prescribe `g` on `[0,∞)`; the lemmas above assume a bound on all of
`ℝ`. Since `oddExt g` only sees `g` on `(0,∞)`, every statement transfers via
`oddExt (evenExt g) = oddExt g` (`evenExt g = g ∘ |·|` is bounded by the half-line bound). -/

theorem abs_evenExt_le_of_Ici (hB : ∀ y, 0 ≤ y → |g y| ≤ B) (y : ℝ) : |evenExt g y| ≤ B :=
  hB _ (abs_nonneg y)

theorem abs_oddExt_le_of_Ici (hB : ∀ y, 0 ≤ y → |g y| ≤ B) (y : ℝ) : |oddExt g y| ≤ B :=
  (abs_oddExt_le_abs y).trans (hB _ (abs_nonneg y))

/-- The odd extension only depends on the values on `(0,∞)`. -/
theorem oddExt_congr {g₁ g₂ : ℝ → ℝ} (h : EqOn g₁ g₂ (Ioi 0)) : oddExt g₁ = oddExt g₂ := by
  ext y
  rcases lt_trichotomy 0 y with hy | hy | hy
  · rw [oddExt_of_pos hy, oddExt_of_pos hy, h hy]
  · subst hy; simp
  · rw [oddExt_of_neg hy, oddExt_of_neg hy, h (show (0:ℝ) < -y from neg_pos.mpr hy)]

theorem oddExt_evenExt (g : ℝ → ℝ) : oddExt (evenExt g) = oddExt g :=
  oddExt_congr fun y hy => evenExt_of_nonneg (le_of_lt hy)

/-- The Dirichlet half-line integrand `(K(x−y,t) − K(x+y,t)) g(y)` is integrable on `(0,∞)` for
`g` continuous and bounded on `[0,∞)`. -/
theorem integrableOn_heatKernel_sub_mul_Ioi (hα : 0 < α) (ht : 0 < t) (x : ℝ)
    (hg : ContinuousOn g (Ici 0)) (hB : ∀ y, 0 ≤ y → |g y| ≤ B) :
    IntegrableOn (fun y => (heatKernel α (x - y) t - heatKernel α (x + y) t) * g y) (Ioi 0) := by
  have hm : AEStronglyMeasurable (evenExt g) volume := aestronglyMeasurable_evenExt hg
  have hBe : ∀ y, |evenExt g y| ≤ B := abs_evenExt_le_of_Ici hB
  have h1 := integrable_heatKernel_mul_of_bounded hα ht x hm hBe
  have h2 := integrable_heatKernel_add_mul_of_bounded hα ht x hm hBe
  refine ((h1.sub h2).integrableOn (s := Ioi 0)).congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [evenExt_of_nonneg (le_of_lt hy)]; ring

/-- **Dirichlet half-line kernel** for data continuous and bounded on `[0,∞)`:
`(K ∗ oddExt g)(x,t) = ∫₀^∞ (K(x−y,t) − K(x+y,t)) g(y) dy`. -/
theorem heatConvolutionHK_oddExt_eq_of_Ici (hα : 0 < α) (ht : 0 < t)
    (hg : ContinuousOn g (Ici 0)) (hB : ∀ y, 0 ≤ y → |g y| ≤ B) (x : ℝ) :
    heatConvolutionHK α (oddExt g) x t =
      ∫ y in Ioi 0, (heatKernel α (x - y) t - heatKernel α (x + y) t) * g y := by
  rw [← oddExt_evenExt g, heatConvolutionHK_oddExt_eq hα ht
    (continuous_evenExt hg).continuousOn (abs_evenExt_le_of_Ici hB) x]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by
    rw [evenExt_of_nonneg (le_of_lt hy)]

/-- **Odd reflection, initial trace** for data continuous and bounded on `[0,∞)`: the reflected
solution tends to `g(x₀)` at `(x₀, 0⁺)` for every `x₀ > 0` (no compatibility `g(0) = 0`). -/
theorem tendsto_heatConvolutionHK_oddExt_of_Ici (hα : 0 < α) (hg : ContinuousOn g (Ici 0))
    (hB : ∀ y, 0 ≤ y → |g y| ≤ B) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α (oddExt g) p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g x₀)) := by
  have h := tendsto_heatConvolutionHK_oddExt hα (continuous_evenExt hg).continuousOn
    (abs_evenExt_le_of_Ici hB) hx₀
  rwa [oddExt_evenExt, evenExt_of_nonneg hx₀.le] at h

/-- **Corner compatibility is sufficient**: with `g 0 = 0` the odd extension is continuous, and
the reflected solution tends to `g(x₀)` at `(x₀, 0⁺)` for every `x₀ ≥ 0`, including the corner
`x₀ = 0`. -/
theorem tendsto_heatConvolutionHK_oddExt_of_zero (hα : 0 < α) (hg : ContinuousOn g (Ici 0))
    (h0 : g 0 = 0) (hB : ∀ y, 0 ≤ y → |g y| ≤ B) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    Tendsto (fun p : ℝ × ℝ => heatConvolutionHK α (oddExt g) p.1 p.2) (𝓝[univ ×ˢ Ioi 0] (x₀, 0))
      (𝓝 (g x₀)) := by
  have h := tendsto_heatConvolutionHK_of_bounded_continuous hα (continuous_oddExt hg h0)
    (abs_oddExt_le_of_Ici hB) x₀
  rcases hx₀.lt_or_eq with hx | hx
  · rwa [oddExt_of_pos hx] at h
  · subst hx; rw [oddExt_zero] at h; rwa [h0]

/-! ### Corner compatibility is necessary -/

/-- The vertical path `t ↦ (x, t)`, `t ↓ 0`, enters `(x, 0)` through `s ×ˢ (0,∞)` when `x ∈ s`. -/
theorem tendsto_vertical_nhdsWithin (x : ℝ) {s : Set ℝ} (hx : x ∈ s) :
    Tendsto (fun t : ℝ => ((x, t) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[s ×ˢ Ioi 0] (x, 0)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨(tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun t ht => ⟨hx, ht⟩⟩

/-- **Corner compatibility is necessary.** If `u(0,t) = 0` for `t > 0`, `u(x,t) → g(x)` as
`t ↓ 0` for every `x > 0`, `g` is continuous from the right at `0`, and `u` has a joint limit
`L` at the corner `(0,0)` through `x ≥ 0`, `t > 0`, then `L = 0` and `g 0 = 0`. -/
theorem corner_compat_of_tendsto {u : ℝ → ℝ → ℝ} (hg : ContinuousWithinAt g (Ici 0) 0)
    (hbc : ∀ t, 0 < t → u 0 t = 0)
    (hinit : ∀ x, 0 < x → Tendsto (fun t => u x t) (𝓝[>] 0) (𝓝 (g x))) {L : ℝ}
    (hL : Tendsto (fun p : ℝ × ℝ => u p.1 p.2) (𝓝[Ici 0 ×ˢ Ioi 0] (0, 0)) (𝓝 L)) :
    L = 0 ∧ g 0 = 0 := by
  have h1 : Tendsto (fun t : ℝ => u 0 t) (𝓝[>] 0) (𝓝 L) :=
    hL.comp (tendsto_vertical_nhdsWithin 0 self_mem_Ici)
  have h2 : Tendsto (fun t : ℝ => u 0 t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hbc t ht).symm)
  have hL0 : L = 0 := tendsto_nhds_unique h1 h2
  subst hL0
  refine ⟨rfl, ?_⟩
  have key : ∀ ε, 0 < ε → |g 0| ≤ ε := by
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hL
    obtain ⟨δ, hδ, hδ'⟩ := hL ε hε
    have hgx : ∀ x, 0 < x → x < δ → |g x| ≤ ε := by
      intro x hx hxδ
      have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), |u x t| ≤ ε := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        have hmem : ((x, t) : ℝ × ℝ) ∈ Ici (0:ℝ) ×ˢ Ioi (0:ℝ) := ⟨hx.le, ht.1⟩
        have hdist : dist ((x, t) : ℝ × ℝ) (0, 0) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hx,
            abs_of_pos ht.1]
          exact max_lt hxδ ht.2
        have := hδ' hmem hdist
        simp only [Real.dist_eq, sub_zero] at this
        exact this.le
      exact le_of_tendsto (hinit x hx).abs hev
    have hgl : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hg.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), |g x| ≤ ε := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
      exact hgx x hx.1 hx.2
    exact le_of_tendsto hgl.abs hev
  by_contra h
  have hpos : 0 < |g 0| := abs_pos.mpr h
  have := key (|g 0| / 2) (by positivity)
  linarith

end Heat
