import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generator
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Multiplication semigroups on `L²`

Let `(α, μ)` be a measure space and `m : α → 𝕜` (`𝕜 = ℝ` or `ℂ`) an a.e.-strongly measurable
symbol with `re (m x) ≤ ω` for all `x`. Then

  `(T t f)(x) = e^{t m(x)} f(x)`

is a `C₀`-semigroup on `L²(μ; 𝕜)` with `‖T t‖ ≤ e^{ωt}`, whose generator is the maximal
multiplication operator `A f = m f` on `D(A) = {f ∈ L² : m f ∈ L²}`.

This is the model unbounded example: through the Fourier transform, the heat semigroup
(`m(ξ) = −|ξ|²`), the Schrödinger group (`m(ξ) = −i|ξ|²`) and general Fourier-multiplier
semigroups are instances (the Fourier conjugation is not built here).

## Main definitions and statements

* `C0Semigroup.mulL2`: multiplication by a bounded a.e.-strongly measurable function as a bounded
  operator on `L²`, with `‖mulL2 g‖ ≤ C` when `‖g‖ ≤ C` (`norm_mulL2_le`);
* `C0Semigroup.ofMultiplier m hm hω`: the multiplication semigroup;
* `C0Semigroup.ofMultiplier_apply_ae`: `T t f = e^{t m} f` a.e. for `t ≥ 0`;
* `C0Semigroup.ofMultiplier_isBound`: `‖T t‖ ≤ e^{ωt}`;
* `C0Semigroup.ofMultiplier_hasGenAt`, `ofMultiplier_mem_domain_iff`,
  `ofMultiplier_generator_ae`: `f ∈ D(A) ↔ m f ∈ L²`, and `A f = m f` a.e.

The exponential is Mathlib's `NormedSpace.exp` on `𝕜` (for `𝕜 = ℂ` it is `Complex.exp`, for
`𝕜 = ℝ` it is `Real.exp`); the identity `‖exp z‖ = e^{re z}` is `C0Semigroup.norm_exp_eq`.
-/

open Filter Topology Set MeasureTheory

open scoped ENNReal

noncomputable section

namespace C0Semigroup

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The scalar exponential in `𝕜` -/

section Scalar

/-- `‖exp z‖ = e^{re z}` in `𝕜 = ℝ` or `ℂ`. -/
theorem norm_exp_eq (z : 𝕜) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  have hstar : (starRingEnd 𝕜) (NormedSpace.exp z) = NormedSpace.exp ((starRingEnd 𝕜) z) :=
    NormedSpace.star_exp z
  have hreal : NormedSpace.exp (((2 * RCLike.re z : ℝ)) : 𝕜) =
      ((Real.exp (2 * RCLike.re z) : ℝ) : 𝕜) := by
    rw [Real.exp_eq_exp_ℝ, ← RCLike.algebraMap_eq_ofReal]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have key : ((‖NormedSpace.exp z‖ ^ 2 : ℝ) : 𝕜) = ((Real.exp (RCLike.re z) ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, hstar, ← NormedSpace.exp_add, RCLike.add_conj,
      show (2 : 𝕜) * (RCLike.re z : 𝕜) = ((2 * RCLike.re z : ℝ) : 𝕜) by push_cast; ring, hreal,
      sq, ← Real.exp_add, two_mul]
  have h2 := RCLike.ofReal_inj.1 key
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h2

/-- `d/du exp (u c) = exp (u c) c`. -/
private theorem hasDerivAt_exp_ofReal_mul (c : 𝕜) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : 𝕜) * c))
      (NormedSpace.exp ((t : 𝕜) * c) * c) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) c t
  simp only [RCLike.real_smul_eq_coe_mul] at h
  exact h

/-- The norm of `NormedSpace.exp ((u : 𝕜) * c)` equals the exponential of `u * RCLike.re c`. -/
private theorem norm_exp_ofReal_mul (u : ℝ) (c : 𝕜) :
    ‖NormedSpace.exp ((u : 𝕜) * c)‖ = Real.exp (u * RCLike.re c) := by
  rw [norm_exp_eq, RCLike.re_ofReal_mul]

/-- `‖exp (h c) − 1‖ ≤ ‖c‖ e^{h max(re c, 0)} h` for `h ≥ 0`. -/
private theorem norm_exp_sub_one_le (c : 𝕜) {h : ℝ} (hh : 0 ≤ h) :
    ‖NormedSpace.exp ((h : 𝕜) * c) - 1‖ ≤ ‖c‖ * Real.exp (h * max (RCLike.re c) 0) * h := by
  have hd : ∀ u ∈ Icc (0 : ℝ) h, HasDerivWithinAt (fun u : ℝ ↦ NormedSpace.exp ((u : 𝕜) * c))
      (NormedSpace.exp ((u : 𝕜) * c) * c) (Icc 0 h) u :=
    fun u _ ↦ (hasDerivAt_exp_ofReal_mul c u).hasDerivWithinAt
  have hb : ∀ u ∈ Ico (0 : ℝ) h, ‖NormedSpace.exp ((u : 𝕜) * c) * c‖ ≤
      ‖c‖ * Real.exp (h * max (RCLike.re c) 0) := fun u hu ↦ by
    rw [norm_mul, norm_exp_ofReal_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    calc u * RCLike.re c ≤ u * max (RCLike.re c) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hu.1
      _ ≤ h * max (RCLike.re c) 0 :=
          mul_le_mul_of_nonneg_right hu.2.le (le_max_right _ _)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb h ⟨hh, le_rfl⟩
  simpa using this

/-- `h⁻¹ (exp (h c) − 1) → c` as `h → 0⁺`. -/
private theorem tendsto_exp_slope (c : 𝕜) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (NormedSpace.exp ((h : 𝕜) * c) - 1)) (𝓝[>] 0) (𝓝 c) := by
  have h := (hasDerivAt_exp_ofReal_mul c 0).tendsto_slope_zero_right
  simpa using h

end Scalar

/-! ### Dominated convergence in `L²` -/

section Dominated

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Dominated convergence for the `L²` seminorm along a countably generated filter. -/
private theorem tendsto_eLpNorm_two_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → 𝕜} {G : α → 𝕜} {b : α → ℝ} (hb : MemLp b 2 μ)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ) (hG : AEStronglyMeasurable G μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ b x) (hGb : ∀ᵐ x ∂μ, ‖G x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (G x))) :
    Tendsto (fun i ↦ eLpNorm (F i - G) 2 μ) l (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have heq : (fun i ↦ eLpNorm (F i - G) 2 μ) =ᶠ[l]
      (fun i ↦ (∫⁻ x, ‖(F i - G) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)) :=
    hF.mono fun i hi ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2t (hi.sub hG)
  have hint : Tendsto (fun i ↦ ∫⁻ x, ‖(F i - G) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) l
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x ↦ (2 * ‖b x‖ₑ) ^ (2 : ℝ≥0∞).toReal) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with i hi
      exact ((hi.sub hG).enorm.pow_const _)
    · filter_upwards [hbound] with i hi
      filter_upwards [hi, hGb] with x hx hgx
      refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
      calc ‖(F i - G) x‖ₑ ≤ ‖F i x‖ₑ + ‖G x‖ₑ := by
            simpa only [Pi.sub_apply] using enorm_sub_le
        _ ≤ ‖b x‖ₑ + ‖b x‖ₑ := by
            gcongr
            · exact enorm_le_iff_norm_le.2 (hx.trans (le_abs_self _))
            · exact enorm_le_iff_norm_le.2 (hgx.trans (le_abs_self _))
        _ = 2 * ‖b x‖ₑ := (two_mul _).symm
    · have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h2 h2t hb.eLpNorm_lt_top
      have : ∀ x, (2 * ‖b x‖ₑ) ^ (2 : ℝ≥0∞).toReal =
          2 ^ (2 : ℝ≥0∞).toReal * ‖b x‖ₑ ^ (2 : ℝ≥0∞).toReal := fun x ↦
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg
      simp_rw [this]
      rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) hfin.ne
    · filter_upwards [hlim] with x hx
      have h0 : Tendsto (fun i ↦ ‖(F i - G) x‖ₑ) l (𝓝 0) := by
        have := (hx.sub_const (G x)).enorm
        simpa using this
      have hc := (ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos (by simp)] at hc
      exact hc.comp h0
  rw [lintegral_zero] at hint
  have hc := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by simp)] at hc
  exact (hc.comp hint).congr' heq.symm

end Dominated

/-! ### Multiplication operators on `L²` -/

section MulL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `g` is almost everywhere strongly measurable with respect to `μ` and `∀ x, ‖g x‖ ≤ C`, then
the map `fun x ↦ g x * f x` belongs to $L^2$ with respect to `μ`. -/
private theorem memLp_mul_of_bound (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) (C : ℝ)
    (hC : ∀ x, ‖g x‖ ≤ C) (f : Lp 𝕜 2 μ) : MemLp (fun x ↦ g x * f x) 2 μ :=
  (memLp_top_of_bound hg C (ae_of_all _ hC)).fun_mul (Lp.memLp f)

/-- Multiplication by a bounded a.e.-strongly measurable function `g`, as a bounded operator on
`L²(μ; 𝕜)`. -/
def mulL2 (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_bound g hg C hC f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_bound g hg C hC (f₁ + f₂)).coeFn_toLp,
          (memLp_mul_of_bound g hg C hC f₁).coeFn_toLp,
          (memLp_mul_of_bound g hg C hC f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_mul_of_bound g hg C hC f₁).toLp _)
            ((memLp_mul_of_bound g hg C hC f₂).toLp _)] with x h h₁ h₂ ha hb
        rw [h, hb, Pi.add_apply, h₁, h₂, ha, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_bound g hg C hC (c • f)).coeFn_toLp,
          (memLp_mul_of_bound g hg C hC f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_of_bound g hg C hC f).toLp _)] with x h h₁ hs hs'
        rw [h, RingHom.id_apply, hs', Pi.smul_apply, h₁, hs, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    C fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul_of_bound g hg C hC f).coeFn_toLp] with x hx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- If `g` is almost everywhere strongly measurable with respect to `μ` and `∀ x, ‖g x‖ ≤ C`, then
`(mulL2 g hg C hC f : α → 𝕜)` agrees with the map `fun x ↦ g x * f x` almost everywhere with
respect to `μ`. -/
theorem coeFn_mulL2 (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C)
    (f : Lp 𝕜 2 μ) : (mulL2 g hg C hC f : α → 𝕜) =ᵐ[μ] fun x ↦ g x * f x :=
  (memLp_mul_of_bound g hg C hC f).coeFn_toLp

/-- Assume `g` is almost everywhere strongly measurable with respect to `μ`, `∀ x, ‖g x‖ ≤ C`, and
`0 ≤ C`. Then the norm of `mulL2 g hg C hC` is bounded above by `C`. -/
theorem norm_mulL2_le (g : α → 𝕜) (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) (hC0 : 0 ≤ C) : ‖mulL2 g hg C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

end MulL2

/-! ### The multiplication semigroup -/

section Semigroup

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (m : α → 𝕜)

/-- The symbol `x ↦ exp (t⁺ m x)` of `T t`. -/
private def expSym (t : ℝ) (x : α) : 𝕜 := NormedSpace.exp (((max t 0 : ℝ) : 𝕜) * m x)

omit [MeasurableSpace α] in
/-- If `0 ≤ t`, then `expSym m t x` equals `NormedSpace.exp ((t : 𝕜) * m x)`. -/
private theorem expSym_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : α) :
    expSym m t x = NormedSpace.exp ((t : 𝕜) * m x) := by
  rw [expSym, max_eq_left ht]

omit [MeasurableSpace α] in
/-- The norm of `expSym m t x` equals the exponential of `max t 0 * RCLike.re (m x)`. -/
private theorem norm_expSym (t : ℝ) (x : α) :
    ‖expSym m t x‖ = Real.exp (max t 0 * RCLike.re (m x)) :=
  norm_exp_ofReal_mul _ _

omit [MeasurableSpace α] in
/-- If `∀ x, RCLike.re (m x) ≤ ω`, then the norm of `expSym m t x` is bounded above by the
exponential of `max t 0 * ω`. -/
private theorem norm_expSym_le {ω : ℝ} (hω : ∀ x, RCLike.re (m x) ≤ ω) (t : ℝ) (x : α) :
    ‖expSym m t x‖ ≤ Real.exp (max t 0 * ω) := by
  rw [norm_expSym]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hω x) (le_max_right _ _))

/-- If `m` is almost everywhere strongly measurable with respect to `μ`, then `expSym m t` is
almost everywhere strongly measurable with respect to `μ`. -/
private theorem aestronglyMeasurable_expSym (hm : AEStronglyMeasurable m μ) (t : ℝ) :
    AEStronglyMeasurable (expSym m t) μ :=
  NormedSpace.exp_continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hm)

omit [MeasurableSpace α] in
/-- The map `fun t ↦ expSym m t x` is continuous. -/
private theorem continuous_expSym (x : α) : Continuous fun t ↦ expSym m t x :=
  NormedSpace.exp_continuous.comp
    ((RCLike.continuous_ofReal.comp (continuous_id.max continuous_const)).mul continuous_const)

omit [MeasurableSpace α] in
/-- `expSym m 0 x` equals one. -/
private theorem expSym_zero (x : α) : expSym m 0 x = 1 := by
  simp [expSym]

omit [MeasurableSpace α] in
/-- If `0 ≤ s` and `0 ≤ t`, then `expSym m (s + t) x` equals `expSym m s x * expSym m t x`. -/
private theorem expSym_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : α) :
    expSym m (s + t) x = expSym m s x * expSym m t x := by
  rw [expSym_of_nonneg m (add_nonneg hs ht), expSym_of_nonneg m hs, expSym_of_nonneg m ht,
    RCLike.ofReal_add, add_mul, NormedSpace.exp_add]

variable (hm : AEStronglyMeasurable m μ) {ω : ℝ} (hω : ∀ x, RCLike.re (m x) ≤ ω)

/-- `T t = M_{exp (t⁺ m)}`. -/
private def multOp (t : ℝ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  mulL2 (expSym m t) (aestronglyMeasurable_expSym m hm t) _ (norm_expSym_le m hω t)

/-- `(multOp m hm hω t f : α → 𝕜)` agrees with the map `fun x ↦ expSym m t x * f x` almost
everywhere with respect to `μ`. -/
private theorem coeFn_multOp (t : ℝ) (f : Lp 𝕜 2 μ) :
    (multOp m hm hω t f : α → 𝕜) =ᵐ[μ] fun x ↦ expSym m t x * f x :=
  coeFn_mulL2 _ _ _ _ f

/-- The map `fun t ↦ multOp m hm hω t f` is continuous. -/
private theorem continuous_multOp_apply (f : Lp 𝕜 2 μ) :
    Continuous fun t ↦ multOp m hm hω t f := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hb : MemLp (fun x ↦ Real.exp ((|t₀| + 1) * max ω 0) * ‖f x‖) 2 μ :=
    (Lp.memLp f).norm.const_mul _
  have hbd : ∀ t, |t - t₀| < 1 → ∀ x, ‖expSym m t x * f x‖ ≤
      Real.exp ((|t₀| + 1) * max ω 0) * ‖f x‖ := fun t ht x ↦ by
    rw [norm_mul, norm_expSym]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : max t 0 ≤ |t₀| + 1 := max_le (by
      have := abs_sub_lt_iff.1 ht; have := le_abs_self t₀; linarith) (by positivity)
    calc max t 0 * RCLike.re (m x) ≤ max t 0 * max ω 0 :=
          mul_le_mul_of_nonneg_left ((hω x).trans (le_max_left _ _)) (le_max_right _ _)
      _ ≤ (|t₀| + 1) * max ω 0 := mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
  have hev : ∀ᶠ t in 𝓝 t₀, |t - t₀| < 1 := by
    filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  have h := tendsto_eLpNorm_two_of_dominated (l := 𝓝 t₀) (μ := μ)
    (F := fun t x ↦ expSym m t x * f x) (G := fun x ↦ expSym m t₀ x * f x) hb
    (Eventually.of_forall fun t ↦
      (aestronglyMeasurable_expSym m hm t).mul (Lp.aestronglyMeasurable f))
    ((aestronglyMeasurable_expSym m hm t₀).mul (Lp.aestronglyMeasurable f))
    (hev.mono fun t ht ↦ ae_of_all _ (hbd t ht)) (ae_of_all _ (hbd t₀ (by simp)))
    (ae_of_all _ fun x ↦ ((continuous_expSym m x).tendsto t₀).mul_const _)
  refine h.congr' (Eventually.of_forall fun t ↦ ?_)
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_multOp m hm hω t f, coeFn_multOp m hm hω t₀ f] with x h1 h2
  simp [h1, h2]

/-- The **multiplication semigroup** `T t f = e^{t m} f` on `L²(μ; 𝕜)`, for an a.e.-strongly
measurable symbol `m` with `re m ≤ ω` (for `t < 0` it is extended by `T t = 1`). -/
def ofMultiplier : C0Semigroup 𝕜 (Lp 𝕜 2 μ) where
  toFun := multOp m hm hω
  map_zero' := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_multOp m hm hω 0 f] with x hx
    rw [hx, expSym_zero, one_mul]
    rfl
  map_add' s t hs ht := by
    ext1 f
    refine Lp.ext ?_
    show _ =ᵐ[μ] ⇑(multOp m hm hω s (multOp m hm hω t f))
    filter_upwards [coeFn_multOp m hm hω (s + t) f, coeFn_multOp m hm hω s (multOp m hm hω t f),
      coeFn_multOp m hm hω t f] with x h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, expSym_add m hs ht]
  continuousOn_apply' f := (continuous_multOp_apply m hm hω f).continuousOn

/-- `T t f = e^{t m} f` a.e., for `t ≥ 0`. -/
theorem ofMultiplier_apply_ae {t : ℝ} (ht : 0 ≤ t) (f : Lp 𝕜 2 μ) :
    (ofMultiplier m hm hω t f : α → 𝕜) =ᵐ[μ] fun x ↦ NormedSpace.exp ((t : 𝕜) * m x) * f x := by
  filter_upwards [coeFn_multOp m hm hω t f] with x hx
  rw [← expSym_of_nonneg m ht]
  exact hx

/-- `‖T t‖ ≤ e^{ωt}`. -/
theorem ofMultiplier_isBound : (ofMultiplier m hm hω).IsBound 1 ω := fun t ht ↦ by
  rw [one_mul]
  calc ‖multOp m hm hω t‖ ≤ Real.exp (max t 0 * ω) :=
        norm_mulL2_le (expSym m t) (aestronglyMeasurable_expSym m hm t) (norm_expSym_le m hω t)
          (Real.exp_pos _).le
    _ = Real.exp (ω * t) := by rw [max_eq_left ht, mul_comm]

/-! ### The generator -/

/-- The difference quotient `h⁻¹ (T h f − f)`, a.e. -/
private theorem coeFn_diffQuot (h : ℝ) (f : Lp 𝕜 2 μ) :
    (⇑(h⁻¹ • (ofMultiplier m hm hω h f - f)) : α → 𝕜) =ᵐ[μ]
      fun x ↦ h⁻¹ • (expSym m h x * f x - f x) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (ofMultiplier m hm hω h f - f),
    Lp.coeFn_sub (ofMultiplier m hm hω h f) f, coeFn_multOp m hm hω h f] with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply]
  exact congrArg (fun y ↦ h⁻¹ • (y - f x)) h3

omit [MeasurableSpace α] in
/-- `(fun h : ℝ ↦ h⁻¹ • (expSym m h x * f x - f x))` converges to `m x * f x` along `𝓝[>] 0`. -/
private theorem tendsto_diffQuot_apply (f : α → 𝕜) (x : α) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • (expSym m h x * f x - f x)) (𝓝[>] 0) (𝓝 (m x * f x)) := by
  refine ((tendsto_exp_slope (m x)).mul_const (f x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [expSym_of_nonneg m (le_of_lt hh), smul_mul_assoc, sub_mul, one_mul]

omit [MeasurableSpace α] in
/-- Assume `∀ x, RCLike.re (m x) ≤ ω'`, `0 < h`, and `h ≤ 1`. Then the norm of `h⁻¹ • (expSym m h
x * f x - f x)` is bounded above by `Real.exp (max ω' 0) * ‖m x * f x‖`. -/
private theorem norm_diffQuot_le {ω' : ℝ} (hω' : ∀ x, RCLike.re (m x) ≤ ω') {h : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (f : α → 𝕜) (x : α) :
    ‖h⁻¹ • (expSym m h x * f x - f x)‖ ≤ Real.exp (max ω' 0) * ‖m x * f x‖ := by
  rw [expSym_of_nonneg m hh.le, show NormedSpace.exp ((h : 𝕜) * m x) * f x - f x =
      (NormedSpace.exp ((h : 𝕜) * m x) - 1) * f x by ring, norm_smul, norm_mul, norm_mul,
    Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  have hE := norm_exp_sub_one_le (m x) hh.le
  have hexp : Real.exp (h * max (RCLike.re (m x)) 0) ≤ Real.exp (max ω' 0) := by
    refine Real.exp_le_exp.2 ?_
    calc h * max (RCLike.re (m x)) 0 ≤ 1 * max ω' 0 :=
          mul_le_mul hh1 (max_le_max (hω' x) le_rfl) (le_max_right _ _) zero_le_one
      _ = max ω' 0 := one_mul _
  have hf := norm_nonneg (f x)
  have hm0 := norm_nonneg (m x)
  calc h⁻¹ * (‖NormedSpace.exp ((h : 𝕜) * m x) - 1‖ * ‖f x‖)
      ≤ h⁻¹ * (‖m x‖ * Real.exp (h * max (RCLike.re (m x)) 0) * h * ‖f x‖) := by gcongr
    _ = ‖m x‖ * Real.exp (h * max (RCLike.re (m x)) 0) * ‖f x‖ := by field_simp
    _ ≤ Real.exp (max ω' 0) * (‖m x‖ * ‖f x‖) := by
        have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hm0 hf)
        linarith

/-- If `m f ∈ L²`, then `h⁻¹ (T h f − f) → m f` in `L²`: `f ∈ D(A)` and `A f = m f`. -/
theorem ofMultiplier_hasGenAt (f : Lp 𝕜 2 μ) (hmf : MemLp (fun x ↦ m x * f x) 2 μ) :
    (ofMultiplier m hm hω).HasGenAt f (hmf.toLp _) := by
  unfold HasGenAt
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  have hb : MemLp (fun x ↦ Real.exp (max ω 0) * ‖m x * f x‖) 2 μ := hmf.norm.const_mul _
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hd := tendsto_eLpNorm_two_of_dominated (l := 𝓝[>] (0 : ℝ)) (μ := μ)
    (F := fun h x ↦ h⁻¹ • (expSym m h x * f x - f x)) (G := fun x ↦ m x * f x) hb
    (Eventually.of_forall fun h ↦ (((aestronglyMeasurable_expSym m hm h).mul
      (Lp.aestronglyMeasurable f)).sub (Lp.aestronglyMeasurable f)).const_smul _)
    hmf.aestronglyMeasurable
    (hev.mono fun h hh ↦ ae_of_all _ fun x ↦ norm_diffQuot_le m hω hh.1 hh.2 f x)
    (ae_of_all _ fun x ↦
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (le_max_right _ _)))
    (ae_of_all _ fun x ↦ tendsto_diffQuot_apply m f x)
  refine hd.congr' (Eventually.of_forall fun h ↦ eLpNorm_congr_ae ?_)
  filter_upwards [coeFn_diffQuot m hm hω h f] with x hx
  simp [hx]

/-- If `h⁻¹ (T h f − f) → g` in `L²`, then `g = m f` a.e. (via an a.e.-convergent
subsequence). -/
private theorem ae_eq_of_hasGenAt {f g : Lp 𝕜 2 μ} (hfg : (ofMultiplier m hm hω).HasGenAt f g) :
    (g : α → 𝕜) =ᵐ[μ] fun x ↦ m x * f x := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae'
  have hall : ∀ᵐ x ∂μ, ∀ i, (⇑((ns i)⁻¹ • (ofMultiplier m hm hω (ns i) f - f)) : α → 𝕜) x =
      (ns i)⁻¹ • (expSym m (ns i) x * f x - f x) :=
    ae_all_iff.2 fun i ↦ coeFn_diffQuot m hm hω (ns i) f
  filter_upwards [hae, hall] with x hx hx'
  exact tendsto_nhds_unique hx
    (((tendsto_diffQuot_apply m f x).comp hns).congr fun i ↦ (hx' i).symm)

/-- **The generator of the multiplication semigroup**: `D(A) = {f ∈ L² : m f ∈ L²}`. -/
theorem ofMultiplier_mem_domain_iff (f : Lp 𝕜 2 μ) :
    f ∈ (ofMultiplier m hm hω).generator.domain ↔ MemLp (fun x ↦ m x * f x) 2 μ := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := ((ofMultiplier m hm hω).mem_domain_iff).1 hf
    exact MemLp.ae_eq (ae_eq_of_hasGenAt m hm hω hg) (Lp.memLp g)
  · intro hmf
    exact (ofMultiplier m hm hω).mem_domain_of_hasGenAt (ofMultiplier_hasGenAt m hm hω f hmf)

/-- `A f = m f` a.e. on `D(A)`. -/
theorem ofMultiplier_generator_ae (f : (ofMultiplier m hm hω).generator.domain) :
    ((ofMultiplier m hm hω).generator f : α → 𝕜) =ᵐ[μ] fun x ↦ m x * (f : Lp 𝕜 2 μ) x :=
  ae_eq_of_hasGenAt m hm hω ((ofMultiplier m hm hω).hasGenAt_generator f)

/-- `A f = m f` as elements of `L²`. -/
theorem ofMultiplier_generator_eq (f : Lp 𝕜 2 μ) (hmf : MemLp (fun x ↦ m x * f x) 2 μ) :
    (ofMultiplier m hm hω).generator ⟨f, (ofMultiplier_mem_domain_iff m hm hω f).2 hmf⟩ =
      hmf.toLp _ :=
  (ofMultiplier m hm hω).generator_eq_of_hasGenAt _ (ofMultiplier_hasGenAt m hm hω f hmf)

end Semigroup

end C0Semigroup
