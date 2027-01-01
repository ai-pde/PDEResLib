import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal

/-!
# Density of test functions in weighted Sobolev spaces on `E`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `1 ≤ p < ∞` and `w` a continuous weight on `E` (`ContinuousWeight ⊤`). Then test
functions are dense in `W^{k,p}(E, w; F)` for every `k`
(`MemWeightedWkp.exists_testFunction_tendsto`): the weighted Sobolev space is the completion of
the test functions in the weighted Sobolev norm. No condition on `w` beyond continuity and
positivity is needed. The bundled forms (dense range, extension by continuity) are in
`Sobolev/Weighted/TestFunction.lean`.

Global bounds for mollifiers in `Lᵖ(w μ)` do need a condition on `w`: **uniform local
comparability**, `w (x + y) ≤ C w x` for `‖y‖ ≤ 1`, a hypothesis `hw` of the theorems that use it
(not a structure on weights). It holds for `w = 1`, for the weights `⟨x⟩^η`, `η ∈ ℝ`, and for every
differentiable weight with `‖D w‖ ≤ C w` (in particular for smooth weights with
`‖Dʲ w‖ ≤ Cⱼ w`).

## Main definitions

* `PDEResLib.ContinuousWeight.bracketRpow E η`: the weight `⟨x⟩^η = (1 + ‖x‖²)^{η/2}` on `E`.

## Main results

* Comparable weights: `ContinuousWeight.one_add_le` (`w = 1`),
  `ContinuousWeight.bracketRpow_add_le` (`⟨x + y⟩^η ≤ 3^{|η|/2} ⟨x⟩^η` for `‖y‖ ≤ 1`),
  `PDEResLib.le_exp_mul_norm_mul_of_norm_fderiv_le` (`w (x + y) ≤ exp (C ‖y‖) w x` if
  `‖D w‖ ≤ C w`), `ContinuousWeight.add_le_exp_mul_of_norm_fderiv_le` and
  `ContinuousWeight.add_le_exp_mul_of_norm_iteratedFDeriv_one_le` (`w (x + y) ≤ exp C · w x`).
* `ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub_of_isCompact`: for every continuous
  weight, `ρ_ε ⋆ f → f` in `Lᵖ(w μ)` if `f` vanishes outside a compact set.
* For comparable weights: `ContinuousWeight.eLpNorm_normed_convolution_le`, **Young's inequality
  in `Lᵖ(w μ)`**, `‖ρ ⋆ f‖_{Lᵖ(w μ)} ≤ C^{1/p} ‖f‖_{Lᵖ(w μ)}` for mollifiers `ρ` of radius at most
  `1`, and `ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub`: `ρ_ε ⋆ f → f` in `Lᵖ(w μ)`.
* Mollification of weighted Sobolev functions: `MemWeightedWkp.contDiff_normed_convolution`,
  `MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact` (compact
  support, every continuous weight), and for comparable weights
  `MemWeightedWkp.memLp_iteratedFDeriv_normed_convolution` and
  `MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub`
  (`ρ_ε ⋆ f → f` in `W^{k,p}(E, w)`).
* `MemWeightedWkp.exists_testFunction_eLpNorm_sub_le`, `MemWeightedWkp.exists_testFunction_tendsto`:
  **density of test functions in `W^{k,p}(E, w; F)`** for every continuous weight.

## Implementation notes

* Density: cut off first, then mollify. Cutting off (`D^j (χ(·/R) f) → D^j f`,
  `MemWeightedWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub` in
  `Sobolev/Weighted/Multiplier.lean`) uses the Leibniz rule for weak derivatives and works
  for any measure. The cut-off function vanishes outside a compact set `K`; on the compact set
  `cthickening 1 K` the continuous positive weight is bounded above and below, so `w μ` and `μ`
  are comparable there and the unweighted mollifier convergence
  (`PDEResLib.tendsto_eLpNorm_normed_convolution_sub`) applies to `D^j (ρ_ε ⋆ f) = ρ_ε ⋆ D^j f`.
* Mollifying first would need `‖ρ_ε ⋆ f‖_{Lᵖ(w μ)} ≲ ‖f‖_{Lᵖ(w μ)}` for `f` without compact
  support, which is where comparability enters.
* Young's inequality: `w^{1/p} (ρ ⋆ f)` is bounded pointwise by `C^{1/p} ρ ⋆ (w^{1/p} |f|)`, since
  `w(x) ≤ C w(y)` for `‖x - y‖ ≤ 1`, and Young's inequality without weight applies
  (`eLpNorm_le_lintegral_mul_of_enorm_le`). Only this direction of the comparability is used.
* Convergence in `Lᵖ(w μ)` for comparable weights: split `f = 1_{B_R} f + 1_{B_Rᶜ} f`. The tail
  is small in `Lᵖ(w μ)` and mollification is uniformly bounded there by Young's inequality; the
  truncation has compact support.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

namespace ContinuousWeight

/-! ### Weights on the whole space -/

section Top

variable {E : Type*} [NormedAddCommGroup E] (w : ContinuousWeight (⊤ : Opens E))

/-- A continuous weight on the whole space is continuous. -/
theorem continuous_of_top : Continuous w :=
  continuousOn_univ.1 (by simpa using w.continuousOn)

/-- A continuous weight on the whole space is positive. -/
theorem pos_of_top (x : E) : 0 < w x :=
  w.pos x (by simp)

/-- A uniformly locally comparable weight, `w (x + y) ≤ C w x` for `‖y‖ ≤ 1`, has `1 ≤ C`. -/
theorem one_le_of_comparable {C : ℝ} (hw : ∀ x y : E, ‖y‖ ≤ 1 → w (x + y) ≤ C * w x) : 1 ≤ C := by
  have h := hw 0 0 (by simp)
  rw [add_zero] at h
  exact (le_mul_iff_one_le_left (w.pos_of_top 0)).1 h

variable [MeasurableSpace E]

/-- The weighted measure of a weight on the whole space: `w μ = μ.withDensity (ofReal ∘ w)`. -/
theorem measure_of_top (μ : Measure E) :
    w.measure μ = μ.withDensity fun x ↦ ENNReal.ofReal (w x) := by
  simp [measure]

/-- `w μ ≪ μ` for a weight on the whole space. -/
theorem measure_absolutelyContinuous_of_top (μ : Measure E) : w.measure μ ≪ μ := by
  simpa using w.measure_absolutelyContinuous μ

variable [OpensMeasurableSpace E] (μ : Measure E)

/-- `μ ≪ w μ` for a weight on the whole space. -/
theorem absolutelyContinuous_measure_of_top : μ ≪ w.measure μ := by
  simpa using w.absolutelyContinuous_measure μ

end Top

/-! ### Uniformly locally comparable weights -/

section Comparable

variable {E : Type*} [NormedAddCommGroup E]

/-- The trivial weight is uniformly locally comparable. -/
theorem one_add_le (x y : E) : one (⊤ : Opens E) (x + y) ≤ 1 * one (⊤ : Opens E) x := by
  simp

variable (E) in
/-- The weight `⟨x⟩^η = (1 + ‖x‖²)^{η/2}` on `E` (Japanese bracket `PDEResLib.bracket`,
`Sobolev/Bessel/Bracket.lean`), for any real `η`. -/
def bracketRpow (η : ℝ) : ContinuousWeight (⊤ : Opens E) where
  toFun x := bracket x ^ η
  continuousOn := (continuous_bracket_rpow η).continuousOn
  pos x _ := Real.rpow_pos_of_pos (bracket_pos x) _

/-- The bundled weight `bracketRpow E η` is the power `⟨x⟩^η` of the bracket. -/
theorem bracketRpow_apply_eq_bracket (η : ℝ) (x : E) : bracketRpow E η x = bracket x ^ η := rfl

/-- `bracketRpow E η x` equals `(1 + ‖x‖ ^ 2) ^ (η / 2)`. -/
@[simp]
theorem bracketRpow_apply (η : ℝ) (x : E) : bracketRpow E η x = (1 + ‖x‖ ^ 2) ^ (η / 2) :=
  bracket_rpow_eq x η

/-- `1 + ‖x + y‖² ≤ 3 (1 + ‖x‖²)` for `‖y‖ ≤ 1`. -/
private theorem one_add_norm_add_sq_le (x y : E) (hy : ‖y‖ ≤ 1) :
    1 + ‖x + y‖ ^ 2 ≤ 3 * (1 + ‖x‖ ^ 2) := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + 1 := (norm_add_le x y).trans (by linarith)
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- **The weights `⟨x⟩^η` are uniformly locally comparable**:
`⟨x + y⟩^η ≤ 3^{|η|/2} ⟨x⟩^η` for `‖y‖ ≤ 1`. -/
theorem bracketRpow_add_le (η : ℝ) (x y : E) (hy : ‖y‖ ≤ 1) :
    bracketRpow E η (x + y) ≤ 3 ^ (|η| / 2) * bracketRpow E η x := by
  simp only [bracketRpow_apply]
  set a := 1 + ‖x + y‖ ^ 2
  set b := 1 + ‖x‖ ^ 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a ≤ 3 * b := one_add_norm_add_sq_le x y hy
  have hba : b ≤ 3 * a := by
    have := one_add_norm_add_sq_le (x + y) (-y) (by rwa [norm_neg])
    rwa [add_neg_cancel_right] at this
  rcases le_or_gt 0 η with hη | hη
  · rw [abs_of_nonneg hη, ← Real.mul_rpow (by norm_num) hb.le]
    exact Real.rpow_le_rpow ha.le hab (by positivity)
  · rw [abs_of_neg hη]
    calc a ^ (η / 2) ≤ (b / 3) ^ (η / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 3 ^ (-η / 2) * b ^ (η / 2) := by
          rw [Real.div_rpow hb.le (by norm_num), div_eq_mul_inv, mul_comm, neg_div,
            Real.rpow_neg (by norm_num)]

variable [NormedSpace ℝ E]

/-- **A logarithmic gradient bound gives local comparability**: if `w > 0` is differentiable with
`‖D w‖ ≤ C w`, then `w (x + y) ≤ exp (C ‖y‖) w x` (`log w` is `C`-Lipschitz). -/
theorem _root_.PDEResLib.le_exp_mul_norm_mul_of_norm_fderiv_le {w : E → ℝ}
    (hw : Differentiable ℝ w) (hpos : ∀ x, 0 < w x) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ w x‖ ≤ C * w x) (x y : E) :
    w (x + y) ≤ Real.exp (C * ‖y‖) * w x := by
  have hd : ∀ z, HasFDerivAt (fun z ↦ Real.log (w z)) ((w z)⁻¹ • fderiv ℝ w z) z :=
    fun z ↦ (hw z).hasFDerivAt.log (hpos z).ne'
  have hlog : ‖Real.log (w (x + y)) - Real.log (w x)‖ ≤ C * ‖x + y - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ (hd z).differentiableAt)
      (fun z _ ↦ by
        rw [(hd z).fderiv, norm_smul, norm_inv, Real.norm_of_nonneg (hpos z).le]
        exact (inv_mul_le_iff₀ (hpos z)).2 ((hC z).trans_eq (mul_comm _ _)))
      (mem_univ _) (mem_univ _)
  rw [add_sub_cancel_left] at hlog
  have h := (abs_le.1 (Real.norm_eq_abs _ ▸ hlog)).2
  calc w (x + y) = Real.exp (Real.log (w (x + y))) := (Real.exp_log (hpos _)).symm
    _ ≤ Real.exp (C * ‖y‖ + Real.log (w x)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (C * ‖y‖) * w x := by rw [Real.exp_add, Real.exp_log (hpos x)]

/-- **Weights with a logarithmic gradient bound are uniformly locally comparable**: a
differentiable weight with `‖D w‖ ≤ C w` satisfies `w (x + y) ≤ exp C · w x` for `‖y‖ ≤ 1`. -/
theorem add_le_exp_mul_of_norm_fderiv_le (w : ContinuousWeight (⊤ : Opens E))
    (hw : Differentiable ℝ w) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ w x‖ ≤ C * w x) (x y : E)
    (hy : ‖y‖ ≤ 1) : w (x + y) ≤ Real.exp C * w x := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0)) (w.pos_of_top 0)
  refine (le_exp_mul_norm_mul_of_norm_fderiv_le hw w.pos_of_top hC x y).trans ?_
  gcongr
  · exact (w.pos_of_top x).le
  · exact mul_le_of_le_one_right hC0 hy

/-- **Smooth weights with `‖D w‖ ≤ C w` are uniformly locally comparable** (the first-order
bound of the weights `‖Dʲ w‖ ≤ Cⱼ w` used for weighted energy estimates): a differentiable weight
with `‖D¹ w‖ ≤ C w` satisfies `w (x + y) ≤ exp C · w x` for `‖y‖ ≤ 1`. -/
theorem add_le_exp_mul_of_norm_iteratedFDeriv_one_le (w : ContinuousWeight (⊤ : Opens E))
    (hw : Differentiable ℝ w) {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 1 w x‖ ≤ C * w x) (x y : E)
    (hy : ‖y‖ ≤ 1) : w (x + y) ≤ Real.exp C * w x :=
  w.add_le_exp_mul_of_norm_fderiv_le hw
    (fun z ↦ (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := z) w).symm.trans_le (hC z)) x y hy

end Comparable

/-! ### Mollification in weighted `Lᵖ` -/

section Mollification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞}
  {w : ContinuousWeight (⊤ : Opens E)} {C : ℝ}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- **Approximation by convergent families**: if `a i ≤ b m + c m i` for every `m` and eventually
all `i`, where `b m → 0` and `c m i → 0` in `i` for every `m`, then `a i → 0`. -/
theorem _root_.PDEResLib.tendsto_zero_of_forall_eventually_le_add {ι κ : Type*} {l : Filter ι}
    {l' : Filter κ} [l'.NeBot] {a : ι → ℝ≥0∞} {b : κ → ℝ≥0∞} {c : κ → ι → ℝ≥0∞}
    (hb : Tendsto b l' (𝓝 0)) (hc : ∀ m, Tendsto (c m) l (𝓝 0))
    (h : ∀ m, ∀ᶠ i in l, a i ≤ b m + c m i) : Tendsto a l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 hb _ hε2).exists
  filter_upwards [h m, ENNReal.tendsto_nhds_zero.1 (hc m) _ hε2] with i h1 h2
  exact h1.trans ((add_le_add hm h2).trans_eq (ENNReal.add_halves ε))

/-- **Young's inequality for mollifiers in weighted `Lᵖ`**: for a weight with
`w (x + y) ≤ C w x` (`‖y‖ ≤ 1`) and a mollifier of radius at most `1`,
`‖φ.normed μ ⋆ f‖_{Lᵖ(w μ)} ≤ C^{1/p} ‖f‖_{Lᵖ(w μ)}`, `1 ≤ p < ∞`. -/
theorem eLpNorm_normed_convolution_le (hw : ∀ x y : E, ‖y‖ ≤ 1 → w (x + y) ≤ C * w x)
    (φ : ContDiffBump (0 : E)) (hφ : φ.rOut ≤ 1) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p (w.measure μ) ≤
      ENNReal.ofReal C ^ (1 / p.toReal) * eLpNorm f p (w.measure μ) := by
  have hC : 0 ≤ C := zero_le_one.trans (w.one_le_of_comparable hw)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hwm : Measurable fun x ↦ w x ^ (1 / p.toReal) := w.continuous_of_top.measurable.pow_const _
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ (w.pos_of_top x).le
  have hρ1 : ∫⁻ t, ‖φ.normed μ t‖ₑ ∂μ = 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm φ.integrable_normed]
    simp only [Real.norm_of_nonneg (φ.nonneg_normed _), φ.integral_normed, ENNReal.ofReal_one]
  have hcm : AEStronglyMeasurable (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) μ :=
    φ.continuous_normed.aestronglyMeasurable.convolution _ hf
  rw [w.measure_of_top, ← eLpNorm_rpow_smul w.continuous_of_top.aemeasurable (ae_of_all _ hw0) hp0
    hp' hcm, ← eLpNorm_rpow_smul w.continuous_of_top.aemeasurable (ae_of_all _ hw0) hp0 hp' hf]
  refine (eLpNorm_le_lintegral_mul_of_enorm_le hp (hwm.aestronglyMeasurable.smul hcm)
    (K := fun t ↦ ENNReal.ofReal C ^ (1 / p.toReal) * ‖φ.normed μ t‖ₑ)
    (φ.continuous_normed.measurable.eNorm.const_mul _).aemeasurable
    (hwm.aestronglyMeasurable.smul hf) (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
  · rw [Pi.smul_apply', convolution_lsmul_swap, eNorm_smul]
    refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : φ.normed μ (x - y) = 0
    · simp [hy]
    have hxy : ‖x - y‖ ≤ 1 := by
      have : x - y ∈ support (φ.normed μ) := hy
      rw [φ.support_normed_eq, mem_ball_zero_iff] at this
      exact this.le.trans hφ
    have h1 : ‖w x ^ (1 / p.toReal)‖ₑ ≤
        ENNReal.ofReal C ^ (1 / p.toReal) * ‖w y ^ (1 / p.toReal)‖ₑ := by
      rw [Real.eNorm_of_nonneg (by have := hw0 x; positivity),
        Real.eNorm_of_nonneg (by have := hw0 y; positivity),
        ENNReal.ofReal_rpow_of_nonneg hC (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow hC (hw0 y)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hw0 x) ?_ (by positivity))
      simpa using hw y (x - y) hxy
    simp only [Pi.smul_apply', eNorm_smul]
    calc _ ≤ ENNReal.ofReal C ^ (1 / p.toReal) * ‖w y ^ (1 / p.toReal)‖ₑ *
          (‖φ.normed μ (x - y)‖ₑ * ‖f y‖ₑ) := by gcongr
      _ = _ := by ring
  · rw [lintegral_const_mul _ φ.continuous_normed.measurable.eNorm, hρ1, mul_one]
    rfl

variable [CompleteSpace G]

/-- **Mollifiers converge in weighted `Lᵖ` for compactly supported functions**, for every
continuous weight: if `f ∈ Lᵖ(w μ)` vanishes a.e. outside a compact set `K` and `1 ≤ p < ∞`, then
`φ i.normed μ ⋆ f → f` in `Lᵖ(w μ)` as the radii `(φ i).rOut` tend to `0`. On the compact set
`cthickening 1 K`, which contains the supports, `w μ` and `μ` are comparable. -/
theorem tendsto_eLpNorm_normed_convolution_sub_of_isCompact {K : Set E} (hK : IsCompact K)
    {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G}
    (hf : MemLp f p (w.measure μ)) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p
      (w.measure μ)) l (𝓝 0) := by
  -- `f` agrees a.e. with `g = 1_K f`, which is in `Lᵖ(μ)`
  set g := K.indicator f
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hfK] with x hx
    by_cases hxK : x ∈ K
    · exact (indicator_of_mem hxK f).symm
    · rw [show g x = 0 from indicator_of_notMem hxK f, hx hxK]
  obtain ⟨c, hc, hle⟩ := w.restrict_le_smul_measure_restrict μ hK (subset_univ _)
  have hg : MemLp g p μ :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      ((hf.restrict K).of_measure_le_smul hc hle)
  -- the mollifications of `g` converge in `Lᵖ(w μ)`: they vanish outside a fixed compact set
  set L : Set E := cthickening 1 K
  obtain ⟨c', hc', hle'⟩ := w.measure_restrict_le_smul_restrict μ hK.cthickening (subset_univ _)
  have hlim := ENNReal.Tendsto.const_mul
    (PDEResLib.tendsto_eLpNorm_normed_convolution_sub (μ := μ) hφ hp hp' hg)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc') :
      (0 : ℝ≥0∞) ≠ 0 ∨ c' ^ (1 / p).toReal ≠ ⊤)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hφ.eventually (Iio_mem_nhds one_pos)] with i hi
  set X := (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - g
  have hfX : (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f =ᵐ[w.measure μ] X := by
    rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hfg]
    filter_upwards [(w.measure_absolutelyContinuous_of_top μ).ae_le hfg] with x hx
    simp only [X, Pi.sub_apply, hx]
  have hgK : support g ⊆ K := support_indicator_subset
  have hXL : support X ⊆ L := by
    refine (support_sub _ _).trans (union_subset ?_ (hgK.trans (self_subset_cthickening K)))
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ha
    refine mem_cthickening_of_dist_le _ b 1 K (hgK hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (ha.trans hi).le
  rw [eLpNorm_congr_ae hfX]
  refine (eLpNorm_le_mul_eLpNorm_restrict_of_ae_eq_zero hK.cthickening.measurableSet hle'
    (ae_of_all _ fun x hx ↦ notMem_support.1 fun h ↦ hx (hXL h))).trans ?_
  exact mul_le_mul_right (eLpNorm_mono_measure X Measure.restrict_le_self) _

/-- **Mollifiers converge in weighted `Lᵖ`**: for a weight with `w (x + y) ≤ C w x` (`‖y‖ ≤ 1`),
`f ∈ Lᵖ(w μ)` and `1 ≤ p < ∞`, the mollifications `φ i.normed μ ⋆ f` converge to `f` in
`Lᵖ(w μ)` as the radii `(φ i).rOut` tend to `0`. -/
theorem tendsto_eLpNorm_normed_convolution_sub (hw : ∀ x y : E, ‖y‖ ≤ 1 → w (x + y) ≤ C * w x)
    {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G}
    (hf : MemLp f p (w.measure μ)) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p
      (w.measure μ)) l (𝓝 0) := by
  set M : ℝ≥0∞ := ENNReal.ofReal C ^ (1 / p.toReal)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hfμ : AEStronglyMeasurable f μ :=
    hf.aestronglyMeasurable.mono_ac (w.absolutelyContinuous_measure_of_top μ)
  have hfl : LocallyIntegrable f μ := by
    have := w.locallyIntegrableOn_of_memLp μ hf hp
    rwa [Opens.coe_top, locallyIntegrableOn_univ] at this
  -- split `f = g m + h m`, where `h m` is the part of `f` outside a large ball
  set T : ℕ → Set E := fun m ↦ {x | (m : ℝ) + 1 ≤ ‖x‖}
  have hT : ∀ m, MeasurableSet (T m) := fun m ↦ measurableSet_le measurable_const measurable_norm
  have htail := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_indicator_le_norm hf hp')
    (Or.inr (ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩) : (0 : ℝ≥0∞) ≠ 0 ∨ M + 1 ≠ ⊤)
  rw [mul_zero] at htail
  -- `g m` vanishes outside a compact set, so its mollifications converge in `Lᵖ(w μ)`
  refine tendsto_zero_of_forall_eventually_le_add htail (fun m ↦
    tendsto_eLpNorm_normed_convolution_sub_of_isCompact (f := (T m)ᶜ.indicator f)
      (isCompact_closedBall (0 : E) ((m : ℝ) + 1)) hφ hp hp'
      (hf.indicator (hT m).compl.nullMeasurableSet) (ae_of_all _ fun x hx ↦
        indicator_of_notMem (fun h ↦ hx (mem_closedBall_zero_iff.2 (not_le.1 h).le)) f)) fun m ↦ ?_
  filter_upwards [hφ.eventually (Iic_mem_nhds one_pos)] with i hi
  set ρ := (φ i).normed μ
  set g := (T m)ᶜ.indicator f
  set h := (T m).indicator f
  have hex : ∀ {u : E → G}, LocallyIntegrable u μ →
      ConvolutionExists ρ u (ContinuousLinearMap.lsmul ℝ ℝ) μ := fun hu ↦
    (φ i).hasCompactSupport_normed.convolutionExists_left _ (φ i).continuous_normed hu
  have hsplit : ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h - h +
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - g) := by
    rw [sub_add_sub_comm, ← (hex (hfl.indicator (hT m))).distrib_add
      (hex (hfl.indicator (hT m).compl)), indicator_self_add_compl]
  rw [hsplit]
  refine (eLpNorm_add_le hp).trans (add_le_add_left ((eLpNorm_sub_le hp).trans ?_) _)
  rw [add_mul, one_mul]
  exact add_le_add_left (eLpNorm_normed_convolution_le hw (φ i) hi hp hp'
    (hfμ.indicator (hT m))) _

end Mollification

end ContinuousWeight

/-! ### Density of test functions -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}
  {w : ContinuousWeight (⊤ : Opens E)} {C : ℝ} {k j : ℕ} {f : E → F}

omit [μ.IsAddHaarMeasure] in
/-- A function of `W^{k,p}(E, w)`, `1 ≤ p`, is locally integrable. -/
theorem MemWeightedWkp.locallyIntegrable [IsFiniteMeasureOnCompacts μ]
    (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p) :
    LocallyIntegrable f μ := by
  have := w.locallyIntegrableOn_of_memLp μ hf.memLp hp
  rwa [Opens.coe_top, locallyIntegrableOn_univ] at this

/-- For `f ∈ W^{k,p}(E, w)` and `j ≤ k`, `D^j (φ.normed μ ⋆ f) = φ.normed μ ⋆ D^j f` everywhere. -/
theorem MemWeightedWkp.iteratedFDeriv_normed_convolution (hf : MemWeightedWkp μ w p k f)
    (φ : ContDiffBump (0 : E)) (hj : j ≤ k) (x : E) :
    iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] weakIteratedFDeriv μ ⊤ j f) x :=
  hf.hasWeakFTaylorSeriesUpTo.iteratedFDeriv_normed_convolution φ hj (by simp)

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- The mollification of `f ∈ W^{k,p}(E, w)` (`1 ≤ p`) is smooth. -/
theorem MemWeightedWkp.contDiff_normed_convolution (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    (hf.locallyIntegrable hp)

/-- The derivatives up to order `k` of the mollification of `f ∈ W^{k,p}(E, w)` by a mollifier
of radius at most `1` are in `Lᵖ(w μ)`, `1 ≤ p < ∞`, for a weight with `w (x + y) ≤ C w x`
(`‖y‖ ≤ 1`). -/
theorem MemWeightedWkp.memLp_iteratedFDeriv_normed_convolution
    (hw : ∀ x y : E, ‖y‖ ≤ 1 → w (x + y) ≤ C * w x) (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (φ : ContDiffBump (0 : E)) (hφ : φ.rOut ≤ 1) (hj : j ≤ k) :
    MemLp (iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) p
      (w.measure μ) := by
  have hD := hf.memLp_weakIteratedFDeriv hj
  refine ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 ?_)
  rw [funext (hf.iteratedFDeriv_normed_convolution φ hj)]
  refine (ContinuousWeight.eLpNorm_normed_convolution_le hw φ hφ hp hp'
    (hD.aestronglyMeasurable.mono_ac (w.absolutelyContinuous_measure_of_top μ))).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    hD.eLpNorm_lt_top

/-- **Convergence of mollified weighted Sobolev functions**: for `f ∈ W^{k,p}(E, w)`,
`1 ≤ p < ∞`, a weight with `w (x + y) ≤ C w x` (`‖y‖ ≤ 1`) and `j ≤ k`,
`D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(w μ)` as the radii tend to `0`. -/
theorem MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub
    (hw : ∀ x y : E, ‖y‖ ≤ 1 → w (x + y) ≤ C * w x) (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hj : j ≤ k) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ ⊤ j f x) p
        (w.measure μ)) l (𝓝 0) := by
  refine (ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub hw hφ hp hp'
    (hf.memLp_weakIteratedFDeriv hj)).congr fun i ↦ ?_
  congr 1
  funext x
  simp only [Pi.sub_apply, hf.iteratedFDeriv_normed_convolution (φ i) hj x]

/-- **Mollifying a compactly supported weighted Sobolev function**, for every continuous weight:
for `f ∈ W^{k,p}(E, w)` vanishing a.e. outside a compact set, `1 ≤ p < ∞` and `j ≤ k`,
`D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(w μ)` as the radii tend to `0`. -/
theorem MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact
    (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K)
    (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hj : j ≤ k) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ ⊤ j f x) p
        (w.measure μ)) l (𝓝 0) := by
  have hD : ∀ᵐ x ∂μ, x ∉ K → weakIteratedFDeriv μ ⊤ j f x = 0 := by
    simpa using hf.hasWeakFTaylorSeriesUpTo.ae_weakIteratedFDeriv_eq_zero_of_isClosed hK.isClosed
      (by simpa using hfK) hj
  refine (ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub_of_isCompact hK hφ hp hp'
    (hf.memLp_weakIteratedFDeriv hj) hD).congr
      fun i ↦ ?_
  congr 1
  funext x
  simp only [Pi.sub_apply, hf.iteratedFDeriv_normed_convolution (φ i) hj x]

/-- **Test functions are dense in `W^{k,p}(E, w)`**, quantitative form: for every continuous
weight `w` on `E`, `f ∈ W^{k,p}(E, w)`, `1 ≤ p < ∞`, and `ε ≠ 0` there is a test function
`ψ ∈ 𝓓(E)` with `‖D^j ψ - D^j f‖_{Lᵖ(w μ)} ≤ ε` for all `j ≤ k` (cut off at infinity, then
mollify). -/
theorem MemWeightedWkp.exists_testFunction_eLpNorm_sub_le (hf : MemWeightedWkp μ w p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      eLpNorm (fun x ↦ iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p
        (w.measure μ) ≤ ε := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_contDiff_eq_one_of_norm_le_one E
  have hc : ∀ m : ℕ, HasCompactSupport fun y : E ↦ χ (((m : ℝ) + 1)⁻¹ • y) := fun m ↦
    hχc.comp_smul (inv_ne_zero (by positivity))
  have hg := fun m : ℕ ↦ hf.contDiff_smul_of_hasCompactSupport
    ((hχ.comp (contDiff_const_smul ((m : ℝ) + 1)⁻¹)).of_le (by exact_mod_cast le_top)) (hc m)
  obtain ⟨m, i, h⟩ := exists_add_le_of_tendsto_zero (finite_Iic k)
    (c := fun j (m i : ℕ) ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      ((bumpOfRadius E (1 / ((i : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • f y) x -
      weakIteratedFDeriv μ ⊤ j (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • f y) x) p (w.measure μ))
    (fun j hj ↦ hf.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp' hχ hχc hχ1 hj)
    (fun m j hj ↦ (hg m).tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact hp hp'
      (hc m).smul_right (ae_of_all _ fun _ hx ↦
        image_eq_zero_of_notMem_tsupport (f := fun _ ↦ _ • _) hx)
      (tendsto_bumpOfRadius_one_div_rOut E) hj) hε
  exact ⟨⟨_, (hg m).contDiff_normed_convolution hp _,
    (ContDiffBump.hasCompactSupport_normed _).convolution _ (hc m).smul_right, subset_univ _⟩,
    fun j hj ↦ (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ _ _).trans
      ((add_comm _ _).trans_le (h j hj))⟩

/-- **Test functions are dense in `W^{k,p}(E, w)`**: for every continuous weight `w` on `E`,
`f ∈ W^{k,p}(E, w)` and `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E)` whose derivatives of
every order `j ≤ k` converge in `Lᵖ(w μ)` to the weak derivatives of `f`. -/
theorem MemWeightedWkp.exists_testFunction_tendsto (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p (w.measure μ)) atTop (𝓝 0) :=
  exists_seq_tendsto_zero_of_forall_exists_le (s := Iic k) fun _ hε ↦
    hf.exists_testFunction_eLpNorm_sub_le hp hp' hε

end Sobolev

end PDEResLib
