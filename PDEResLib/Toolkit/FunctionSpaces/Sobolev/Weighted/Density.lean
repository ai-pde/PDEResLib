import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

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
* Young's inequality: Jensen's inequality for the probability kernel, Tonelli, and translation
  invariance of `μ`, `∫ w(x) |f(x - t)|ᵖ dx = ∫ w(z + t) |f(z)|ᵖ dz ≤ C ∫ w |f|ᵖ` for `‖t‖ ≤ 1`.
  Only this direction of the comparability is used.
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

/-- **Young's inequality for mollifiers in weighted `Lᵖ`**: for a weight with
`w (x + y) ≤ C w x` (`‖y‖ ≤ 1`) and a mollifier of radius at most `1`,
`‖φ.normed μ ⋆ f‖_{Lᵖ(w μ)} ≤ C^{1/p} ‖f‖_{Lᵖ(w μ)}`, `1 ≤ p < ∞`. -/
theorem eLpNorm_normed_convolution_le (hw : ∀ x y : E, ‖y‖ ≤ 1 → w (x + y) ≤ C * w x)
    (φ : ContDiffBump (0 : E)) (hφ : φ.rOut ≤ 1) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p (w.measure μ) ≤
      ENNReal.ofReal C ^ (1 / p.toReal) * eLpNorm f p (w.measure μ) := by
  have hC : 0 ≤ C := zero_le_one.trans (w.one_le_of_comparable hw)
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hf.ae_eq_mk,
    eLpNorm_congr_ae ((w.measure_absolutelyContinuous_of_top μ).ae_le hf.ae_eq_mk)]
  have hf₀ : Measurable fun x ↦ ‖hf.mk f x‖ₑ := hf.stronglyMeasurable_mk.eNorm
  set f₀ := hf.mk f
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  set q := p.toReal
  set W : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x)
  have hW : Measurable W := (w.continuous_of_top).measurable.ennreal_ofReal
  set ρ : E → ℝ≥0∞ := fun t ↦ ‖φ.normed μ t‖ₑ
  have hρ : Measurable ρ := φ.continuous_normed.measurable.eNorm
  have hρ1 : ∫⁻ t, ρ t ∂μ = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := μ))
      (Eventually.of_forall φ.nonneg_normed)
    rw [φ.integral_normed, ENNReal.ofReal_one] at h1
    rw [h1]
    exact lintegral_congr fun t ↦ Real.eNorm_of_nonneg (φ.nonneg_normed t)
  have hint : ∀ g : E → G, ∫⁻ x, ‖g x‖ₑ ^ q ∂w.measure μ = ∫⁻ x, W x * ‖g x‖ₑ ^ q ∂μ := by
    intro g
    rw [w.measure_of_top, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hW
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    rfl
  have hF : Measurable fun z : E × E ↦ W z.1 * (ρ z.2 * ‖f₀ (z.1 - z.2)‖ₑ ^ q) :=
    (hW.comp measurable_fst).mul ((hρ.comp measurable_snd).mul
      ((hf₀.comp (measurable_fst.sub measurable_snd)).pow_const _))
  have hpt : ∀ x, ‖(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f₀) x‖ₑ ^ q ≤
      ∫⁻ t, ρ t * ‖f₀ (x - t)‖ₑ ^ q ∂μ := fun x ↦ by
    refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans
      (lintegral_mul_rpow_le hρ (hf₀.comp (measurable_const.sub measurable_id)) hρ1 hq)
    rw [convolution_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp [eNorm_smul, ρ]
  have hshift : ∀ t, ρ t ≠ 0 → ∫⁻ x, W x * ‖f₀ (x - t)‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal C * ∫⁻ x, W x * ‖f₀ x‖ₑ ^ q ∂μ := by
    intro t ht
    have htn : ‖t‖ ≤ 1 := by
      have hmem : t ∈ support (φ.normed μ) := fun h ↦ ht (by simp [ρ, h])
      rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hmem
      exact hmem.le.trans hφ
    calc ∫⁻ x, W x * ‖f₀ (x - t)‖ₑ ^ q ∂μ
        = ∫⁻ x, W (x - t + t) * ‖f₀ (x - t)‖ₑ ^ q ∂μ := by simp only [sub_add_cancel]
      _ = ∫⁻ z, W (z + t) * ‖f₀ z‖ₑ ^ q ∂μ :=
          lintegral_sub_right_eq_self (fun z ↦ W (z + t) * ‖f₀ z‖ₑ ^ q) t
      _ ≤ ∫⁻ z, ENNReal.ofReal C * (W z * ‖f₀ z‖ₑ ^ q) ∂μ := by
          refine lintegral_mono fun z ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
          gcongr
          exact ENNReal.ofReal_le_ofReal (hw z t htn)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have key : ∫⁻ x, W x * ‖(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f₀) x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal C * ∫⁻ x, W x * ‖f₀ x‖ₑ ^ q ∂μ :=
    calc _ ≤ ∫⁻ x, W x * ∫⁻ t, ρ t * ‖f₀ (x - t)‖ₑ ^ q ∂μ ∂μ :=
          lintegral_mono fun x ↦ by gcongr; exact hpt x
      _ = ∫⁻ x, ∫⁻ t, W x * (ρ t * ‖f₀ (x - t)‖ₑ ^ q) ∂μ ∂μ := lintegral_congr fun x ↦
          (lintegral_const_mul _ (hρ.mul
            ((hf₀.comp (measurable_const.sub measurable_id)).pow_const _))).symm
      _ = ∫⁻ t, ∫⁻ x, W x * (ρ t * ‖f₀ (x - t)‖ₑ ^ q) ∂μ ∂μ :=
          lintegral_lintegral_swap hF.aemeasurable
      _ = ∫⁻ t, ρ t * ∫⁻ x, W x * ‖f₀ (x - t)‖ₑ ^ q ∂μ ∂μ := by
          refine lintegral_congr fun t ↦ ?_
          rw [← lintegral_const_mul (ρ t) (f := fun x ↦ W x * ‖f₀ (x - t)‖ₑ ^ q) (hW.mul
            ((hf₀.comp (measurable_id.sub measurable_const)).pow_const _))]
          exact lintegral_congr fun x ↦ by ring
      _ ≤ ∫⁻ t, ρ t * (ENNReal.ofReal C * ∫⁻ x, W x * ‖f₀ x‖ₑ ^ q ∂μ) ∂μ := by
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : ρ t = 0
          · simp [ht]
          · gcongr; exact hshift t ht
      _ = _ := by rw [lintegral_mul_const _ hρ, hρ1, one_mul]
  have hfw : AEStronglyMeasurable (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f₀) μ :=
    YoungConvolution.aestronglyMeasurable_convolution μ _
      φ.continuous_normed.aestronglyMeasurable hf.stronglyMeasurable_mk.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hfw.mono_ac
      (w.measure_absolutelyContinuous_of_top μ)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.stronglyMeasurable_mk.aestronglyMeasurable,
    hint, hint, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow key (by positivity)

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
  have hX : AEStronglyMeasurable X μ :=
    ((φ i).continuous_normed.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      hg.aestronglyMeasurable).sub hg.aestronglyMeasurable
  have hgK : support g ⊆ K := support_indicator_subset
  have hXL : support X ⊆ L := by
    refine (support_sub _ _).trans (union_subset ?_ (hgK.trans (self_subset_cthickening K)))
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ha
    refine mem_cthickening_of_dist_le _ b 1 K (hgK hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (ha.trans hi).le
  calc eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p (w.measure μ)
      = eLpNorm X p ((w.measure μ).restrict L) := by
        rw [eLpNorm_congr_ae hfX, eLpNorm_restrict_eq_of_support_subset
          (hX.mono_ac (w.measure_absolutelyContinuous_of_top μ)) hXL]
    _ ≤ eLpNorm X p (c' • μ.restrict L) := eLpNorm_mono_measure _ hle'
    _ = c' ^ (1 / p).toReal * eLpNorm X p (μ.restrict L) := by
        rw [eLpNorm_smul_measure_of_ne_top hp' _ _
          (hX.mono_measure Measure.restrict_le_self), smul_eq_mul]
    _ ≤ c' ^ (1 / p).toReal * eLpNorm X p μ :=
        mul_le_mul_right (eLpNorm_mono_measure X Measure.restrict_le_self) _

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
  -- the part of `f` outside a large ball
  set S : ℕ → Set E := fun m ↦ {x | ‖x‖ < (m : ℝ) + 1}
  have hS : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_lt measurable_norm measurable_const
  have hSc : ∀ m, (S m)ᶜ = {x : E | (m : ℝ) + 1 ≤ ‖x‖} := fun m ↦ by
    ext x
    simp [S]
  have htail := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_indicator_le_norm hf hp')
    (Or.inr (ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩) : (0 : ℝ≥0∞) ≠ 0 ∨ M + 1 ≠ ⊤)
  rw [mul_zero] at htail
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 htail (ε / 2) hε2).exists
  set g := (S m).indicator f
  set h := (S m)ᶜ.indicator f
  have hfg : f = g + h := (indicator_self_add_compl (S m) f).symm
  have hgl : LocallyIntegrable g μ := hfl.indicator (hS m)
  have hhl : LocallyIntegrable h μ := by
    have : h = f - g := by rw [hfg]; abel
    rw [this]
    exact hfl.sub hgl
  -- `g` vanishes outside a compact set, so its mollifications converge in `Lᵖ(w μ)`
  have hg0 : ∀ x, x ∉ closedBall (0 : E) ((m : ℝ) + 1) → g x = 0 := fun x hx ↦
    indicator_of_notMem (s := S m) (fun hxS ↦ hx (mem_closedBall_zero_iff.2 (le_of_lt hxS))) f
  have hgconv : Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g -
      g) p (w.measure μ)) l (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub_of_isCompact (isCompact_closedBall _ _) hφ hp hp'
      (hf.indicator (hS m).nullMeasurableSet) (ae_of_all _ hg0)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hgconv (ε / 2) hε2,
    hφ.eventually (Iic_mem_nhds one_pos)] with i hi hi1
  set ρ := (φ i).normed μ
  have hρc : HasCompactSupport ρ := (φ i).hasCompactSupport_normed
  have hex : ∀ {u : E → G}, LocallyIntegrable u μ →
      ConvolutionExists ρ u (ContinuousLinearMap.lsmul ℝ ℝ) μ := fun hu ↦
    hρc.convolutionExists_left _ (φ i).continuous_normed hu
  have hcont : ∀ {u : E → G}, LocallyIntegrable u μ →
      Continuous (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) := fun hu ↦
    hρc.continuous_convolution_left _ (φ i).continuous_normed hu
  have hsplit : ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h +
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - g) - h := by
    funext x
    have := (hex hgl x).distrib_add (hex hhl x)
    rw [← hfg] at this
    simp only [Pi.add_apply, Pi.sub_apply, this]
    rw [hfg]
    simp only [Pi.add_apply]
    abel
  have hgw : AEStronglyMeasurable g (w.measure μ) := hf.aestronglyMeasurable.indicator (hS m)
  have hhw : AEStronglyMeasurable h (w.measure μ) := hf.aestronglyMeasurable.indicator (hS m).compl
  have hhμ : AEStronglyMeasurable h μ := hfμ.indicator (hS m).compl
  have hm' : (M + 1) * eLpNorm h p (w.measure μ) ≤ ε / 2 := by
    rw [show h = {x : E | (m : ℝ) + 1 ≤ ‖x‖}.indicator f by simp only [h, hSc]]
    exact hm
  rw [hsplit]
  calc eLpNorm (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h +
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - g) - h) p (w.measure μ)
      ≤ eLpNorm (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) p (w.measure μ) +
          eLpNorm (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - g) p (w.measure μ) +
          eLpNorm h p (w.measure μ) := by
        refine (eLpNorm_sub_le hp).trans ?_
        gcongr
        exact eLpNorm_add_le hp
    _ ≤ M * eLpNorm h p (w.measure μ) + ε / 2 + eLpNorm h p (w.measure μ) := by
        gcongr
        exact eLpNorm_normed_convolution_le hw (φ i) hi1 hp hp' hhμ
    _ = (M + 1) * eLpNorm h p (w.measure μ) + ε / 2 := by ring
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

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
  -- the weak differentials vanish a.e. on the open set `Kᶜ`, where `f` vanishes
  set V : Opens E := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hf0 : f =ᵐ[μ.restrict V] 0 := by
    filter_upwards [ae_restrict_of_ae hfK, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    exact hx hxV
  have hDV : ∀ᵐ x ∂μ.restrict V, weakIteratedFDeriv μ ⊤ j f x = 0 := by
    filter_upwards [hf.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq le_top hj,
      weakIteratedFDeriv_congr_ae (j := j) hf0,
      (HasWeakFTaylorSeriesUpTo.zero (μ := μ) (Ω := V) (k := j) (F := F)).weakIteratedFDeriv_ae_eq
        le_rfl] with x h1 h2 h3
    rw [← h1, h2, h3]
    rfl
  refine (ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub_of_isCompact hK hφ hp hp'
    (hf.memLp_weakIteratedFDeriv hj) ((ae_restrict_iff' V.isOpen.measurableSet).1 hDV)).congr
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
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε
  -- cutoff
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ x : E, ‖x‖ ≤ 1 → χ x = 1 := fun x hx ↦
    χ.one_of_mem_closedBall (by simpa [χ] using hx)
  obtain ⟨m, hm⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hf.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp'
      χ.contDiff χ.hasCompactSupport hχ1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _
        hε2).exists
  set R : ℝ := (m : ℝ) + 1
  have hR : R⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  set g : E → F := fun y ↦ χ (R⁻¹ • y) • f y
  have hχR : HasCompactSupport fun y ↦ χ (R⁻¹ • y) := χ.hasCompactSupport.comp_smul hR
  have hscale : ContDiff ℝ k (fun y : E ↦ R⁻¹ • y) := contDiff_const_smul R⁻¹
  have hχdiff : ContDiff ℝ k (fun y : E ↦ χ (R⁻¹ • y)) := χ.contDiff.comp hscale
  have hg : MemWeightedWkp μ w p k g := hf.contDiff_smul_of_hasCompactSupport hχdiff hχR
  have hgc : HasCompactSupport g := hχR.smul_right
  -- mollification
  have hmoll : Tendsto (fun n : ℕ ↦ (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨i, hi⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1
      (hg.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact hp hp' hgc
        (ae_of_all _ fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) hmoll
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2).exists
  let ψ : 𝓓((⊤ : Opens E), F) :=
    ⟨(bumpOfRadius E (1 / ((i : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g,
      hg.contDiff_normed_convolution hp _,
      (bumpOfRadius E (1 / ((i : ℝ) + 1))).hasCompactSupport_normed.convolution _ hgc,
      subset_univ _⟩
  refine ⟨ψ, fun j hj ↦ ?_⟩
  have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  let A (x : E) := iteratedFDeriv ℝ j ψ x
  let B (x : E) := weakIteratedFDeriv μ ⊤ j g x
  let D (x : E) := weakIteratedFDeriv μ ⊤ j f x
  change eLpNorm (A - D) p (w.measure μ) ≤ ε
  calc eLpNorm (A - D) p (w.measure μ)
      = eLpNorm ((A - B) + (B - D)) p (w.measure μ) := by rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (A - B) p (w.measure μ) + eLpNorm (B - D) p (w.measure μ) :=
      eLpNorm_add_le (f := A - B) (g := B - D) (μ := w.measure μ) hp
    _ ≤ ε / 2 + ε / 2 := add_le_add (hi j hj') (hm j hj')
    _ = ε := ENNReal.add_halves ε

/-- **Test functions are dense in `W^{k,p}(E, w)`**: for every continuous weight `w` on `E`,
`f ∈ W^{k,p}(E, w)` and `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E)` whose derivatives of
every order `j ≤ k` converge in `Lᵖ(w μ)` to the weak derivatives of `f`. -/
theorem MemWeightedWkp.exists_testFunction_tendsto (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p (w.measure μ)) atTop (𝓝 0) := by
  choose φ hφ using fun n : ℕ ↦ hf.exists_testFunction_eLpNorm_sub_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ))).ne'
  refine ⟨φ, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) fun n ↦ hφ n j hj⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Sobolev

end PDEResLib
