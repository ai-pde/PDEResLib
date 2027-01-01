import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Seminorm

/-!
# Indicator functions and the fractional Poincaré inequality

Two elementary consequences of the definition of the Gagliardo seminorm
`PDEResLib.fracDiffENorm μ Ω p s g = [g]_{W^{s,p}(Ω)}` on arbitrary (convex, bounded) sets
`Ω ⊆ E`, for a real normed space `E` of dimension `n`.

## Main results

* **Indicators** (`μ` an additive Haar measure, `Ω` convex and measurable, `B` measurable): if
  `s p > 1` and `[1_B]_{W^{s,p}(Ω)} < ∞`, then `1_B` is a.e. constant on `Ω`, i.e.
  `μ (Ω ∩ B) = 0` or `μ (Ω \ B) = 0`
  (`PDEResLib.measure_inter_eq_zero_or_measure_diff_eq_zero_of_fracDiffENorm_lt_top`). Hence
  `[g]_{W^{s,p}(Ω)} = ∞` for every `g` which agrees a.e. on `Ω` with the indicator of a set
  splitting `Ω` (`PDEResLib.fracDiffENorm_indicator_eq_top`,
  `PDEResLib.fracDiffENorm_eq_top_of_ae_eq_indicator`), and such a `g` is not in `W^{s,p}(Ω)` for
  `s < 1` (`PDEResLib.not_memWsp_of_ae_eq_indicator`). For `p = 2`: `1_B ∉ Hˢ(Ω)` for `s > 1/2`.
  The ingredient is the halving change of variables `y ↦ (x + y)/2`
  (`PDEResLib.setLIntegral_comp_midpoint_le`).
* **Fractional Poincaré inequality** on a set of finite positive measure and diameter at most
  `D`, for any measure `μ` and values in a Banach space (`1 ≤ p < ∞`):
  `‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ D^{s + n/p} μ(Ω)^{-1/p} [u]_{W^{s,p}(Ω)}`
  (`PDEResLib.eLpNorm_sub_average_le`), from the pointwise Jensen bound
  `PDEResLib.enorm_const_sub_setAverage_rpow_le`.

## Proof of the indicator dichotomy

For an indicator, `‖1_B x - 1_B y‖ᵖ = ‖1_B x - 1_B y‖ ∈ {0, 1}`, so the triangle inequality
through the midpoint `m = (x + y)/2` holds without the power. Let
`T = ∫_Ω ∫_Ω ‖1_B x - 1_B y‖ / ‖x - y‖^{n + sp} = [1_B]_{W^{s,p}(Ω)}ᵖ`. Since
`‖x - y‖ = 2 ‖x - m‖ = 2 ‖y - m‖`, the substitution `y ↦ m` (Jacobian `2⁻ⁿ`, and `m ∈ Ω` by
convexity) gives `T ≤ 2^{-(n + sp)} · 2 · 2ⁿ · T = 2^{1 - sp} T`. If `T < ∞` and `sp > 1`, this
forces `T = 0`. The endpoint `sp = 1` needs a different argument and is not treated here.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Indicator functions -/

/-- The difference of two values of an indicator is `0` or `±1`, so its powers do not change the
norm. -/
private theorem enorm_indicator_sub_rpow {α : Type*} {B : Set α} {q : ℝ} (hq : 0 < q) (x y : α) :
    ‖B.indicator (1 : α → ℝ) x - B.indicator 1 y‖ₑ ^ q =
      ‖B.indicator (1 : α → ℝ) x - B.indicator 1 y‖ₑ := by
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy, ENNReal.zero_rpow_of_pos hq]

section Indicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω B : Set E} {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

/-- The midpoint map `y ↦ x/2 + y/2` as a homeomorphism. -/
private def midpointHomeomorph (x : E) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans
    (Homeomorph.addLeft ((1 / 2 : ℝ) • x))

/-- The midpoint map with one point fixed multiplies the measure by `2^n`. -/
private theorem map_midpointHomeomorph (x : E) :
    Measure.map (midpointHomeomorph x) μ = (2 ^ Module.finrank ℝ E : ℝ≥0∞) • μ := by
  have h : (midpointHomeomorph x : E → E) =
      (fun z ↦ (1 / 2 : ℝ) • x + z) ∘ fun y ↦ (1 / 2 : ℝ) • y := rfl
  rw [h, ← Measure.map_map (measurable_const_add _) (measurable_const_smul _),
    Measure.map_addHaar_smul μ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Measure.map_smul _ (measurable_const_add _).aemeasurable,
    map_add_left_eq_self]
  simp

/-- **Halving change of variables.** For a convex measurable `Ω`, `x ∈ Ω` and any
`f : E → ℝ≥0∞` (no measurability needed): `∫_Ω f((x + y)/2) dμ(y) ≤ 2ⁿ ∫_Ω f dμ`. -/
theorem setLIntegral_comp_midpoint_le (hΩm : MeasurableSet Ω) (hΩ : Convex ℝ Ω) {x : E}
    (hx : x ∈ Ω) (f : E → ℝ≥0∞) :
    ∫⁻ y in Ω, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ≤
      2 ^ Module.finrank ℝ E * ∫⁻ m in Ω, f m ∂μ := by
  calc ∫⁻ y in Ω, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ
      ≤ ∫⁻ y in Ω, Ω.indicator f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ := by
        refine setLIntegral_mono' hΩm fun y hy ↦ ?_
        rw [Set.indicator_of_mem (hΩ hx hy (by norm_num) (by norm_num) (by norm_num))]
    _ ≤ ∫⁻ y, Ω.indicator f (midpointHomeomorph x y) ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, Ω.indicator f z ∂(Measure.map (midpointHomeomorph x) μ) :=
        ((midpointHomeomorph x).measurableEmbedding.lintegral_map _).symm
    _ = 2 ^ Module.finrank ℝ E * ∫⁻ m in Ω, f m ∂μ := by
        rw [map_midpointHomeomorph, lintegral_smul_measure, lintegral_indicator hΩm, smul_eq_mul]

/-- The Gagliardo integrand of an indicator, `‖1_B x - 1_B y‖ / ‖x - y‖^{n + sp}`. -/
private def indKernel (s : ℝ) (p : ℝ≥0∞) (B : Set E) (x y : E) : ℝ≥0∞ :=
  ‖B.indicator (1 : E → ℝ) x - B.indicator 1 y‖ₑ / ‖x - y‖ₑ ^ (n + s * p.toReal)

/-- The kernel of the fractional seminorm of an indicator is measurable. -/
private theorem measurable_indKernel (hB : MeasurableSet B) :
    Measurable fun z : E × E ↦ indKernel s p B z.1 z.2 := by
  have hu : Measurable (B.indicator (1 : E → ℝ)) := measurable_const.indicator hB
  exact ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).eNorm.div
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _)

omit [μ.IsAddHaarMeasure] in
/-- `[1_B]_{W^{s,p}(Ω)}ᵖ = ∫_Ω ∫_Ω ‖1_B x - 1_B y‖ / ‖x - y‖^{n + sp}`. -/
private theorem fracDiffENorm_indicator_rpow [SigmaFinite μ]
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) (hB : MeasurableSet B) :
    fracDiffENorm μ Ω p s (B.indicator (1 : E → ℝ)) ^ p.toReal =
      ∫⁻ x in Ω, ∫⁻ y in Ω, indKernel s p B x y ∂μ ∂μ := by
  have hu : Measurable (B.indicator (1 : E → ℝ)) := measurable_const.indicator hB
  rw [fracDiffENorm_rpow_eq_lintegral hp0 hp hu.aestronglyMeasurable]
  simp only [enorm_indicator_sub_rpow (ENNReal.toReal_pos hp0 hp), indKernel]

omit [μ.IsAddHaarMeasure] in
/-- The kernel at the midpoint of `x` and `y` is measurable in `y`. -/
private theorem measurable_indKernel_midpoint (hB : MeasurableSet B) (x : E) :
    Measurable fun y ↦ indKernel s p B x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have hu : Measurable (B.indicator (1 : E → ℝ)) := measurable_const.indicator hB
  have hm : Measurable fun y : E ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y :=
    (measurable_const_smul _).const_add _
  exact (measurable_const.sub (hu.comp hm)).eNorm.div
    ((measurable_const.sub hm).eNorm.pow_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- With `m = (x + y) / 2` and `c = n + s p`,
`2 ^ c K(x, y) ≤ K(x, m) + K(y, m)`. -/
private theorem rpow_mul_indKernel_le_midpoint (hsp : 0 ≤ s * p.toReal) (x y : E) :
    (2 : ℝ≥0∞) ^ (n + s * p.toReal) * indKernel s p B x y ≤
      indKernel s p B x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
        indKernel s p B y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hc : 0 ≤ n + s * p.toReal := by positivity
  have hxm : ‖x - y‖ₑ = 2 * ‖x - m‖ₑ := by
    rw [show x - y = (2 : ℝ) • (x - m) by module, eNorm_smul,
      Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat]
  have hym : ‖y - m‖ₑ = ‖x - m‖ₑ := by
    rw [show y - m = -(x - m) by module, eNorm_neg]
  rw [indKernel, indKernel, indKernel, hym, ← ENNReal.add_div, hxm,
    ENNReal.mul_rpow_of_nonneg _ _ hc, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (by simp) (by finiteness)]
  gcongr
  simpa only [eDist_eq_eNorm_sub] using edist_triangle_right (B.indicator (1 : E → ℝ) x) _ _

/-- The halving inequality `2^{n + sp} T ≤ 2^{n + 1} T` for the Gagliardo integral `T` of an
indicator on a convex set. -/
private theorem rpow_mul_lintegral_indKernel_le (hsp : 0 ≤ s * p.toReal) (hΩm : MeasurableSet Ω)
    (hΩ : Convex ℝ Ω) (hB : MeasurableSet B) :
    (2 : ℝ≥0∞) ^ (n + s * p.toReal) * ∫⁻ x in Ω, ∫⁻ y in Ω, indKernel s p B x y ∂μ ∂μ ≤
      (2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ x in Ω, ∫⁻ y in Ω, indKernel s p B x y ∂μ ∂μ := by
  set K := indKernel s p B
  set T := ∫⁻ x in Ω, ∫⁻ y in Ω, K x y ∂μ ∂μ
  have hAt : (2 : ℝ≥0∞) ^ (n + s * p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hKm : Measurable fun z : E × E ↦ K z.1 z.2 := measurable_indKernel hB
  have h1 : Measurable fun z : E × E ↦ K z.1 ((1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2) :=
    hKm.comp (f := fun z : E × E ↦ (z.1, (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2)) (by fun_prop)
  have h2 : Measurable fun z : E × E ↦ K z.2 ((1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2) :=
    hKm.comp (f := fun z : E × E ↦ (z.2, (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2)) (by fun_prop)
  have hI1 : ∫⁻ x in Ω, ∫⁻ y in Ω, K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ ≤
      2 ^ Module.finrank ℝ E * T :=
    (setLIntegral_mono' hΩm fun x hx ↦ setLIntegral_comp_midpoint_le hΩm hΩ hx (K x)).trans_eq
      (lintegral_const_mul' _ _ (by simp))
  have hI2 : ∫⁻ x in Ω, ∫⁻ y in Ω, K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ ≤
      2 ^ Module.finrank ℝ E * T := by
    rw [lintegral_lintegral_swap h2.aemeasurable]
    simpa only [add_comm] using hI1
  calc (2 : ℝ≥0∞) ^ (n + s * p.toReal) * T
      = ∫⁻ x in Ω, ∫⁻ y in Ω, 2 ^ (n + s * p.toReal) * K x y ∂μ ∂μ := by
        simp_rw [T, lintegral_const_mul' _ _ hAt]
    _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, (K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
          K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ∂μ ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ rpow_mul_indKernel_le_midpoint hsp x y
    _ ≤ 2 ^ Module.finrank ℝ E * T + 2 ^ Module.finrank ℝ E * T := by
        rw [lintegral_congr fun x ↦ lintegral_add_left (measurable_indKernel_midpoint hB x) _,
          lintegral_add_left h1.lintegral_prod_right']
        exact add_le_add hI1 hI2
    _ = 2 ^ (n + 1) * T := by
        rw [← two_mul, ← mul_assoc, ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
          ENNReal.rpow_one, ENNReal.rpow_natCast, mul_comm (2 : ℝ≥0∞)]

/-- **Indicators are a.e. constant when `s p > 1`.** If `Ω` is convex and measurable, `B` is
measurable and `[1_B]_{W^{s,p}(Ω)} < ∞` with `s p > 1`, then `B` either has null intersection with
`Ω` or contains almost all of `Ω`. -/
theorem measure_inter_eq_zero_or_measure_diff_eq_zero_of_fracDiffENorm_lt_top
    (hsp : 1 < s * p.toReal) (hΩm : MeasurableSet Ω) (hΩ : Convex ℝ Ω) (hB : MeasurableSet B)
    (h : fracDiffENorm μ Ω p s (B.indicator (1 : E → ℝ)) ≠ ⊤) :
    μ (Ω ∩ B) = 0 ∨ μ (Ω \ B) = 0 := by
  have hpr : 0 < p.toReal := by
    refine ENNReal.toReal_nonneg.lt_of_ne fun h' ↦ ?_
    rw [← h', mul_zero] at hsp
    linarith
  have hp0 : p ≠ 0 := (ENNReal.toReal_pos_iff.1 hpr).1.ne'
  have hp : p ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hpr).2.ne
  have hz : fracDiffENorm μ Ω p s (B.indicator (1 : E → ℝ)) = 0 := by
    by_contra h0
    have hle := rpow_mul_lintegral_indKernel_le (μ := μ) (one_pos.trans hsp).le hΩm hΩ hB
    rw [← fracDiffENorm_indicator_rpow hp0 hp hB, ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) h).ne' (by finiteness)] at hle
    exact hle.not_gt (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      (by linarith))
  rw [fracDiffENorm_eq_zero_iff hp0] at hz
  have hsub : B ×ˢ Bᶜ ⊆ {z : E × E | B.indicator (1 : E → ℝ) z.1 ≠ B.indicator 1 z.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
  have h0 := measure_mono_null hsub (ae_iff.1 hz)
  rwa [Measure.prod_prod, Measure.restrict_apply hB, Measure.restrict_apply hB.compl,
    mul_eq_zero, Set.inter_comm, Set.inter_comm Bᶜ, ← Set.sdiff_eq] at h0

/-- `[1_B]_{W^{s,p}(Ω)} = ∞` when `s p > 1`, `Ω` is convex and `B` splits `Ω` into two parts of
positive measure. -/
theorem fracDiffENorm_indicator_eq_top (hsp : 1 < s * p.toReal) (hΩm : MeasurableSet Ω)
    (hΩ : Convex ℝ Ω) (hB : MeasurableSet B) (h₁ : μ (Ω ∩ B) ≠ 0) (h₂ : μ (Ω \ B) ≠ 0) :
    fracDiffENorm μ Ω p s (B.indicator (1 : E → ℝ)) = ⊤ := by
  by_contra h
  rcases measure_inter_eq_zero_or_measure_diff_eq_zero_of_fracDiffENorm_lt_top hsp hΩm hΩ hB
    (lt_top_iff_ne_top.2 h).ne with h' | h'
  exacts [h₁ h', h₂ h']

/-- **No function a.e. equal to a splitting indicator has finite seminorm** (`s p > 1`, `Ω`
convex): if `g = 1_B` a.e. on `Ω` and `B` splits `Ω`, then `[g]_{W^{s,p}(Ω)} = ∞`. -/
theorem fracDiffENorm_eq_top_of_ae_eq_indicator (hsp : 1 < s * p.toReal)
    (hΩm : MeasurableSet Ω) (hΩ : Convex ℝ Ω) (hB : MeasurableSet B) (h₁ : μ (Ω ∩ B) ≠ 0)
    (h₂ : μ (Ω \ B) ≠ 0) {g : E → ℝ} (hg : g =ᵐ[μ.restrict Ω] B.indicator (1 : E → ℝ)) :
    fracDiffENorm μ Ω p s g = ⊤ := by
  rw [fracDiffENorm_congr_ae hg, fracDiffENorm_indicator_eq_top hsp hΩm hΩ hB h₁ h₂]

/-- **`1_B ∉ W^{s,p}(Ω)` for `s p > 1`**, `s < 1` (for `p = 2`: `1_B ∉ Hˢ(Ω)` for
`1/2 < s < 1`): on a convex open set `Ω`, no `g` which agrees a.e. on `Ω` with the indicator of a
set splitting `Ω` lies in `W^{s,p}(Ω)`. -/
theorem not_memWsp_of_ae_eq_indicator {Ω : Opens E} (hs : s < 1) (hsp : 1 < s * p.toReal)
    (hΩ : Convex ℝ (Ω : Set E)) (hB : MeasurableSet B) (h₁ : μ (Ω ∩ B) ≠ 0)
    (h₂ : μ (Ω \ B) ≠ 0) {g : E → ℝ} (hg : g =ᵐ[μ.restrict Ω] B.indicator (1 : E → ℝ)) :
    ¬ MemWsp μ Ω p s g := by
  intro h
  have hs0 : 0 < s := pos_of_mul_pos_left (one_pos.trans hsp) ENNReal.toReal_nonneg
  have hfr : Int.fract s = s := Int.fract_eq_self.2 ⟨hs0.le, hs⟩
  have h' := h.2 (hfr.symm ▸ hs0.ne')
  rw [hfr] at h'
  revert h'
  rw [Nat.floor_eq_zero.2 hs, imp_false, not_lt, top_le_iff,
    ← fracDiffENorm_eq_top_of_ae_eq_indicator hsp Ω.isOpen.measurableSet hΩ hB h₁ h₂ hg]
  simpa using fracDiffENorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E ℝ).symm g

end Indicator

/-! ### The fractional Poincaré inequality -/

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω : Set E} {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

variable [SFinite μ]

/-- **Fractional Poincaré inequality for integrable functions** on a set of finite positive measure
and diameter at most `D`, for any measure `μ`, values in a Banach space, `1 ≤ p < ∞` and
`s + n/p ≥ 0`: `‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ D^{s + n/p} μ(Ω)^{-1/p} [u]_{W^{s,p}(Ω)}`. In particular
`u ∈ Lᵖ(Ω)` if `[u]_{W^{s,p}(Ω)} < ∞`. -/
theorem eLpNorm_sub_average_le_of_integrableOn (hΩ : MeasurableSet Ω) (hΩ0 : μ Ω ≠ 0)
    (hΩt : μ Ω ≠ ⊤)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs : 0 ≤ s + n * p⁻¹.toReal) {D : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {u : E → F} (hu : IntegrableOn u Ω μ) :
    eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal D ^ (s + n * p⁻¹.toReal) * μ Ω ^ (-p⁻¹.toReal) * fracDiffENorm μ Ω p s u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm : AEStronglyMeasurable u (μ.restrict Ω) := hu.aestronglyMeasurable
  have hpinv : (s + n * p⁻¹.toReal) * p.toReal = n + s * p.toReal := by
    rw [ENNReal.toReal_inv]; field_simp; ring
  have he : 0 ≤ n + s * p.toReal := hpinv ▸ mul_nonneg hs hq.le
  rw [eLpNorm_le_iff_lintegral_rpow_le (f := fun x ↦ u x - ⨍ y in Ω, u y ∂μ)
    (hm.sub aestronglyMeasurable_const) hp0 hp, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hpinv, ENNReal.toReal_inv, neg_mul,
    inv_mul_cancel₀ hq.ne', ENNReal.rpow_neg_one, mul_comm (_ ^ _) (μ Ω)⁻¹,
    fracDiffENorm_rpow_eq_lintegral hp0 hp hm,
    ← lintegral_const_mul' _ _ (by finiteness)]
  exact setLIntegral_mono' hΩ fun x hx ↦ enorm_sub_setAverage_rpow_le_mul_lintegral hp1 hp he
    hΩ subset_rfl hΩ0 hΩt
    hu (hD x hx)

/-- **Integrable functions with finite Gagliardo seminorm are in `Lᵖ`**: on a set `Ω` of finite
measure and finite diameter, `u ∈ L¹(Ω)` and `[u]_{W^{s,p}(Ω)} < ∞` give `u ∈ Lᵖ(Ω)`, `1 ≤ p < ∞`,
`s + n/p ≥ 0`. -/
theorem memLp_of_integrableOn_of_fracDiffENorm_lt_top (hΩ : MeasurableSet Ω) (hΩt : μ Ω ≠ ⊤)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs : 0 ≤ s + n * p⁻¹.toReal) {D : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {u : E → F} (hu : IntegrableOn u Ω μ)
    (h : fracDiffENorm μ Ω p s u < ⊤) : MemLp u p (μ.restrict Ω) := by
  have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩt
  rcases eq_or_ne (μ Ω) 0 with hΩ0 | hΩ0
  · simp [Measure.restrict_eq_zero.2 hΩ0]
  have hm : MemLp (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').2
      ((eLpNorm_sub_average_le_of_integrableOn hΩ hΩ0 hΩt hp1 hp hs hD hu).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness)
          (ENNReal.rpow_ne_top_of_ne_zero hΩ0 hΩt).lt_top) h))
  simpa [Function.comp_def, Pi.add_def] using hm.add (memLp_const (⨍ y in Ω, u y ∂μ))

/-- **Fractional Poincaré inequality** on a set of finite positive measure and diameter at most
`D`, for any measure `μ`, values in a Banach space, `1 ≤ p < ∞` and `s + n/p ≥ 0`:
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ D^{s + n/p} μ(Ω)^{-1/p} [u]_{W^{s,p}(Ω)}`. -/
theorem eLpNorm_sub_average_le (hΩ : MeasurableSet Ω) (hΩ0 : μ Ω ≠ 0) (hΩt : μ Ω ≠ ⊤)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs : 0 ≤ s + n * p⁻¹.toReal) {D : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {u : E → F} (hu : MemLp u p (μ.restrict Ω)) :
    eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal D ^ (s + n * p⁻¹.toReal) * μ Ω ^ (-p⁻¹.toReal) * fracDiffENorm μ Ω p s u :=
  eLpNorm_sub_average_le_of_integrableOn hΩ hΩ0 hΩt hp1 hp hs hD
    (hu.integrableOn_of_subset hp1 subset_rfl hΩt)

end Poincare

end PDEResLib
