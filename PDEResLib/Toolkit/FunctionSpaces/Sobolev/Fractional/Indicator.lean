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
  congr 1
  rw [abs_of_pos (by positivity), one_div, inv_pow, inv_inv, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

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
/-- The midpoint bound `K(x, y) ≤ 2^{-(n + sp)} (K(x, m) + K(y, m))`, `m = (x + y)/2`. -/
private theorem indKernel_le_midpoint (hsp : 0 ≤ s * p.toReal) (x y : E) :
    indKernel s p B x y ≤ ((2 : ℝ≥0∞) ^ (n + s * p.toReal))⁻¹ *
      (indKernel s p B x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
        indKernel s p B y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
  set m := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  set c : ℝ := n + s * p.toReal
  have hc : 0 ≤ c := by positivity
  set u := B.indicator (1 : E → ℝ)
  have hxm : ‖x - y‖ₑ = 2 * ‖x - m‖ₑ := by
    rw [show x - y = (2 : ℝ) • (x - m) by simp only [m]; module, eNorm_smul,
      Real.eNorm_eq_ofReal (by norm_num), ENNReal.ofReal_ofNat]
  have hym : ‖y - m‖ₑ = ‖x - m‖ₑ := by
    rw [show y - m = -(x - m) by simp only [m]; module, eNorm_neg]
  set A := (2 : ℝ≥0∞) ^ c
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc (by norm_num)
  have hρ : ‖x - y‖ₑ ^ c = A * ‖x - m‖ₑ ^ c := by
    rw [hxm, ENNReal.mul_rpow_of_nonneg _ _ hc]
  have htri : ‖u x - u y‖ₑ ≤ ‖u x - u m‖ₑ + ‖u y - u m‖ₑ := by
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, edist_comm (u y)]
    exact edist_triangle _ _ _
  calc indKernel s p B x y = ‖u x - u y‖ₑ / (A * ‖x - m‖ₑ ^ c) := by
        rw [indKernel, ← hρ]
    _ ≤ (‖u x - u m‖ₑ + ‖u y - u m‖ₑ) / (A * ‖x - m‖ₑ ^ c) := by gcongr
    _ = A⁻¹ * (‖u x - u m‖ₑ / ‖x - m‖ₑ ^ c + ‖u y - u m‖ₑ / ‖y - m‖ₑ ^ c) := by
        rw [hym, ← ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt)]
        ring
    _ = _ := rfl

/-- The halving inequality `2^{n + sp} T ≤ 2^{n + 1} T` for the Gagliardo integral `T` of an
indicator on a convex set. -/
private theorem rpow_mul_lintegral_indKernel_le (hsp : 0 ≤ s * p.toReal) (hΩm : MeasurableSet Ω)
    (hΩ : Convex ℝ Ω) (hB : MeasurableSet B) :
    (2 : ℝ≥0∞) ^ (n + s * p.toReal) * ∫⁻ x in Ω, ∫⁻ y in Ω, indKernel s p B x y ∂μ ∂μ ≤
      (2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ x in Ω, ∫⁻ y in Ω, indKernel s p B x y ∂μ ∂μ := by
  set K := indKernel s p B
  set T := ∫⁻ x in Ω, ∫⁻ y in Ω, K x y ∂μ ∂μ
  set A := (2 : ℝ≥0∞) ^ (n + s * p.toReal)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hKm : Measurable fun z : E × E ↦ K z.1 z.2 := measurable_indKernel hB
  have hM : Measurable fun z : E × E ↦ (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2 := by fun_prop
  have h1 : Measurable fun z : E × E ↦ K z.1 ((1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2) :=
    hKm.comp (g := fun z : E × E ↦ K z.1 z.2)
      (f := fun z : E × E ↦ (z.1, (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2))
      (measurable_fst.prodMk hM)
  have h2 : Measurable fun z : E × E ↦ K z.2 ((1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2) :=
    hKm.comp (g := fun z : E × E ↦ K z.1 z.2)
      (f := fun z : E × E ↦ (z.2, (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2))
      (measurable_snd.prodMk hM)
  -- each half: integrate `y ↦ K(x, m)` first, with the halving change of variables
  have hI1 : ∫⁻ x in Ω, ∫⁻ y in Ω, K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ ≤
      2 ^ Module.finrank ℝ E * T := by
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ
        ≤ ∫⁻ x in Ω, 2 ^ Module.finrank ℝ E * ∫⁻ m in Ω, K x m ∂μ ∂μ :=
          setLIntegral_mono' hΩm fun x hx ↦ setLIntegral_comp_midpoint_le hΩm hΩ hx (K x)
      _ = _ := lintegral_const_mul' _ _ (by simp)
  have hI2 : ∫⁻ x in Ω, ∫⁻ y in Ω, K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ ≤
      2 ^ Module.finrank ℝ E * T := by
    rw [lintegral_lintegral_swap h2.aemeasurable]
    refine le_of_eq_of_le (lintegral_congr fun a ↦ lintegral_congr fun b ↦ ?_) hI1
    rw [add_comm]
  have hinner : ∀ x, ∫⁻ y in Ω, A⁻¹ * (K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
      K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ∂μ =
      A⁻¹ * ((∫⁻ y in Ω, K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ) +
        ∫⁻ y in Ω, K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ) := fun x ↦ by
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hA0),
      lintegral_add_left (measurable_indKernel_midpoint hB x)]
  have hT : T ≤ A⁻¹ * (2 ^ Module.finrank ℝ E * T + 2 ^ Module.finrank ℝ E * T) := by
    calc T ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, A⁻¹ * (K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) +
          K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ∂μ ∂μ :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ indKernel_le_midpoint hsp x y
      _ = A⁻¹ * ((∫⁻ x in Ω, ∫⁻ y in Ω, K x ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ) +
          ∫⁻ x in Ω, ∫⁻ y in Ω, K y ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∂μ ∂μ) := by
          rw [lintegral_congr fun x ↦ hinner x,
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hA0),
            lintegral_add_left h1.lintegral_prod_right']
      _ ≤ _ := by gcongr
  calc A * T ≤ A * (A⁻¹ * (2 ^ Module.finrank ℝ E * T + 2 ^ Module.finrank ℝ E * T)) := by
        gcongr
    _ = 2 ^ (n + 1) * T := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 hAt, one_mul, ← two_mul, ← mul_assoc,
          ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one,
          ENNReal.rpow_natCast, mul_comm (2 : ℝ≥0∞)]

/-- **Indicators are a.e. constant when `s p > 1`.** If `Ω` is convex and measurable, `B` is
measurable and `[1_B]_{W^{s,p}(Ω)} < ∞` with `s p > 1`, then `B` either has null intersection with
`Ω` or contains almost all of `Ω`. -/
theorem measure_inter_eq_zero_or_measure_diff_eq_zero_of_fracDiffENorm_lt_top
    (hsp : 1 < s * p.toReal) (hΩm : MeasurableSet Ω) (hΩ : Convex ℝ Ω) (hB : MeasurableSet B)
    (h : fracDiffENorm μ Ω p s (B.indicator (1 : E → ℝ)) ≠ ⊤) :
    μ (Ω ∩ B) = 0 ∨ μ (Ω \ B) = 0 := by
  have hpr : 0 < p.toReal := by
    rcases (ENNReal.toReal_nonneg (a := p)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hsp
      norm_num at hsp
  have hp0 : p ≠ 0 := fun h' ↦ by simp [h'] at hpr
  have hp : p ≠ ⊤ := fun h' ↦ by simp [h'] at hpr
  set T := ∫⁻ x in Ω, ∫⁻ y in Ω, indKernel s p B x y ∂μ ∂μ with hT
  have hTtop : T ≠ ⊤ := by
    rw [hT, ← fracDiffENorm_indicator_rpow hp0 hp hB]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg h
  -- `T < ∞` and `2^{n + sp} T ≤ 2^{n + 1} T` force `T = 0`
  have hT0 : T = 0 := by
    by_contra hT0
    have hle := (ENNReal.mul_le_mul_iff_left hT0 hTtop).1
      (rpow_mul_lintegral_indKernel_le (μ := μ) (by linarith) hΩm hΩ hB)
    have hlt : (2 : ℝ≥0∞) ^ (n + 1) < 2 ^ (n + s * p.toReal) :=
      ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by linarith)
    exact hle.not_gt hlt
  -- hence `1_B x = 1_B y` for a.e. `(x, y) ∈ Ω × Ω`
  have hu : Measurable (B.indicator (1 : E → ℝ)) := measurable_const.indicator hB
  have hz : fracDiffENorm μ Ω p s (B.indicator (1 : E → ℝ)) = 0 := by
    have h0 := fracDiffENorm_indicator_rpow (μ := μ) (Ω := Ω) (s := s) hp0 hp hB
    rw [← hT, hT0, ENNReal.rpow_eq_zero_iff] at h0
    rcases h0 with ⟨h0, -⟩ | ⟨-, h0⟩
    · exact h0
    · exact absurd h0 hpr.not_gt
  rw [fracDiffENorm_eq_zero_iff hp0] at hz
  have hsub : B ×ˢ Bᶜ ⊆ {z : E × E | B.indicator (1 : E → ℝ) z.1 ≠ B.indicator 1 z.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
  have h0 := measure_mono_null hsub (ae_iff.1 hz)
  rw [Measure.prod_prod, Measure.restrict_apply hB, Measure.restrict_apply hB.compl,
    mul_eq_zero, Set.inter_comm, Set.inter_comm Bᶜ, ← Set.sdiff_eq] at h0
  exact h0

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
  have hs0 : 0 < s := by
    by_contra h'
    have : s * p.toReal ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h') ENNReal.toReal_nonneg
    linarith
  have hfl : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 hs
  have hfr : Int.fract s = s := Int.fract_eq_self.2 ⟨hs0.le, hs⟩
  have h' := h.2 (hfr.symm ▸ hs0.ne')
  rw [hfr] at h'
  revert h'
  rw [hfl, imp_false, not_lt, top_le_iff]
  rw [← fracDiffENorm_eq_top_of_ae_eq_indicator hsp Ω.isOpen.measurableSet hΩ hB h₁ h₂ hg]
  rw [weakIteratedFDeriv_zero]
  exact fracDiffENorm_linearIsometryEquiv_comp (continuousMultilinearCurryFin0 ℝ E ℝ).symm g

end Indicator

/-! ### The fractional Poincaré inequality -/

section Poincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {Ω : Set E} {p : ℝ≥0∞} {s : ℝ}

local notation "n" => (Module.finrank ℝ E : ℝ)

variable [SFinite μ]

/-- **Fractional Poincaré inequality** on a set of finite positive measure and diameter at most
`D`, for any measure `μ`, values in a Banach space, `1 ≤ p < ∞` and `s + n/p ≥ 0`:
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} ≤ D^{s + n/p} μ(Ω)^{-1/p} [u]_{W^{s,p}(Ω)}`. -/
theorem eLpNorm_sub_average_le (hΩ : MeasurableSet Ω) (hΩ0 : μ Ω ≠ 0) (hΩt : μ Ω ≠ ⊤)
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hs : 0 ≤ s + n * p⁻¹.toReal) {D : ℝ}
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {u : E → F} (hu : MemLp u p (μ.restrict Ω)) :
    eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) p (μ.restrict Ω) ≤
      ENNReal.ofReal D ^ (s + n * p⁻¹.toReal) * μ Ω ^ (-p⁻¹.toReal) * fracDiffENorm μ Ω p s u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpinv : p⁻¹.toReal = 1 / p.toReal := by rw [ENNReal.toReal_inv, one_div]
  have hc : 0 ≤ n + s * p.toReal := by
    have := mul_nonneg hs hq.le
    rwa [add_mul, hpinv, mul_assoc, one_div_mul_cancel hq.ne', mul_one, add_comm] at this
  set C := ENNReal.ofReal D ^ (n + s * p.toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc ENNReal.ofReal_ne_top
  have hui : IntegrableOn u Ω μ := by
    have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩt
    exact hu.integrable hp1
  have hpt : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖u x - u y‖ₑ ^ p.toReal ≤
      C * (‖u x - u y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal)) := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · simp [ENNReal.zero_rpow_of_pos hq]
    have hb0 : ‖x - y‖ₑ ^ (n + s * p.toReal) ≠ 0 :=
      (ENNReal.rpow_pos (eNorm_pos.2 (sub_ne_zero.2 hne)) eNorm_ne_top).ne'
    have hbt : ‖x - y‖ₑ ^ (n + s * p.toReal) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hc eNorm_ne_top
    calc ‖u x - u y‖ₑ ^ p.toReal = ‖x - y‖ₑ ^ (n + s * p.toReal) *
          (‖u x - u y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal)) :=
          (ENNReal.mul_div_cancel hb0 hbt).symm
      _ ≤ _ := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hD x hx y hy)) hc
  have key : ∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p.toReal ∂μ ≤
      (μ Ω)⁻¹ * (C * fracDiffENorm μ Ω p s u ^ p.toReal) := by
    calc ∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ x in Ω, (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p.toReal ∂μ ∂μ :=
          lintegral_mono fun x ↦
            enorm_const_sub_setAverage_rpow_le hΩ0 hΩt hui hp1 hp (u x)
      _ = (μ Ω)⁻¹ * ∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p.toReal ∂μ ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hΩ0)
      _ ≤ (μ Ω)⁻¹ * ∫⁻ x in Ω, ∫⁻ y in Ω, C *
            (‖u x - u y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ (n + s * p.toReal)) ∂μ ∂μ := by
          exact mul_le_mul_of_nonneg_left (setLIntegral_mono' hΩ fun x hx ↦
            setLIntegral_mono' hΩ fun y hy ↦ hpt x hx y hy) zero_le
      _ = (μ Ω)⁻¹ * (C * fracDiffENorm μ Ω p s u ^ p.toReal) := by
          simp_rw [lintegral_const_mul' _ _ hC]
          rw [fracDiffENorm_rpow_eq_lintegral hp0 hp hu.aestronglyMeasurable]
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hΩ0
  have hD0 : 0 ≤ D := (norm_nonneg _).trans ((sub_self x₀).symm ▸ hD x₀ hx₀ x₀ hx₀)
  have hm : AEStronglyMeasurable (fun x ↦ u x - ⨍ y in Ω, u y ∂μ) (μ.restrict Ω) :=
    hu.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm]
  calc (∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ ((μ Ω)⁻¹ * (C * fracDiffENorm μ Ω p s u ^ p.toReal)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
          hpinv]
        have e : (n + s * p.toReal) * (1 / p.toReal) = s + n * (1 / p.toReal) := by
          field_simp
          ring
        rw [e, neg_one_mul]
        ring

end Poincare

end PDEResLib
