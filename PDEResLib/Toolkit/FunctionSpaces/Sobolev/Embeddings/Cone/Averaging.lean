import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.FunctionalInequalities.Elementary

/-!
# Cone averages and the dyadic cone-averaging estimate

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, and `F` a real Banach space. Fix an axis vector `c`, a radius `r > 0` and a height `h > 0`.
For `ρ > 0` the **averaging ball** is `coneBall c r ρ = ball (ρ c) (ρ r) = ρ • ball c r`, and the
**cone average** of `g : E → F` is
`A_ρ g (x) = ⨍_{y ∈ coneBall c r ρ} g (x + y) dμ(y)` (`PDEResLib.coneAverage`).
For `0 < ρ < h` the ball `x + coneBall c r ρ` lies in the cone `finiteCone x c h r`. On a set `A`
of vertices whose cones lie in `U`, the averages only see values of `g` on `U`.

The averages are controlled by three estimates (with `1 ≤ p < ∞`):
* (a) `‖A_ρ g (x)‖ ≤ μ(B_ρ)^{-1/p} ‖g‖_{Lᵖ(U)}` (Jensen);
* (b) `‖g - A_ρ g‖_{Lᵖ(A)} ≤ K` if every translation by `y ∈ B_ρ` changes `g` by at most `K`
  in `Lᵖ(A)` (Jensen and Tonelli);
* (c) `‖A_{ρ/2} g (x) - A_ρ g (x)‖ ≤ (μ(B_{ρ/2})⁻¹ μ(B_ρ)⁻¹ μ(B_{2ρ(‖c‖+r)}))^{1/p} K` if the
  translations by every `k` change `g` by at most `K` in `Lᵖ` of the set of points `z` with
  `z - x ∈ B_{ρ/2}`, `z - x + k ∈ B_ρ` (two applications of Jensen, the substitution
  `y = y' + k` and Tonelli).

Interpolating `‖T‖_{L^q} ≤ ‖T‖_∞^{1-p/q} ‖T‖_{Lᵖ}^{p/q}` for the dyadic increments
`T_j = A_{ρ_{j+1}} g - A_{ρ_j} g`, `ρ_j = (h/4) 2^{-j}`, gives
`‖T_j‖_{L^q(A)} ≲ ρ_j^{s - n/p + n/q} G` when the translation estimates hold with the factor
`ρˢ G`. The exponent is positive iff `1/p - s/n < 1/q`, so the increments are summable, and
`A_{ρ_j} g → g` in `Lᵖ(A)` by (b). This proves the abstract embedding
`exists_eLpNorm_restrict_le_of_translation`:
`‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + G)`, `p ≤ q ≤ ∞`, with `C` depending only on
`μ, c, r, h, p, q, s` (not on `U`, `A`, `g`). The case `q = ∞` (the `L^∞` bound, for `s p > n`)
is included.

## Main definitions

* `PDEResLib.coneBall c r ρ`: the averaging ball `ball (ρ • c) (ρ * r)`.
* `PDEResLib.coneAverage μ g c r ρ x`: the cone average.

## Main results

* (a) `enorm_coneAverage_rpow_le`, `enorm_coneAverage_le`; (b) `lintegral_sub_coneAverage_rpow_le`,
  `eLpNorm_sub_coneAverage_le`; (c) `enorm_coneAverage_half_sub_rpow_le`,
  `enorm_coneAverage_half_sub_le`.
* `PDEResLib.eLpNorm_restrict_le_of_forall_enorm_le`: interpolation between a pointwise and an
  `Lᵖ` bound, `p ≤ q ≤ ∞`.
* `PDEResLib.eLpNorm_le_of_tendstoInMeasure_of_dyadic`: summation of geometrically decaying
  increments and lower semicontinuity of the `L^q` norm.
* `PDEResLib.exists_eLpNorm_restrict_le_of_dyadic_approximation`: interpolation of dyadic
  approximations, on any measure space.
* `PDEResLib.setLIntegral_setLIntegral_eq_lintegral_translation`: the substitution `y = z + k`,
  `∫_S ∫_T Φ(z, y) = ∫_k ∫_{S ∩ (T - k)} Φ(z, z + k)`.
* `PDEResLib.exists_eLpNorm_restrict_le_of_forall_axis`: estimates for cones with a fixed axis
  imply estimates under the cone condition, with one constant.
* `PDEResLib.exists_eLpNorm_restrict_le_of_translation`: **the dyadic cone-averaging estimate**
  for any function with cone-adapted translation estimates of order `s`.

Auxiliary: `measure_ball_eq_ofReal`, `measure_coneBall`, `measureReal_ball_one_pos`,
`measure_coneBall_ne_zero`, `measure_coneBall_ne_top`, `isOpen_coneBall`,
`inv_smul_mem_ball_of_mem_coneBall`, `add_mem_finiteCone_of_mem_coneBall`,
`norm_lt_of_mem_coneBall`, `stronglyMeasurable_coneAverage`, `integrableOn_comp_add_of_memLp`,
`eLpNorm_le_iff_lintegral_rpow_le`,
`ofReal_mul_rpow_mul_ofReal_mul_rpow`, `le_rpow_one_div_mul_of_rpow_le`.

## Implementation notes

* The translation hypothesis of the abstract estimate only asks for sets `S` whose points `z`
  lie, together with `z + k`, in one closed cone `{x} ∪ finiteCone x c (2ρ) r` with `x ∈ A`.
  For `W^{1,p}` this gives the segment `[z, z + k]` inside `U` by convexity of the closed cone
  (`AveragingLp.lean`). For fractional Sobolev functions the hypothesis is to be derived
  from a ball-averaging translation estimate (the order `s` is then the order of
  differentiability).
* `g` is only assumed in `Lᵖ(U)`. It is replaced by a strongly measurable representative, which
  makes the averages strongly measurable and the integrands jointly measurable (Tonelli).
* Everything is basis-free: the cones and balls are those of the norm of `E`.
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Averaging balls -/

/-- The averaging ball at scale `ρ`: `ball (ρ • c) (ρ * r)`, that is `ρ • ball c r` for `ρ > 0`. -/
def coneBall (c : E) (r ρ : ℝ) : Set E :=
  ball (ρ • c) (ρ * r)

/-- Averaging balls are open. -/
theorem isOpen_coneBall (c : E) (r ρ : ℝ) : IsOpen (coneBall c r ρ) :=
  isOpen_ball

/-- A point of `coneBall c r ρ` is `ρ • b` with `b ∈ ball c r`. -/
theorem inv_smul_mem_ball_of_mem_coneBall {c y : E} {r ρ : ℝ} (hρ : 0 < ρ)
    (hy : y ∈ coneBall c r ρ) : ρ⁻¹ • y ∈ ball c r := by
  rw [coneBall, mem_ball, dist_eq_norm] at hy
  rw [mem_ball, dist_eq_norm]
  have e : ρ⁻¹ • y - c = ρ⁻¹ • (y - ρ • c) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_lt_iff₀ hρ]
  exact hy

/-- `x + coneBall c r ρ` lies in the cone `finiteCone x c h r` for `0 < ρ < h`. -/
theorem add_mem_finiteCone_of_mem_coneBall {c x y : E} {r ρ h : ℝ} (hρ : 0 < ρ) (hρh : ρ < h)
    (hy : y ∈ coneBall c r ρ) : x + y ∈ finiteCone x c h r := by
  refine ⟨ρ, ⟨hρ, hρh⟩, ρ⁻¹ • y, inv_smul_mem_ball_of_mem_coneBall hρ hy, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

/-- Points of `coneBall c r ρ` have norm `< ρ (‖c‖ + r)`. -/
theorem norm_lt_of_mem_coneBall {c y : E} {r ρ : ℝ} (hρ : 0 ≤ ρ) (hy : y ∈ coneBall c r ρ) :
    ‖y‖ < ρ * (‖c‖ + r) := by
  rw [coneBall, mem_ball, dist_eq_norm] at hy
  calc ‖y‖ = ‖(y - ρ • c) + ρ • c‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - ρ • c‖ + ‖ρ • c‖ := norm_add_le _ _
    _ < ρ * r + ρ * ‖c‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρ]; linarith
    _ = ρ * (‖c‖ + r) := by ring

/-- A translation which maps a point of `coneBall c r (ρ / 2)` into `coneBall c r ρ` has norm
`< 2ρ (‖c‖ + r)`. -/
theorem norm_lt_of_add_mem_coneBall {c y k : E} {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
    (hy : y ∈ coneBall c r (ρ / 2)) (hk : y + k ∈ coneBall c r ρ) : ‖k‖ < 2 * ρ * (‖c‖ + r) := by
  have h₁ := norm_lt_of_mem_coneBall (half_pos hρ).le hy
  have h₂ := norm_lt_of_mem_coneBall hρ.le hk
  have h₃ : ‖k‖ ≤ ‖y + k‖ + ‖y‖ := by simpa using norm_sub_le (y + k) y
  have : 0 ≤ ρ * (‖c‖ + r) := by positivity
  linarith

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The measure of a ball: `μ (ball x R) = μ(B₁) Rⁿ` for `R > 0`. -/
theorem measure_ball_eq_ofReal (x : E) {R : ℝ} (hR : 0 < R) :
    μ (ball x R) = ENNReal.ofReal (μ.real (ball (0 : E) 1) * R ^ finrank ℝ E) := by
  rw [Measure.addHaar_ball_of_pos μ _ hR, mul_comm, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal measure_ball_lt_top.ne]

/-- The measure of an averaging ball: `μ (coneBall c r ρ) = μ(B₁) (ρ r)ⁿ`. -/
theorem measure_coneBall (c : E) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    μ (coneBall c r ρ) =
      ENNReal.ofReal (μ.real (ball (0 : E) 1) * (ρ * r) ^ finrank ℝ E) :=
  measure_ball_eq_ofReal μ _ (mul_pos hρ hr)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The real number `μ(B₁)` is positive. -/
theorem measureReal_ball_one_pos [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] :
    0 < μ.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Averaging balls of positive scale have positive measure. -/
theorem measure_coneBall_ne_zero [μ.IsOpenPosMeasure] (c : E) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    μ (coneBall c r ρ) ≠ 0 :=
  (measure_ball_pos μ _ (mul_pos hρ hr)).ne'

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Averaging balls have finite measure. -/
theorem measure_coneBall_ne_top [IsFiniteMeasureOnCompacts μ]
    (c : E) (r ρ : ℝ) : μ (coneBall c r ρ) ≠ ⊤ :=
  measure_ball_lt_top.ne

end Measure

/-! ### Cone averages -/

section Average

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The **cone average** of `g` at scale `ρ` at the point `x`:
`⨍_{y ∈ ball (ρ c, ρ r)} g (x + y) dμ(y)`. For `x ∈ A` with `finiteCone x c h r ⊆ U` and
`0 < ρ < h`, it only involves values of `g` on the cone, hence on `U`. -/
def coneAverage (g : E → F) (c : E) (r ρ : ℝ) (x : E) : F :=
  ⨍ y in coneBall c r ρ, g (x + y) ∂μ

variable {μ}

omit [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- Cone averages of a strongly measurable function are strongly measurable. -/
theorem stronglyMeasurable_coneAverage [SigmaFinite μ]
    {g : E → F} (hg : StronglyMeasurable g) (c : E)
    (r ρ : ℝ) : StronglyMeasurable (coneAverage μ g c r ρ) := by
  have h : StronglyMeasurable fun p : E × E ↦ g (p.1 + p.2) := hg.comp_measurable measurable_add
  have := (h.integral_prod_right' (ν := μ.restrict (coneBall c r ρ))).const_smul
    (μ.real (coneBall c r ρ))⁻¹
  convert this using 1
  funext x
  simp only [PDEResLib.coneAverage, setAverage_eq, Pi.smul_apply]

omit [CompleteSpace F] in
/-- Functions which agree a.e. on `U` have the same cone average at `x` if
`x + coneBall c r ρ ⊆ U`. -/
theorem coneAverage_congr_ae {f g : E → F} {U : Set E} (hfg : f =ᵐ[μ.restrict U] g) {c x : E}
    {r ρ : ℝ} (hxU : ∀ y ∈ coneBall c r ρ, x + y ∈ U) :
    coneAverage μ f c r ρ x = coneAverage μ g c r ρ x := by
  have h := ae_eq_comp_add_right_restrict hfg fun y hy ↦ by rw [add_comm]; exact hxU y hy
  simp only [coneAverage, setAverage_eq, add_comm x]
  rw [integral_congr_ae h]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- A function in `Lᵖ(U)`, `1 ≤ p`, is integrable on `S` after translation by `x`, if `μ(S) < ∞`
and `x + S ⊆ U`. -/
theorem integrableOn_comp_add_of_memLp {g : E → F} {U S : Set E}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hgp : MemLp g p (μ.restrict U)) (hS : μ S ≠ ⊤) {x : E}
    (hxS : ∀ y ∈ S, x + y ∈ U) : IntegrableOn (fun y ↦ g (x + y)) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS
  refine MemLp.integrable hp1 ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').2
    (lt_of_le_of_lt ?_ hgp.eLpNorm_lt_top))
  have := eLpNorm_comp_add_right_restrict_le (μ := μ) g (A := S) (h := x)
    (fun y hy ↦ by rw [add_comm]; exact hxS y hy) p
  simpa only [add_comm _ x] using this

omit [CompleteSpace F] in
/-- Cone averages of a function which is a.e. strongly measurable on `U` are a.e. strongly
measurable on every measurable set `A` with `A + coneBall c r ρ ⊆ U`. -/
theorem aestronglyMeasurable_coneAverage {f : E → F} {U A : Set E}
    (hf : AEStronglyMeasurable f (μ.restrict U)) (hA : MeasurableSet A) {c : E} {r ρ : ℝ}
    (hAU : ∀ x ∈ A, ∀ y ∈ coneBall c r ρ, x + y ∈ U) :
    AEStronglyMeasurable (coneAverage μ f c r ρ) (μ.restrict A) :=
  (stronglyMeasurable_coneAverage hf.stronglyMeasurable_mk c r ρ).aestronglyMeasurable.congr <|
    (ae_restrict_mem hA).mono fun x hx ↦ (coneAverage_congr_ae hf.ae_eq_mk (hAU x hx)).symm

/-! ### The three basic estimates -/

/-- **(a) Pointwise bound**: if `x + coneBall c r ρ ⊆ U`, then
`‖A_ρ g (x)‖ᴾ ≤ μ(coneBall)⁻¹ ∫_U ‖g‖ᴾ` for `1 ≤ P`. -/
theorem enorm_coneAverage_rpow_le {g : E → F} {c : E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {U : Set E} {x : E} (hxU : ∀ y ∈ coneBall c r ρ, x + y ∈ U)
    (hi : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ) {P : ℝ} (hP : 1 ≤ P) :
    ‖coneAverage μ g c r ρ x‖ₑ ^ P ≤
      (μ (coneBall c r ρ))⁻¹ * ∫⁻ z in U, ‖g z‖ₑ ^ P ∂μ := by
  have h := enorm_setAverage_sub_rpow_le (measure_coneBall_ne_zero μ c hr hρ)
    (measure_coneBall_ne_top μ c r ρ) hi 0 hP
  simp only [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (setLIntegral_comp_add_left_le (μ := μ) (fun z ↦ ‖g z‖ₑ ^ P) x hxU) (by positivity))

/-- **(b) Approximation in `Lᵖ`**: if `x + coneBall c r ρ ⊆ U` for `x ∈ A` and every translation
by `y ∈ coneBall c r ρ` satisfies `∫_A ‖g (x + y) - g x‖ᴾ ≤ K`, then
`∫_A ‖g - A_ρ g‖ᴾ ≤ K`. -/
theorem lintegral_sub_coneAverage_rpow_le {g : E → F} (hg : StronglyMeasurable g) {c : E}
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {A : Set E} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ) {P : ℝ} (hP : 1 ≤ P)
    {K : ℝ≥0∞} (htr : ∀ y ∈ coneBall c r ρ, ∫⁻ x in A, ‖g (x + y) - g x‖ₑ ^ P ∂μ ≤ K) :
    ∫⁻ x in A, ‖g x - coneAverage μ g c r ρ x‖ₑ ^ P ∂μ ≤ K := by
  set B := coneBall c r ρ
  have hB0 := measure_coneBall_ne_zero μ c hr hρ
  have hBt := measure_coneBall_ne_top μ c r ρ
  have hΦ : Measurable (Function.uncurry fun x y ↦ ‖g (x + y) - g x‖ₑ ^ P) :=
    (((hg.comp_measurable measurable_add).sub (hg.comp_measurable measurable_fst)).eNorm).pow_const
      P
  calc ∫⁻ x in A, ‖g x - coneAverage μ g c r ρ x‖ₑ ^ P ∂μ
      ≤ ∫⁻ x in A, (μ B)⁻¹ * ∫⁻ y in B, ‖g (x + y) - g x‖ₑ ^ P ∂μ ∂μ := by
        refine setLIntegral_mono' hA fun x hx ↦ ?_
        rw [eNorm_sub_rev]
        exact enorm_setAverage_sub_rpow_le hB0 hBt (hi x hx) (g x) hP
    _ = (μ B)⁻¹ * ∫⁻ y in B, ∫⁻ x in A, ‖g (x + y) - g x‖ₑ ^ P ∂μ ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0),
          lintegral_lintegral_swap hΦ.aemeasurable]
    _ ≤ (μ B)⁻¹ * ∫⁻ _ in B, K ∂μ :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' (isOpen_coneBall c r ρ).measurableSet htr)
          (by positivity)
    _ = K := by
        rw [setLIntegral_const, ← mul_assoc, mul_comm _ K, mul_assoc,
          ENNReal.inv_mul_cancel hB0 hBt, mul_one]

omit [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F] in
/-- **Double integrals in terms of translations**:
`∫_{z ∈ S} ∫_{y ∈ T} Φ(z, y) = ∫_k ∫_{z ∈ S, z + k ∈ T} Φ(z, z + k)`. -/
theorem setLIntegral_setLIntegral_eq_lintegral_translation {Φ : E × E → ℝ≥0∞} (hΦ : Measurable Φ)
    {S T : Set E} (hT : MeasurableSet T) :
    ∫⁻ z in S, ∫⁻ y in T, Φ (z, y) ∂μ ∂μ =
      ∫⁻ k, ∫⁻ z in S ∩ (· + k) ⁻¹' T, Φ (z, z + k) ∂μ ∂μ := by
  have hm : Measurable fun q : E × E ↦ T.indicator (fun y ↦ Φ (q.1, y)) (q.1 + q.2) :=
    Measurable.ite (measurable_add hT) (hΦ.comp (measurable_fst.prodMk measurable_add))
      measurable_const
  calc _ = ∫⁻ z in S, ∫⁻ k, T.indicator (fun y ↦ Φ (z, y)) (z + k) ∂μ ∂μ :=
        lintegral_congr fun z ↦ by rw [lintegral_add_left_eq_self, lintegral_indicator hT]
    _ = ∫⁻ k, ∫⁻ z in S, ((· + k) ⁻¹' T).indicator (fun z ↦ Φ (z, z + k)) z ∂μ ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := lintegral_congr fun k ↦ by
        rw [setLIntegral_indicator (measurable_add_const k hT), inter_comm]

/-- **(c) Dyadic increments, pointwise**: if the translation estimate
`∫_{S_k} ‖g (z + k) - g z‖ᴾ ≤ K` holds on the sets
`S_k = {z | z - x ∈ coneBall c r (ρ/2), z - x + k ∈ coneBall c r ρ}` for every `k`, then
`‖A_{ρ/2} g (x) - A_ρ g (x)‖ᴾ ≤ μ(B_{ρ/2})⁻¹ μ(B_ρ)⁻¹ μ(ball 0 (2ρ(‖c‖ + r))) K`. -/
theorem enorm_coneAverage_half_sub_rpow_le {g : E → F} (hg : StronglyMeasurable g) {c : E}
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {x : E}
    (hi₁ : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r (ρ / 2)) μ)
    (hi₂ : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ) {P : ℝ} (hP : 1 ≤ P)
    {K : ℝ≥0∞} (htr : ∀ k : E, ∫⁻ z in {z | z - x ∈ coneBall c r (ρ / 2) ∧
      z - x + k ∈ coneBall c r ρ}, ‖g (z + k) - g z‖ₑ ^ P ∂μ ≤ K) :
    ‖coneAverage μ g c r (ρ / 2) x - coneAverage μ g c r ρ x‖ₑ ^ P ≤
      (μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ *
        (μ (ball (0 : E) (2 * ρ * (‖c‖ + r))) * K)) := by
  have hB'0 := measure_coneBall_ne_zero μ c hr (half_pos hρ)
  have hB0 := measure_coneBall_ne_zero μ c hr hρ
  -- two applications of Jensen's inequality
  have hJ : ‖coneAverage μ g c r (ρ / 2) x - coneAverage μ g c r ρ x‖ₑ ^ P ≤
      (μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ * ∫⁻ y' in coneBall c r (ρ / 2),
        ∫⁻ y in coneBall c r ρ, ‖g (x + y) - g (x + y')‖ₑ ^ P ∂μ ∂μ) := by
    refine (enorm_setAverage_sub_rpow_le hB'0 (measure_coneBall_ne_top μ c r _) hi₁ _ hP).trans ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)]
    gcongr with y'
    rw [eNorm_sub_rev]
    exact enorm_setAverage_sub_rpow_le hB0 (measure_coneBall_ne_top μ c r ρ) hi₂ _ hP
  refine hJ.trans ?_
  gcongr
  -- the substitution `y = y' + k`
  have hΦ : Measurable fun q : E × E ↦ ‖g (x + q.2) - g (x + q.1)‖ₑ ^ P :=
    ((hg.comp_measurable (measurable_snd.const_add x)).sub
      (hg.comp_measurable (measurable_fst.const_add x))).eNorm.pow_const P
  rw [setLIntegral_setLIntegral_eq_lintegral_translation hΦ (isOpen_coneBall c r ρ).measurableSet,
    mul_comm, ← lintegral_indicator_const measurableSet_ball K]
  refine lintegral_mono fun k ↦ ?_
  by_cases hk : k ∈ ball (0 : E) (2 * ρ * (‖c‖ + r))
  · rw [indicator_of_mem hk]
    simp only [← add_assoc]
    exact (setLIntegral_comp_add_left_le (fun z ↦ ‖g (z + k) - g z‖ₑ ^ P) x
      fun y hy ↦ by simpa using hy).trans (htr k)
  · have hS : coneBall c r (ρ / 2) ∩ (· + k) ⁻¹' coneBall c r ρ = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦
        hk (mem_ball_zero_iff.2 (norm_lt_of_add_mem_coneBall hr.le hρ hy.1 hy.2))
    simp [hS]

end Average

/-! ### Interpolation and exponent algebra -/

section Interpolation

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {F : Type*} [NormedAddCommGroup F]

/-- **Interpolation between a pointwise bound and an `Lᵖ` bound**: if `‖T‖ ≤ m` on `A` and
`p ≤ q ≤ ∞`, then `‖T‖_{L^q(A)} ≤ m^{1 - p/q} ‖T‖_{Lᵖ(A)}^{p/q}` (with `p/q = 0` for `q = ∞`). -/
theorem eLpNorm_restrict_le_of_forall_enorm_le {A : Set α} (hA : MeasurableSet A) {T : α → F}
    (hT : AEStronglyMeasurable T (ν.restrict A)) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hpq : p ≤ q) {m : ℝ≥0∞} (hm : ∀ x ∈ A, ‖T x‖ₑ ≤ m) :
    eLpNorm T q (ν.restrict A) ≤
      m ^ (1 - p.toReal / q.toReal) * eLpNorm T p (ν.restrict A) ^ (p.toReal / q.toReal) := by
  rcases eq_or_ne q ⊤ with rfl | hq
  · simp only [ENNReal.toReal_top, div_zero, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero,
      mul_one]
    rw [eLpNorm_exponent_top hT]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_restrict_of_forall_mem hA hm)
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hPQ : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hQ0 : 0 < q.toReal := hP0.trans_le hPQ
  have hq0 : q ≠ 0 := (ENNReal.toReal_pos_iff.1 hQ0).1.ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hT,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hT]
  calc (∫⁻ x in A, ‖T x‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal)
      ≤ (m ^ (q.toReal - p.toReal) * ∫⁻ x in A, ‖T x‖ₑ ^ p.toReal ∂ν) ^ (1 / q.toReal) := by
        gcongr
        rw [← lintegral_const_mul'' _ (hT.eNorm.pow_const _)]
        refine setLIntegral_mono' hA fun x hx ↦ ?_
        calc ‖T x‖ₑ ^ q.toReal = ‖T x‖ₑ ^ (q.toReal - p.toReal) * ‖T x‖ₑ ^ p.toReal := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hP0.le, sub_add_cancel]
          _ ≤ m ^ (q.toReal - p.toReal) * ‖T x‖ₑ ^ p.toReal := by
              gcongr
              exact hm x hx
    _ = m ^ (1 - p.toReal / q.toReal) *
          ((∫⁻ x in A, ‖T x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal)) ^ (p.toReal / q.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2
        · field_simp
        · field_simp

/-- If `‖T‖ ≤ m` on `A` and `p ≤ q ≤ ∞`, then `‖T‖_{L^q(A)} ≤ m + ‖T‖_{Lᵖ(A)}`. -/
theorem eLpNorm_restrict_le_add_of_forall_enorm_le {A : Set α} (hA : MeasurableSet A) {T : α → F}
    (hT : AEStronglyMeasurable T (ν.restrict A)) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hpq : p ≤ q) {m : ℝ≥0∞} (hm : ∀ x ∈ A, ‖T x‖ₑ ≤ m) :
    eLpNorm T q (ν.restrict A) ≤ m + eLpNorm T p (ν.restrict A) := by
  refine (eLpNorm_restrict_le_of_forall_enorm_le hA hT hp0 hp hpq hm).trans
    (rpow_mul_rpow_le_add _ _ (by positivity) ?_)
  rcases eq_or_ne q ⊤ with rfl | hq
  · simp
  · exact div_le_one_of_le₀ (ENNReal.toReal_mono hq hpq) ENNReal.toReal_nonneg

/-- `(a G)^{1-θ} (b G)^θ = a^{1-θ} b^θ G` for reals `a, b ≥ 0` and `0 ≤ θ ≤ 1`. -/
theorem ofReal_mul_rpow_mul_ofReal_mul_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (G : ℝ≥0∞)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (ENNReal.ofReal a * G) ^ (1 - θ) * (ENNReal.ofReal b * G) ^ θ =
      ENNReal.ofReal (a ^ (1 - θ) * b ^ θ) * G := by
  have h1 : 0 ≤ 1 - θ := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1, ENNReal.mul_rpow_of_nonneg _ _ hθ0,
    ENNReal.ofReal_rpow_of_nonneg ha h1, ENNReal.ofReal_rpow_of_nonneg hb hθ0,
    ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal (a ^ (1 - θ)) * G ^ (1 - θ) * (ENNReal.ofReal (b ^ θ) * G ^ θ)
      = ENNReal.ofReal (a ^ (1 - θ)) * ENNReal.ofReal (b ^ θ) * (G ^ (1 - θ) * G ^ θ) := by
        ring
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h1 hθ0, sub_add_cancel, ENNReal.rpow_one]

/-- **Summation of dyadic increments**: if `F j → g` in measure, `‖F 0‖_{L^q} ≤ K₀` and
`‖F (j+1) - F j‖_{L^q} ≤ c rʲ`, then `‖g‖_{L^q} ≤ K₀ + c (1 - r)⁻¹` (`1 ≤ q`). -/
theorem eLpNorm_le_of_tendstoInMeasure_of_dyadic {Fs : ℕ → α → F} {g : α → F} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hF : ∀ j, AEStronglyMeasurable (Fs j) ν)
    (hlim : TendstoInMeasure ν Fs atTop g) {K₀ c r : ℝ≥0∞} (h0 : eLpNorm (Fs 0) q ν ≤ K₀)
    (hstep : ∀ j, eLpNorm (Fs (j + 1) - Fs j) q ν ≤ c * r ^ j) :
    eLpNorm g q ν ≤ K₀ + c * (1 - r)⁻¹ := by
  have key : ∀ J, eLpNorm (Fs J) q ν ≤ K₀ + c * ∑ j ∈ Finset.range J, r ^ j := by
    intro J
    induction J with
    | zero => simpa using h0
    | succ J ih =>
      calc eLpNorm (Fs (J + 1)) q ν = eLpNorm (Fs J + (Fs (J + 1) - Fs J)) q ν := by
            rw [add_sub_cancel]
        _ ≤ eLpNorm (Fs J) q ν + eLpNorm (Fs (J + 1) - Fs J) q ν :=
            eLpNorm_add_le hq
        _ ≤ (K₀ + c * ∑ j ∈ Finset.range J, r ^ j) + c * r ^ J := add_le_add ih (hstep J)
        _ = K₀ + c * ∑ j ∈ Finset.range (J + 1), r ^ j := by
            rw [Finset.sum_range_succ, mul_add, add_assoc]
  have hbound : ∀ J, eLpNorm (Fs J) q ν ≤ K₀ + c * (1 - r)⁻¹ := fun J ↦ by
    refine (key J).trans ?_
    gcongr
    rw [← ENNReal.tsum_geometric]
    exact sum_le_tsum _
  exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hlim hF

/-- `(ρ₁ 2^{-j})^α = ρ₁^α (2^{-α})^j`. -/
private theorem rpow_dyadic {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (α : ℝ) (j : ℕ) :
    (ρ₁ * (1 / 2) ^ j) ^ α = ρ₁ ^ α * ((1 / 2 : ℝ) ^ α) ^ j := by
  rw [Real.mul_rpow hρ₁ (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) α]

/-- The exponent algebra of the increments:
`(K ρ^e)^{1-θ} (2 ρ^s)^θ = K^{1-θ} 2^θ ρ^{e(1-θ)+sθ}`. -/
private theorem rpow_increment {K ρ e s θ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) :
    (K * ρ ^ e) ^ (1 - θ) * (2 * ρ ^ s) ^ θ =
      K ^ (1 - θ) * 2 ^ θ * ρ ^ (e * (1 - θ) + s * θ) := by
  rw [Real.mul_rpow hK (by positivity), Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le, Real.rpow_add hρ]
  ring

/-- **Interpolation of dyadic approximations**: let `1 ≤ p ≤ q ≤ ∞`, `p < ∞`, and let `F_j`
approximate `g` on `A` at the scales `ρ_j = ρ₁ 2^{-j}`, with `‖F_0‖ ≤ a₀ N` and
`‖F_{j+1} - F_j‖ ≤ K ρ_j^e G` pointwise, `‖g‖_{Lᵖ(A)} ≤ N` and `‖g - F_j‖_{Lᵖ(A)} ≤ ρ_j^s G`
(`s > 0`). If `e (1 - p/q) + s p/q > 0`, then `‖g‖_{L^q(A)} ≤ C (N + G)` with `C` depending only on
the exponents, `ρ₁`, `K` and `a₀`. -/
theorem exists_eLpNorm_restrict_le_of_dyadic_approximation {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hpq : p ≤ q) {s e ρ₁ K : ℝ} (hs : 0 < s) (hρ₁ : 0 < ρ₁) (hK : 0 ≤ K)
    (hα : 0 < e * (1 - p.toReal / q.toReal) + s * (p.toReal / q.toReal)) {a₀ : ℝ≥0∞}
    (ha₀ : a₀ ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (ν : Measure α) (A : Set α) (g : α → F) (Fs : ℕ → α → F)
      (N G : ℝ≥0∞), MeasurableSet A → (∀ j, AEStronglyMeasurable (Fs j) (ν.restrict A)) →
      eLpNorm g p (ν.restrict A) ≤ N → (∀ x ∈ A, ‖Fs 0 x‖ₑ ≤ a₀ * N) →
      (∀ j, ∀ x ∈ A, ‖Fs (j + 1) x - Fs j x‖ₑ ≤
        ENNReal.ofReal (K * (ρ₁ * (1 / 2) ^ j) ^ e) * G) →
      (∀ j, eLpNorm (g - Fs j) p (ν.restrict A) ≤
        ENNReal.ofReal ((ρ₁ * (1 / 2) ^ j) ^ s) * G) →
      eLpNorm g q (ν.restrict A) ≤ C * (N + G) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set θ := p.toReal / q.toReal
  set β := e * (1 - θ) + s * θ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rcases eq_or_ne q ⊤ with hq | hq
    · simp [θ, hq]
    · exact div_le_one_of_le₀ (ENNReal.toReal_mono hq hpq) ENNReal.toReal_nonneg
  set K₀ : ℝ≥0∞ := a₀ + 1 + ENNReal.ofReal (ρ₁ ^ s)
  set cc : ℝ≥0∞ := ENNReal.ofReal (K ^ (1 - θ) * 2 ^ θ * ρ₁ ^ β)
  set rr : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ β)
  have hrr : rr < 1 := ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hC : K₀ + cc * (1 - rr)⁻¹ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by finiteness,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hrr).ne')⟩
  refine ⟨K₀ + cc * (1 - rr)⁻¹, hC.lt_top, fun ν A g Fs N G hA hFm hg hM0 hC hB ↦ ?_⟩
  rcases eq_or_ne G ⊤ with rfl | hG
  · rw [add_top, ENNReal.mul_top (by simp [K₀])]
    exact le_top
  set ρs : ℕ → ℝ := fun j ↦ ρ₁ * (1 / 2) ^ j
  have hρpos (j) : 0 < ρs j := by positivity
  -- `Lᵖ` bounds
  have hL0 : eLpNorm (Fs 0) p (ν.restrict A) ≤ N + ENNReal.ofReal (ρ₁ ^ s) * G := by
    rw [← sub_sub_cancel g (Fs 0)]
    exact (eLpNorm_sub_le hp1).trans (add_le_add hg (by simpa using hB 0))
  have hLj (j) : eLpNorm (Fs (j + 1) - Fs j) p (ν.restrict A) ≤
      ENNReal.ofReal (2 * ρs j ^ s) * G := by
    have hle : ENNReal.ofReal (ρs (j + 1) ^ s) ≤ ENNReal.ofReal (ρs j ^ s) := by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hρpos _).le ?_ hs.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ)
        hρ₁.le
    rw [← sub_sub_sub_cancel_left (Fs j) (Fs (j + 1)) g, two_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    exact (eLpNorm_sub_le hp1).trans (add_le_add (hB j) ((hB (j + 1)).trans (by gcongr)))
  -- interpolation
  have h0 : eLpNorm (Fs 0) q (ν.restrict A) ≤ K₀ * (N + G) :=
    calc _ ≤ a₀ * N + (N + ENNReal.ofReal (ρ₁ ^ s) * G) :=
          (eLpNorm_restrict_le_add_of_forall_enorm_le hA (hFm 0) hp0 hp hpq hM0).trans (by gcongr)
      _ ≤ a₀ * (N + G) + (1 * (N + G) + ENNReal.ofReal (ρ₁ ^ s) * (N + G)) := by
          rw [one_mul]; gcongr <;> simp
      _ = _ := by ring
  have hstep (j) : eLpNorm (Fs (j + 1) - Fs j) q (ν.restrict A) ≤ (cc * (N + G)) * rr ^ j := by
    refine (eLpNorm_restrict_le_of_forall_enorm_le hA ((hFm (j + 1)).sub (hFm j)) hp0 hp hpq
      (hC j)).trans ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hLj j) hθ0)).trans ?_)
    rw [ofReal_mul_rpow_mul_ofReal_mul_rpow (by positivity) (by positivity) G hθ0 hθ1,
      rpow_increment hK (hρpos j), rpow_dyadic hρ₁.le, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), mul_right_comm]
    gcongr
    exact le_add_self
  -- convergence
  have hlim : TendstoInMeasure (ν.restrict A) Fs atTop g := by
    refine tendstoInMeasure_of_tendsto_eLpNorm hp0 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ ↦ zero_le) fun j ↦ (eLpNorm_sub_comm _ _ _ _).trans_le (hB j))
    have h1 : Tendsto (fun j ↦ ρs j ^ s) atTop (𝓝 0) := by
      simp_rw [ρs, rpow_dyadic hρ₁.le]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hs)).const_mul (ρ₁ ^ s)
    simpa only [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hG)
  exact (eLpNorm_le_of_tendstoInMeasure_of_dyadic (hp1.trans hpq) hFm hlim h0 hstep).trans_eq
    (by ring)

end Interpolation

/-! ### The dyadic cone-averaging estimate -/

/-- From `aᴾ ≤ X bᴾ` (`P > 0`) to `a ≤ X^{1/P} b`. -/
theorem le_rpow_one_div_mul_of_rpow_le {a b X : ℝ≥0∞} {P : ℝ} (hP : 0 < P)
    (h : a ^ P ≤ X * b ^ P) : a ≤ X ^ (1 / P) * b := by
  have h' := ENNReal.rpow_le_rpow h (one_div_nonneg.2 hP.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hP.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP.ne', ENNReal.rpow_one] at h'

section Dyadic

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **(a′) Pointwise bound, norm form**: `‖A_ρ g (x)‖ ≤ μ(coneBall)^{-1/p} ‖g‖_{Lᵖ(U)}` if
`x + coneBall c r ρ ⊆ U`, `1 ≤ p < ∞`. -/
theorem enorm_coneAverage_le {g : E → F} {U : Set E}
    (hg : AEStronglyMeasurable g (μ.restrict U)) {c : E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {x : E} (hxU : ∀ y ∈ coneBall c r ρ, x + y ∈ U)
    (hi : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) :
    ‖coneAverage μ g c r ρ x‖ₑ ≤
      (μ (coneBall c r ρ))⁻¹ ^ (1 / p.toReal) *
        eLpNorm g p (μ.restrict U) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  refine le_rpow_one_div_mul_of_rpow_le (by linarith) ?_
  have h := enorm_coneAverage_rpow_le hr hρ hxU hi hP1
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by linarith), ENNReal.rpow_one]

/-- **(b′) Approximation in `Lᵖ`, norm form**: if every translation by `y ∈ coneBall c r ρ`
satisfies `‖g (· + y) - g‖_{Lᵖ(A)} ≤ K`, then `‖g - A_ρ g‖_{Lᵖ(A)} ≤ K`, `1 ≤ p < ∞`. -/
theorem eLpNorm_sub_coneAverage_le {g : E → F} (hg : StronglyMeasurable g) {c : E} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) {A : Set E} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {K : ℝ≥0∞}
    (htr : ∀ y ∈ coneBall c r ρ, eLpNorm (fun x ↦ g (x + y) - g x) p (μ.restrict A) ≤ K) :
    eLpNorm (g - coneAverage μ g c r ρ) p (μ.restrict A) ≤ K := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  rw [eLpNorm_le_iff_lintegral_rpow_le
    (hg.sub (stronglyMeasurable_coneAverage hg c r ρ)).aestronglyMeasurable hp0 hp]
  exact lintegral_sub_coneAverage_rpow_le hg hr hρ hA hi hP1 fun y hy ↦
    (eLpNorm_le_iff_lintegral_rpow_le ((hg.comp_measurable (measurable_add_const y)).sub
      hg).aestronglyMeasurable hp0 hp).1 (htr y hy)

/-- **(c′) Dyadic increments, norm form**: under the translation estimate
`‖g (· + k) - g‖_{Lᵖ(S_k)} ≤ K` on the sets `S_k` of `enorm_coneAverage_half_sub_rpow_le`,
`‖A_{ρ/2} g (x) - A_ρ g (x)‖ ≤ (μ(B_{ρ/2})⁻¹ μ(B_ρ)⁻¹ μ(ball 0 (2ρ(‖c‖ + r))))^{1/p} K`. -/
theorem enorm_coneAverage_half_sub_le {g : E → F} (hg : StronglyMeasurable g) {c : E}
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {x : E}
    (hi₁ : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r (ρ / 2)) μ)
    (hi₂ : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {K : ℝ≥0∞} (htr : ∀ k : E, eLpNorm (fun z ↦ g (z + k) - g z) p
      (μ.restrict {z | z - x ∈ coneBall c r (ρ / 2) ∧ z - x + k ∈ coneBall c r ρ}) ≤ K) :
    ‖coneAverage μ g c r (ρ / 2) x - coneAverage μ g c r ρ x‖ₑ ≤
      ((μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ *
        μ (ball (0 : E) (2 * ρ * (‖c‖ + r))))) ^ (1 / p.toReal) * K := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  refine le_rpow_one_div_mul_of_rpow_le (by linarith) ?_
  refine (enorm_coneAverage_half_sub_rpow_le hg hr hρ hi₁ hi₂ hP1 (K := K ^ p.toReal)
    fun k ↦ (eLpNorm_le_iff_lintegral_rpow_le ((hg.comp_measurable (measurable_add_const k)).sub
      hg).aestronglyMeasurable hp0 hp).1 (htr k)).trans (le_of_eq ?_)
  ring

/-- The volume factor of the estimate (c), raised to the power `1/P`, times `ρ^s` is
`K ρ^{s - n/P}` with an explicit `K` (step in the proof of `exists_eLpNorm_restrict_le_aux`). -/
private theorem coneBall_volume_factor_mul_rpow {c : E} {r : ℝ} (hr : 0 < r) {P : ℝ} (hP : 0 < P)
    (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ *
      μ (ball (0 : E) (2 * ρ * (‖c‖ + r))))) ^ (1 / P) * ENNReal.ofReal (ρ ^ s) =
      ENNReal.ofReal (((2 * (‖c‖ + r)) ^ finrank ℝ E / (μ.real (ball (0 : E) 1) *
        (r / 2) ^ finrank ℝ E * r ^ finrank ℝ E)) ^ (1 / P) * ρ ^ (s - finrank ℝ E / P)) := by
  set n := finrank ℝ E with hn
  have hm₁ : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_one_pos μ
  have hcr : 0 < ‖c‖ + r := by positivity
  have hX : (μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ *
      μ (ball (0 : E) (2 * ρ * (‖c‖ + r)))) = ENNReal.ofReal ((2 * (‖c‖ + r)) ^ n /
        (μ.real (ball (0 : E) 1) * (r / 2) ^ n * r ^ n) / ρ ^ n) := by
    rw [measure_coneBall μ c hr (half_pos hρ), measure_coneBall μ c hr hρ,
      measure_ball_eq_ofReal μ 0 (by positivity : 0 < 2 * ρ * (‖c‖ + r)),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 2 * ρ * (‖c‖ + r) = ρ * (2 * (‖c‖ + r)) by ring,
      show ρ / 2 * r = ρ * (r / 2) by ring, mul_pow, mul_pow, mul_pow]
    simp only [← hn]
    field_simp
  rw [hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ρ, ← Real.rpow_mul hρ.le, Real.rpow_sub hρ, mul_one_div]
  congr 1
  field_simp

omit [μ.IsAddHaarMeasure] in
/-- **From cones with a fixed axis to the cone condition**: let `θ > 0`, `1 ≤ q`, and let `P i f`
and `N i f` be a property and a quantity attached to a set `S i` and a function `f`. If for every
axis `d` there is `C < ∞` with `‖f‖_{L^q(A)} ≤ C N i f` whenever `P i f` and
`finiteCone x d h (θ / 2) ⊆ S i` for all `x ∈ A ⊆ S i`, then the same holds, with one constant, for
all `A ⊆ S i` with `ConeConditionOn (S i) A h θ`. -/
theorem exists_eLpNorm_restrict_le_of_forall_axis {ι G : Type*} [NormedAddCommGroup G]
    {h θ : ℝ} (hθ : 0 < θ) {q : ℝ≥0∞} (hq : 1 ≤ q) (S : ι → Set E) {P : ι → (E → G) → Prop}
    {N : ι → (E → G) → ℝ≥0∞}
    (hfix : ∀ d : E, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (i : ι) (A : Set E) (f : E → G), MeasurableSet A →
      A ⊆ S i → (∀ x ∈ A, finiteCone x d h (θ / 2) ⊆ S i) → P i f →
      eLpNorm f q (μ.restrict A) ≤ C * N i f) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (i : ι) (A : Set E) (f : E → G), MeasurableSet A → A ⊆ S i →
      ConeConditionOn (S i) A h θ → P i f → eLpNorm f q (μ.restrict A) ≤ C * N i f := by
  obtain ⟨D, -, hD⟩ := exists_finset_forall_coneConditionOn (E := E) hθ
  choose C hC hmain using hfix
  refine ⟨∑ d ∈ D, C d, ENNReal.sum_lt_top.2 fun d _ ↦ hC d, fun i A f hA hAS hcone hf ↦ ?_⟩
  refine (eLpNorm_restrict_le_sum D (fun d ↦ A ∩ {x | finiteCone x d h (θ / 2) ⊆ S i})
    (fun x hx ↦ ?_) f hq).trans ?_
  · simpa [hx] using hD _ A h hcone hx
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun d _ ↦ hmain d i _ f
      (hA.inter (isClosed_setOf_finiteCone_subset (S i) d h (θ / 2)).measurableSet)
      (inter_subset_left.trans hAS) (fun x hx ↦ hx.2) hf

/-- The estimate (c) at one scale `ρ < h / 2` under the translation estimate of
`exists_eLpNorm_restrict_le_of_translation` (step in the proof of
`exists_eLpNorm_restrict_le_aux`). -/
private theorem enorm_coneAverage_half_sub_le_ofReal_mul {g : E → F} (hg : StronglyMeasurable g)
    {c x : E} {r h ρ s : ℝ} (hr : 0 < r) (hρ : ρ ∈ Ioo 0 (h / 2)) {U : Set E}
    (hxU : finiteCone x c h r ⊆ U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hgU : MemLp g p (μ.restrict U)) {G : ℝ≥0∞}
    (htr : ∀ (S : Set E) (k : E), MeasurableSet S → (∀ z ∈ S, z ∈ finiteCone x c (2 * ρ) r ∧
        z + k ∈ finiteCone x c (2 * ρ) r) →
      eLpNorm (fun z ↦ g (z + k) - g z) p (μ.restrict S) ≤ ENNReal.ofReal (ρ ^ s) * G) :
    ‖coneAverage μ g c r (ρ / 2) x - coneAverage μ g c r ρ x‖ₑ ≤
      ENNReal.ofReal (((2 * (‖c‖ + r)) ^ finrank ℝ E / (μ.real (ball (0 : E) 1) *
        (r / 2) ^ finrank ℝ E * r ^ finrank ℝ E)) ^ (1 / p.toReal) *
          ρ ^ (s - finrank ℝ E / p.toReal)) * G := by
  obtain ⟨hρ0, hρh⟩ := hρ
  have hi (t) (ht : 0 < t) (hth : t < h) : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r t) μ :=
    integrableOn_comp_add_of_memLp hp1 hgU (measure_coneBall_ne_top μ c r t)
      fun y hy ↦ hxU (add_mem_finiteCone_of_mem_coneBall ht hth hy)
  rw [← coneBall_volume_factor_mul_rpow (μ := μ) hr
    (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp) s hρ0, mul_assoc]
  refine enorm_coneAverage_half_sub_le hg hr hρ0 (hi _ (by linarith) (by linarith))
    (hi _ hρ0 (by linarith)) hp1 hp fun k ↦ htr _ k ?_ fun z hz ↦ ⟨?_, ?_⟩
  · exact ((isOpen_coneBall c r _).measurableSet.preimage (measurable_sub_const x)).inter
      ((isOpen_coneBall c r _).measurableSet.preimage ((measurable_sub_const x).add_const k))
  · simpa using add_mem_finiteCone_of_mem_coneBall (x := x) (h := 2 * ρ) (half_pos hρ0)
      (by linarith) hz.1
  · simpa [← add_assoc] using add_mem_finiteCone_of_mem_coneBall (x := x) (h := 2 * ρ) hρ0
      (by linarith) hz.2

variable (μ) in
/-- The dyadic cone-averaging estimate for strongly measurable `g`. -/
private theorem exists_eLpNorm_restrict_le_aux (c : E) {r h s : ℝ} (hr : 0 < r) (hh : 0 < h)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqs : 1 / p.toReal - s / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U A : Set E) (g : E → F) (G : ℝ≥0∞), StronglyMeasurable g →
      MeasurableSet A → (∀ x ∈ A, finiteCone x c h r ⊆ U) → MemLp g p (μ.restrict U) →
      (∀ ρ ∈ Ioo 0 (h / 2), ∀ (S : Set E) (k : E), MeasurableSet S →
        (∀ z ∈ S, ∃ x ∈ A, z ∈ insert x (finiteCone x c (2 * ρ) r) ∧
          z + k ∈ insert x (finiteCone x c (2 * ρ) r)) →
        eLpNorm (fun z ↦ g (z + k) - g z) p (μ.restrict S) ≤ ENNReal.ofReal (ρ ^ s) * G) →
      A ⊆ U → eLpNorm g q (μ.restrict A) ≤ C * (eLpNorm g p (μ.restrict U) + G) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- exponents
  have hQP : 1 / q.toReal ≤ 1 / p.toReal := by
    simpa [ENNReal.toReal_inv] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_le_inv.2 hpq)
  have hsn : 0 < s / finrank ℝ E := by linarith
  have hn : (0 : ℝ) < finrank ℝ E :=
    (Nat.cast_nonneg _).lt_of_ne fun h0 ↦ by simp [← h0] at hsn
  have hs : 0 < s := (div_pos_iff_of_pos_right hn).1 hsn
  have hα : 0 < (s - finrank ℝ E / p.toReal) * (1 - p.toReal / q.toReal) +
      s * (p.toReal / q.toReal) := by
    have h1 : (s - finrank ℝ E / p.toReal) * (1 - p.toReal / q.toReal) + s * (p.toReal / q.toReal) =
        finrank ℝ E * (s / finrank ℝ E - 1 / p.toReal + 1 / q.toReal) := by
      rw [div_eq_mul_one_div p.toReal q.toReal]; field_simp; ring
    rw [h1]
    exact mul_pos hn (by linarith)
  -- scales
  set ρs : ℕ → ℝ := fun j ↦ h / 4 * (1 / 2) ^ j
  have hρ (j) : ρs j ∈ Ioo 0 (h / 2) := ⟨by positivity, (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by linarith)⟩
  have hρh (j) : ρs j < h := by linarith [(hρ j).2]
  have hm₁ : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_one_pos μ
  set K : ℝ := ((2 * (‖c‖ + r)) ^ finrank ℝ E / (μ.real (ball (0 : E) 1) *
    (r / 2) ^ finrank ℝ E * r ^ finrank ℝ E)) ^ (1 / p.toReal)
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_of_dyadic_approximation (α := E) (F := F)
    hp1 hp hpq hs (by positivity : 0 < h / 4) (by positivity : 0 ≤ K) hα
    (a₀ := (μ (coneBall c r (ρs 0)))⁻¹ ^ (1 / p.toReal)) (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (ENNReal.inv_ne_top.2 (measure_coneBall_ne_zero μ c hr (hρ 0).1)))
  refine ⟨C, hC, fun U A g G hg hA hcone hgU htr hAU ↦ ?_⟩
  have hBU (x) (hx : x ∈ A) (j) : ∀ y ∈ coneBall c r (ρs j), x + y ∈ U := fun y hy ↦
    hcone x hx (add_mem_finiteCone_of_mem_coneBall (hρ j).1 (hρh j) hy)
  have hint (x) (hx : x ∈ A) (j) : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r (ρs j)) μ :=
    integrableOn_comp_add_of_memLp hp1 hgU (measure_coneBall_ne_top μ c r _) (hBU x hx j)
  refine hmain μ A g (fun j ↦ coneAverage μ g c r (ρs j)) _ G hA
    (fun j ↦ (stronglyMeasurable_coneAverage hg c r _).aestronglyMeasurable)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hAU le_rfl)) (fun x hx ↦
      enorm_coneAverage_le hg.aestronglyMeasurable hr (hρ 0).1 (hBU x hx 0) (hint x hx 0) hp1 hp)
    (fun j x hx ↦ ?_) fun j ↦ ?_
  · rw [show ρs (j + 1) = ρs j / 2 by simp only [ρs, pow_succ]; ring]
    exact enorm_coneAverage_half_sub_le_ofReal_mul hg hr (hρ j) (hcone x hx) hp1 hp hgU
      fun S k hS hSk ↦ htr _ (hρ j) S k hS fun z hz ↦
        ⟨x, hx, mem_insert_of_mem _ (hSk z hz).1, mem_insert_of_mem _ (hSk z hz).2⟩
  · exact eLpNorm_sub_coneAverage_le hg hr (hρ j).1 hA (fun x hx ↦ hint x hx j) hp1 hp fun y hy ↦
      htr _ (hρ j) A y hA fun z hz ↦ ⟨z, hz, mem_insert _ _, mem_insert_of_mem _
        (add_mem_finiteCone_of_mem_coneBall (hρ j).1 (by linarith [(hρ j).1]) hy)⟩

variable (μ) in
/-- **The dyadic cone-averaging estimate** (abstract form). Fix an axis vector `c`, a radius
`r > 0` and a height `h > 0`, exponents `1 ≤ p < ∞`, `p ≤ q ≤ ∞` and an order `s` with
`1/p - s/n < 1/q`, `n = dim E`. There is `C < ∞` such that for all sets `A ⊆ U`, `A` measurable,
with `finiteCone x c h r ⊆ U` for every `x ∈ A`, and every `g ∈ Lᵖ(U)` satisfying the
translation estimate
`‖g (· + k) - g‖_{Lᵖ(S)} ≤ ρˢ G` whenever `0 < ρ < h/2` and every `z ∈ S` lies, together with
`z + k`, in one closed cone `{x} ∪ finiteCone x c (2ρ) r`, `x ∈ A`,
we have `‖g‖_{L^q(A)} ≤ C (‖g‖_{Lᵖ(U)} + G)`. The constant depends only on `μ`, `c`, `r`, `h`,
`p`, `q`, `s`. For `g ∈ W^{1,p}(U)` the translation estimate holds with `s = 1`
(`AveragingLp.lean`). -/
theorem exists_eLpNorm_restrict_le_of_translation (c : E) {r h s : ℝ} (hr : 0 < r) (hh : 0 < h)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hpq : p ≤ q)
    (hpqs : 1 / p.toReal - s / finrank ℝ E < 1 / q.toReal) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (U A : Set E) (g : E → F) (G : ℝ≥0∞), MeasurableSet A → A ⊆ U →
      (∀ x ∈ A, finiteCone x c h r ⊆ U) → MemLp g p (μ.restrict U) →
      (∀ ρ ∈ Ioo 0 (h / 2), ∀ (S : Set E) (k : E), MeasurableSet S →
        (∀ z ∈ S, ∃ x ∈ A, z ∈ insert x (finiteCone x c (2 * ρ) r) ∧
          z + k ∈ insert x (finiteCone x c (2 * ρ) r)) →
        eLpNorm (fun z ↦ g (z + k) - g z) p (μ.restrict S) ≤ ENNReal.ofReal (ρ ^ s) * G) →
      eLpNorm g q (μ.restrict A) ≤ C * (eLpNorm g p (μ.restrict U) + G) := by
  obtain ⟨C, hC, hmain⟩ := exists_eLpNorm_restrict_le_aux μ (F := F) c hr hh hp1 hp hpq hpqs
  refine ⟨C, hC, fun U A g G hA hAU hcone hgU htr ↦ ?_⟩
  -- replace `g` by a strongly measurable representative
  set g' := hgU.aestronglyMeasurable.mk g
  have hgg' : g =ᵐ[μ.restrict U] g' := hgU.aestronglyMeasurable.ae_eq_mk
  have hmem : ∀ ρ ∈ Ioo 0 (h / 2), ∀ x ∈ A, insert x (finiteCone x c (2 * ρ) r) ⊆ U :=
    fun ρ hρ x hx ↦ insert_subset (hAU hx)
      ((finiteCone_mono (by linarith [hρ.2]) le_rfl).trans (hcone x hx))
  rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hAU hgg'), eLpNorm_congr_ae hgg']
  refine hmain U A g' G hgU.aestronglyMeasurable.stronglyMeasurable_mk hA hcone
    (hgU.ae_eq hgg') ?_ hAU
  intro ρ hρ S k hS hSk
  have hSU : S ⊆ U := fun z hz ↦ by
    obtain ⟨x, hx, h₁, -⟩ := hSk z hz
    exact hmem ρ hρ x hx h₁
  have hSkU : ∀ z ∈ S, z + k ∈ U := fun z hz ↦ by
    obtain ⟨x, hx, -, h₂⟩ := hSk z hz
    exact hmem ρ hρ x hx h₂
  have hae : (fun z ↦ g' (z + k) - g' z) =ᵐ[μ.restrict S] fun z ↦ g (z + k) - g z := by
    filter_upwards [ae_eq_comp_add_right_restrict hgg' hSkU,
      ae_restrict_of_ae_restrict_of_subset hSU hgg'] with z h₁ h₂
    rw [h₁, h₂]
  rw [eLpNorm_congr_ae hae]
  exact htr ρ hρ S k hS hSk

end Dyadic

end PDEResLib
