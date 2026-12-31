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
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  set B' := coneBall c r (ρ / 2)
  set B := coneBall c r ρ
  set D := ball (0 : E) (2 * ρ * (‖c‖ + r))
  have hB'0 := measure_coneBall_ne_zero μ c hr hρ2
  have hB't := measure_coneBall_ne_top μ c r (ρ / 2)
  have hB0 := measure_coneBall_ne_zero μ c hr hρ
  have hBt := measure_coneBall_ne_top μ c r ρ
  have hBm : MeasurableSet B := (isOpen_coneBall c r ρ).measurableSet
  have hB'm : MeasurableSet B' := (isOpen_coneBall c r (ρ / 2)).measurableSet
  set Φ : E → E → ℝ≥0∞ := fun y' y ↦ ‖g (x + y) - g (x + y')‖ₑ ^ P
  -- two applications of Jensen's inequality
  have hJ : ‖coneAverage μ g c r (ρ / 2) x - coneAverage μ g c r ρ x‖ₑ ^ P ≤
      (μ B')⁻¹ * ((μ B)⁻¹ * ∫⁻ y' in B', ∫⁻ y in B, Φ y' y ∂μ ∂μ) := by
    refine (enorm_setAverage_sub_rpow_le hB'0 hB't hi₁ _ hP).trans ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)]
    gcongr with y'
    rw [eNorm_sub_rev]
    exact enorm_setAverage_sub_rpow_le hB0 hBt hi₂ _ hP
  refine hJ.trans ?_
  gcongr
  -- the substitution `y = y' + k` and Tonelli
  set Ψ : E → E → ℝ≥0∞ := fun y' k ↦ B.indicator (Φ y') (y' + k)
  have hΨ : Measurable (Function.uncurry Ψ) := by
    have h1 : MeasurableSet {q : E × E | q.1 + q.2 ∈ B} := measurable_add hBm
    refine Measurable.ite h1 ?_ measurable_const
    exact (((hg.comp_measurable ((measurable_const_add x).comp measurable_add)).sub
      (hg.comp_measurable ((measurable_const_add x).comp measurable_fst))).eNorm).pow_const P
  have hsub : ∀ y', ∫⁻ y in B, Φ y' y ∂μ = ∫⁻ k, Ψ y' k ∂μ := fun y' ↦ by
    rw [← lintegral_indicator hBm]
    exact (lintegral_add_left_eq_self (μ := μ) (B.indicator (Φ y')) y').symm
  simp_rw [hsub]
  rw [lintegral_lintegral_swap hΨ.aemeasurable, mul_comm, ← lintegral_indicator_const
    measurableSet_ball K]
  refine lintegral_mono fun k ↦ ?_
  set S : Set E := {z | z - x ∈ B' ∧ z - x + k ∈ B}
  have hS : ∫⁻ y' in B', Ψ y' k ∂μ ≤ ∫⁻ z in S, ‖g (z + k) - g z‖ₑ ^ P ∂μ := by
    rw [← lintegral_indicator hB'm]
    calc ∫⁻ y', B'.indicator (fun y' ↦ Ψ y' k) y' ∂μ
        ≤ ∫⁻ y', (fun y' ↦ ‖g (x + y' + k) - g (x + y')‖ₑ ^ P) y' ∂μ.restrict
            {y' | y' ∈ B' ∧ y' + k ∈ B} := by
          rw [← lintegral_indicator (show MeasurableSet {y' | y' ∈ B' ∧ y' + k ∈ B} from
            hB'm.inter (measurable_add_const k hBm))]
          refine lintegral_mono fun y' ↦ ?_
          simp only [Ψ, Φ, add_assoc]
          by_cases h₁ : y' ∈ B'
          · by_cases h₂ : y' + k ∈ B
            · rw [indicator_of_mem h₁, indicator_of_mem h₂, indicator_of_mem
                (show y' ∈ {y' | y' ∈ B' ∧ y' + k ∈ B} from ⟨h₁, h₂⟩)]
            · rw [indicator_of_mem h₁, indicator_of_notMem h₂]; exact zero_le
          · rw [indicator_of_notMem h₁]; exact zero_le
      _ ≤ ∫⁻ z in S, ‖g (z + k) - g z‖ₑ ^ P ∂μ :=
          setLIntegral_comp_add_left_le (fun z ↦ ‖g (z + k) - g z‖ₑ ^ P) x fun y' hy' ↦ by
            simpa [S] using hy'
  by_cases hk : k ∈ D
  · rw [indicator_of_mem hk]
    exact hS.trans (htr k)
  · rw [indicator_of_notMem hk]
    have hSe : S = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ hk ?_
      have h₁ := norm_lt_of_mem_coneBall hρ2.le hz.1
      have h₂ := norm_lt_of_mem_coneBall hρ.le hz.2
      rw [mem_ball, dist_zero_right]
      calc ‖k‖ = ‖(z - x + k) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z - x + k‖ + ‖z - x‖ := norm_sub_le _ _
        _ < ρ * (‖c‖ + r) + ρ / 2 * (‖c‖ + r) := add_lt_add h₂ h₁
        _ ≤ 2 * ρ * (‖c‖ + r) := by nlinarith [norm_nonneg c]
    refine hS.trans ?_
    rw [hSe, Measure.restrict_empty, lintegral_zero_measure]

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

/-- `‖f‖_{Lᵖ} ≤ K` iff `∫ ‖f‖ᵖ ≤ Kᵖ`, for `0 < p < ∞`. -/
theorem eLpNorm_le_iff_lintegral_rpow_le {f : α → F} (hf : AEStronglyMeasurable f ν)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {K : ℝ≥0∞} : eLpNorm f p ν ≤ K ↔
      ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν ≤ K ^ p.toReal := by
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, ← ENNReal.rpow_le_rpow_iff hP0,
    ← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]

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
  obtain ⟨ns, _, hae⟩ := hlim.exists_seq_tendsto_ae
  have hg := aestronglyMeasurable_of_tendsto_ae atTop (fun i ↦ hF (ns i)) hae
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i ↦ hF (ns i)) g hg hae).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun i ↦ hbound (ns i)))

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

/-- The product of the volume factors is `κ / ρ^n` (step in the proof of
`exists_eLpNorm_restrict_le_aux`). -/
private theorem exists_eLpNorm_restrict_le_aux_hXr {c : E} {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn_def : n = finrank ℝ E) {m₁ : ℝ} (hm₁_def : m₁ = μ.real (ball (0 : E) 1)) (hm₁ : 0 < m₁)
    {κ : ℝ} (hκ_def : κ = (2 * (‖c‖ + r)) ^ n / (m₁ * (r / 2) ^ n * r ^ n)) {ρ : ℝ} (hρ : 0 < ρ) :
    (μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ * μ (ball (0 : E) (2 * ρ * (‖c‖ + r)))) =
    ENNReal.ofReal (κ / ρ ^ n) := by
  subst hκ_def hm₁_def hn_def
  set n : ℕ := finrank ℝ E with hn_def
  set m₁ : ℝ := μ.real (ball (0 : E) 1) with hm₁_def
  set κ : ℝ := (2 * (‖c‖ + r)) ^ n / (m₁ * (r / 2) ^ n * r ^ n) with hκ_def
  rw [measure_coneBall μ c hr (half_pos hρ), measure_coneBall μ c hr hρ,
    measure_ball_eq_ofReal μ 0 (by positivity : 0 < 2 * ρ * (‖c‖ + r)),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← hn_def, ← hm₁_def, hκ_def, show 2 * ρ * (‖c‖ + r) = ρ * (2 * (‖c‖ + r)) by ring,
    show ρ / 2 * r = ρ * (r / 2) by ring, mul_pow, mul_pow, mul_pow]
  field_simp

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
/-- The first average is bounded in `L^q` by the `L^p` norm (step in the proof of
`exists_eLpNorm_restrict_le_aux`). -/
private theorem exists_eLpNorm_restrict_le_aux_h0 (c : E) (r h : ℝ) {s : ℝ} {p q : ℝ≥0∞}
    (hp : p ≠ ⊤) (hpq : p ≤ q) {P : ℝ} (hP_def : P = p.toReal) {Q : ℝ} (hQ_def : Q = q.toReal)
    (hp0 : p ≠ 0) {θ : ℝ} (hθ_def : θ = P / Q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {ρ₁ : ℝ}
    (hρ₁_def : ρ₁ = h / 4) {ρs : ℕ → ℝ} (hρs_def : ρs = fun j ↦ ρ₁ * (1 / 2) ^ j) {B₀ : Set E}
    (hB₀_def : B₀ = coneBall c r (ρs 0)) {a₀ : ℝ≥0∞} (ha₀_def : a₀ = (μ B₀)⁻¹ ^ (1 / P)) {K₀ : ℝ≥0∞}
    (hK₀_def : K₀ = a₀ + 1 + ENNReal.ofReal (ρ₁ ^ s)) (U : Set E) {A : Set E} (g : E → F) {G : ℝ≥0∞}
    (hA : MeasurableSet A) {Ng : ℝ≥0∞} (hNg_def : Ng = eLpNorm g p (μ.restrict U)) {N : ℝ≥0∞}
    (hN_def : N = Ng + G) {Fs : ℕ → E → F} (hFs_def : Fs = fun j ↦ coneAverage μ g c r (ρs j))
    (hFm : ∀ j, StronglyMeasurable (Fs j)) (hM0 : ∀ x ∈ A, ‖Fs 0 x‖ₑ ≤ a₀ * Ng)
    (hL0 : eLpNorm (Fs 0) p (μ.restrict A) ≤ Ng + ENNReal.ofReal (ρ₁ ^ s) * G) :
    eLpNorm (Fs 0) q (μ.restrict A) ≤ K₀ * N := by
  subst hFs_def hN_def hNg_def hK₀_def ha₀_def hB₀_def hρs_def hρ₁_def hθ_def hQ_def hP_def
  set P : ℝ := p.toReal with hP_def
  set Q : ℝ := q.toReal with hQ_def
  set θ : ℝ := P / Q with hθ_def
  set ρ₁ : ℝ := h / 4 with hρ₁_def
  set ρs : ℕ → ℝ := fun j ↦ ρ₁ * (1 / 2) ^ j with hρs_def
  set B₀ : Set E := coneBall c r (ρs 0) with hB₀_def
  set a₀ : ℝ≥0∞ := (μ B₀)⁻¹ ^ (1 / P) with ha₀_def
  set K₀ : ℝ≥0∞ := a₀ + 1 + ENNReal.ofReal (ρ₁ ^ s) with hK₀_def
  set Ng : ℝ≥0∞ := eLpNorm g p (μ.restrict U) with hNg_def
  set N : ℝ≥0∞ := Ng + G with hN_def
  set Fs : ℕ → E → F := fun j ↦ coneAverage μ g c r (ρs j) with hFs_def
  refine (eLpNorm_restrict_le_of_forall_enorm_le hA (hFm 0).aestronglyMeasurable hp0 hp hpq
    hM0).trans ?_
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hL0 hθ0)).trans ?_
  refine (rpow_mul_rpow_le_add _ _ hθ0 hθ1).trans ?_
  calc a₀ * Ng + (Ng + ENNReal.ofReal (ρ₁ ^ s) * G)
      ≤ a₀ * N + (1 * N + ENNReal.ofReal (ρ₁ ^ s) * N) := by
        gcongr
        · exact le_self_add
        · rw [one_mul]; exact le_self_add
        · exact le_add_self
    _ = K₀ * N := by rw [hK₀_def]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [NormedSpace ℝ F] [CompleteSpace F] in
/-- The averages over shrinking cones converge to `g` in measure (step in the proof of
`exists_eLpNorm_restrict_le_aux`). -/
private theorem exists_eLpNorm_restrict_le_aux_hconv {s : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hs : 0 < s) {ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) {ρs : ℕ → ℝ}
    (hρs_def : ρs = fun j ↦ ρ₁ * (1 / 2) ^ j) {A : Set E} {g : E → F} {G : ℝ≥0∞} (hG : G ≠ ⊤)
    {Fs : ℕ → E → F} (hB : ∀ j, eLpNorm (g - Fs j) p (μ.restrict A) ≤
      ENNReal.ofReal (ρs j ^ s) * G) :
    TendstoInMeasure (μ.restrict A) Fs atTop g := by
  refine tendstoInMeasure_of_tendsto_eLpNorm hp0 ?_
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (ρs j ^ s) * G) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ ρ₁ ^ s * ((1 / 2 : ℝ) ^ s) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hs)).const_mul (ρ₁ ^ s)
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hG)
    simp only [ENNReal.ofReal_zero, zero_mul] at h2
    refine h2.congr fun j ↦ ?_
    rw [hρs_def, rpow_dyadic hρ₁]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun j ↦ ?_
  rw [eLpNorm_sub_comm]
  exact hB j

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
  -- exponents
  set n := finrank ℝ E with hn_def
  set P := p.toReal with hP_def
  set Q := q.toReal with hQ_def
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP1 : 1 ≤ P := by simpa using ENNReal.toReal_mono hp hp1
  have hP0 : 0 < P := by linarith
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hQP : 1 / Q ≤ 1 / P := by
    rcases eq_or_ne q ⊤ with hq | hq
    · rw [hQ_def, hq, ENNReal.toReal_top, div_zero]; positivity
    · exact one_div_le_one_div_of_le hP0 (ENNReal.toReal_mono hq hpq)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, sub_zero] at hpqs; linarith
    · exact h0
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < s := by
    have : 0 < s / n := by linarith
    exact (div_pos_iff_of_pos_right hnR).1 this
  set θ := P / Q with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg hP0.le ENNReal.toReal_nonneg
  have hθ1 : θ ≤ 1 := by
    rcases eq_or_ne q ⊤ with hq | hq
    · rw [hθ_def, hQ_def, hq, ENNReal.toReal_top, div_zero]; norm_num
    · exact div_le_one_of_le₀ (ENNReal.toReal_mono hq hpq) ENNReal.toReal_nonneg
  set α := s - n / P + n / Q with hα_def
  have hα : 0 < α := by
    have e1 : (n : ℝ) * (s / n) = s := by field_simp
    have : α = n * (s / n - 1 / P + 1 / Q) := by
      rw [hα_def, mul_add, mul_sub, e1, mul_one_div, mul_one_div]
    rw [this]
    exact mul_pos hnR (by linarith)
  have hαθ : (s - n / P) * (1 - θ) + s * θ = α := by
    have : n / P * θ = n / Q := by
      rw [hθ_def, div_mul_div_comm, mul_comm (n : ℝ) P, mul_div_mul_left _ _ hP0.ne']
    rw [hα_def, ← this]; ring
  -- scales
  set ρ₁ : ℝ := h / 4 with hρ₁_def
  have hρ₁ : 0 < ρ₁ := by positivity
  set ρs : ℕ → ℝ := fun j ↦ ρ₁ * (1 / 2) ^ j with hρs_def
  have hρpos : ∀ j, 0 < ρs j := fun j ↦ by positivity
  have hρle : ∀ j, ρs j ≤ ρ₁ := fun j ↦
    mul_le_of_le_one_right hρ₁.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hρlt : ∀ j, ρs j < h / 2 := fun j ↦ (hρle j).trans_lt (by linarith)
  have hρsucc : ∀ j, ρs (j + 1) = ρs j / 2 := fun j ↦ by
    simp only [hρs_def, pow_succ]; ring
  -- constants
  set m₁ := μ.real (ball (0 : E) 1) with hm₁_def
  have hm₁ : 0 < m₁ := measureReal_ball_one_pos μ
  set κ : ℝ := (2 * (‖c‖ + r)) ^ n / (m₁ * (r / 2) ^ n * r ^ n) with hκ_def
  have hκ : 0 ≤ κ := by positivity
  set Kc : ℝ := κ ^ (1 / P) with hKc_def
  have hKc : 0 ≤ Kc := by positivity
  have hX : ∀ ρ : ℝ, 0 < ρ → ∀ G' : ℝ≥0∞,
      ((μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ *
        μ (ball (0 : E) (2 * ρ * (‖c‖ + r))))) ^ (1 / P) * (ENNReal.ofReal (ρ ^ s) * G') =
      ENNReal.ofReal (Kc * ρ ^ (s - n / P)) * G' := by
    intro ρ hρ G'
    have hcr : 0 < ‖c‖ + r := by positivity
    have hXr : (μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ * μ (ball (0 : E) (2 * ρ *
        (‖c‖ + r)))) = ENNReal.ofReal (κ / ρ ^ n) := exists_eLpNorm_restrict_le_aux_hXr hr hn_def
        hm₁_def hm₁ hκ_def hρ
    rw [hXr, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.div_rpow hκ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hρ.le,
      Real.rpow_sub hρ, hKc_def, mul_one_div]
    field_simp
  set B₀ := coneBall c r (ρs 0)
  set a₀ : ℝ≥0∞ := (μ B₀)⁻¹ ^ (1 / P) with ha₀_def
  have ha₀ : a₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.inv_ne_top.2 (measure_coneBall_ne_zero μ c hr (hρpos 0)))
  set K₀ : ℝ≥0∞ := a₀ + 1 + ENNReal.ofReal (ρ₁ ^ s) with hK₀_def
  set cc : ℝ≥0∞ := ENNReal.ofReal (Kc ^ (1 - θ) * 2 ^ θ * ρ₁ ^ α) with hcc_def
  set rr : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ α) with hrr_def
  have hrr : rr < 1 := by
    rw [hrr_def, ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hK₀1 : 1 ≤ K₀ := le_add_right (le_add_self)
  refine ⟨K₀ + cc * (1 - rr)⁻¹, ?_, ?_⟩
  · refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    · exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ha₀.lt_top, ENNReal.one_lt_top⟩,
        ENNReal.ofReal_lt_top⟩
    · rw [ENNReal.inv_lt_top]; exact tsub_pos_iff_lt.2 hrr
  intro U A g G hg hA hcone hgU htr hAU
  set Ng := eLpNorm g p (μ.restrict U)
  set N := Ng + G
  rcases eq_or_ne G ⊤ with hG | hG
  · have hC0 : K₀ + cc * (1 - rr)⁻¹ ≠ 0 :=
      (zero_lt_one.trans_le (hK₀1.trans le_self_add)).ne'
    rw [show N = ⊤ by simp [N, hG], ENNReal.mul_top hC0]
    exact le_top
  -- the averages
  have hBU : ∀ x ∈ A, ∀ ρ, 0 < ρ → ρ < h → ∀ y ∈ coneBall c r ρ, x + y ∈ U :=
    fun x hx ρ hρ hρh y hy ↦ hcone x hx (add_mem_finiteCone_of_mem_coneBall hρ hρh hy)
  have hint : ∀ x ∈ A, ∀ ρ, 0 < ρ → ρ < h →
      IntegrableOn (fun y ↦ g (x + y)) (coneBall c r ρ) μ := fun x hx ρ hρ hρh ↦
    integrableOn_comp_add_of_memLp hp1 hgU (measure_coneBall_ne_top μ c r ρ)
      (hBU x hx ρ hρ hρh)
  set Fs : ℕ → E → F := fun j ↦ coneAverage μ g c r (ρs j) with hFs_def
  have hFm : ∀ j, StronglyMeasurable (Fs j) := fun j ↦ stronglyMeasurable_coneAverage hg c r (ρs j)
  -- (b) at each scale
  have hB : ∀ j, eLpNorm (g - Fs j) p (μ.restrict A) ≤ ENNReal.ofReal (ρs j ^ s) * G := by
    intro j
    refine eLpNorm_sub_coneAverage_le hg hr (hρpos j) hA
      (fun x hx ↦ hint x hx _ (hρpos j) (by linarith [hρlt j])) hp1 hp fun y hy ↦ ?_
    refine htr (ρs j) ⟨hρpos j, hρlt j⟩ A y hA fun z hz ↦ ⟨z, hz, mem_insert _ _, ?_⟩
    exact mem_insert_of_mem _
      (add_mem_finiteCone_of_mem_coneBall (hρpos j) (by linarith [hρpos j]) hy)
  -- (c) at each scale
  have hC : ∀ j, ∀ x ∈ A, ‖Fs (j + 1) x - Fs j x‖ₑ ≤
      ENNReal.ofReal (Kc * ρs j ^ (s - n / P)) * G := by
    intro j x hx
    have hρ := hρpos j
    have hρ2 : 0 < ρs j / 2 := half_pos hρ
    have hFs1 : Fs (j + 1) x = coneAverage μ g c r (ρs j / 2) x := by
      simp only [hFs_def, hρsucc]
    rw [hFs1, ← hX _ hρ]
    refine enorm_coneAverage_half_sub_le hg hr hρ
      (hint x hx _ hρ2 (by linarith [hρlt j])) (hint x hx _ hρ (by linarith [hρlt j]))
      hp1 hp fun k ↦ ?_
    refine htr (ρs j) ⟨hρ, hρlt j⟩ _ k ?_ fun z hz ↦ ⟨x, hx, ?_, ?_⟩
    · exact ((isOpen_coneBall c r _).measurableSet.preimage (measurable_sub_const x)).inter
        ((isOpen_coneBall c r _).measurableSet.preimage ((measurable_sub_const x).add_const k))
    · refine mem_insert_of_mem _ ?_
      have := add_mem_finiteCone_of_mem_coneBall (x := x) (h := 2 * ρs j) hρ2
        (by linarith) hz.1
      rwa [add_sub_cancel] at this
    · refine mem_insert_of_mem _ ?_
      have := add_mem_finiteCone_of_mem_coneBall (x := x) (h := 2 * ρs j) hρ
        (by linarith) hz.2
      rwa [← add_assoc, add_sub_cancel] at this
  -- (a) for the first average
  have hM0 : ∀ x ∈ A, ‖Fs 0 x‖ₑ ≤ a₀ * Ng := fun x hx ↦
    (enorm_coneAverage_le hg.aestronglyMeasurable hr (hρpos 0)
      (hBU x hx _ (hρpos 0) (by linarith [hρlt 0]))
      (hint x hx _ (hρpos 0) (by linarith [hρlt 0])) hp1 hp).trans
        (mul_le_mul_right le_rfl _)
  -- `Lᵖ` bounds
  have hgA : eLpNorm g p (μ.restrict A) ≤ Ng :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hAU le_rfl)
  have hL0 : eLpNorm (Fs 0) p (μ.restrict A) ≤ Ng + ENNReal.ofReal (ρ₁ ^ s) * G := by
    have e : Fs 0 = g - (g - Fs 0) := by rw [sub_sub_cancel]
    rw [e]
    refine (eLpNorm_sub_le hp1).trans ?_
    gcongr
    simpa [hρs_def] using hB 0
  have hLj : ∀ j, eLpNorm (Fs (j + 1) - Fs j) p (μ.restrict A) ≤
      ENNReal.ofReal (2 * ρs j ^ s) * G := by
    intro j
    have e : Fs (j + 1) - Fs j = (g - Fs j) - (g - Fs (j + 1)) := by abel
    rw [e]
    refine (eLpNorm_sub_le hp1).trans ?_
    have hle : ENNReal.ofReal (ρs (j + 1) ^ s) ≤ ENNReal.ofReal (ρs j ^ s) := by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hρpos _).le ?_ hs.le)
      rw [hρsucc]; linarith [hρpos j]
    calc eLpNorm (g - Fs j) p (μ.restrict A) + eLpNorm (g - Fs (j + 1)) p (μ.restrict A)
        ≤ ENNReal.ofReal (ρs j ^ s) * G + ENNReal.ofReal (ρs j ^ s) * G :=
          add_le_add (hB j) ((hB (j + 1)).trans (by gcongr))
      _ = ENNReal.ofReal (2 * ρs j ^ s) * G := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  -- interpolation
  have h0 : eLpNorm (Fs 0) q (μ.restrict A) ≤ K₀ * N := exists_eLpNorm_restrict_le_aux_h0 c r h hp
      hpq rfl rfl hp0 rfl hθ0 hθ1 rfl rfl rfl rfl hK₀_def U g hA rfl rfl rfl hFm hM0 hL0 (P := P) (Q
      := Q) (θ := θ) (ρ₁ := ρ₁) (ρs := ρs) (B₀ := B₀) (a₀ := a₀) (Ng := Ng) (N := N) (Fs := Fs)
  have hstep : ∀ j, eLpNorm (Fs (j + 1) - Fs j) q (μ.restrict A) ≤ (cc * N) * rr ^ j := by
    intro j
    refine (eLpNorm_restrict_le_of_forall_enorm_le hA
      ((hFm (j + 1)).sub (hFm j)).aestronglyMeasurable hp0 hp hpq (hC j)).trans ?_
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hLj j) hθ0)).trans ?_
    rw [ofReal_mul_rpow_mul_ofReal_mul_rpow (by positivity) (by positivity) G hθ0 hθ1,
      rpow_increment hKc (hρpos j), hαθ, hρs_def, rpow_dyadic hρ₁.le, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ← hcc_def,
      ← hrr_def]
    calc cc * rr ^ j * G ≤ cc * rr ^ j * N := by gcongr; exact le_add_self
      _ = cc * N * rr ^ j := by ring
  -- convergence of the averages
  have hconv : TendstoInMeasure (μ.restrict A) Fs atTop g := exists_eLpNorm_restrict_le_aux_hconv
      hp0 hs hρ₁.le hρs_def hG hB
  refine (eLpNorm_le_of_tendstoInMeasure_of_dyadic hq1 (fun j ↦ (hFm j).aestronglyMeasurable)
    hconv h0 hstep).trans (le_of_eq ?_)
  ring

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
