import PDEResLib.Toolkit.HarmonicAnalysis.Potential.MaximalFunction

/-!
# The Hardy–Littlewood–Sobolev inequality

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 1` with an additive Haar measure
`μ`, `ω = μ(B(0,1))` the measure of the unit ball of the norm of `E`, and `0 < α < n`. The
**Riesz potential** of order `α` of `f : E → ℝ≥0∞` is
`I_α f (x) = ∫ ‖x - y‖^{α-n} f(y) dμ(y)` (`PDEResLib.rieszPotential`). This file proves the
Hardy–Littlewood–Sobolev inequality `‖I_α f‖_{L^q} ≤ C ‖f‖_{Lᵖ}` for `1 < p < q < ∞`,
`1/q = 1/p - α/n`, with the explicit constant (`PDEResLib.rieszPotentialConst`)
`C = (n ω / α + (n (p-1) ω / (n - α p))^{(p-1)/p}) · (2ᵖ 3ⁿ p/(p-1))^{1/q}`,
and its bilinear form.

## Main results

* `PDEResLib.rieszPotential_le_mul_maximalFunction_rpow`: **the pointwise inequality of Hedberg**,
  `I_α f (x) ≤ (n ω / α + (n (p-1) ω / (n - α p))^{(p-1)/p}) ‖f‖_{Lᵖ}^{αp/n} (M f (x))^{1 - αp/n}`
  for `1 < p < n/α`.
* `PDEResLib.lintegral_rieszPotential_rpow_le`, `PDEResLib.eLpNorm_rieszPotential_le`: **the
  Hardy–Littlewood–Sobolev inequality** (strong type `(p, q)`), for `ℝ≥0∞`-valued `f`;
  `PDEResLib.eLpNorm_rieszPotential_enorm_le`: the same for `‖f‖` with `f` valued in a normed group.
* `PDEResLib.lintegral_mul_rieszPotential_le`,
  `PDEResLib.lintegral_lintegral_mul_rpow_mul_le`: **the bilinear form**
  `∫∫ g(x) ‖x - y‖^{α-n} f(y) ≤ C ‖f‖_{Lᵖ} ‖g‖_{Lʳ}` for `p, r > 1`,
  `1/p + 1/r + (n-α)/n = 2`, with the constant `C` of the `(p, q)` bound.
* `PDEResLib.lintegral_lintegral_mul_norm_sub_rpow_mul_le`: the same with the kernel `‖x - y‖^γ`,
  `-n < γ < 0`, `1/p + 1/r = 2 + γ/n` (the form used for the cancellation lemma of kinetic
  theory).

Auxiliary: the kernel estimates `PDEResLib.lintegral_ball_rpow_mul_le_maximalFunction` (near part,
`∫_{B(x,R)} ‖x-y‖^{α-n} f(y) ≤ n R^α ω / α · M f (x)`, by the layer-cake decomposition of the
kernel, `PDEResLib.lintegral_ball_rpow_mul_eq`) and `PDEResLib.lintegral_compl_ball_rpow_mul_le`
(far part, by Hölder); `PDEResLib.measurable_rieszPotential`, `PDEResLib.rieszPotential_congr_ae`.

## Implementation notes

* **Route.** Hedberg's proof: split the kernel at the radius `R`, bound the near part by the
  maximal function and the far part by Hölder's inequality, and choose
  `R = (‖f‖_{Lᵖ} / M f (x))^{p/n}`. Then the strong type `(p, p)` of the maximal function
  (`Toolkit/HarmonicAnalysis/Potential/MaximalFunction.lean`, proved there from the Vitali covering
  lemma and the layer-cake formula) gives the inequality. This avoids an off-diagonal Marcinkiewicz
  interpolation theorem, which neither Mathlib nor PDEResLib has, and gives explicit constants.
* **The kernel.** `‖x - y‖^{α-n}` is the `ℝ≥0∞`-power `‖x - y‖ₑ ^ (α - n)`, equal to `∞` on the
  diagonal; the diagonal is `μ`-null. For `α = 1` this is the kernel of the Riesz potential
  of order one of `Sobolev/Embeddings/Cone/RieszPotential.lean` (`PDEResLib.rieszKernel`, which uses
  the real power and differs only at `y = x`); the bridge is in the critical Sobolev embedding
  file. A separate general-`α` object is needed because `rieszKernel` is defined for order one
  only.
* `f` is `ℝ≥0∞`-valued and only a.e.-measurable. No normalisation constant is put in front of the
  potential.
-/

open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The **Riesz potential** of order `α`, `I_α f (x) = ∫ ‖x - y‖^{α-n} f(y) dμ(y)` (`n = dim E`),
of `f : E → ℝ≥0∞`. The kernel is the `ℝ≥0∞`-power, `∞` on the diagonal for `α < n`. -/
def rieszPotential (α : ℝ) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ

/-- The constant of the Hardy–Littlewood–Sobolev inequality for `I_α : Lᵖ → L^q`,
`1/q = 1/p - α/n`:
`(n ω / α + (n (p-1) ω / (n - α p))^{(p-1)/p}) · (2ᵖ 3ⁿ p/(p-1))^{1/p - α/n}`,
`ω = μ(B(0,1))`, `n = dim E`. -/
def rieszPotentialConst (α p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (finrank ℝ E / α) * μ (ball (0 : E) 1) +
    (ENNReal.ofReal (finrank ℝ E * (p - 1) / (finrank ℝ E - α * p)) * μ (ball (0 : E) 1)) ^
      ((p - 1) / p)) *
    (2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1))) ^ (1 / p - α / finrank ℝ E)

variable {μ}

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The constant of the Hardy–Littlewood–Sobolev inequality is finite for `p > 1`, `αp < n`. -/
theorem rieszPotentialConst_lt_top [IsFiniteMeasureOnCompacts μ]
    {α p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hαp : α * p < finrank ℝ E) : rieszPotentialConst μ α p < ⊤ := by
  have hn : (0 : ℝ) < finrank ℝ E := by nlinarith
  have hq : 0 ≤ 1 / p - α / finrank ℝ E := by
    rw [sub_nonneg, div_le_div_iff₀ hn (by linarith)]; linarith
  refine ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    measure_ball_lt_top, ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)⟩)
    (ENNReal.rpow_lt_top_of_nonneg hq ?_)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (by simp)) ENNReal.ofReal_ne_top
  exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)

omit [μ.IsAddHaarMeasure] in
/-- The Riesz potential of a measurable function is measurable. -/
theorem measurable_rieszPotential [SigmaFinite μ] {α : ℝ} {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rieszPotential μ α f) :=
  Measurable.lintegral_prod_right' (f := fun q : E × E ↦ ‖q.1 - q.2‖ₑ ^ (α - finrank ℝ E) * f q.2)
    (((measurable_fst.sub measurable_snd).eNorm.pow_const _).mul (hf.comp measurable_snd))

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The Riesz potential only depends on the a.e. class of `f`. -/
theorem rieszPotential_congr_ae {α : ℝ} {f g : E → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    rieszPotential μ α f = rieszPotential μ α g := by
  ext x
  exact lintegral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

omit [μ.IsAddHaarMeasure] in
/-- The Riesz potential of an a.e.-measurable function is measurable. -/
theorem measurable_rieszPotential_of_aemeasurable [SigmaFinite μ] {α : ℝ} {f : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) : Measurable (rieszPotential μ α f) := by
  rw [rieszPotential_congr_ae hf.ae_eq_mk]
  exact measurable_rieszPotential hf.measurable_mk

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The Riesz potential of an a.e. vanishing function vanishes. -/
theorem rieszPotential_eq_zero_of_ae_eq_zero {α : ℝ} {f : E → ℝ≥0∞} (h : f =ᵐ[μ] 0) (x : E) :
    rieszPotential μ α f x = 0 := by
  rw [rieszPotential_congr_ae h]; simp [rieszPotential]

/-! ### The near and far parts of the kernel -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Translation of an integral over the complement of a ball:
`∫_{B(x,R)ᶜ} F(y - x) dμ(y) = ∫_{B(0,R)ᶜ} F dμ`. -/
theorem setLIntegral_compl_ball_comp_sub [μ.IsAddLeftInvariant] (F : E → ℝ≥0∞) (x : E) (R : ℝ) :
    ∫⁻ y in (ball x R)ᶜ, F (y - x) ∂μ = ∫⁻ z in (ball 0 R)ᶜ, F z ∂μ := by
  have hpre : (· - x) ⁻¹' (ball (0 : E) R)ᶜ = (ball x R)ᶜ := by ext y; simp [dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_sub_right μ x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight x) F _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The superlevel sets of the truncated kernel are balls: for `b < 0`, `R > 0` and `s > 0`,
`{y ∈ B(x, R) | ‖x - y‖ᵇ > s} = B(x, min R (s^{1/b}))`. -/
theorem ball_inter_setOf_lt_rpow {b R s : ℝ} (hb : b < 0) (hR : 0 < R) (hs : 0 < s) (x : E) :
    ball x R ∩ {y | ENNReal.ofReal s < ‖x - y‖ₑ ^ b} = ball x (min R (s ^ (1 / b))) := by
  ext y
  simp only [mem_inter_iff, mem_ball, mem_ofPred_eq, lt_min_iff]
  rcases eq_or_ne y x with rfl | hyx
  · simp [ENNReal.zero_rpow_of_neg hb, hR, Real.rpow_pos_of_pos hs]
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx.symm)
  rw [dist_comm, dist_eq_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hd,
    ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hd _), one_div,
    Real.lt_rpow_inv_iff_of_neg hd hs hb]

omit [μ.IsAddHaarMeasure] in
/-- **The layer-cake decomposition of the truncated kernel**: for `α < n`, `R > 0` and measurable
`g`, `∫_{B(x,R)} ‖x-y‖^{α-n} g(y) dμ(y) = ∫_{(0,∞)} ∫_{B(x, ρ(s))} g dμ ds` with
`ρ(s) = min R (s^{1/(α-n)})`. -/
theorem lintegral_ball_rpow_mul_eq [SigmaFinite μ]
    {α : ℝ} (hα : α < finrank ℝ E) {R : ℝ} (hR : 0 < R)
    {g : E → ℝ≥0∞} (hg : Measurable g) (x : E) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * g y ∂μ =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in ball x (min R (s ^ (1 / (α - finrank ℝ E)))), g y ∂μ := by
  set k : E → ℝ≥0∞ := fun y ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E)
  have hk : Measurable k := (measurable_const.sub measurable_id).eNorm.pow_const _
  have h := lintegral_rpow_eq_lintegral_meas_lt (ν := (μ.restrict (ball x R)).withDensity g)
    hk.aemeasurable one_pos
  simp only [ENNReal.rpow_one, sub_self, Real.rpow_zero, mul_one, ENNReal.ofReal_one] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hk] at h
  simp_rw [mul_comm _ (g _)]
  refine h.trans (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_)
  have hm : MeasurableSet {y | ENNReal.ofReal s < k y} := measurableSet_lt measurable_const hk
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm, inter_comm,
    ball_inter_setOf_lt_rpow (by linarith) hR hs x]

/-- `∫_{B(x,R)} ‖x - y‖^{α-n} dμ(y) = n R^α ω / α` for `0 < α`, `R > 0`, `n = dim E ≥ 1`. -/
theorem setLIntegral_ball_enorm_sub_rpow [Nontrivial E] {α : ℝ} (hα0 : 0 < α) {R : ℝ}
    (hR : 0 < R) (x : E) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ =
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) := by
  simp_rw [eNorm_sub_rev x]
  rw [setLIntegral_ball_norm_sub μ (fun z ↦ ‖z‖ₑ ^ (α - finrank ℝ E)) x R,
    lintegral_ball_norm_rpow μ (by linarith) hR, add_sub_cancel]

/-- **The near part of the kernel**: for `0 < α < n`, `R > 0` and a.e.-measurable `f`,
`∫_{B(x,R)} ‖x - y‖^{α-n} f(y) dμ(y) ≤ n R^α ω / α · M f (x)`. -/
theorem lintegral_ball_rpow_mul_le_maximalFunction {α : ℝ} (hα0 : 0 < α)
    (hα : α < finrank ℝ E) {R : ℝ} (hR : 0 < R) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (x : E) :
    ∫⁻ y in ball x R, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ≤
      ENNReal.ofReal (finrank ℝ E * R ^ α / α) * μ (ball (0 : E) 1) * maximalFunction μ f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hα0.trans hα)
  rw [maximalFunction_congr_ae hf.ae_eq_mk, lintegral_congr_ae (ae_restrict_of_ae
    (hf.ae_eq_mk.mono fun y hy ↦ congrArg (‖x - y‖ₑ ^ (α - finrank ℝ E) * ·) hy)),
    lintegral_ball_rpow_mul_eq hα hR hf.measurable_mk x,
    ← setLIntegral_ball_enorm_sub_rpow hα0 hR x, ← lintegral_mul_const _ (by fun_prop),
    lintegral_ball_rpow_mul_eq hα hR measurable_const x]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  rw [setLIntegral_const, mul_comm]
  exact lintegral_ball_le_measure_mul_maximalFunction _ x (lt_min hR (Real.rpow_pos_of_pos hs _))

/-- **The far part of the kernel**: for `1 < p`, `α p < n`, `R > 0` and a.e.-measurable `f`,
`∫_{B(x,R)ᶜ} ‖x - y‖^{α-n} f(y) dμ(y) ≤ (n (p-1) ω / (n - α p))^{(p-1)/p} R^{α - n/p} ‖f‖_{Lᵖ}`
(Hölder's inequality). -/
theorem lintegral_compl_ball_rpow_mul_le {α p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hαp : α * p < finrank ℝ E)
    {R : ℝ} (hR : 0 < R) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (x : E) :
    ∫⁻ y in (ball x R)ᶜ, ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ≤
      (ENNReal.ofReal (finrank ℝ E * (p - 1) / (finrank ℝ E - α * p)) * μ (ball (0 : E) 1)) ^
        ((p - 1) / p) * ENNReal.ofReal (R ^ (α - finrank ℝ E / p)) *
          (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) := by
  have hp1 : 0 < p - 1 := by linarith
  have hnαp : 0 < finrank ℝ E - α * p := by linarith
  have hn : (0 : ℝ) < finrank ℝ E := by nlinarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hn)
  have hconj : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have he : finrank ℝ E + (α - finrank ℝ E) * (p / (p - 1)) =
      -((finrank ℝ E - α * p) / (p - 1)) := by field_simp; ring
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hconj (by fun_prop) hf.restrict).trans
    (mul_le_mul' (le_of_eq ?_) (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
      (by positivity)))
  simp_rw [← ENNReal.rpow_mul, eNorm_sub_rev x]
  rw [setLIntegral_compl_ball_comp_sub (fun z ↦ ‖z‖ₑ ^ ((α - finrank ℝ E) * (p / (p - 1)))) x R,
    lintegral_compl_ball_norm_rpow μ (by linarith [div_pos hnαp hp1]) hR, he, neg_neg, one_div_div,
    show finrank ℝ E * R ^ (-((finrank ℝ E - α * p) / (p - 1))) /
        ((finrank ℝ E - α * p) / (p - 1)) = finrank ℝ E * (p - 1) / (finrank ℝ E - α * p) *
        R ^ (-((finrank ℝ E - α * p) / (p - 1))) by field_simp,
    ENNReal.ofReal_mul (by positivity), mul_right_comm, ENNReal.mul_rpow_of_nonneg _ _
      (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul hR.le]
  congr 3
  field_simp
  ring

/-! ### The pointwise inequality and the strong type -/

omit [BorelSpace E] in
/-- A function vanishing a.e. on every ball around `x` vanishes a.e. -/
private theorem ae_eq_zero_of_maximalFunction_eq_zero {f : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    {x : E} (h : maximalFunction μ f x = 0) : f =ᵐ[μ] 0 := by
  have hk : ∀ k : ℕ, ∀ᵐ y ∂μ.restrict (ball x (k + 1)), f y = 0 := fun k ↦ by
    have h0 := lintegral_ball_le_measure_mul_maximalFunction (μ := μ) f x
      (r := k + 1) (by positivity)
    rw [h, mul_zero, nonpos_iff_eq_zero] at h0
    exact (lintegral_eq_zero_iff' hf.restrict).1 h0
  have := (ae_restrict_iUnion_iff (fun k : ℕ ↦ ball x (k + 1)) (fun y ↦ f y = 0)).2 hk
  rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at this

/-- Every `c ∈ (0, ∞)` in `ℝ≥0∞` is `eᵃ` for a real `a`: products and powers of such numbers
become linear expressions in the exponents. -/
theorem exists_eq_ofReal_exp {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) :
    ∃ a, c = ENNReal.ofReal (Real.exp a) :=
  ⟨Real.log c.toReal, by rw [Real.exp_log (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]⟩

/-- **Hedberg's pointwise inequality**: for `0 < α`, `1 < p`, `α p < n` and a.e.-measurable
`f : E → ℝ≥0∞`,
`I_α f (x) ≤ (n ω / α + (n (p-1) ω / (n - α p))^{(p-1)/p}) (∫ fᵖ)^{α/n} (M f (x))^{1 - αp/n}`,
`ω = μ(B(0,1))`. Note `(∫ fᵖ)^{α/n} = ‖f‖_{Lᵖ}^{αp/n}`. -/
theorem rieszPotential_le_mul_maximalFunction_rpow {α p : ℝ} (hα0 : 0 < α) (hp : 1 < p)
    (hαp : α * p < finrank ℝ E) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (x : E) :
    rieszPotential μ α f x ≤
      (ENNReal.ofReal (finrank ℝ E / α) * μ (ball (0 : E) 1) +
        (ENNReal.ofReal (finrank ℝ E * (p - 1) / (finrank ℝ E - α * p)) *
          μ (ball (0 : E) 1)) ^ ((p - 1) / p)) *
        (∫⁻ y, f y ^ p ∂μ) ^ (α / finrank ℝ E) *
          maximalFunction μ f x ^ (1 - α * p / finrank ℝ E) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hp0 : 0 < p := by linarith
  have hn : 0 < n := by nlinarith
  have hα : α < n := by nlinarith
  have hθ : 0 < 1 - α * p / n := by rwa [sub_pos, div_lt_one hn]
  set A := ENNReal.ofReal (n / α) * μ (ball (0 : E) 1)
  set B := (ENNReal.ofReal (n * (p - 1) / (n - α * p)) * μ (ball (0 : E) 1)) ^ ((p - 1) / p)
  set J := ∫⁻ y, f y ^ p ∂μ
  set M := maximalFunction μ f x
  -- degenerate cases
  by_cases hf0 : f =ᵐ[μ] 0
  · simp [rieszPotential_eq_zero_of_ae_eq_zero hf0 x]
  have hJ0 : J ≠ 0 := fun h ↦ hf0 (((lintegral_eq_zero_iff' (hf.pow_const p)).1 h).mono
    fun y hy ↦ (ENNReal.rpow_eq_zero_iff_of_pos hp0).1 hy)
  have hM0 : M ≠ 0 := fun h ↦ hf0 (ae_eq_zero_of_maximalFunction_eq_zero hf h)
  have hA0 : A + B ≠ 0 := by
    simp [A, (measure_ball_pos μ (0 : E) one_pos).ne', div_pos hn hα0]
  rcases eq_or_ne J ⊤ with hJt | hJt
  · have hMθ : M ^ (1 - α * p / n) ≠ 0 := by simp [hM0, (div_lt_one hn).2 hαp |>.le]
    simp [hJt, hA0, div_pos hα0 hn, hMθ]
  rcases eq_or_ne M ⊤ with hMt | hMt
  · simp [hMt, hA0, hJ0, hJt, hθ]
  -- write `J = exp a`, `M = exp b` and split at the radius `R` with `R^{n/p} M = J^{1/p}`
  obtain ⟨a, ha⟩ := exists_eq_ofReal_exp hJ0 hJt
  obtain ⟨b, hb⟩ := exists_eq_ofReal_exp hM0 hMt
  have hR := Real.exp_pos (p / n * (a / p - b))
  rw [rieszPotential, ← lintegral_add_compl _ (measurableSet_ball (x := x)
    (ε := Real.exp (p / n * (a / p - b))))]
  refine (add_le_add (lintegral_ball_rpow_mul_le_maximalFunction hα0 hα hR hf x)
    (lintegral_compl_ball_rpow_mul_le hα0 hp hαp hR hf x)).trans_eq ?_
  rw [mul_div_right_comm, ENNReal.ofReal_mul (by positivity), mul_right_comm (ENNReal.ofReal _)]
  change A * _ * M + B * _ * J ^ (1 / p) = _
  rw [ha, hb]
  simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_mul]
  congr 4 <;> · field_simp; ring

/-- **The Hardy–Littlewood–Sobolev inequality** (strong type `(p, q)`), integral form: for
`0 < α < n`, `1 < p`, `q > 0` with `1/q = 1/p - α/n` and a.e.-measurable `f : E → ℝ≥0∞`,
`∫ (I_α f)^q ≤ C^q (∫ fᵖ)^{q/p}`, `C = rieszPotentialConst μ α p`. -/
theorem lintegral_rieszPotential_rpow_le {α p q : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    (hp : 1 < p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - α / finrank ℝ E) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, rieszPotential μ α f x ^ q ∂μ ≤
      rieszPotentialConst μ α p ^ q * (∫⁻ y, f y ^ p ∂μ) ^ (q / p) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn : 0 < n := hα0.trans hα
  have hp0 : 0 < p := by linarith
  have hαp : α * p < n := by
    have h1 : α / n < p⁻¹ := by linarith [inv_pos.2 hq]
    rwa [lt_inv_comm₀ (by positivity) hp0, inv_div, lt_div_iff₀ hα0, mul_comm] at h1
  set A := ENNReal.ofReal (n / α) * μ (ball (0 : E) 1) +
    (ENNReal.ofReal (n * (p - 1) / (n - α * p)) * μ (ball (0 : E) 1)) ^ ((p - 1) / p)
  set K : ℝ≥0∞ := 2 ^ p * 3 ^ finrank ℝ E * ENNReal.ofReal (p / (p - 1))
  set J := ∫⁻ y, f y ^ p ∂μ
  have hθq : (1 - α * p / n) * q = p := by
    have : 1 - α * p / n = p * q⁻¹ := by rw [hpq]; field_simp
    rw [this, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]
  have hJq : α / n * q + 1 = q / p := by
    have : α / n = p⁻¹ - q⁻¹ := by linarith
    rw [this]; field_simp; ring
  have hpw : ∀ x, rieszPotential μ α f x ^ q ≤
      A ^ q * J ^ (α / n * q) * maximalFunction μ f x ^ p := fun x ↦ by
    calc rieszPotential μ α f x ^ q
        ≤ (A * J ^ (α / n) * maximalFunction μ f x ^ (1 - α * p / n)) ^ q :=
          ENNReal.rpow_le_rpow (rieszPotential_le_mul_maximalFunction_rpow hα0 hp hαp hf x) hq.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hθq]
  have hconst : rieszPotentialConst μ α p ^ q = A ^ q * K := by
    rw [rieszPotentialConst, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
      show (1 / p - α / finrank ℝ E) * q = 1 by
        rw [one_div, ← hn_def, ← hpq, inv_mul_cancel₀ hq.ne'],
      ENNReal.rpow_one]
  calc ∫⁻ x, rieszPotential μ α f x ^ q ∂μ
      ≤ ∫⁻ x, A ^ q * J ^ (α / n * q) * maximalFunction μ f x ^ p ∂μ := lintegral_mono hpw
    _ = A ^ q * J ^ (α / n * q) * ∫⁻ x, maximalFunction μ f x ^ p ∂μ :=
        lintegral_const_mul _ ((measurable_maximalFunction f).pow_const p)
    _ ≤ A ^ q * J ^ (α / n * q) * (K * J) := by
        gcongr; exact lintegral_maximalFunction_rpow_le hf hp
    _ = _ := by
        rw [hconst, ← hJq, ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one,
          ENNReal.rpow_one]
        ring

/-- **The Hardy–Littlewood–Sobolev inequality** (strong type `(p, q)`): for `0 < α < n`,
`1 < p`, `1/q = 1/p - α/n` (`p, q ∈ ℝ≥0`) and a.e.-measurable `f : E → ℝ≥0∞`,
`‖I_α f‖_{L^q} ≤ C ‖f‖_{Lᵖ}` with
`C = rieszPotentialConst μ α p = (n ω/α + (n (p-1) ω/(n - α p))^{(p-1)/p}) (2ᵖ 3ⁿ p/(p-1))^{1/q}`,
`ω = μ(B(0,1))`, `n = dim E`. -/
theorem eLpNorm_rieszPotential_le {α : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E) {p q : ℝ≥0}
    (hp : 1 < p) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    eLpNorm (rieszPotential μ α f) q μ ≤ rieszPotentialConst μ α p * eLpNorm f p μ := by
  have hRm : AEStronglyMeasurable (rieszPotential μ α f) μ :=
    (measurable_rieszPotential_of_aemeasurable hf).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero hRm]
  have hq : 0 < (q : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hq0)
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by simpa using (zero_lt_one.trans hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.coe_ne_top hRm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.coe_ne_top hf.aestronglyMeasurable, one_div,
    ENNReal.rpow_inv_le_iff (by simpa using hq), ENNReal.mul_rpow_of_nonneg _ _ (by simp),
    ← ENNReal.rpow_mul, one_div_mul_eq_div]
  exact lintegral_rieszPotential_rpow_le hα0 hα (by exact_mod_cast hp) hq hpq hf

/-- **The Hardy–Littlewood–Sobolev inequality for normed-group-valued functions**:
`‖I_α ‖f‖‖_{L^q} ≤ C ‖f‖_{Lᵖ}` under the hypotheses of `PDEResLib.eLpNorm_rieszPotential_le`. -/
theorem eLpNorm_rieszPotential_enorm_le {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α)
    (hα : α < finrank ℝ E) {p q : ℝ≥0} (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - α / finrank ℝ E) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (rieszPotential μ α fun y ↦ ‖f y‖ₑ) q μ ≤ rieszPotentialConst μ α p * eLpNorm f p μ :=
  by simpa only [eLpNorm_eNorm f hf] using eLpNorm_rieszPotential_le hα0 hα hp hpq hf.eNorm

/-! ### The bilinear form -/

/-- **The bilinear Hardy–Littlewood–Sobolev inequality**: for `0 < α < n`, `p, r > 1` with
`1/p + 1/r + (n - α)/n = 2` and a.e.-measurable `f, g : E → ℝ≥0∞`,
`∫ g · I_α f ≤ C ‖f‖_{Lᵖ} ‖g‖_{Lʳ}`, `C = rieszPotentialConst μ α p`. -/
theorem lintegral_mul_rieszPotential_le {α p r : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    (hp : 1 < p) (hr : 1 < r) (hpr : p⁻¹ + r⁻¹ + (finrank ℝ E - α) / finrank ℝ E = 2)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, g x * rieszPotential μ α f x ∂μ ≤
      rieszPotentialConst μ α p * (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hn : (0 : ℝ) < finrank ℝ E := hα0.trans hα
  set q := r.conjExponent
  have hconj : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have hq : 0 < q := hconj.symm.pos
  have hpq : q⁻¹ = p⁻¹ - α / finrank ℝ E := by
    have h1 := hconj.inv_add_inv_eq_one
    have h2 : ((finrank ℝ E : ℝ) - α) / finrank ℝ E = 1 - α / finrank ℝ E := by field_simp
    linarith
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hg
    (measurable_rieszPotential_of_aemeasurable (α := α) hf).aemeasurable
  refine hH.trans ?_
  rw [mul_comm _ ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r))]
  gcongr
  rw [one_div q, ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, one_div_mul_eq_div]
  exact lintegral_rieszPotential_rpow_le hα0 hα hp hq hpq hf

/-- **The bilinear Hardy–Littlewood–Sobolev inequality, double-integral form**: for `0 < α < n`,
`p, r > 1` with `1/p + 1/r + (n - α)/n = 2` and a.e.-measurable `f, g : E → ℝ≥0∞`,
`∫∫ g(x) ‖x - y‖^{α-n} f(y) dμ(y) dμ(x) ≤ C ‖f‖_{Lᵖ} ‖g‖_{Lʳ}`,
`C = rieszPotentialConst μ α p`. -/
theorem lintegral_lintegral_mul_rpow_mul_le {α p r : ℝ} (hα0 : 0 < α) (hα : α < finrank ℝ E)
    (hp : 1 < p) (hr : 1 < r) (hpr : p⁻¹ + r⁻¹ + (finrank ℝ E - α) / finrank ℝ E = 2)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, ∫⁻ y, g x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ ∂μ ≤
      rieszPotentialConst μ α p * (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have h : ∀ x, ∫⁻ y, g x * ‖x - y‖ₑ ^ (α - finrank ℝ E) * f y ∂μ =
      g x * rieszPotential μ α f x := fun x ↦ by
    simp_rw [mul_assoc]
    exact lintegral_const_mul'' _
      (((measurable_const.sub measurable_id).eNorm.pow_const _).aemeasurable.mul hf)
  simp_rw [h]
  exact lintegral_mul_rieszPotential_le hα0 hα hp hr hpr hf hg

/-- **The bilinear inequality for the kernel `‖x - y‖^γ`, `-n < γ < 0`** (the form behind the
cancellation lemma of kinetic theory): for `p, r > 1` with `1/p + 1/r = 2 + γ/n` and
a.e.-measurable `f, g : E → ℝ≥0∞`,
`∫∫ g(x) ‖x - y‖^γ f(y) dμ(y) dμ(x) ≤ C ‖f‖_{Lᵖ} ‖g‖_{Lʳ}`,
`C = rieszPotentialConst μ (n + γ) p`. -/
theorem lintegral_lintegral_mul_norm_sub_rpow_mul_le {γ p r : ℝ} (hγ0 : -(finrank ℝ E : ℝ) < γ)
    (hγ : γ < 0) (hp : 1 < p) (hr : 1 < r) (hpr : p⁻¹ + r⁻¹ = 2 + γ / finrank ℝ E)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, ∫⁻ y, g x * ‖x - y‖ₑ ^ γ * f y ∂μ ∂μ ≤
      rieszPotentialConst μ (finrank ℝ E + γ) p * (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) *
        (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hpr' : p⁻¹ + r⁻¹ + ((finrank ℝ E : ℝ) - (finrank ℝ E + γ)) / finrank ℝ E = 2 := by
    rw [show (finrank ℝ E : ℝ) - (finrank ℝ E + γ) = -γ by ring, neg_div]
    linarith
  have h := lintegral_lintegral_mul_rpow_mul_le (μ := μ) (α := finrank ℝ E + γ) (by linarith)
    (by linarith) hp hr hpr' hf hg
  rwa [add_sub_cancel_left] at h

end PDEResLib
