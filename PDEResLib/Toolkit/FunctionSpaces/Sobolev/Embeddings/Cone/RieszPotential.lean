import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal

/-!
# The Riesz potential of order one on sets of finite measure

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`. The Riesz
kernel of order one is `|y|^{1 - n}` (`PDEResLib.rieszKernel`). This file proves the two estimates
behind the potential form of the Poincaré inequality (Gilbarg–Trudinger, Lemma 7.12):

* `PDEResLib.lintegral_rieszKernel_le`: the **kernel bound**
  `∫_A |x - z|^{1-n} dz ≤ K μ(A)^{1/n}`
  for every `x` and every set `A`, with the explicit constant `K = n μ(B(0,1)) + 1`: split `A` at
  the ball `B(x, R)`, `μ(B(x, R)) ~ μ(A)`, using
  `∫_{B(0, R)} |y|^{1-n} dy = R ∫_{B(0, 1)} |y|^{1-n} dy` (scaling), the value
  `∫_{B(0,1)} |y|^{1-n} dy = n μ(B(0,1))` (polar coordinates,
  `PDEResLib.lintegral_ball_rieszKernel`) and `|x - z|^{1-n} ≤ R^{1-n}` off the ball.
  `PDEResLib.exists_lintegral_rieszKernel_le` is the existential form.
* `PDEResLib.eLpNorm_lintegral_rieszKernel_le`: the **Schur test** for the Riesz potential
  `V_W g (x) = ∫_W |x - z|^{1-n} g(z) dz`: if `∫_W |x - z|^{1-n} dz ≤ M` for every `x`, then
  `‖V_W g‖_{Lᵖ(W)} ≤ M ‖g‖_{Lᵖ(W)}`, `1 ≤ p ≤ ∞` (Hölder for each `x`, then Tonelli).

Also `PDEResLib.setLIntegral_lintegral_rieszKernel_le` (`∫_A V_W g ≤ M ∫_W g` by Tonelli) and
`PDEResLib.eLpNorm_lintegral_rieszKernel_le_measure_rpow`
(`‖V_W g‖_{Lᵖ(W)} ≤ (n μ(B(0,1)) + 1) μ(W)^{1/n} ‖g‖_{Lᵖ(W)}`; existential form
`PDEResLib.exists_eLpNorm_lintegral_rieszKernel_le_measure_rpow`). For Lebesgue measure on `ℝⁿ` the
constant is `n π^{n/2} / Γ(n/2 + 1) + 1` (`Sobolev/Poincare/Mean/Constants.lean`).

The pointwise Hölder step of the Schur test is `PDEResLib.lintegral_mul_rpow_le_lintegral_rpow_mul`
(`Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`).

Auxiliary: `PDEResLib.rieszKernel_comp_smul` (homogeneity), `PDEResLib.rieszKernel_le_of_le`
(monotonicity), `PDEResLib.lintegral_ball_rieszKernel_lt_top`.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The **Riesz kernel of order one** `|y|^{1 - n}`, `n = dim E`, as an `ℝ≥0∞`-valued function (with
the value of the real power at `y = 0`, irrelevant for integrals). -/
def rieszKernel (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y‖ ^ (1 - (finrank ℝ E : ℝ)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Riesz kernel is even. -/
theorem rieszKernel_neg (y : E) : rieszKernel (-y) = rieszKernel y := by
  simp [rieszKernel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|x - z|^{1-n} = |z - x|^{1-n}`. -/
theorem rieszKernel_sub_comm (x z : E) : rieszKernel (x - z) = rieszKernel (z - x) := by
  rw [← neg_sub, rieszKernel_neg]

omit [FiniteDimensional ℝ E] in
/-- The Riesz kernel is measurable. -/
theorem measurable_rieszKernel : Measurable (rieszKernel : E → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Homogeneity of degree `1 - n`: `|R y|^{1-n} = R^{1-n} |y|^{1-n}` for `R ≥ 0`. -/
theorem rieszKernel_comp_smul {R : ℝ} (hR : 0 ≤ R) (y : E) :
    rieszKernel (R • y) = ENNReal.ofReal (R ^ (1 - (finrank ℝ E : ℝ))) * rieszKernel y := by
  rw [rieszKernel, rieszKernel, norm_smul, Real.norm_of_nonneg hR,
    Real.mul_rpow hR (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hR _)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Off the ball of radius `R > 0`, the Riesz kernel is at most `R^{1-n}`. -/
theorem rieszKernel_le_of_le (hn : 0 < finrank ℝ E) {R : ℝ} (hR : 0 < R) {y : E}
    (hy : R ≤ ‖y‖) : rieszKernel y ≤ ENNReal.ofReal (R ^ (1 - (finrank ℝ E : ℝ))) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hy (by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
    linarith))

/-- The Riesz kernel is integrable on the unit ball: `∫_{B(0,1)} |y|^{1-n} dy < ∞`. -/
theorem lintegral_ball_rieszKernel_lt_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) : ∫⁻ y in ball (0 : E) 1, rieszKernel y ∂μ < ∞ := by
  have hint : IntegrableOn (fun y : E ↦ ‖y‖ ^ (1 - (finrank ℝ E : ℝ))) (ball 0 1) μ := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (finrank ℝ E : ℝ) - 1) hn
      (by linarith) (ae_of_all _ fun y ↦ ?_)
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable)
    rw [one_mul, neg_sub, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hint.2
  rw [rieszKernel, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **The integral of the Riesz kernel over the unit ball** (polar coordinates):
`∫_{B(0,1)} |y|^{1-n} dy = n μ(B(0,1))`. For Lebesgue measure on `ℝⁿ` this is the area
`n ωₙ = 2 π^{n/2} / Γ(n/2)` of the unit sphere. -/
theorem lintegral_ball_rieszKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∫⁻ y in ball (0 : E) 1, rieszKernel y ∂μ = finrank ℝ E * μ (ball (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hae : ∀ᵐ y ∂μ.restrict (ball (0 : E) 1),
      rieszKernel y = ‖y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with y hy
    simp only [rieszKernel, ← ofReal_norm]
    exact (ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)).symm
  rw [lintegral_congr_ae hae, lintegral_ball_norm_rpow μ (by linarith) one_pos]
  simp

/-- **The kernel bound with an explicit constant** (Gilbarg–Trudinger, (7.31)):
`∫_A |x - z|^{1-n} dz ≤ (n μ(B(0,1)) + 1) μ(A)^{1/n}` for every `x ∈ E` and every set `A ⊆ E`.

The constant is `n μ(B(0,1)) + 1 = ∫_{B(0,1)} |y|^{1-n} dy + 1`
(`PDEResLib.lintegral_ball_rieszKernel`). For Lebesgue measure on `ℝⁿ` it is
`n π^{n/2} / Γ(n/2 + 1) + 1`, at most the classical constant `2 ∫_{B(0,1)} |y|^{1-n} dy + 1`. -/
theorem lintegral_rieszKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) (x : E) (A : Set E) :
    ∫⁻ z in A, rieszKernel (x - z) ∂μ ≤
      (finrank ℝ E * μ (ball (0 : E) 1) + 1) * μ A ^ (1 / (finrank ℝ E : ℝ)) := by
  set n := finrank ℝ E
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set I := ∫⁻ y in ball (0 : E) 1, rieszKernel y ∂μ
  have hIeq : I = n * μ (ball (0 : E) 1) := lintegral_ball_rieszKernel μ hn
  rcases eq_or_ne (μ A) 0 with hA0 | hA0
  · simp [Measure.restrict_eq_zero.2 hA0]
  rcases eq_or_ne (μ A) ∞ with hAt | hAt
  · rw [hAt, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simp)]
    exact le_top
  set R := (μ A).toReal ^ (1 / (n : ℝ))
  have hA : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 hAt
  have hR : 0 < R := Real.rpow_pos_of_pos hA _
  have hRn : R ^ (n : ℝ) = (μ A).toReal := by
    rw [← Real.rpow_mul hA.le, one_div_mul_cancel hnR.ne', Real.rpow_one]
  -- the integral over the ball `B(x, R)`: `R ∫_{B(0,1)} |y|^{1-n} dy`, by scaling
  have hball : ∫⁻ z, (ball x R).indicator (fun z ↦ rieszKernel (x - z)) z ∂μ =
      ENNReal.ofReal R * I := by
    have h1 : ∀ z, (ball x R).indicator (fun z ↦ rieszKernel (x - z)) z =
        (ball (0 : E) R).indicator rieszKernel (x - z) := fun z ↦ by
      simp only [indicator, mem_ball, dist_eq_norm, sub_zero, norm_sub_rev]
    simp_rw [h1]
    rw [lintegral_sub_left_eq_self]
    have h2 := lintegral_comp_homothety (μ := μ) 0 hR.ne' ((ball (0 : E) R).indicator rieszKernel)
    simp only [zero_add, sub_zero] at h2
    have h3 : ∀ u : E, (ball (0 : E) R).indicator rieszKernel (R • u) =
        ENNReal.ofReal (R ^ (1 - (n : ℝ))) * (ball (0 : E) 1).indicator rieszKernel u := by
      intro u
      by_cases hu : u ∈ ball (0 : E) 1
      · have hRu : R • u ∈ ball (0 : E) R := by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
          rw [mem_ball, dist_zero_right] at hu
          nlinarith
        rw [indicator_of_mem hRu, indicator_of_mem hu, rieszKernel_comp_smul hR.le]
      · have hRu : R • u ∉ ball (0 : E) R := by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, not_lt]
          rw [mem_ball, dist_zero_right, not_lt] at hu
          nlinarith
        rw [indicator_of_notMem hRu, indicator_of_notMem hu, mul_zero]
    simp_rw [h3] at h2
    rw [lintegral_const_mul _ (measurable_rieszKernel.indicator measurableSet_ball),
      lintegral_indicator measurableSet_ball] at h2
    have hRn' : (R ^ n : ℝ) * R ^ (1 - (n : ℝ)) = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]; simp
    have hinv : ENNReal.ofReal (R ^ n) * ENNReal.ofReal |R ^ n|⁻¹ = 1 := by
      rw [abs_of_pos (pow_pos hR n), ← ENNReal.ofReal_mul (pow_pos hR n).le,
        mul_inv_cancel₀ (pow_pos hR n).ne', ENNReal.ofReal_one]
    calc ∫⁻ y, (ball (0 : E) R).indicator rieszKernel y ∂μ
        = ENNReal.ofReal (R ^ n) * ENNReal.ofReal |R ^ n|⁻¹ *
            ∫⁻ y, (ball (0 : E) R).indicator rieszKernel y ∂μ := by rw [hinv, one_mul]
      _ = ENNReal.ofReal (R ^ n) * (ENNReal.ofReal (R ^ (1 - (n : ℝ))) * I) := by
        rw [mul_assoc, ← h2]
      _ = ENNReal.ofReal R * I := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hR n).le, hRn']
  have hRA : ENNReal.ofReal (R ^ (1 - (n : ℝ))) * μ A = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal hAt, ← hRn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← Real.rpow_add hR]
    norm_num
  have hRpow : ENNReal.ofReal R = μ A ^ (1 / (n : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hAt]
  calc ∫⁻ z in A, rieszKernel (x - z) ∂μ
      ≤ ∫⁻ z in A, ((ball x R).indicator (fun z ↦ rieszKernel (x - z)) z +
          ENNReal.ofReal (R ^ (1 - (n : ℝ)))) ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ ball x R
        · rw [indicator_of_mem hz]; exact le_self_add
        · rw [indicator_of_notMem hz, zero_add]
          refine rieszKernel_le_of_le hn hR ?_
          rw [mem_ball, dist_eq_norm, not_lt] at hz
          rwa [norm_sub_rev]
    _ = ∫⁻ z in A, (ball x R).indicator (fun z ↦ rieszKernel (x - z)) z ∂μ +
          ENNReal.ofReal (R ^ (1 - (n : ℝ))) * μ A := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z, (ball x R).indicator (fun z ↦ rieszKernel (x - z)) z ∂μ +
          ENNReal.ofReal (R ^ (1 - (n : ℝ))) * μ A := by
        gcongr; exact Measure.restrict_le_self
    _ = ENNReal.ofReal R * (I + 1) := by rw [hball, hRA, mul_add, mul_one]
    _ = (n * μ (ball (0 : E) 1) + 1) * μ A ^ (1 / (n : ℝ)) := by
        rw [hRpow, mul_comm, hIeq]

/-- **The kernel bound** (Gilbarg–Trudinger, (7.31)): there is `K = K(E, μ)` with
`∫_A |x - z|^{1-n} dz ≤ K μ(A)^{1/n}` for every `x ∈ E` and every set `A ⊆ E`; explicitly
`K = n μ(B(0,1)) + 1` (`PDEResLib.lintegral_rieszKernel_le`). -/
theorem exists_lintegral_rieszKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∃ K : ℝ≥0, ∀ (x : E) (A : Set E),
      ∫⁻ z in A, rieszKernel (x - z) ∂μ ≤ K * μ A ^ (1 / (finrank ℝ E : ℝ)) :=
  ⟨finrank ℝ E * (μ (ball (0 : E) 1)).toNNReal + 1, fun x A ↦ by
    simpa [ENNReal.coe_toNNReal measure_ball_lt_top.ne] using lintegral_rieszKernel_le μ hn x A⟩

omit [μ.IsAddHaarMeasure] in
/-- **The Schur test for the Riesz potential** (Gilbarg–Trudinger, Lemma 7.12): if
`∫_W |x - z|^{1-n} dz ≤ M` for every `x`, then the potential
`V g (x) = ∫_W |x - z|^{1-n} g(z) dz` satisfies `‖V g‖_{Lᵖ(W)} ≤ M ‖g‖_{Lᵖ(W)}` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_lintegral_rieszKernel_le [SigmaFinite μ] {W : Set E} {M : ℝ≥0∞}
    (hM : ∀ x, ∫⁻ z in W, rieszKernel (x - z) ∂μ ≤ M) {g : E → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict W)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ z in W, rieszKernel (x - z) * g z ∂μ) p (μ.restrict W) ≤
      M * eLpNorm g p (μ.restrict W) := by
  have hkm : ∀ x, Measurable fun z : E ↦ rieszKernel (x - z) := fun x ↦
    measurable_rieszKernel.comp (measurable_const.sub measurable_id)
  have hprod₀ : AEMeasurable (Function.uncurry fun x z ↦ rieszKernel (x - z) * g z)
      ((μ.restrict W).prod (μ.restrict W)) :=
    (measurable_rieszKernel.comp measurable_sub).aemeasurable.mul
      (hg.comp_snd (μ := μ.restrict W))
  have hmeas : AEStronglyMeasurable (fun x ↦ ∫⁻ z in W, rieszKernel (x - z) * g z ∂μ)
      (μ.restrict W) :=
    hprod₀.lintegral_prod_right'.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top hmeas, eLpNorm_exponent_top hg.aestronglyMeasurable]
    have hae : ∀ᵐ z ∂μ.restrict W, g z ≤ eLpNormEssSup g (μ.restrict W) := by
      simpa using ae_le_eLpNormEssSup (f := g) (μ := μ.restrict W)
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
    simp only [eNorm_eq_self]
    calc ∫⁻ z in W, rieszKernel (x - z) * g z ∂μ
        ≤ ∫⁻ z in W, rieszKernel (x - z) * eLpNormEssSup g (μ.restrict W) ∂μ :=
          lintegral_mono_ae (hae.mono fun z hz ↦ mul_le_mul_right hz _)
      _ = (∫⁻ z in W, rieszKernel (x - z) ∂μ) * eLpNormEssSup g (μ.restrict W) :=
          lintegral_mul_const _ (hkm x)
      _ ≤ M * eLpNormEssSup g (μ.restrict W) := mul_le_mul_left (hM x) _
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q := p.toReal
  have hq : 1 ≤ q := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hq0 : 0 < q := by linarith
  -- the pointwise Hölder bound
  have hpt' : ∀ x, (∫⁻ z in W, rieszKernel (x - z) * g z ∂μ) ^ q ≤
      M ^ (q - 1) * ∫⁻ z in W, rieszKernel (x - z) * g z ^ q ∂μ := fun x ↦
    (lintegral_mul_rpow_le_lintegral_rpow_mul (hkm x).aemeasurable hg hq).trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow (hM x) (by linarith)) _)
  -- Tonelli and the kernel bound in the other variable
  have hprod : AEMeasurable (Function.uncurry fun x z ↦ rieszKernel (x - z) * g z ^ q)
      ((μ.restrict W).prod (μ.restrict W)) :=
    (measurable_rieszKernel.comp measurable_sub).aemeasurable.mul
      ((hg.pow_const q).comp_snd (μ := μ.restrict W))
  have hswap : ∫⁻ x in W, ∫⁻ z in W, rieszKernel (x - z) * g z ^ q ∂μ ∂μ ≤
      M * ∫⁻ z in W, g z ^ q ∂μ := by
    rw [lintegral_lintegral_swap hprod]
    calc ∫⁻ z in W, ∫⁻ x in W, rieszKernel (x - z) * g z ^ q ∂μ ∂μ
        = ∫⁻ z in W, (∫⁻ x in W, rieszKernel (z - x) ∂μ) * g z ^ q ∂μ := by
          refine lintegral_congr fun z ↦ ?_
          simp_rw [rieszKernel_sub_comm _ z]
          exact lintegral_mul_const _ (hkm z)
      _ ≤ ∫⁻ z in W, M * g z ^ q ∂μ := lintegral_mono fun z ↦ mul_le_mul_left (hM z) _
      _ = M * ∫⁻ z in W, g z ^ q ∂μ := lintegral_const_mul'' _ (hg.pow_const q)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x in W, (∫⁻ z in W, rieszKernel (x - z) * g z ∂μ) ^ q ∂μ) ^ (1 / q)
      ≤ (M ^ (q - 1) * (M * ∫⁻ z in W, g z ^ q ∂μ)) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc _ ≤ ∫⁻ x in W, M ^ (q - 1) * ∫⁻ z in W, rieszKernel (x - z) * g z ^ q ∂μ ∂μ :=
              lintegral_mono hpt'
          _ = M ^ (q - 1) * ∫⁻ x in W, ∫⁻ z in W, rieszKernel (x - z) * g z ^ q ∂μ ∂μ :=
              lintegral_const_mul'' _ hprod.lintegral_prod_right'
          _ ≤ _ := mul_le_mul_right hswap _
    _ = M * (∫⁻ z in W, g z ^ q ∂μ) ^ (1 / q) := by
        have hMq : M ^ (q - 1) * M = M ^ q := by
          calc M ^ (q - 1) * M = M ^ (q - 1) * M ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = M ^ q := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]; ring_nf
        rw [← mul_assoc, hMq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

omit [μ.IsAddHaarMeasure] in
/-- **Integrated kernel bound** (Tonelli): if `∫_A |x - z|^{1-n} dx ≤ M` for every `z`, then
`∫_A ∫_W |x - z|^{1-n} g(z) dz dx ≤ M ∫_W g`. -/
theorem setLIntegral_lintegral_rieszKernel_le [SigmaFinite μ] {A W : Set E} {M : ℝ≥0∞}
    (hM : ∀ z, ∫⁻ x in A, rieszKernel (x - z) ∂μ ≤ M) {g : E → ℝ≥0∞}
    (hg : AEMeasurable g (μ.restrict W)) :
    ∫⁻ x in A, ∫⁻ z in W, rieszKernel (x - z) * g z ∂μ ∂μ ≤ M * ∫⁻ z in W, g z ∂μ := by
  have hprod : AEMeasurable (Function.uncurry fun x z ↦ rieszKernel (x - z) * g z)
      ((μ.restrict A).prod (μ.restrict W)) :=
    (measurable_rieszKernel.comp measurable_sub).aemeasurable.mul
      (hg.comp_snd (μ := μ.restrict A))
  rw [lintegral_lintegral_swap hprod]
  calc ∫⁻ z in W, ∫⁻ x in A, rieszKernel (x - z) * g z ∂μ ∂μ
      = ∫⁻ z in W, (∫⁻ x in A, rieszKernel (x - z) ∂μ) * g z ∂μ := lintegral_congr fun z ↦
        lintegral_mul_const _ (measurable_rieszKernel.comp (measurable_id.sub_const z))
    _ ≤ ∫⁻ z in W, M * g z ∂μ := lintegral_mono fun z ↦ mul_le_mul_left (hM z) _
    _ = M * ∫⁻ z in W, g z ∂μ := lintegral_const_mul'' _ hg

/-- **The Riesz potential on a set of finite measure, explicit constant** (Gilbarg–Trudinger,
Lemma 7.12): `‖V_W g‖_{Lᵖ(W)} ≤ (n μ(B(0,1)) + 1) μ(W)^{1/n} ‖g‖_{Lᵖ(W)}` for `1 ≤ p ≤ ∞`, with
the constant of the kernel bound `PDEResLib.lintegral_rieszKernel_le`. -/
theorem eLpNorm_lintegral_rieszKernel_le_measure_rpow (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) (W : Set E) {g : E → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict W))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ z in W, rieszKernel (x - z) * g z ∂μ) p (μ.restrict W) ≤
      (finrank ℝ E * μ (ball (0 : E) 1) + 1) * μ W ^ (1 / (finrank ℝ E : ℝ)) *
        eLpNorm g p (μ.restrict W) :=
  eLpNorm_lintegral_rieszKernel_le (fun x ↦ lintegral_rieszKernel_le μ hn x W) hg hp

/-- **The Riesz potential on a set of finite measure** (Gilbarg–Trudinger, Lemma 7.12):
`‖V_W g‖_{Lᵖ(W)} ≤ K μ(W)^{1/n} ‖g‖_{Lᵖ(W)}` for `1 ≤ p ≤ ∞`, `K` the constant of the kernel bound
`PDEResLib.exists_lintegral_rieszKernel_le`; explicitly `K = n μ(B(0,1)) + 1`
(`PDEResLib.eLpNorm_lintegral_rieszKernel_le_measure_rpow`). -/
theorem exists_eLpNorm_lintegral_rieszKernel_le_measure_rpow (μ : Measure E)
    [μ.IsAddHaarMeasure] (hn : 0 < finrank ℝ E) :
    ∃ K : ℝ≥0, ∀ (W : Set E) {g : E → ℝ≥0∞}, AEMeasurable g (μ.restrict W) → ∀ {p : ℝ≥0∞},
      1 ≤ p → eLpNorm (fun x ↦ ∫⁻ z in W, rieszKernel (x - z) * g z ∂μ) p (μ.restrict W) ≤
        K * μ W ^ (1 / (finrank ℝ E : ℝ)) * eLpNorm g p (μ.restrict W) := by
  obtain ⟨K, hK⟩ := exists_lintegral_rieszKernel_le μ hn
  exact ⟨K, fun W g hg p hp ↦ eLpNorm_lintegral_rieszKernel_le (fun x ↦ hK x W) hg hp⟩

end PDEResLib
