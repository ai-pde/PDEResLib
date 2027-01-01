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
  `∫_{B(0, R)} |y|^{1-n} dy = R n μ(B(0,1))` (polar coordinates,
  `PDEResLib.lintegral_ball_rieszKernel_of_pos`) and `|x - z|^{1-n} ≤ R^{1-n}` off the ball.
  `PDEResLib.exists_lintegral_rieszKernel_le` is the existential form.
* `PDEResLib.eLpNorm_lintegral_rieszKernel_le`: the **Schur test** for the Riesz potential
  `V_W g (x) = ∫_W |x - z|^{1-n} g(z) dz`: if `∫_W |x - z|^{1-n} dz ≤ M` for every `x`, then
  `‖V_W g‖_{Lᵖ(W)} ≤ M ‖g‖_{Lᵖ(W)}`, `1 ≤ p ≤ ∞`; the case of a general kernel is
  `PDEResLib.eLpNorm_lintegral_mul_le_of_forall_lintegral_le`
  (`Toolkit/MeasureTheory/Convolution/KernelYoung.lean`).

Also `PDEResLib.setLIntegral_lintegral_rieszKernel_le` (`∫_A V_W g ≤ M ∫_W g` by Tonelli) and
`PDEResLib.eLpNorm_lintegral_rieszKernel_le_measure_rpow`
(`‖V_W g‖_{Lᵖ(W)} ≤ (n μ(B(0,1)) + 1) μ(W)^{1/n} ‖g‖_{Lᵖ(W)}`; existential form
`PDEResLib.exists_eLpNorm_lintegral_rieszKernel_le_measure_rpow`). For Lebesgue measure on `ℝⁿ` the
constant is `n π^{n/2} / Γ(n/2 + 1) + 1` (`Sobolev/Poincare/Mean/Constants.lean`).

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

/-- The integral of the Riesz kernel over a ball (polar coordinates):
`∫_{B(0,R)} |y|^{1-n} dy = R n μ(B(0,1))` for `R > 0`. -/
theorem lintegral_ball_rieszKernel_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball (0 : E) R, rieszKernel y ∂μ =
      ENNReal.ofReal R * (finrank ℝ E * μ (ball (0 : E) 1)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hae : ∀ᵐ y ∂μ, rieszKernel y = ‖y‖ₑ ^ (1 - (finrank ℝ E : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with y hy
    rw [rieszKernel, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hy)]
  rw [lintegral_congr_ae (ae_restrict_of_ae hae), lintegral_ball_norm_rpow μ (by linarith) hR]
  simp [mul_comm _ R, ENNReal.ofReal_mul hR.le, mul_assoc]

/-- The Riesz kernel is integrable on the unit ball: `∫_{B(0,1)} |y|^{1-n} dy < ∞`. -/
theorem lintegral_ball_rieszKernel_lt_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) : ∫⁻ y in ball (0 : E) 1, rieszKernel y ∂μ < ∞ := by
  rw [lintegral_ball_rieszKernel_of_pos μ hn one_pos]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)

/-- **The integral of the Riesz kernel over the unit ball** (polar coordinates):
`∫_{B(0,1)} |y|^{1-n} dy = n μ(B(0,1))`. For Lebesgue measure on `ℝⁿ` this is the area
`n ωₙ = 2 π^{n/2} / Γ(n/2)` of the unit sphere. -/
theorem lintegral_ball_rieszKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∫⁻ y in ball (0 : E) 1, rieszKernel y ∂μ = finrank ℝ E * μ (ball (0 : E) 1) := by
  simpa using lintegral_ball_rieszKernel_of_pos μ hn one_pos

/-- **The kernel bound with an explicit constant** (Gilbarg–Trudinger, (7.31)):
`∫_A |x - z|^{1-n} dz ≤ (n μ(B(0,1)) + 1) μ(A)^{1/n}` for every `x ∈ E` and every set `A ⊆ E`.

The constant is `n μ(B(0,1)) + 1 = ∫_{B(0,1)} |y|^{1-n} dy + 1`
(`PDEResLib.lintegral_ball_rieszKernel`). For Lebesgue measure on `ℝⁿ` it is
`n π^{n/2} / Γ(n/2 + 1) + 1`, at most the classical constant `2 ∫_{B(0,1)} |y|^{1-n} dy + 1`. -/
theorem lintegral_rieszKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) (x : E) (A : Set E) :
    ∫⁻ z in A, rieszKernel (x - z) ∂μ ≤
      (finrank ℝ E * μ (ball (0 : E) 1) + 1) * μ A ^ (1 / (finrank ℝ E : ℝ)) := by
  have hnR : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  rcases eq_or_ne (μ A) 0 with hA0 | hA0
  · simp [Measure.restrict_eq_zero.2 hA0]
  rcases eq_or_ne (μ A) ∞ with hAt | hAt
  · rw [hAt, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simp)]
    exact le_top
  -- the radius `R = μ(A)^{1/n}`
  set m := μ A ^ (1 / (finrank ℝ E : ℝ))
  have hm0 : m ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hAt).ne'
  have hmt : m ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hAt
  have hR : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  have hin : ∫⁻ z in ball x m.toReal, rieszKernel (x - z) ∂μ =
      m * (finrank ℝ E * μ (ball (0 : E) 1)) := by
    rw [← ENNReal.ofReal_toReal hmt, ENNReal.toReal_ofReal hR.le,
      ← lintegral_ball_rieszKernel_of_pos μ hn hR, ← lintegral_indicator measurableSet_ball,
      ← lintegral_indicator measurableSet_ball, ← lintegral_sub_left_eq_self _ x]
    simp [indicator, dist_eq_norm]
  have hmn : m ^ (finrank ℝ E : ℝ) = μ A := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hnR.ne', ENNReal.rpow_one]
  have hout : ∫⁻ z in (ball x m.toReal)ᶜ, rieszKernel (x - z) ∂μ.restrict A ≤ m := by
    calc _ ≤ ∫⁻ _ in (ball x m.toReal)ᶜ, m ^ (1 - (finrank ℝ E : ℝ)) ∂μ.restrict A := by
          refine setLIntegral_mono' measurableSet_ball.compl fun z hz ↦ ?_
          refine (rieszKernel_le_of_le hn hR ?_).trans_eq ?_
          · simpa [dist_eq_norm, norm_sub_rev] using hz
          · rw [← ENNReal.ofReal_rpow_of_pos hR, ENNReal.ofReal_toReal hmt]
      _ ≤ m ^ (1 - (finrank ℝ E : ℝ)) * m ^ (finrank ℝ E : ℝ) := by
          rw [setLIntegral_const, hmn]
          exact mul_le_mul' le_rfl
            ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ A))
      _ = m := by rw [← ENNReal.rpow_add _ _ hm0 hmt, sub_add_cancel, ENNReal.rpow_one]
  calc ∫⁻ z in A, rieszKernel (x - z) ∂μ
      = ∫⁻ z in ball x m.toReal, rieszKernel (x - z) ∂μ.restrict A +
          ∫⁻ z in (ball x m.toReal)ᶜ, rieszKernel (x - z) ∂μ.restrict A :=
        (lintegral_add_compl _ measurableSet_ball).symm
    _ ≤ m * (finrank ℝ E * μ (ball (0 : E) 1)) + m := by
        rw [← hin]
        exact add_le_add (lintegral_mono' (Measure.restrict_mono le_rfl Measure.restrict_le_self)
          le_rfl) hout
    _ = _ := by ring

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
  refine eLpNorm_lintegral_mul_le_of_forall_lintegral_le (k := fun x z ↦ rieszKernel (x - z))
    (measurable_rieszKernel.comp measurable_sub) hM (fun z ↦ ?_) hg hp
  simpa only [rieszKernel_sub_comm _ z] using hM z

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
