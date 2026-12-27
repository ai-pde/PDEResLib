import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.PotentialEstimate
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.TestFunctionBound

/-!
# The scale-invariant Poincaré inequality `‖u‖_{Lᵖ(Ω)} ≤ A μ(Ω)^{1/n} ‖Du‖_{Lᵖ(Ω)}`

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ` and `F` a
real Banach space. There is a constant `A = A(E, μ)` such that for every open set `Ω` of finite
measure, every `1 ≤ p ≤ ∞` and every `u ∈ W₀^{1,p}(Ω; F)`,

`‖u‖_{Lᵖ(Ω)} ≤ A μ(Ω)^{1/n} ‖Du‖_{Lᵖ(Ω)}`

(Gilbarg–Trudinger, (7.44)). The constant depends neither on `Ω` nor on `p`, and the factor
`μ(Ω)^{1/n}` is the correct scaling: the inequality is invariant under dilations.

## Main results

* `PDEResLib.exists_enorm_le_lintegral_rieszKernel_fderiv`: the **potential bound**
  `‖φ(x)‖ ≤ C₀ ∫ |x - z|^{1-n} ‖Dφ(z)‖ dz` for `φ ∈ C¹_c(E; F)`, with `C₀ = C₀(E, μ)`.
* `PDEResLib.exists_eLpNorm_le_measure_rpow_mul_eLpNorm_fderiv`: the inequality
  `‖φ‖_{Lᵖ} ≤ A μ(U)^{1/n} ‖Dφ‖_{Lᵖ}` for `φ ∈ C¹_c(E; F)` supported in an arbitrary set `U`.
* `PDEResLib.exists_eLpNorm_le_measure_rpow_mul_of_memWkpZero`: **the scale-invariant Poincaré
  inequality on `W₀^{1,p}(Ω; F)`**.

## Implementation notes

The potential bound is the potential estimate on balls
(`PDEResLib.enorm_sub_setAverage_le_of_contDiffOn`, Gilbarg–Trudinger, Lemma 7.16) on a ball
`B(0, 5R)` containing `x` and the support of `φ`, with the mean taken over the ball `B(3R e, R)`
where `φ` vanishes: the constant `D^n / (n μ(S))` of that estimate is then independent of `R`.
The inequality follows from the Schur test for the Riesz potential on `U`
(`PDEResLib.exists_eLpNorm_lintegral_rieszKernel_le_measure_rpow`), and extends to `W₀^{1,p}` by
density (`PDEResLib.MemWkpZero.eLpNorm_le_of_forall_testFunction_fderiv`). Unlike the route
through the Gagliardo–Nirenberg–Sobolev inequality, this covers `n = 1`, `p ≥ n` and `p = ∞`
uniformly and allows any Banach space of values.
-/

open MeasureTheory TopologicalSpace Filter Set Metric Module Distributions
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The potential bound for compactly supported functions**: in dimension `n ≥ 1` there is
`C₀ < ∞` such that `‖φ x‖ ≤ C₀ ∫ |x - z|^{1-n} ‖Dφ z‖ dz` for every `φ ∈ C¹_c(E; F)` and every
`x`. -/
theorem exists_enorm_le_lintegral_rieszKernel_fderiv (hn : 0 < finrank ℝ E) :
    ∃ C₀ : ℝ≥0∞, C₀ ≠ ⊤ ∧ ∀ φ : E → F, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ x : E,
      ‖φ x‖ₑ ≤ C₀ * ∫⁻ z, rieszKernel (x - z) * ‖fderiv ℝ φ z‖ₑ ∂μ := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set n := finrank ℝ E
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set B₁ := μ (ball (0 : E) 1)
  have hB₁0 : B₁ ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hB₁t : B₁ ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal (10 ^ n / n) * B₁⁻¹, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 hB₁0), fun φ hφ hφc x => ?_⟩
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨R₀, hR₀⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max ‖x‖ R₀ + 1
  have hR : 0 < R := by positivity
  have hxR : ‖x‖ < R := by simp only [R]; linarith [le_max_left ‖x‖ R₀]
  have hsupp : tsupport φ ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall
    (by simp only [R]; linarith [le_max_right ‖x‖ R₀]))
  -- the sets of the potential estimate
  set U : Set E := ball 0 (5 * R)
  set S : Set E := ball ((3 * R) • e) R
  have hSU : S ⊆ U := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ ≤ ‖y - (3 * R) • e‖ + ‖(3 * R) • e‖ := norm_le_norm_sub_add _ _
      _ < R + 3 * R := by
          rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
          linarith
      _ ≤ 5 * R := by linarith
  have hS0 : ∀ y ∈ S, φ y = 0 := fun y hy => by
    refine image_eq_zero_of_notMem_tsupport fun hy' => ?_
    have h1 := mem_closedBall_zero_iff.1 (hsupp hy')
    rw [mem_ball, dist_eq_norm] at hy
    have h2 : ‖(3 * R) • e‖ ≤ ‖y‖ + ‖y - (3 * R) • e‖ := norm_le_norm_add_norm_sub _ _
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)] at h2
    linarith
  have hμS : μ S = ENNReal.ofReal (R ^ n) * B₁ := μ.addHaar_ball _ hR.le
  have hμS0 : μ S ≠ 0 := by
    rw [hμS]
    exact mul_ne_zero (by simpa using pow_pos hR n) hB₁0
  have hμSt : μ S ≠ ⊤ := measure_ball_lt_top.ne
  have havg : ⨍ y in S, φ y ∂μ = 0 := by
    rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero hS0, smul_zero]
  have h := enorm_sub_setAverage_le_of_contDiffOn (μ := μ) hn isOpen_ball (convex_ball 0 _)
    (D := 10 * R) (by positivity) (fun a ha b hb => by
      rw [mem_ball_zero_iff] at ha hb
      linarith [norm_sub_le a b]) measurableSet_ball hSU hμS0 hμSt hφ.contDiffOn
    ((hφ.continuous.integrable_of_hasCompactSupport hφc).integrableOn)
    (mem_ball_zero_iff.2 (by linarith))
  rw [havg, sub_zero] at h
  refine h.trans (mul_le_mul (le_of_eq ?_) (setLIntegral_le_lintegral _ _) bot_le bot_le)
  -- the constant does not depend on `R`
  have hRn : ENNReal.ofReal (R ^ n) ≠ 0 := by simpa using pow_pos hR n
  rw [hμS, ENNReal.mul_inv (Or.inl hRn) (Or.inl ENNReal.ofReal_ne_top),
    show (10 * R) ^ n / n = R ^ n * (10 ^ n / n) by rw [mul_pow]; ring,
    ENNReal.ofReal_mul (by positivity)]
  calc (ENNReal.ofReal (R ^ n))⁻¹ * B₁⁻¹ * (ENNReal.ofReal (R ^ n) * ENNReal.ofReal (10 ^ n / n))
      = ((ENNReal.ofReal (R ^ n))⁻¹ * ENNReal.ofReal (R ^ n)) *
          (ENNReal.ofReal (10 ^ n / n) * B₁⁻¹) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hRn ENNReal.ofReal_ne_top, one_mul]

/-- **The scale-invariant Poincaré inequality for compactly supported functions**: in dimension
`n ≥ 1` there is `A` such that `‖φ‖_{Lᵖ} ≤ A μ(U)^{1/n} ‖Dφ‖_{Lᵖ}` for every set `U`, every
`φ ∈ C¹_c(E; F)` supported in `U` and every `1 ≤ p ≤ ∞`. -/
theorem exists_eLpNorm_le_measure_rpow_mul_eLpNorm_fderiv (hn : 0 < finrank ℝ E) :
    ∃ A : ℝ≥0, ∀ (U : Set E) (φ : E → F), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ {p : ℝ≥0∞}, 1 ≤ p →
        eLpNorm φ p μ ≤ A * μ U ^ (1 / (finrank ℝ E : ℝ)) * eLpNorm (fderiv ℝ φ) p μ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_enorm_le_lintegral_rieszKernel_fderiv (μ := μ) (F := F) hn
  obtain ⟨K, hK⟩ := exists_eLpNorm_lintegral_rieszKernel_le_measure_rpow μ hn
  refine ⟨C₀.toNNReal * K, fun U φ hφ hφc hU p hp => ?_⟩
  have hsφ : Function.support φ ⊆ U := (subset_tsupport φ).trans hU
  have hsD : Function.support (fderiv ℝ φ) ⊆ U :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hU)
  set g : E → ℝ≥0∞ := fun z => ‖fderiv ℝ φ z‖ₑ
  have hg : AEMeasurable g (μ.restrict U) :=
    ((hφ.continuous_fderiv one_ne_zero).enorm).aemeasurable
  have hgU : ∀ x, ∫⁻ z, rieszKernel (x - z) * g z ∂μ = ∫⁻ z in U, rieszKernel (x - z) * g z ∂μ :=
    fun x => (setLIntegral_eq_of_support_subset fun z hz => by
      by_contra h
      have : g z = 0 := by
        have h0 : fderiv ℝ φ z = 0 := Function.notMem_support.1 (fun h' => h (hsD h'))
        change ‖fderiv ℝ φ z‖ₑ = 0
        rw [h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
      simp [this] at hz).symm
  have hDφ := hφ.continuous_fderiv one_ne_zero
  rw [← eLpNorm_restrict_eq_of_support_subset hφ.continuous.aestronglyMeasurable hsφ,
    ← eLpNorm_restrict_eq_of_support_subset hDφ.aestronglyMeasurable hsD]
  have h1 : eLpNorm φ p (μ.restrict U) ≤ (C₀.toNNReal : ℝ≥0∞) *
      eLpNorm (fun x => ∫⁻ z in U, rieszKernel (x - z) * g z ∂μ) p (μ.restrict U) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hφ.continuous.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [enorm_eq_self, ENNReal.coe_toNNReal hC₀, ← hgU]
      exact hC φ hφ hφc x) p
  have h3 : eLpNorm g p (μ.restrict U) = eLpNorm (fderiv ℝ φ) p (μ.restrict U) :=
    eLpNorm_eNorm _ hDφ.aestronglyMeasurable
  calc eLpNorm φ p (μ.restrict U)
      ≤ (C₀.toNNReal : ℝ≥0∞) * (K * μ U ^ (1 / (finrank ℝ E : ℝ)) * eLpNorm g p (μ.restrict U)) :=
        h1.trans (by gcongr; exact hK U hg hp)
    _ = _ := by
        rw [h3, ENNReal.coe_mul]
        ring

/-- **The scale-invariant Poincaré inequality on `W₀^{1,p}(Ω; F)`**: in dimension `n ≥ 1` there is
`A`, depending only on `E` and `μ`, such that for every open `Ω` of finite measure, every
`1 ≤ p ≤ ∞` and every `f ∈ W₀^{1,p}(Ω; F)`, `‖f‖_{Lᵖ(Ω)} ≤ A μ(Ω)^{1/n} ‖Df‖_{Lᵖ(Ω)}`. -/
theorem exists_eLpNorm_le_measure_rpow_mul_of_memWkpZero (hn : 0 < finrank ℝ E) :
    ∃ A : ℝ≥0, ∀ (Ω : Opens E), μ Ω ≠ ⊤ → ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ f : E → F,
      MemWkpZero μ Ω p 1 f → eLpNorm f p (μ.restrict Ω) ≤ A * μ Ω ^ (1 / (finrank ℝ E : ℝ)) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_le_measure_rpow_mul_eLpNorm_fderiv (μ := μ) (F := F) hn
  refine ⟨A, fun Ω hΩ p hp f hf => ?_⟩
  have hfin : μ Ω ^ (1 / (finrank ℝ E : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ
  have h := hf.eLpNorm_le_of_forall_testFunction_fderiv hp Measure.AbsolutelyContinuous.rfl
    (A * (μ Ω ^ (1 / (finrank ℝ E : ℝ))).toNNReal) fun φ => by
      have hm := φ.contDiff.continuous_fderiv (by simp)
      rw [eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
          ((subset_tsupport _).trans φ.tsupport_subset),
        ← eLpNormWithoutMeasurability_eq (hm.aestronglyMeasurable (μ := μ.restrict Ω)),
        eLpNorm_fderiv_restrict_eq_of_tsupport_subset φ.tsupport_subset,
        eLpNormWithoutMeasurability_eq (hm.aestronglyMeasurable (μ := μ)),
        ENNReal.coe_mul, ENNReal.coe_toNNReal hfin]
      exact hA Ω φ (φ.contDiff.of_le (by exact_mod_cast le_top)) φ.hasCompactSupport
        φ.tsupport_subset hp
  rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hfin] at h

end PDEResLib
