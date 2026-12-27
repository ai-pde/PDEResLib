import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.PoincareWirtinger

/-!
# The Poincaré–Wirtinger inequality on balls, with the scaling constant

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a
finite-dimensional real normed space and `1 ≤ p < ∞`. There is `C ≥ 0` such that for every ball
`B = B(x₀, R)` of the norm of `E` and every `f ∈ W^{1,p}(B; F)`,
`‖f - ⨍_B f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}`: the constant is independent of `x₀` and `R`.

## Main results

* `PDEResLib.exists_eLpNorm_sub_setAverage_le_ball`: the scaled Poincaré–Wirtinger inequality on
  balls.
* `PDEResLib.exists_eLpNorm_le_ball_of_setIntegral_eq_zero`: its mean-zero form
  `‖f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}` for `∫_B f = 0`.

## Implementation notes

The inequality on the unit ball `B(0, 1)` is `PDEResLib.exists_eLpNorm_sub_setAverage_le_of_convex`
(balls are convex). It is transported to `B(x₀, R)` along `y ↦ x₀ + R y`: the Sobolev class and
the weak differential by the translation and dilation invariance of the core
(`PDEResLib.MemWkp.comp_add_right`, `PDEResLib.MemWkp.comp_smul` and their `HasWeakFDeriv`
versions, with the uniqueness of weak differentials), and the `Lᵖ` norms by the change of
variables `PDEResLib.eLpNorm_comp_add_smul_le`, whose constants `R^{∓n/p}` cancel.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Poincaré–Wirtinger inequality on balls, with the scaling constant**: for `1 ≤ p < ∞` and `F`
finite-dimensional there is `C ≥ 0` such that for every ball `B = B(x₀, R)`, `R > 0`, and every
`f ∈ W^{1,p}(B; F)`, `‖f - ⨍_B f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}`. -/
theorem exists_eLpNorm_sub_setAverage_le_ball (hp : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ f : E → F,
      MemWkp μ ⟨ball x₀ R, isOpen_ball⟩ p 1 f →
      eLpNorm (fun x => f x - ⨍ y in ball x₀ R, f y ∂μ) p (μ.restrict (ball x₀ R)) ≤
        ENNReal.ofReal (C * R) *
          eLpNorm (weakIteratedFDeriv μ ⟨ball x₀ R, isOpen_ball⟩ 1 f) p
            (μ.restrict (ball x₀ R)) := by
  set Ω₁ : Opens E := ⟨ball 0 1, isOpen_ball⟩
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_sub_setAverage_le_of_convex (μ := μ) (F := F) (Ω := Ω₁)
    hp (convex_ball 0 1) isBounded_ball
  refine ⟨C, hC0, fun x₀ R hR f hf => ?_⟩
  set ΩR : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set n := finrank ℝ E
  set q := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp0 hp
  have hΩ₁m : MeasurableSet (Ω₁ : Set E) := measurableSet_ball
  have hΩRm : MeasurableSet (ΩR : Set E) := measurableSet_ball
  -- the affine map `y ↦ R • y + x₀` maps `B(0, 1)` onto `B(x₀, R)`
  have hmem : ∀ y : E, R • y + x₀ ∈ ball x₀ R ↔ y ∈ ball (0 : E) 1 := fun y => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_zero_right, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hR.le, mul_lt_iff_lt_one_right hR]
  have hO : Opens.comap ⟨(R • ·), continuous_const_smul R⟩
      (Opens.comap ⟨(· + x₀), continuous_add_const x₀⟩ ΩR) = Ω₁ := by
    ext y
    exact hmem y
  set h : E → F := fun y => f (R • y + x₀)
  have hh : MemWkp μ Ω₁ p 1 h := hO ▸ (hf.comp_add_right x₀).comp_smul hR.ne'
  have hDh : HasWeakFDeriv μ Ω₁ h (fun y => R • weakFDeriv μ ΩR f (R • y + x₀)) :=
    hO ▸ ((hf.hasWeakFDeriv_weakFDeriv le_rfl).comp_add_right x₀).comp_smul hR.ne'
  have hae := hDh.weakFDeriv_ae_eq
  have hmaps : MapsTo (fun y => x₀ + R • y) (Ω₁ : Set E) ΩR := by
    intro y hy
    change x₀ + R • y ∈ ball x₀ R
    simpa only [add_comm] using (hmem y).2 hy
  have hDm := (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
  have hDcomp := AEStronglyMeasurable.comp_add_smul hDm x₀ hR.ne' hmaps
  -- the differential of `h`
  have hD : eLpNorm (weakIteratedFDeriv μ Ω₁ 1 h) p (μ.restrict Ω₁) ≤ ENNReal.ofReal R *
      (ENNReal.ofReal |R ^ n|⁻¹ ^ (1 / q) *
        eLpNorm (weakIteratedFDeriv μ ΩR 1 f) p (μ.restrict ΩR)) := by
    calc eLpNorm (weakIteratedFDeriv μ Ω₁ 1 h) p (μ.restrict Ω₁)
        ≤ ENNReal.ofReal R *
            eLpNorm (fun y => weakIteratedFDeriv μ ΩR 1 f (x₀ + R • y)) p (μ.restrict Ω₁) := by
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
            (hh.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable (hae.mono fun y hy => ?_) p
          have h1 := congrArg norm hy
          rw [norm_weakFDeriv, norm_smul, norm_weakFDeriv, Real.norm_of_nonneg hR.le] at h1
          rw [h1, add_comm]
      _ ≤ _ := by
          gcongr
          have hcomp := eLpNorm_comp_add_smul_le (μ := μ) x₀ hR.ne' hp0 hp hΩ₁m hΩRm
            (fun y hy => hmaps hy) (weakIteratedFDeriv μ ΩR 1 f)
          rw [eLpNormWithoutMeasurability_eq hDcomp, eLpNormWithoutMeasurability_eq hDm] at hcomp
          exact hcomp
  -- the averages agree
  set m : F := ⨍ y in ball x₀ R, f y ∂μ
  have havg : ⨍ y in Ω₁, h y ∂μ = m := by
    have hint : ∫ y in Ω₁, h y ∂μ = |(R ^ n)⁻¹| • ∫ y in ball x₀ R, f y ∂μ := by
      rw [← integral_indicator hΩ₁m, ← integral_indicator measurableSet_ball]
      have h1 : (Ω₁ : Set E).indicator h =
          fun y => (fun z => (ball x₀ R).indicator f (z + x₀)) (R • y) := by
        funext y
        by_cases hy : y ∈ ball (0 : E) 1
        · simp [h, Ω₁, hy, indicator_of_mem ((hmem y).2 hy)]
        · simp [Ω₁, hy, indicator_of_notMem (mt (hmem y).1 hy)]
      rw [h1, Measure.integral_comp_smul μ (fun z => (ball x₀ R).indicator f (z + x₀)) R,
        integral_add_right_eq_self (fun z => (ball x₀ R).indicator f z) x₀]
    have hμB : μ (ball (0 : E) 1) = ENNReal.ofReal |R ^ n|⁻¹ * μ (ball x₀ R) := by
      have := lintegral_comp_add_smul (μ := μ) x₀ hR.ne' ((ball x₀ R).indicator 1)
      rw [lintegral_indicator_one measurableSet_ball] at this
      rw [← this, ← lintegral_indicator_one measurableSet_ball]
      congr 1
      funext y
      by_cases hy : y ∈ ball (0 : E) 1
      · have hy' : x₀ + R • y ∈ ball x₀ R := by rw [add_comm]; exact (hmem y).2 hy
        simp [indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : x₀ + R • y ∉ ball x₀ R := by rw [add_comm]; exact mt (hmem y).1 hy
        simp [indicator_of_notMem hy, indicator_of_notMem hy']
    have hμB' : μ.real (ball (0 : E) 1) = |R ^ n|⁻¹ * μ.real (ball x₀ R) := by
      rw [measureReal_def, measureReal_def, hμB, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have ha : |R ^ n|⁻¹ ≠ 0 := inv_ne_zero (abs_pos.2 (pow_pos hR n).ne').ne'
    simp only [m, setAverage_eq]
    rw [hint, show μ.real (Ω₁ : Set E) = _ from hμB', smul_smul, abs_inv, mul_inv,
      mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  -- back to `B(x₀, R)`
  have hback : eLpNorm (fun x => f x - m) p (μ.restrict ΩR) ≤
      ENNReal.ofReal |R⁻¹ ^ n|⁻¹ ^ (1 / q) *
        eLpNorm (fun y => h y - ⨍ z in Ω₁, h z ∂μ) p (μ.restrict Ω₁) := by
    have hmaps : ∀ x ∈ (ΩR : Set E), -(R⁻¹ • x₀) + R⁻¹ • x ∈ (Ω₁ : Set E) := fun x hx => by
      have hx' : R • (-(R⁻¹ • x₀) + R⁻¹ • x) + x₀ = x := by
        rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
          one_smul]
        abel
      exact (hmem _).1 (by rw [hx']; exact hx)
    let l (y : E) := h y - ⨍ z in Ω₁, h z ∂μ
    have hl : AEStronglyMeasurable l (μ.restrict Ω₁) :=
      hh.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hlcomp := AEStronglyMeasurable.comp_add_smul hl (-(R⁻¹ • x₀)) (inv_ne_zero hR.ne')
      (show MapsTo (fun x => -(R⁻¹ • x₀) + R⁻¹ • x) (ΩR : Set E) Ω₁ from fun x hx => hmaps x hx)
    have hc := eLpNorm_comp_add_smul_le (μ := μ) (-(R⁻¹ • x₀)) (inv_ne_zero hR.ne') hp0 hp hΩRm
      hΩ₁m hmaps l
    rw [eLpNormWithoutMeasurability_eq hlcomp, eLpNormWithoutMeasurability_eq hl] at hc
    have he : (fun x => l (-(R⁻¹ • x₀) + R⁻¹ • x)) = fun x => f x - m := by
      funext x
      dsimp only [l, h]
      have hx : R • (-(R⁻¹ • x₀) + R⁻¹ • x) + x₀ = x := by
        rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, one_smul]
        abel
      rw [havg, hx]
    rwa [he] at hc
  -- combine
  have hcancel : ENNReal.ofReal |R⁻¹ ^ n|⁻¹ ^ (1 / q) * ENNReal.ofReal |R ^ n|⁻¹ ^ (1 / q) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
      inv_pow, abs_inv, inv_inv, mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, ENNReal.one_rpow]
  calc eLpNorm (fun x => f x - m) p (μ.restrict ΩR)
      ≤ ENNReal.ofReal |R⁻¹ ^ n|⁻¹ ^ (1 / q) *
          (ENNReal.ofReal C * (ENNReal.ofReal R * (ENNReal.ofReal |R ^ n|⁻¹ ^ (1 / q) *
            eLpNorm (weakIteratedFDeriv μ ΩR 1 f) p (μ.restrict ΩR)))) :=
        hback.trans (by gcongr; exact (hC h hh).trans (by gcongr))
    _ = ENNReal.ofReal (C * R) * eLpNorm (weakIteratedFDeriv μ ΩR 1 f) p (μ.restrict ΩR) := by
        rw [ENNReal.ofReal_mul hC0]
        calc _ = (ENNReal.ofReal |R⁻¹ ^ n|⁻¹ ^ (1 / q) * ENNReal.ofReal |R ^ n|⁻¹ ^ (1 / q)) *
              (ENNReal.ofReal C * ENNReal.ofReal R *
                eLpNorm (weakIteratedFDeriv μ ΩR 1 f) p (μ.restrict ΩR)) := by ring
          _ = _ := by rw [hcancel, one_mul]

/-- **Poincaré inequality for mean-zero functions on balls**: for `1 ≤ p < ∞` and `F`
finite-dimensional there is `C ≥ 0` such that for every ball `B = B(x₀, R)`, `R > 0`, and every
`f ∈ W^{1,p}(B; F)` with `∫_B f = 0`, `‖f‖_{Lᵖ(B)} ≤ C R ‖Df‖_{Lᵖ(B)}`. -/
theorem exists_eLpNorm_le_ball_of_setIntegral_eq_zero (hp : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) (R : ℝ), 0 < R → ∀ f : E → F,
      MemWkp μ ⟨ball x₀ R, isOpen_ball⟩ p 1 f → ∫ x in ball x₀ R, f x ∂μ = 0 →
      eLpNorm f p (μ.restrict (ball x₀ R)) ≤
        ENNReal.ofReal (C * R) *
          eLpNorm (weakIteratedFDeriv μ ⟨ball x₀ R, isOpen_ball⟩ 1 f) p
            (μ.restrict (ball x₀ R)) := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_sub_setAverage_le_ball (μ := μ) (F := F) hp
  refine ⟨C, hC0, fun x₀ R hR f hf h0 => ?_⟩
  have h := hC x₀ R hR f hf
  rw [setAverage_eq, h0, smul_zero] at h
  simpa using h

end PDEResLib
