import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Poincaré inequality in a slab for `C¹` functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `ℓ : E →L[ℝ] ℝ` a continuous linear functional and `v : E` a direction with
`ℓ v = 1`. A `C¹` function `φ : E → F` whose support lies in the slab `{a ≤ ℓ x ≤ b}` satisfies
`‖φ‖_{Lᵖ} ≤ (b - a) ‖∂_v φ‖_{Lᵖ}` for every `1 ≤ p ≤ ∞`. For a test function on `Ω ⊆ {|ℓ x| ≤ R}`
this is `‖φ‖_{Lᵖ(Ω)} ≤ 2R ‖∂_v φ‖_{Lᵖ(Ω)}`.

## Main results

* `PDEResLib.enorm_le_setLIntegral_enorm_fderiv`: the pointwise bound
  `‖φ x‖ ≤ ∫_{a - b}^0 ‖∂_v φ (x + s v)‖ ds` (fundamental theorem of calculus along `v`), and
  `PDEResLib.norm_le_of_support_subset_slab`: `‖φ x‖ ≤ (b - a) sup ‖∂_v φ‖`.
* `PDEResLib.lintegral_rpow_enorm_le_of_support_subset_slab`:
  `∫ ‖φ‖^q ≤ (b - a)^q ∫ ‖∂_v φ‖^q` for real `q ≥ 1`, and its Bochner form
  `PDEResLib.integral_norm_rpow_le_of_support_subset_slab`.
* `PDEResLib.eLpNorm_le_of_support_subset_slab`: `‖φ‖_{Lᵖ} ≤ (b - a) ‖∂_v φ‖_{Lᵖ}`, `1 ≤ p ≤ ∞`.
* One-dimensional case (`E = ℝ`, `ℓ = id`, `v = 1`): `PDEResLib.eLpNorm_le_of_support_subset_Icc`
  and the Bochner form `PDEResLib.integral_norm_rpow_le_of_hasDerivAt`
  (`∫ ‖g‖^q ≤ (b - a)^q ∫ ‖g'‖^q`).
* Test functions: `PDEResLib.eLpNorm_testFunction_le_of_subset_slab` (`Ω ⊆ {a ≤ ℓ ≤ b}`),
  `PDEResLib.eLpNorm_testFunction_le_of_subset_abs_le` (`Ω ⊆ {|ℓ| ≤ R}`, constant `2R`) and
  `PDEResLib.eLpNorm_testFunction_le_of_subset_closedBall` (`Ω ⊆ closedBall c r`:
  `‖φ‖_{Lᵖ(Ω)} ≤ 2r ‖Dφ‖_{Lᵖ(Ω)}`), using `PDEResLib.exists_subset_slab_of_subset_closedBall`.

## Implementation notes

No coordinates and no decomposition `E ≃ ℝ × ker ℓ` are used. The fundamental theorem of calculus
bounds `‖φ x‖` by the integral of `‖∂_v φ‖` over the segment `x + [a - b, 0] v`; Hölder's
inequality on that segment and Tonelli's theorem on `E × [a - b, 0]` reduce the `Lᵖ` bound to the
translation invariance of `μ`. Only `μ` being translation invariant, s-finite and (for `p = ∞`)
positive on open sets is used.
-/

open MeasureTheory Set Function TopologicalSpace Distributions
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Pointwise bounds along lines -/

section Pointwise

omit [NormedSpace ℝ F] in
/-- A continuous function supported in the half-space `{a ≤ ℓ x}` vanishes on `{ℓ x ≤ a}`. -/
theorem eq_zero_of_support_subset_halfSpace {φ : E → F} (hφ : Continuous φ) (ℓ : E →L[ℝ] ℝ)
    {v : E} (hv : ℓ v = 1) {a : ℝ} (hsupp : support φ ⊆ {x | a ≤ ℓ x}) {y : E} (hy : ℓ y ≤ a) :
    φ y = 0 := by
  set g : ℝ → F := fun t ↦ φ (y + t • v)
  have hg : Continuous g := hφ.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hsub : Iic (0 : ℝ) ⊆ g ⁻¹' {0} := by
    rw [← closure_Iio]
    refine closure_minimal (fun t (ht : t < 0) ↦ ?_) (isClosed_singleton.preimage hg)
    refine notMem_support.1 fun h ↦ ?_
    have := hsupp h
    simp only [mem_ofPred_eq, map_add, map_smul, hv, smul_eq_mul, mul_one] at this
    linarith
  simpa [g] using hsub (mem_Iic.2 le_rfl)

/-- The derivative of `φ` along the line `t ↦ x + t • v`. -/
theorem hasDerivAt_comp_add_smul {φ : E → F} (hφ : Differentiable ℝ φ) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (fderiv ℝ φ (x + s • v) v) s := by
  have h : HasDerivAt (fun t : ℝ ↦ x + t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  exact (hφ _).hasFDerivAt.comp_hasDerivAt s h

variable [CompleteSpace F]

/-- **Pointwise bound along `v`**: if `φ` is `C¹` with support in the slab `{a ≤ ℓ x ≤ b}` and
`ℓ v = 1`, then `‖φ x‖ ≤ ∫_{a - b}^0 ‖∂_v φ (x + s v)‖ ds`. -/
theorem enorm_le_setLIntegral_enorm_fderiv {φ : E → F} (hφ : ContDiff ℝ 1 φ) (ℓ : E →L[ℝ] ℝ)
    {v : E} (hv : ℓ v = 1) {a b : ℝ} (hsupp : support φ ⊆ ℓ ⁻¹' Icc a b) (x : E) :
    ‖φ x‖ₑ ≤ ∫⁻ s in Icc (a - b) 0, ‖fderiv ℝ φ (x + s • v) v‖ₑ := by
  by_cases hx : φ x = 0
  · simp [hx]
  have hxab : ℓ x ∈ Icc a b := hsupp hx
  set s₀ := a - ℓ x with hs₀_def
  have hcont : Continuous fun s : ℝ ↦ fderiv ℝ φ (x + s • v) v :=
    ((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have h0 : φ (x + s₀ • v) = 0 :=
    eq_zero_of_support_subset_halfSpace hφ.continuous ℓ hv (hsupp.trans fun y hy ↦ hy.1)
      (by simp [s₀, hv])
  have hftc : ∫ s in s₀..0, fderiv ℝ φ (x + s • v) v = φ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_comp_add_smul (hφ.differentiable one_ne_zero) x v s)
      (hcont.intervalIntegrable _ _)]
    simp [h0]
  have hs₀ : s₀ ≤ 0 := by rw [hs₀_def]; linarith [hxab.1]
  rw [← hftc, intervalIntegral.integral_of_le hs₀]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set ?_)
  exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (by rw [hs₀_def]; linarith [hxab.2]) le_rfl)

/-- **Sup bound in a slab**: if `φ` is `C¹` with support in `{a ≤ ℓ x ≤ b}`, `ℓ v = 1` and
`‖∂_v φ‖ ≤ M` everywhere, then `‖φ x‖ ≤ (b - a) M`. -/
theorem norm_le_of_support_subset_slab {φ : E → F} (hφ : ContDiff ℝ 1 φ) (ℓ : E →L[ℝ] ℝ)
    {v : E} (hv : ℓ v = 1) {a b : ℝ} (hab : a ≤ b) (hsupp : support φ ⊆ ℓ ⁻¹' Icc a b) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ φ y v‖ ≤ M) (x : E) : ‖φ x‖ ≤ (b - a) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h := (enorm_le_setLIntegral_enorm_fderiv hφ ℓ hv hsupp x).trans
    (lintegral_mono (μ := volume.restrict (Icc (a - b) 0)) (g := fun _ ↦ ENNReal.ofReal M)
      fun s ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _))
  rw [setLIntegral_const, Real.volume_Icc, ← ofReal_norm,
    ← ENNReal.ofReal_mul hM0] at h
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 (by linarith))] at h
  linarith

end Pointwise

/-! ### Slabs around bounded sets -/

section Geometry

/-- A set contained in the ball `closedBall c r` lies in a slab of width `2r / ‖v‖` in the
direction of any `v ≠ 0`: there is `ℓ : E →L[ℝ] ℝ` with `ℓ v = 1` and
`s ⊆ {ℓ c - r / ‖v‖ ≤ ℓ x ≤ ℓ c + r / ‖v‖}` (Hahn–Banach). -/
theorem exists_subset_slab_of_subset_closedBall {v : E} (hv : v ≠ 0) {s : Set E} {c : E}
    {r : ℝ} (hs : s ⊆ Metric.closedBall c r) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ v = 1 ∧ s ⊆ ℓ ⁻¹' Icc (ℓ c - r / ‖v‖) (ℓ c + r / ‖v‖) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector ℝ v hv'
  refine ⟨‖v‖⁻¹ • g, by simp [hgv, hv'], fun x hx ↦ ?_⟩
  have hx' : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hs hx
  have h : |(‖v‖⁻¹ • g) x - (‖v‖⁻¹ • g) c| ≤ r / ‖v‖ := by
    rw [← map_sub]
    calc |(‖v‖⁻¹ • g) (x - c)| ≤ ‖‖v‖⁻¹ • g‖ * ‖x - c‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖v‖⁻¹ * r := by
          rw [norm_smul, hg, mul_one, norm_inv, norm_norm]
          exact mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = r / ‖v‖ := by rw [div_eq_inv_mul]
  rw [abs_sub_le_iff] at h
  exact ⟨by linarith, by linarith⟩

end Geometry

/-! ### `Lᵖ` bounds -/

section Lp

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [CompleteSpace F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [BorelSpace E] [FiniteDimensional ℝ E]
  [CompleteSpace F] in
omit [μ.IsAddHaarMeasure] in
/-- A continuous function is bounded everywhere by its essential supremum with respect to a measure
that is positive on nonempty open sets. -/
theorem enorm_le_eLpNormEssSup_of_continuous [μ.IsOpenPosMeasure]
    {ψ : E → F} (hψ : Continuous ψ) (y : E) :
    ‖ψ y‖ₑ ≤ eLpNormEssSup ψ μ := by
  by_contra h
  have hS : IsOpen {z | eLpNormEssSup ψ μ < ‖ψ z‖ₑ} :=
    isOpen_lt continuous_const (continuous_eNorm.comp hψ)
  have hμ : μ {z | eLpNormEssSup ψ μ < ‖ψ z‖ₑ} = 0 := by
    have := ae_iff.1 (ae_le_eLpNormEssSup (μ := μ) (f := ψ))
    simpa only [not_le] using this
  rw [hS.measure_eq_zero_iff μ] at hμ
  exact (eq_empty_iff_forall_notMem.1 hμ y) (not_le.1 h)

/-- **Poincaré inequality in a slab, integral form**: if `φ` is `C¹` with support in the slab
`{a ≤ ℓ x ≤ b}` and `ℓ v = 1`, then `∫ ‖φ‖^q ≤ (b - a)^q ∫ ‖∂_v φ‖^q` for every real `q ≥ 1`. -/
theorem lintegral_rpow_enorm_le_of_support_subset_slab {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) {a b : ℝ} (hsupp : support φ ⊆ ℓ ⁻¹' Icc a b)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, ‖φ x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal (b - a) ^ q * ∫⁻ x, ‖fderiv ℝ φ x v‖ₑ ^ q ∂μ := by
  set ψ : E → F := fun y ↦ fderiv ℝ φ y v with hψ_def
  have hψ : Continuous ψ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set ν : Measure ℝ := volume.restrict (Icc (a - b) 0)
  set L := ENNReal.ofReal (b - a)
  have hν : ν univ = L := by simp [ν, L, Real.volume_Icc]
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  -- Hölder's inequality on each segment
  have hline : ∀ x, ‖φ x‖ₑ ^ q ≤ L ^ (q - 1) * ∫⁻ s, ‖ψ (x + s • v)‖ₑ ^ q ∂ν := by
    intro x
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ ψ (x + s • v)) ν :=
      (hψ.comp (continuous_const.add (continuous_id.smul continuous_const))).aestronglyMeasurable
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal q)
      (by simpa using hq) hm
    rw [eLpNorm_one_eq_lintegral_eNorm hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith)
      ENNReal.ofReal_ne_top hm, hν, ENNReal.toReal_ofReal hq0] at h2
    simp only [ENNReal.toReal_one, div_one] at h2
    calc ‖φ x‖ₑ ^ q ≤ (∫⁻ s, ‖ψ (x + s • v)‖ₑ ∂ν) ^ q :=
          ENNReal.rpow_le_rpow (enorm_le_setLIntegral_enorm_fderiv hφ ℓ hv hsupp x) hq0
      _ ≤ ((∫⁻ s, ‖ψ (x + s • v)‖ₑ ^ q ∂ν) ^ (1 / q) * L ^ (1 - 1 / q)) ^ q :=
          ENNReal.rpow_le_rpow h2 hq0
      _ = L ^ (q - 1) * ∫⁻ s, ‖ψ (x + s • v)‖ₑ ^ q ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel (by linarith), ENNReal.rpow_one, mul_comm]
          congr 2
          field_simp
  have hmeas : Measurable (uncurry fun (x : E) (s : ℝ) ↦ ‖ψ (x + s • v)‖ₑ ^ q) :=
    ((ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp (hψ.comp
      (continuous_fst.add (continuous_snd.smul continuous_const)))))).measurable
  calc ∫⁻ x, ‖φ x‖ₑ ^ q ∂μ ≤ ∫⁻ x, L ^ (q - 1) * ∫⁻ s, ‖ψ (x + s • v)‖ₑ ^ q ∂ν ∂μ :=
        lintegral_mono hline
    _ = L ^ (q - 1) * ∫⁻ s, ∫⁻ x, ‖ψ (x + s • v)‖ₑ ^ q ∂μ ∂ν := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofReal_ne_top), lintegral_lintegral_swap hmeas.aemeasurable]
    _ = L ^ (q - 1) * ∫⁻ _s, ∫⁻ x, ‖ψ x‖ₑ ^ q ∂μ ∂ν := by
        congr 1
        exact lintegral_congr fun s ↦ lintegral_add_right_eq_self (fun y ↦ ‖ψ y‖ₑ ^ q) (s • v)
    _ = L ^ q * ∫⁻ x, ‖ψ x‖ₑ ^ q ∂μ := by
        have hL : L ^ (q - 1) * L = L ^ q := by
          conv_rhs => rw [show q = (q - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        rw [lintegral_const, hν, mul_comm (∫⁻ x, ‖ψ x‖ₑ ^ q ∂μ) L, ← mul_assoc, hL]

/-- **Poincaré inequality in a slab**: if `φ` is `C¹` with support in the slab `{a ≤ ℓ x ≤ b}`
and `ℓ v = 1`, then `‖φ‖_{Lᵖ} ≤ (b - a) ‖∂_v φ‖_{Lᵖ}` for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_le_of_support_subset_slab {φ : E → F} (hφ : ContDiff ℝ 1 φ) (ℓ : E →L[ℝ] ℝ)
    {v : E} (hv : ℓ v = 1) {a b : ℝ} (hsupp : support φ ⊆ ℓ ⁻¹' Icc a b) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm φ p μ ≤ ENNReal.ofReal (b - a) * eLpNorm (fun x ↦ fderiv ℝ φ x v) p μ := by
  have hψ : Continuous fun x ↦ fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hφ.continuous.aestronglyMeasurable,
      eLpNorm_exponent_top hψ.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    refine (enorm_le_setLIntegral_enorm_fderiv hφ ℓ hv hsupp x).trans ?_
    calc ∫⁻ s in Icc (a - b) 0, ‖fderiv ℝ φ (x + s • v) v‖ₑ
        ≤ ∫⁻ _s in Icc (a - b) 0, eLpNormEssSup (fun x ↦ fderiv ℝ φ x v) μ :=
          lintegral_mono fun s ↦ enorm_le_eLpNormEssSup_of_continuous hψ _
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, mul_comm]; congr 2; ring
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hφ.continuous.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hψ.aestronglyMeasurable]
    calc (∫⁻ x, ‖φ x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal (b - a) ^ p.toReal *
            ∫⁻ x, ‖fderiv ℝ φ x v‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_rpow_enorm_le_of_support_subset_slab hφ ℓ hv hsupp hq)
            (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The `∫ ‖f‖^q` of a continuous function as the real part of its lower Lebesgue integral. -/
theorem integral_norm_rpow_eq_toReal_lintegral {G : Type*} [NormedAddCommGroup G] {f : E → G}
    (hf : Continuous f) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x, ‖f x‖ ^ q ∂μ = (∫⁻ x, ‖f x‖ₑ ^ q ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ by positivity)
    (hf.norm.rpow_const fun _ ↦ Or.inr hq).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x ↦ by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
    ofReal_norm]

/-- **Poincaré inequality in a slab, Bochner form**: if `φ` is `C¹` with compact support in the
slab `{a ≤ ℓ x ≤ b}` and `ℓ v = 1`, then `∫ ‖φ‖^q ≤ (b - a)^q ∫ ‖∂_v φ‖^q` for real `q ≥ 1`. -/
theorem integral_norm_rpow_le_of_support_subset_slab {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (ℓ : E →L[ℝ] ℝ) {v : E} (hv : ℓ v = 1) {a b : ℝ} (hab : a ≤ b)
    (hsupp : support φ ⊆ ℓ ⁻¹' Icc a b) {q : ℝ} (hq : 1 ≤ q) :
    ∫ x, ‖φ x‖ ^ q ∂μ ≤ (b - a) ^ q * ∫ x, ‖fderiv ℝ φ x v‖ ^ q ∂μ := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hψ : Continuous fun x ↦ fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable (fun x ↦ ‖fderiv ℝ φ x v‖ ^ q) μ :=
    (hψ.norm.rpow_const fun _ ↦ Or.inr hq0).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply ℝ v).comp_left (g := fun y : F ↦ ‖y‖ ^ q)
        (by simp [Real.zero_rpow (by linarith : q ≠ 0)]))
  have hfin : ∫⁻ x, ‖fderiv ℝ φ x v‖ₑ ^ q ∂μ ≠ ∞ := by
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hint.lintegral_lt_top)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0, ofReal_norm]
  rw [integral_norm_rpow_eq_toReal_lintegral hφ.continuous hq0,
    integral_norm_rpow_eq_toReal_lintegral hψ hq0]
  calc (∫⁻ x, ‖φ x‖ₑ ^ q ∂μ).toReal
      ≤ (ENNReal.ofReal (b - a) ^ q * ∫⁻ x, ‖fderiv ℝ φ x v‖ₑ ^ q ∂μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0
          ENNReal.ofReal_ne_top) hfin) (lintegral_rpow_enorm_le_of_support_subset_slab hφ ℓ hv
          hsupp hq)
    _ = (b - a) ^ q * (∫⁻ x, ‖fderiv ℝ φ x v‖ₑ ^ q ∂μ).toReal := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by linarith)]

/-! ### Test functions -/

/-- **Poincaré inequality for test functions in a slab**: if `Ω ⊆ {a ≤ ℓ x ≤ b}` and `ℓ v = 1`,
then `‖φ‖_{Lᵖ(Ω)} ≤ (b - a) ‖∂_v φ‖_{Lᵖ(Ω)}` for every `φ ∈ 𝓓(Ω, F)` and `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_testFunction_le_of_subset_slab {Ω : Opens E} (φ : 𝓓(Ω, F)) (ℓ : E →L[ℝ] ℝ)
    {v : E} (hv : ℓ v = 1) {a b : ℝ} (hΩ : (Ω : Set E) ⊆ ℓ ⁻¹' Icc a b) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm φ p (μ.restrict Ω) ≤
      ENNReal.ofReal (b - a) * eLpNorm (fun x ↦ fderiv ℝ φ x v) p (μ.restrict Ω) := by
  have hsupp : support φ ⊆ Ω := (subset_tsupport _).trans φ.tsupport_subset
  have hsupp' : support (fun x ↦ fderiv ℝ φ x v) ⊆ Ω := fun x hx ↦
    φ.tsupport_subset (support_fderiv_subset ℝ fun h ↦ hx (by simp [h]))
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hψ : Continuous fun x ↦ fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [eLpNorm_restrict_eq_of_support_subset hφ.continuous.aestronglyMeasurable hsupp,
    eLpNorm_restrict_eq_of_support_subset hψ.aestronglyMeasurable hsupp']
  exact eLpNorm_le_of_support_subset_slab hφ ℓ hv (hsupp.trans hΩ) hp

/-- **Poincaré inequality for test functions in a symmetric slab**: if `Ω ⊆ {|ℓ x| ≤ R}` and
`ℓ v = 1`, then `‖φ‖_{Lᵖ(Ω)} ≤ 2R ‖∂_v φ‖_{Lᵖ(Ω)}` for every `φ ∈ 𝓓(Ω, F)` and `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_testFunction_le_of_subset_abs_le {Ω : Opens E} (φ : 𝓓(Ω, F)) (ℓ : E →L[ℝ] ℝ)
    {v : E} (hv : ℓ v = 1) {R : ℝ} (hΩ : (Ω : Set E) ⊆ {x | |ℓ x| ≤ R}) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm φ p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * R) * eLpNorm (fun x ↦ fderiv ℝ φ x v) p (μ.restrict Ω) := by
  have h := eLpNorm_testFunction_le_of_subset_slab (μ := μ) φ ℓ hv (a := -R) (b := R)
    (fun x hx ↦ abs_le.1 (hΩ hx)) hp
  rwa [sub_neg_eq_add, ← two_mul] at h

/-- **Poincaré inequality for test functions in a ball**: if `Ω ⊆ closedBall c r` and `E` is
nontrivial, then `‖φ‖_{Lᵖ(Ω)} ≤ 2r ‖Dφ‖_{Lᵖ(Ω)}` (operator norm) for every `φ ∈ 𝓓(Ω, F)` and
`1 ≤ p ≤ ∞`. -/
theorem eLpNorm_testFunction_le_of_subset_closedBall [Nontrivial E] {Ω : Opens E}
    (φ : 𝓓(Ω, F)) {c : E} {r : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.closedBall c r) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm φ p (μ.restrict Ω) ≤
      ENNReal.ofReal (2 * r) * eLpNorm (fderiv ℝ φ) p (μ.restrict Ω) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, hℓv, hΩℓ⟩ := exists_subset_slab_of_subset_closedBall hv hΩ
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine (eLpNorm_testFunction_le_of_subset_slab φ ℓ hℓv hΩℓ hp).trans ?_
  have hD : eLpNorm (fun x ↦ fderiv ℝ φ x v) p (μ.restrict Ω) ≤
      ENNReal.ofReal ‖v‖ * eLpNorm (fderiv ℝ φ) p (μ.restrict Ω) := by
    have hφ : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ ?_) p
    rw [mul_comm]
    exact (fderiv ℝ φ x).le_opNorm v
  calc ENNReal.ofReal (ℓ c + r / ‖v‖ - (ℓ c - r / ‖v‖)) *
        eLpNorm (fun x ↦ fderiv ℝ φ x v) p (μ.restrict Ω)
      ≤ ENNReal.ofReal (2 * r / ‖v‖) * (ENNReal.ofReal ‖v‖ *
          eLpNorm (fderiv ℝ φ) p (μ.restrict Ω)) := by
        rw [show ℓ c + r / ‖v‖ - (ℓ c - r / ‖v‖) = 2 * r / ‖v‖ by ring]
        gcongr
    _ = ENNReal.ofReal (2 * r) * eLpNorm (fderiv ℝ φ) p (μ.restrict Ω) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul' hv'.le, div_mul_cancel₀ _ hv'.ne']

end Lp

/-! ### The one-dimensional case -/

section OneDim

variable [CompleteSpace F]

/-- **One-dimensional Poincaré (Friedrichs) inequality**: a `C¹` function `g : ℝ → F` supported in
`[a, b]` satisfies `‖g‖_{Lᵖ} ≤ (b - a) ‖g'‖_{Lᵖ}` for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_le_of_support_subset_Icc {g : ℝ → F} (hg : ContDiff ℝ 1 g) {a b : ℝ}
    (hsupp : support g ⊆ Icc a b) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm g p volume ≤ ENNReal.ofReal (b - a) * eLpNorm (deriv g) p volume :=
  eLpNorm_le_of_support_subset_slab hg (ContinuousLinearMap.id ℝ ℝ) (v := 1) rfl hsupp hp

/-- **One-dimensional Poincaré (Friedrichs) inequality, Bochner form**: if `g : ℝ → F` has the
continuous derivative `g'` and is supported in `[a, b]`, then
`∫ ‖g‖^q ≤ (b - a)^q ∫ ‖g'‖^q` for every real `q ≥ 1`. -/
theorem integral_norm_rpow_le_of_hasDerivAt {g g' : ℝ → F} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') {a b : ℝ} (hab : a ≤ b) (hsupp : support g ⊆ Icc a b) {q : ℝ}
    (hq : 1 ≤ q) : ∫ t, ‖g t‖ ^ q ≤ (b - a) ^ q * ∫ t, ‖g' t‖ ^ q := by
  have hd : deriv g = g' := funext fun t ↦ (hg t).deriv
  have hC : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.2 ⟨fun t ↦ (hg t).differentiableAt, hd ▸ hg'⟩
  have hc : HasCompactSupport g :=
    HasCompactSupport.intro isCompact_Icc fun t ht ↦ notMem_support.1 fun h ↦ ht (hsupp h)
  have := integral_norm_rpow_le_of_support_subset_slab (μ := volume) hC hc
    (ContinuousLinearMap.id ℝ ℝ) (v := 1) rfl hab hsupp hq
  rwa [← hd]

end OneDim

end PDEResLib
