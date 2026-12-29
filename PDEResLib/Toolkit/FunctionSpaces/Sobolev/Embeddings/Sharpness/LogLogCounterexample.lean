import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp

/-!
# The endpoint embedding `W^{1,n} ⊆ L^∞` fails: `log log (1/|x|)`

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 2` with an additive
Haar measure `μ`. On the ball `Ω = B(0, e⁻¹)`, the function `u(x) = log log (1/|x|)` belongs to
`W^{1,n}(Ω)` but is not essentially bounded, so the endpoint case `p = n` of the Sobolev embedding
`W^{1,p} ⊆ L^∞` fails, and no estimate `‖v‖_{L^∞} ≤ C ‖v‖_{W^{1,n}}` holds (UMD PDE qualifying
exam, January 2011, Problem 2).

## Main results

* `PDEResLib.hasWeakFDeriv_of_contDiffOn_diff_singleton`: **removable points** for weak
  differentials. If `f ∈ C¹(Ω \ {x₀})`, `f, Df ∈ L¹_loc(Ω)` and `r⁻¹ ∫_{B(x₀, r)} |f| → 0`, the
  classical differential is a weak differential on `Ω`.
* `PDEResLib.integrableOn_inv_mul_neg_log_rpow`: `∫₀^{1/e} dr / (r (log 1/r)^s) < ∞`, `s > 1`.
* `PDEResLib.memLp_log_neg_log_norm`, `PDEResLib.memLp_fderiv_log_neg_log_norm`: `u, Du ∈ Lⁿ(Ω)`.
* `PDEResLib.hasWeakFDeriv_log_neg_log_norm`, `PDEResLib.weakFDeriv_log_neg_log_norm_ae_eq`: the
  weak differential of `u` is its classical differential.
* `PDEResLib.memWkp_log_neg_log_norm`: `u ∈ W^{1,n}(Ω)`.
* `PDEResLib.eLpNorm_log_neg_log_norm_top`, `PDEResLib.not_memLp_top_log_neg_log_norm`:
  `u ∉ L^∞(Ω)`.
* `PDEResLib.not_exists_eLpNorm_top_le`: there is no `C < ∞` with
  `‖v‖_{L^∞(Ω)} ≤ C (‖v‖_{Lⁿ(Ω)} + ‖Dv‖_{Lⁿ(Ω)})` for all `v ∈ W^{1,n}(Ω)`.

## Implementation notes

* The radial integrals use Mathlib's polar-coordinate formulas `integrableOn_fun_norm_addHaar` and
  `integral_fun_norm_addHaar`; no coordinates are used. Off the origin
  `|Du(x)| = 1 / (|x| log(1/|x|))`, from `u = log (-(1/2) log |x|²)`.
* The origin is removed with the cutoffs `1 - η(k (x - x₀))`: the error term is bounded by
  `k ∫_{B(x₀, 3/k)} |f|`, and for `u` the bound `|u| ≤ 2 |x|^{-1/2}` gives
  `r⁻¹ ∫_{B(0, r)} |u| ≤ C r^{n - 3/2} → 0`.
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace Distributions
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

/-! ### Removable points for weak derivatives -/

section Removable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E}

/-- **Removable points**: if `f` is `C¹` on `Ω \ {x₀}`, `f` and its classical differential are
locally integrable on `Ω`, and `r⁻¹ ∫_{B(x₀, r)} |f| → 0` as `r → 0⁺`, then the classical
differential is a weak differential of `f` on all of `Ω`. -/
theorem hasWeakFDeriv_of_contDiffOn_diff_singleton {f : E → F} {x₀ : E}
    (hf : ContDiffOn ℝ 1 f ((Ω : Set E) \ {x₀})) (hfi : LocallyIntegrableOn f Ω μ)
    (hDfi : LocallyIntegrableOn (fderiv ℝ f) Ω μ)
    (hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ * ∫⁻ x in ball x₀ r, ‖f x‖ₑ ∂μ) (𝓝[>] 0)
      (𝓝 0)) :
    HasWeakFDeriv μ Ω f (fderiv ℝ f) := by
  have hDv : ∀ v : E, LocallyIntegrableOn (fun x ↦ fderiv ℝ f x v) Ω μ := fun v ↦
    (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDfi
  refine ⟨hDfi, fun v ↦ ⟨hfi, hDv v, fun φ ↦ ?_⟩⟩
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  -- the open set `Ω \ {x₀}`
  set Ω' : Opens E := Ω ⊓ ⟨{x₀}ᶜ, isOpen_compl_singleton⟩
  have hΩ' : (Ω' : Set E) = (Ω : Set E) \ {x₀} := by
    simp [Ω', sdiff_eq]
  have hfΩ' : ContDiffOn ℝ 1 f Ω' := hΩ' ▸ hf
  have hfiΩ' : LocallyIntegrableOn f Ω' μ := hfi.mono_set (by rw [hΩ']; exact sdiff_subset)
  -- the cutoffs `χₖ x = 1 - η (aₖ (x - x₀))`
  set η : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖fderiv ℝ η y‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
      |>.bddAbove_range_of_hasCompactSupport (η.hasCompactSupport.fderiv ℝ).norm
    exact ⟨M, fun y ↦ hM ⟨y, rfl⟩⟩
  set a : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have ha : ∀ k, 0 < a k := fun k ↦ by positivity
  have hat : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  set χ : ℕ → E → ℝ := fun k x ↦ 1 - η (a k • (x - x₀))
  have hχs : ∀ k, ContDiff ℝ ∞ (χ k) := fun k ↦
    contDiff_const.sub (η.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  have hχ0 : ∀ k x, ‖x - x₀‖ < 1 / a k → χ k x = 0 := fun k x hx ↦ by
    have : a k • (x - x₀) ∈ closedBall (0 : E) η.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha k).le]
      have := (lt_div_iff₀' (ha k)).1 hx
      change a k * ‖x - x₀‖ ≤ 1; linarith
    simp [χ, η.one_of_mem_closedBall this]
  have hχb : ∀ k x, ‖χ k x‖ ≤ 1 := fun k x ↦ by
    have h1 := η.nonneg (x := a k • (x - x₀))
    have h2 := η.le_one (x := a k • (x - x₀))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only [χ] <;> linarith
  have hDχ : ∀ k x, fderiv ℝ (χ k) x v = -(a k * fderiv ℝ η (a k • (x - x₀)) v) := fun k x ↦ by
    have h1 : HasFDerivAt (fun x ↦ a k • (x - x₀)) (a k • ContinuousLinearMap.id ℝ E) x := by
      simpa using ((hasFDerivAt_id x).sub_const x₀).fun_const_smul (a k)
    have h2 := (((η.contDiff (n := 1)).differentiable one_ne_zero)
      (a k • (x - x₀))).hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (χ k) (0 - fderiv ℝ η (a k • (x - x₀)) ∘L
        (a k • ContinuousLinearMap.id ℝ E)) x := (hasFDerivAt_const (1 : ℝ) x).fun_sub h2
    rw [h3.fderiv]
    simp
  have hDχb : ∀ k x, ‖fderiv ℝ (χ k) x v‖ ≤ a k * (M * ‖v‖) := fun k x ↦ by
    rw [hDχ, norm_neg, norm_mul, Real.norm_of_nonneg (ha k).le]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ η _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg v))) (ha k).le
  have hDχ0 : ∀ k x, 3 / a k ≤ ‖x - x₀‖ → fderiv ℝ (χ k) x v = 0 := fun k x hx ↦ by
    rw [hDχ]
    have : a k • (x - x₀) ∉ tsupport η := by
      rw [η.tsupport_eq, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha k).le,
        not_le]
      have := (div_le_iff₀' (ha k)).1 hx
      linarith
    simp [fderiv_of_notMem_tsupport ℝ this]
  have hχ1 : ∀ k x, 2 / a k ≤ ‖x - x₀‖ → χ k x = 1 := fun k x hx ↦ by
    have : η.rOut ≤ dist (a k • (x - x₀)) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (ha k).le]
      have := (div_le_iff₀' (ha k)).1 hx
      change 2 ≤ _; linarith
    simp [χ, η.zero_of_le_dist this]
  -- the test functions `ψₖ = χₖ φ` on `Ω \ {x₀}`
  have hχt : ∀ k, x₀ ∉ tsupport (χ k) := fun k ↦ by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [ball_mem_nhds x₀ (one_div_pos.2 (ha k))] with x hx
    exact hχ0 k x (by rwa [mem_ball, dist_eq_norm] at hx)
  set ψ : ℕ → 𝓓(Ω', ℝ) := fun k ↦ ⟨fun x ↦ χ k x * φ x, (hχs k).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun x hx ↦ by
      have h1 : x ∈ tsupport (χ k) := tsupport_mul_subset_left hx
      have h2 : x ∈ tsupport φ := tsupport_mul_subset_right hx
      rw [hΩ']
      exact ⟨φ.tsupport_subset h2, fun h ↦ hχt k (by rwa [mem_singleton_iff.1 h] at h1)⟩⟩
  have hψ : ∀ k x, ψ k x = χ k x * φ x := fun k x ↦ rfl
  have hDψ : ∀ k x, fderiv ℝ (ψ k) x v = χ k x * fderiv ℝ φ x v + φ x * fderiv ℝ (χ k) x v :=
    fun k x ↦ by
      change fderiv ℝ (fun x ↦ χ k x * φ x) x v = _
      rw [fderiv_fun_mul (((hχs k).differentiable (by simp)) x)
        ((φ.contDiff.differentiable (by simp)) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
  have key : ∀ k, ∫ x, fderiv ℝ (ψ k) x v • f x ∂μ = -∫ x, ψ k x • fderiv ℝ f x v ∂μ :=
    fun k ↦ by
      have := integral_fderiv_testFunction_smul_eq_neg (μ := μ) hfΩ' (ψ k) v
      rwa [setIntegral_fderiv_testFunction_smul_eq_integral,
        setIntegral_testFunction_smul_eq_integral] at this
  -- `χₖ → 1` off `x₀`
  have hne : ∀ᵐ x ∂μ, x ≠ x₀ := measure_eq_zero_iff_ae_notMem.1 (measure_singleton x₀)
  have hr : Tendsto (fun k ↦ 3 / a k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hat,
      Eventually.of_forall fun k ↦ div_pos three_pos (ha k)⟩
  have hχlim : ∀ x, x ≠ x₀ → Tendsto (fun k ↦ χ k x) atTop (𝓝 1) := fun x hx ↦ by
    have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have hev : ∀ᶠ k in atTop, 2 / a k ≤ ‖x - x₀‖ :=
      (tendsto_const_nhds.div_atTop hat).eventually (ge_mem_nhds hpos)
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ (hχ1 k x hk).symm)
  -- the three limits
  have hI1 : Integrable (fun x ↦ fderiv ℝ φ x v • f x) μ :=
    integrable_fderiv_testFunction_smul φ v hfi
  have hI2 : Integrable (fun x ↦ φ x • fderiv ℝ f x v) μ := integrable_testFunction_smul φ (hDv v)
  have hAi : ∀ k, Integrable (fun x ↦ (χ k x * fderiv ℝ φ x v) • f x) μ := fun k ↦
    (hI1.bdd_smul 1 (hχs k).continuous.aestronglyMeasurable (ae_of_all _ (hχb k))).congr
      (ae_of_all _ fun x ↦ by simp [mul_smul])
  have hBi : ∀ k, Integrable (fun x ↦ (φ x * fderiv ℝ (χ k) x v) • f x) μ := fun k ↦
    ((integrable_fderiv_testFunction_smul (ψ k) v hfiΩ').sub (hAi k)).congr
      (ae_of_all _ fun x ↦ by simp [hDψ, add_smul])
  have hA : Tendsto (fun k ↦ ∫ x, (χ k x * fderiv ℝ φ x v) • f x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ φ x v • f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖fderiv ℝ φ x v • f x‖)
      (fun k ↦ (hAi k).1) hI1.norm (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [mul_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb k x)
    · filter_upwards [hne] with x hx
      simpa using ((hχlim x hx).mul_const (fderiv ℝ φ x v)).smul_const (f x)
  have hC : Tendsto (fun k ↦ ∫ x, ψ k x • fderiv ℝ f x v ∂μ) atTop
      (𝓝 (∫ x, φ x • fderiv ℝ f x v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x • fderiv ℝ f x v‖)
      (fun k ↦ ?_) hI2.norm (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
    · exact ((hI2.bdd_smul 1 (hχs k).continuous.aestronglyMeasurable
        (ae_of_all _ (hχb k))).congr (ae_of_all _ fun x ↦ by simp [hψ, mul_smul])).1
    · rw [hψ, mul_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb k x)
    · filter_upwards [hne] with x hx
      simpa [hψ] using ((hχlim x hx).mul_const (φ x)).smul_const (fderiv ℝ f x v)
  have hB : Tendsto (fun k ↦ ∫ x, (φ x * fderiv ℝ (χ k) x v) • f x ∂μ) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := φ.continuous.norm.bddAbove_range_of_hasCompactSupport
      φ.hasCompactSupport.norm
    have hCφ : ∀ x, ‖φ x‖ ≤ C := fun x ↦ hC ⟨x, rfl⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCφ 0)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set K := C * (M * ‖v‖)
    have hK0 : 0 ≤ K := by positivity
    have hle : ∀ k, ‖∫ x, (φ x * fderiv ℝ (χ k) x v) • f x ∂μ‖ₑ ≤ ENNReal.ofReal (3 * K) *
        (ENNReal.ofReal (3 / a k)⁻¹ * ∫⁻ x in ball x₀ (3 / a k), ‖f x‖ₑ ∂μ) := fun k ↦ by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc ∫⁻ x, ‖(φ x * fderiv ℝ (χ k) x v) • f x‖ₑ ∂μ
          ≤ ∫⁻ x, (ball x₀ (3 / a k)).indicator
            (fun x ↦ ENNReal.ofReal (K * a k) * ‖f x‖ₑ) x ∂μ := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ ball x₀ (3 / a k)
            · rw [indicator_of_mem hx, eNorm_smul, ← ofReal_norm]
              gcongr
              rw [norm_mul]
              calc ‖φ x‖ * ‖fderiv ℝ (χ k) x v‖ ≤ C * (a k * (M * ‖v‖)) :=
                    mul_le_mul (hCφ x) (hDχb k x) (norm_nonneg _) hC0
                _ = K * a k := by ring
            · rw [indicator_of_notMem hx]
              rw [mem_ball, dist_eq_norm, not_lt] at hx
              simp [hDχ0 k x hx]
        _ = ENNReal.ofReal (K * a k) * ∫⁻ x in ball x₀ (3 / a k), ‖f x‖ₑ ∂μ := by
            rw [lintegral_indicator measurableSet_ball,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp
    have hlim' : Tendsto (fun k ↦ ENNReal.ofReal (3 * K) *
        (ENNReal.ofReal (3 / a k)⁻¹ * ∫⁻ x in ball x₀ (3 / a k), ‖f x‖ₑ ∂μ)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 * K)) (hlim.comp hr)
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at this
    have hen : Tendsto (fun k ↦ ‖∫ x, (φ x * fderiv ℝ (χ k) x v) • f x ∂μ‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ ↦ zero_le)
        hle
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen
    simpa [Function.comp_def, toReal_eNorm] using this
  -- conclusion
  have hsum : ∀ k, ∫ x, (χ k x * fderiv ℝ φ x v) • f x ∂μ +
      ∫ x, (φ x * fderiv ℝ (χ k) x v) • f x ∂μ = -∫ x, ψ k x • fderiv ℝ f x v ∂μ := fun k ↦ by
    rw [← key k, ← integral_add (hAi k) (hBi k)]
    congr 1; ext x; rw [hDψ, add_smul]
  have h := tendsto_nhds_unique (hA.add hB) (hC.neg.congr fun k ↦ (hsum k).symm)
  simpa using h

/-! ### Radial calculus -/

/-- `∫₀^{1/e} dy / (y (log(1/y))ⁿ) < ∞` for `n > 1` (antiderivative `(log(1/y))^{1-n}/(n-1)`). -/
theorem integrableOn_inv_mul_neg_log_rpow {n : ℝ} (hn : 1 < n) :
    IntegrableOn (fun y : ℝ ↦ y⁻¹ * (-Real.log y) ^ (-n)) (Ioo 0 (Real.exp (-1))) := by
  set F : ℝ → ℝ := fun y ↦ (-Real.log y) ^ (1 - n) / (n - 1)
  have hn1 : 0 < n - 1 := by linarith
  have hneg : ∀ y ∈ Ioc (0 : ℝ) (Real.exp (-1)), 0 < -Real.log y := fun y hy ↦ by
    have : Real.log y ≤ -1 := by
      calc Real.log y ≤ Real.log (Real.exp (-1)) := Real.log_le_log hy.1 hy.2
        _ = -1 := Real.log_exp _
    linarith
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      HasDerivAt F (y⁻¹ * (-Real.log y) ^ (-n)) y := fun y hy ↦ by
    have hL : 0 < -Real.log y := hneg y ⟨hy.1, hy.2.le⟩
    have h1 : HasDerivAt (fun y ↦ -Real.log y) (-(y⁻¹)) y := (Real.hasDerivAt_log hy.1.ne').neg
    refine ((h1.rpow_const (p := 1 - n) (Or.inl hL.ne')).div_const (n - 1)).congr_deriv ?_
    rw [show 1 - n - 1 = -n by ring]
    field_simp
    ring
  have hcont : ContinuousOn F (Icc 0 (Real.exp (-1))) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h0 | h0
    · subst h0
      have hF0 : F 0 = 0 := by
        simp only [F, Real.log_zero, neg_zero]
        rw [Real.zero_rpow (by linarith), zero_div]
      have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] 0) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        have h3 := ((tendsto_rpow_neg_atTop hn1).comp h1).div_const (n - 1)
        rw [zero_div] at h3
        refine h3.congr fun y ↦ ?_
        simp only [F, Function.comp_apply]
        congr 2; ring
      have h4 : ContinuousWithinAt F (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hF0]; exact hlim
      exact (continuousWithinAt_Ioi_iff_Ici.mp h4).mono Icc_subset_Ici_self
    · have hL : 0 < -Real.log y := hneg y ⟨h0, hy.2⟩
      exact ((((Real.continuousAt_log h0.ne').neg).rpow_const (Or.inl hL.ne')).div_const
        (n - 1)).continuousWithinAt
  have hnonneg : ∀ y ∈ Ioo (0 : ℝ) (Real.exp (-1)), 0 ≤ y⁻¹ * (-Real.log y) ^ (-n) :=
    fun y hy ↦ mul_nonneg (inv_nonneg.mpr hy.1.le)
      (Real.rpow_nonneg (hneg y ⟨hy.1, hy.2.le⟩).le _)
  exact (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg).mono_set
    Ioo_subset_Ioc_self

end Removable

/-! ### The function `log log (1/|x|)` -/

section LogLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `0 < ‖x‖ < e⁻¹`, `log (1/‖x‖) > 1`. -/
private theorem one_lt_neg_log_norm {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ < Real.exp (-1)) :
    1 < -Real.log ‖x‖ := by
  have := Real.log_lt_log (norm_pos_iff.2 hx0) hx
  rw [Real.log_exp] at this
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `log log (1/‖x‖) ≤ log (1/‖x‖) ≤ 2 ‖x‖^{-1/2}` on `0 < ‖x‖ < e⁻¹`. -/
private theorem abs_log_neg_log_norm_le {x : E} (hx0 : x ≠ 0) (hx : ‖x‖ < Real.exp (-1)) :
    |Real.log (-Real.log ‖x‖)| ≤ 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  have hL := one_lt_neg_log_norm hx0 hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [abs_of_pos (Real.log_pos hL)]
  have h1 : Real.log (-Real.log ‖x‖) ≤ -Real.log ‖x‖ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h2 : -Real.log ‖x‖ = 2 * Real.log (‖x‖ ^ (-(1 / 2 : ℝ))) := by
    rw [Real.log_rpow hpos]; ring
  have h3 : Real.log (‖x‖ ^ (-(1 / 2 : ℝ))) ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos _)).trans (by linarith)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `u = log log (1/‖x‖)` off the origin: `|Du(x)| = 1 / (‖x‖ log(1/‖x‖))`. -/
private theorem hasFDerivAt_log_neg_log_norm {x : E} (hx0 : x ≠ 0)
    (hx : ‖x‖ < Real.exp (-1)) :
    HasFDerivAt (fun y : E ↦ Real.log (-Real.log ‖y‖))
      ((-Real.log ‖x‖)⁻¹ • -((‖x‖ ^ 2)⁻¹ • innerSL ℝ x)) x := by
  have hL := one_lt_neg_log_norm hx0 hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have e : (fun y : E ↦ Real.log (-Real.log ‖y‖)) =
      fun y ↦ Real.log (-(1 / 2 * Real.log (‖y‖ ^ 2))) := by
    funext y; rw [Real.log_pow]; push_cast; ring_nf
  rw [e]
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.log (by positivity)
  have h2 := (h1.const_mul (1 / 2)).fun_neg.log
    (show -(1 / 2 * Real.log (‖x‖ ^ 2)) ≠ 0 by rw [Real.log_pow]; push_cast; linarith)
  convert h2 using 1
  ext v
  rw [Real.log_pow]
  simp only [smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply]
  push_cast
  ring

variable [Nontrivial E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `∫_{B(0, r)} ‖x‖^{-1/2} dμ = n μ(B(0, 1)) r^{n - 1/2} / (n - 1/2)`, `n = dim E ≥ 1`. -/
private theorem setIntegral_ball_norm_rpow [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball (0 : E) r, ‖x‖ ^ (-(1 / 2 : ℝ)) ∂μ = finrank ℝ E * μ.real (ball 0 1) *
      (r ^ ((finrank ℝ E : ℝ) - 1 / 2) / ((finrank ℝ E : ℝ) - 1 / 2)) := by
  have hn0 : 1 ≤ finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hn : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn0
  rw [← integral_indicator measurableSet_ball]
  have e1 : (ball (0 : E) r).indicator (fun x ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) =
      fun x ↦ (Iio r).indicator (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) ‖x‖ := by
    funext x; by_cases hx : ‖x‖ < r <;> simp [indicator, hx]
  rw [e1, integral_fun_norm_addHaar μ]
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (finrank ℝ E - 1) •
      (Iio r).indicator (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) y =
      ∫ y in Ioo (0 : ℝ) r, y ^ ((finrank ℝ E : ℝ) - 3 / 2) := by
    have e3 : (fun y : ℝ ↦ y ^ (finrank ℝ E - 1) •
        (Iio r).indicator (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) y) =
        (Iio r).indicator fun y ↦ y ^ (finrank ℝ E - 1) * y ^ (-(1 / 2 : ℝ)) := by
      funext y; by_cases hy : y < r <;> simp [indicator, hy]
    rw [e3, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add hy.1, Nat.cast_sub hn0]
    congr 1; push_cast; ring
  rw [e2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, nsmul_eq_mul,
    smul_eq_mul, show (finrank ℝ E : ℝ) - 3 / 2 + 1 = (finrank ℝ E : ℝ) - 1 / 2 by ring]
  ring

/-- **`log log (1/|x|) ∈ Lⁿ(B(0, e⁻¹))`**. -/
theorem memLp_log_neg_log_norm :
    MemLp (fun x : E ↦ Real.log (-Real.log ‖x‖)) (finrank ℝ E)
      (μ.restrict (ball 0 (Real.exp (-1)))) := by
  set R := Real.exp (-1)
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn0 : 1 ≤ finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hn : (1 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn0
  have hm : AEStronglyMeasurable (fun x : E ↦ Real.log (-Real.log ‖x‖))
      (μ.restrict (ball 0 R)) :=
    (Real.measurable_log.comp (Real.measurable_log.comp measurable_norm).neg).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by exact_mod_cast (by omega : finrank ℝ E ≠ 0)) (by simp),
    ENNReal.toReal_natCast]
  have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  -- the dominating radial function
  have hdom : IntegrableOn (fun x : E ↦ 2 ^ n * ‖x‖ ^ (-(n / 2))) (ball 0 R) μ := by
    refine (integrableOn_fun_norm_addHaar μ (f := fun y : ℝ ↦ 2 ^ n * y ^ (-(n / 2)))).2 ?_
    have h1 : IntegrableOn (fun y : ℝ ↦ 2 ^ n * y ^ (n / 2 - 1)) (Ioo 0 R) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (Real.exp_pos _)).2
        (by linarith)).const_mul _
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast, Nat.cast_sub hn0, Nat.cast_one]
    rw [mul_left_comm, ← Real.rpow_add hy.1]
    congr 2; simp only [n]; ring
  refine hdom.integrable.mono' (hm.norm.aemeasurable.pow_const n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hx0
  rw [mem_ball_zero_iff] at hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  calc |Real.log (-Real.log ‖x‖)| ^ n ≤ (2 * ‖x‖ ^ (-(1 / 2 : ℝ))) ^ n :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_log_neg_log_norm_le hx0 hx) (by linarith)
    _ = 2 ^ n * ‖x‖ ^ (-(n / 2)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (norm_nonneg _)]
        congr 2; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- `|Du(x)| = 1 / (‖x‖ log(1/‖x‖))` on `0 < ‖x‖ < e⁻¹`. -/
private theorem norm_fderiv_log_neg_log_norm {x : E} (hx0 : x ≠ 0)
    (hx : ‖x‖ < Real.exp (-1)) :
    ‖fderiv ℝ (fun y : E ↦ Real.log (-Real.log ‖y‖)) x‖ = (‖x‖ * (-Real.log ‖x‖))⁻¹ := by
  have hL := one_lt_neg_log_norm hx0 hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [(hasFDerivAt_log_neg_log_norm hx0 hx).fderiv, norm_smul, norm_neg, norm_smul,
    innerSL_apply_norm, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **`D log log (1/|x|) ∈ Lⁿ(B(0, e⁻¹))`** for `n = dim E ≥ 2`: `|Du| = 1/(|x| log(1/|x|))`
and `∫₀^{1/e} dr / (r (log 1/r)ⁿ) < ∞`. -/
theorem memLp_fderiv_log_neg_log_norm (hn : 2 ≤ finrank ℝ E) :
    MemLp (fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖)) (finrank ℝ E)
      (μ.restrict (ball 0 (Real.exp (-1)))) := by
  set R := Real.exp (-1)
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn1 : 1 < n := by simp only [n]; exact_mod_cast hn
  have hm := (measurable_fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖)).aestronglyMeasurable
    (μ := μ.restrict (ball 0 R))
  rw [← integrable_norm_rpow_iff hm (by exact_mod_cast (by omega : finrank ℝ E ≠ 0)) (by simp),
    ENNReal.toReal_natCast]
  have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have hrad : IntegrableOn (fun x : E ↦ (‖x‖ * (-Real.log ‖x‖))⁻¹ ^ n) (ball 0 R) μ := by
    refine (integrableOn_fun_norm_addHaar μ
      (f := fun y : ℝ ↦ (y * (-Real.log y))⁻¹ ^ n)).2 ?_
    refine (integrableOn_inv_mul_neg_log_rpow hn1).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hL : 0 < -Real.log y := by
      have := Real.log_lt_log hy.1 hy.2
      rw [Real.log_exp] at this; linarith
    simp only [smul_eq_mul]
    rw [Real.inv_rpow (mul_pos hy.1 hL).le, Real.mul_rpow hy.1.le hL.le, mul_inv,
      ← Real.rpow_neg hy.1.le, ← Real.rpow_neg hL.le, ← mul_assoc, ← Real.rpow_natCast,
      Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_add hy.1,
      show (finrank ℝ E : ℝ) - 1 + -n = -1 by simp only [n]; ring, Real.rpow_neg_one]
  refine hrad.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hx0
  rw [mem_ball_zero_iff] at hx
  rw [norm_fderiv_log_neg_log_norm hx0 hx]

/-- **`log log (1/|x|)` has the weak differential `Du` on `B(0, e⁻¹)`** for `dim E ≥ 2`: the
origin is a removable point. -/
theorem hasWeakFDeriv_log_neg_log_norm (hn : 2 ≤ finrank ℝ E) :
    HasWeakFDeriv μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩
      (fun x : E ↦ Real.log (-Real.log ‖x‖)) (fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖)) := by
  set R := Real.exp (-1)
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn2 : 2 ≤ n := by simp only [n]; exact_mod_cast hn
  have hR : 0 < R := Real.exp_pos _
  have : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
  refine hasWeakFDeriv_of_contDiffOn_diff_singleton (x₀ := 0) ?_
    (IntegrableOn.locallyIntegrableOn (memLp_log_neg_log_norm.integrable hp1))
    (IntegrableOn.locallyIntegrableOn ((memLp_fderiv_log_neg_log_norm hn).integrable hp1)) ?_
  · intro x hx
    have hx0 : x ≠ 0 := hx.2
    have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx.1
    have hL := one_lt_neg_log_norm hx0 hxR
    exact ((((contDiffAt_norm ℝ hx0).log (norm_ne_zero_iff.2 hx0)).neg).log
      (by linarith)).contDiffWithinAt
  -- `r⁻¹ ∫_{B(0, r)} |u| → 0`
  set C : ℝ := 2 * (n * μ.real (ball (0 : E) 1) / (n - 1 / 2))
  have hC : 0 ≤ C := by
    have : 0 < n - 1 / 2 := by linarith
    positivity
  have hbound : ∀ r, 0 < r → r ≤ R →
      ENNReal.ofReal r⁻¹ * ∫⁻ x in ball 0 r, ‖Real.log (-Real.log ‖x‖)‖ₑ ∂μ ≤
        ENNReal.ofReal (C * r ^ (n - 3 / 2)) := by
    intro r hr hrR
    have hint : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-(1 / 2 : ℝ))) (ball 0 r) μ := by
      refine (integrableOn_fun_norm_addHaar μ (f := fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ)))).2 ?_
      have h1 : IntegrableOn (fun y : ℝ ↦ y ^ (n - 3 / 2)) (Ioo 0 r) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 (by linarith)
      refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      simp only [smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one, ← Real.rpow_add hy.1]
      congr 1; simp only [n]; ring
    have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
    have h1 : ∫⁻ x in ball 0 r, ‖Real.log (-Real.log ‖x‖)‖ₑ ∂μ ≤
        ∫⁻ x in ball 0 r, ENNReal.ofReal (2 * ‖x‖ ^ (-(1 / 2 : ℝ))) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hx0
      rw [mem_ball_zero_iff] at hx
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_log_neg_log_norm_le hx0 (hx.trans_le hrR))
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2)
      (Eventually.of_forall fun x ↦ by positivity), integral_const_mul,
      setIntegral_ball_norm_rpow hr.le] at h1
    refine (mul_le_mul_of_nonneg_left h1 zero_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : r ^ (n - 1 / 2) = r * r ^ (n - 3 / 2) := by
      rw [show n - 1 / 2 = 1 + (n - 3 / 2) by ring, Real.rpow_add hr, Real.rpow_one]
    simp only [C, n] at this ⊢
    rw [this]
    field_simp
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ (n - 3 / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (n - 3 / 2) (Or.inr (by linarith))).tendsto
      ).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (by linarith)] at h
    simpa using ENNReal.tendsto_ofReal (h.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact hbound r hr.1 hr.2.le

/-- **`log log (1/|x|) ∈ W^{1,n}(B(0, e⁻¹))`** for `n = dim E ≥ 2`. -/
theorem memWkp_log_neg_log_norm (hn : 2 ≤ finrank ℝ E) :
    MemWkp μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ (finrank ℝ E) 1
      (fun x : E ↦ Real.log (-Real.log ‖x‖)) :=
  memWkp_one_iff.2 ⟨memLp_log_neg_log_norm, _, hasWeakFDeriv_log_neg_log_norm hn,
    memLp_fderiv_log_neg_log_norm hn⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- **`log log (1/|x|) ∉ L^∞(B(0, e⁻¹))`**. -/
theorem eLpNorm_log_neg_log_norm_top [μ.IsOpenPosMeasure] [NormedSpace ℝ E] :
    eLpNorm (fun x : E ↦ Real.log (-Real.log ‖x‖)) ⊤ (μ.restrict (ball 0 (Real.exp (-1)))) =
      ⊤ := by
  set R := Real.exp (-1)
  by_contra h
  set C := (eLpNorm (fun x : E ↦ Real.log (-Real.log ‖x‖)) ⊤ (μ.restrict (ball 0 R))).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hae : ∀ᵐ x ∂μ.restrict (ball 0 R), ‖Real.log (-Real.log ‖x‖)‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x : E ↦ Real.log (-Real.log ‖x‖))
      (μ := μ.restrict (ball 0 R))] with x hx
    have hm : AEStronglyMeasurable (fun x : E ↦ Real.log (-Real.log ‖x‖))
        (μ.restrict (ball 0 R)) :=
      (Real.measurable_log.comp (Real.measurable_log.comp measurable_norm).neg).aestronglyMeasurable
    rw [← eLpNorm_exponent_top hm] at hx
    have := ENNReal.toReal_mono h hx
    rwa [toReal_eNorm] at this
  -- the punctured ball where `u > C`
  set t := Real.exp (-Real.exp (C + 1))
  have ht : 0 < t := Real.exp_pos _
  have htR : t < R := by
    refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
    have := Real.add_one_le_exp (C + 1)
    linarith
  set S := ball (0 : E) t \ {0}
  have hSo : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hSn : S.Nonempty := by
    refine ⟨(t / 2 / ‖y‖) • y, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
      linarith
    · simp [hy, ht.ne']
  have hpos : 0 < μ S := hSo.measure_pos μ hSn
  have hbig : ∀ x ∈ S, C < ‖Real.log (-Real.log ‖x‖)‖ := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.2
    have hxt : ‖x‖ < t := mem_ball_zero_iff.1 hx.1
    have h1 : Real.exp (C + 1) < -Real.log ‖x‖ := by
      have := Real.log_lt_log (norm_pos_iff.2 hx0) hxt
      rw [Real.log_exp] at this; linarith
    have h2 : C + 1 < Real.log (-Real.log ‖x‖) := by
      rw [← Real.log_exp (C + 1)]; exact Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.norm_eq_abs]
    exact (by linarith : C < C + 1).trans (h2.trans_le (le_abs_self _))
  have h0 : μ.restrict (ball 0 R) {x | C < ‖Real.log (-Real.log ‖x‖)‖} = 0 := by
    rw [ae_iff] at hae; simpa [not_le] using hae
  have hsub : S ⊆ ball 0 R ∩ {x | C < ‖Real.log (-Real.log ‖x‖)‖} := fun x hx ↦
    ⟨ball_subset_ball htR.le hx.1, hbig x hx⟩
  have : μ S = 0 := by
    refine measure_mono_null hsub ?_
    rw [Measure.restrict_apply' measurableSet_ball, inter_comm] at h0
    exact h0
  exact hpos.ne' this

/-- The weak differential of `log log (1/|x|)` on `B(0, e⁻¹)` is its classical differential off
the origin, a.e. (`dim E ≥ 2`). -/
theorem weakFDeriv_log_neg_log_norm_ae_eq (hn : 2 ≤ finrank ℝ E) :
    weakFDeriv μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ (fun x : E ↦ Real.log (-Real.log ‖x‖))
      =ᵐ[μ.restrict (ball 0 (Real.exp (-1)))]
        fderiv ℝ fun x : E ↦ Real.log (-Real.log ‖x‖) :=
  (hasWeakFDeriv_log_neg_log_norm hn).weakFDeriv_ae_eq

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- `log log (1/|x|)` is not essentially bounded on `B(0, e⁻¹)`. -/
theorem not_memLp_top_log_neg_log_norm [μ.IsOpenPosMeasure] [NormedSpace ℝ E] :
    ¬ MemLp (fun x : E ↦ Real.log (-Real.log ‖x‖)) ⊤ (μ.restrict (ball 0 (Real.exp (-1)))) :=
  fun h ↦ h.eLpNorm_ne_top eLpNorm_log_neg_log_norm_top

/-- **The endpoint Sobolev inequality fails**: for `n = dim E ≥ 2` there is no estimate
`‖v‖_{L^∞(Ω)} ≤ C (‖v‖_{Lⁿ(Ω)} + ‖Dv‖_{Lⁿ(Ω)})` on `W^{1,n}(Ω)`, `Ω = B(0, e⁻¹)`. -/
theorem not_exists_eLpNorm_top_le (hn : 2 ≤ finrank ℝ E) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : E → ℝ,
      MemWkp μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ (finrank ℝ E) 1 v →
        eLpNorm v ⊤ (μ.restrict (ball 0 (Real.exp (-1)))) ≤
          C * (eLpNorm v (finrank ℝ E) (μ.restrict (ball 0 (Real.exp (-1)))) +
            eLpNorm (weakFDeriv μ ⟨ball 0 (Real.exp (-1)), isOpen_ball⟩ v) (finrank ℝ E)
              (μ.restrict (ball 0 (Real.exp (-1))))) := by
  rintro ⟨C, hC, hbound⟩
  have hu := memWkp_log_neg_log_norm (μ := μ) hn
  have h := hbound _ hu
  rw [eLpNorm_log_neg_log_norm_top] at h
  exact (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2 ⟨hu.memLp.eLpNorm_lt_top,
    (hu.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩)).ne (top_le_iff.1 h)

end LogLog

end PDEResLib
