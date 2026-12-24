import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Radial powers `|x|^α` as Sobolev functions

Let `E` be a finite-dimensional real inner-product space of dimension `n ≥ 1` with an additive Haar
measure `μ`. For real `α`, the radial power `u(x) = ‖x‖^α` (Evans, §5.2.2, Example 2) has classical
gradient `Du(x) = α ‖x‖^{α-2} ⟪x, ·⟫` off the origin. This file proves the sharp integrability
criteria and the Sobolev membership of `u`, the source of the standard counterexamples to Sobolev
embeddings.

## Main results

* `PDEResLib.integrableOn_ball_norm_rpow_iff`: `‖x‖^s ∈ L¹(B(0, r))` iff `s > -n` (polar
  coordinates, Mathlib's `integrableOn_fun_norm_addHaar`).
* `PDEResLib.memLp_norm_rpow_iff`: `‖x‖^α ∈ Lᵖ(B(0, r))` iff `α p > -n` (`0 < p < ∞`).
* `PDEResLib.hasWeakFDeriv_norm_rpow`: for `α > 1 - n`, `Du = α ‖x‖^{α-2} ⟪x, ·⟫` is the weak
  differential of `‖x‖^α` on every open set (across the origin): regularize by
  `(‖x‖² + ε²)^{α/2}` and pass to the limit with dominated convergence
  (`PDEResLib.hasWeakFDeriv_of_tendsto_lintegral`).
* `PDEResLib.memLp_grad_norm_rpow`, `PDEResLib.memWkp_norm_rpow`: the gradient is in `Lᵖ(B(0, r))`
  if `(α - 1) p > -n`, and `‖x‖^α ∈ W^{1,p}(B(0, r))` if `α p > -n` and `(α - 1) p > -n`,
  `1 ≤ p < ∞`.
* `PDEResLib.eLpNorm_norm_rpow_ball`: the closed form
  `‖‖x‖^α‖_{Lᵖ(B(0,R))} = (n μ(B(0,1)) R^{n + α p} / (n + α p))^{1/p}`.
* Translates: `PDEResLib.hasWeakFDeriv_norm_sub_rpow`, `PDEResLib.memWkp_norm_sub_rpow`
  (`‖x - y‖^α ∈ W^{1,p}(B(0, 1))` for `y ∈ B(0, 1)`) and the uniform bound
  `PDEResLib.norm_ofMemWkp_norm_sub_rpow_le` with the explicit constant `A(α) + √n |α| A(α - 1)`,
  `A(b) = (n μ(B(0,1)) 2^{n + b p} / (n + b p))^{1/p}` (existential form
  `PDEResLib.exists_norm_ofMemWkp_norm_sub_rpow_le`).
* `PDEResLib.exists_memWkp_tsum_norm_sub_rpow`: **a Sobolev function singular on a dense set**
  (Evans, §5.2.2, Example 3): `Σ_k 2^{-(k+1)} ‖x - x_k‖^α` converges in `W^{1,p}(B(0, 1))` and a.e.,
  for any points `x_k ∈ B(0, 1)`.
* `PDEResLib.eLpNorm_norm_rpow_top_eq_top`, `PDEResLib.not_memLp_top_norm_rpow`,
  `PDEResLib.not_exists_bounded_ae_eq_norm_rpow`: for `α < 0`, `‖x‖^α` is essentially unbounded on
  every ball around `0`, so no function a.e. equal to it is bounded.

Auxiliary: `PDEResLib.rpow_sq_add_sq_le`, `PDEResLib.sq_norm_rpow_half`,
`PDEResLib.hasFDerivAt_sq_norm_add_sq_rpow`, `PDEResLib.eLpNorm_comp_sub_ball_le`.
-/

open MeasureTheory Set Metric Module Filter Topology TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `‖x‖^s` is integrable on `B(0, r)` iff `s > -n`, `n = dim E ≥ 1`. -/
theorem integrableOn_ball_norm_rpow_iff (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 r) μ ↔ -(finrank ℝ E : ℝ) < s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  rw [integrableOn_fun_norm_addHaar μ (f := fun y => y ^ s)]
  have e : ∀ y ∈ Ioo (0 : ℝ) r, y ^ (finrank ℝ E - 1) • y ^ s =
      y ^ (((finrank ℝ E : ℝ) - 1) + s) := fun y hy => by
    rw [smul_eq_mul, Real.rpow_add hy.1, ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [integrableOn_congr_fun e measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

/-- `‖x‖^α ∈ Lᵖ(B(0, r))` iff `α p > -n` (`0 < p < ∞`). -/
theorem memLp_norm_rpow_iff (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) (α : ℝ) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    MemLp (fun x : E => ‖x‖ ^ α) p (μ.restrict (ball 0 r)) ↔
      -(finrank ℝ E : ℝ) < α * p.toReal := by
  have hm : AEStronglyMeasurable (fun x : E => ‖x‖ ^ α) (μ.restrict (ball 0 r)) :=
    (continuous_norm.measurable.pow_const α).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm hp0 hpt, ← integrableOn_ball_norm_rpow_iff μ hn hr]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]

/-- For `α < 0`, `‖x‖^α` is essentially unbounded on `B(0, r)`: `‖‖x‖^α‖_{L^∞(B(0,r))} = ∞`. -/
theorem eLpNorm_norm_rpow_top_eq_top (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) {α : ℝ}
    (hα : α < 0) : eLpNorm (fun x : E => ‖x‖ ^ α) ∞ (μ.restrict (ball 0 r)) = ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  by_contra h
  set C := (eLpNorm (fun x : E => ‖x‖ ^ α) ∞ (μ.restrict (ball 0 r))).toReal
  have hae : ∀ᵐ x ∂μ.restrict (ball 0 r), ‖x‖ ^ α ≤ C := by
    have h1 := ae_le_eLpNormEssSup (f := fun x : E => ‖x‖ ^ α) (μ := μ.restrict (ball 0 r))
    rw [← eLpNorm_exponent_top ((measurable_norm.pow_const _).aestronglyMeasurable)] at h1
    filter_upwards [h1] with x hx
    have := ENNReal.toReal_mono h hx
    rwa [toReal_enorm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at this
  set ρ := min r ((|C| + 1) ^ (1 / α))
  have hρ0 : 0 < ρ := lt_min hr (Real.rpow_pos_of_pos (by positivity) _)
  have hρ : |C| + 1 ≤ ρ ^ α := by
    calc |C| + 1 = ((|C| + 1) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne, Real.rpow_one]
      _ ≤ ρ ^ α := Real.rpow_le_rpow_of_nonpos hρ0 (min_le_right _ _) hα.le
  -- on `B(0, ρ) \ {0}` the bound fails
  have hbad : ∀ x ∈ ball (0 : E) ρ, x ≠ 0 → C < ‖x‖ ^ α := fun x hx hx0 => by
    rw [mem_ball, dist_zero_right] at hx
    have := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx0) hx.le hα.le
    linarith [le_abs_self C]
  have hnull : μ.restrict (ball 0 r) (ball 0 ρ \ {0}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
    exact not_le.2 (hbad x hx.1 hx.2)
  rw [Measure.restrict_apply (measurableSet_ball.diff (measurableSet_singleton 0)),
    show ball (0 : E) ρ \ {0} ∩ ball 0 r = ball 0 ρ \ {0} by
      ext x
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have h1 := h.1
      rw [mem_ball, dist_zero_right] at h1 ⊢
      exact h1.trans_le (min_le_left _ _),
    measure_sdiff_null (measure_singleton 0)] at hnull
  exact (measure_ball_pos μ 0 hρ0).ne' hnull

/-- For `α < 0`, `‖x‖^α ∉ L^∞(B(0, r))`. -/
theorem not_memLp_top_norm_rpow (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) {α : ℝ}
    (hα : α < 0) : ¬ MemLp (fun x : E => ‖x‖ ^ α) ∞ (μ.restrict (ball 0 r)) := fun h =>
  h.eLpNorm_ne_top (eLpNorm_norm_rpow_top_eq_top μ hn hr hα)

/-- For `α < 0`, no function equal to `‖x‖^α` a.e. on `B(0, r)` is bounded on `B(0, r)`. -/
theorem not_exists_bounded_ae_eq_norm_rpow (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (hα : α < 0) :
    ¬ ∃ g : E → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : E) r, |g x| ≤ M) ∧
      (fun x : E => ‖x‖ ^ α) =ᵐ[μ.restrict (ball 0 r)] g := by
  rintro ⟨g, ⟨M, hM⟩, hg⟩
  have h1 : eLpNorm g ∞ (μ.restrict (ball 0 r)) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top ((measurable_norm.pow_const _).aestronglyMeasurable.congr hg)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs]; exact hM x hx
  rw [← eLpNorm_congr_ae hg, eLpNorm_norm_rpow_top_eq_top μ hn hr hα] at h1
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)

/-! ### The weak gradient -/

/-- `(t² + ε²)^β ≤ (t²)^β + (t² + 1)^β` for `t ≥ 0` and `0 < ε ≤ 1`, `t ≠ 0` if `β < 0`. -/
theorem rpow_sq_add_sq_le {t ε β : ℝ} (ht : 0 < t) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (t ^ 2 + ε ^ 2) ^ β ≤ (t ^ 2) ^ β + (t ^ 2 + 1) ^ β := by
  have h0 : 0 < t ^ 2 := by positivity
  have h1 : 0 ≤ (t ^ 2) ^ β := Real.rpow_nonneg h0.le _
  have h2 : 0 ≤ (t ^ 2 + 1) ^ β := Real.rpow_nonneg (by positivity) _
  rcases le_or_gt β 0 with hβ | hβ
  · have := Real.rpow_le_rpow_of_nonpos h0 (by nlinarith : t ^ 2 ≤ t ^ 2 + ε ^ 2) hβ
    linarith
  · have := Real.rpow_le_rpow (by positivity) (by nlinarith : t ^ 2 + ε ^ 2 ≤ t ^ 2 + 1) hβ.le
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(‖x‖²)^{α/2} = ‖x‖^α`. -/
theorem sq_norm_rpow_half (x : E) (α : ℝ) : (‖x‖ ^ 2) ^ (α / 2) = ‖x‖ ^ α := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The regularization `(‖x‖² + ε²)^{α/2}` of `‖x‖^α` is smooth, with differential
`α (‖x‖² + ε²)^{α/2 - 1} ⟪x, ·⟫`. -/
theorem hasFDerivAt_sq_norm_add_sq_rpow {ε : ℝ} (hε : ε ≠ 0) (α : ℝ) (x : E) :
    HasFDerivAt (fun x : E => (‖x‖ ^ 2 + ε ^ 2) ^ (α / 2))
      ((α * (‖x‖ ^ 2 + ε ^ 2) ^ (α / 2 - 1)) • innerSL ℝ x) x := by
  have hpos : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (((hasFDerivAt_id x).norm_sq).add_const (ε ^ 2)).rpow_const (p := α / 2) (Or.inl hpos)
  simp only [id] at h
  refine h.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  push_cast
  ring

variable {μ}

/-- **The weak gradient of a radial power**: for `α > 1 - n`, `Du(x) = α ‖x‖^{α-2} ⟪x, ·⟫` is the
weak differential of `u(x) = ‖x‖^α` on every open set (across the origin). -/
theorem hasWeakFDeriv_norm_rpow (hn : 0 < finrank ℝ E) {α : ℝ} (hα : 1 - finrank ℝ E < α)
    (Ω : Opens E) :
    HasWeakFDeriv μ Ω (fun x : E => ‖x‖ ^ α) (fun x => (α * ‖x‖ ^ (α - 2)) • innerSL ℝ x) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hn1 : 1 ≤ finrank ℝ E := hn
  set u : E → ℝ := fun x => ‖x‖ ^ α
  set Du : E → E →L[ℝ] ℝ := fun x => (α * ‖x‖ ^ (α - 2)) • innerSL ℝ x
  have hDu : ∀ x : E, x ≠ 0 → ‖Du x‖ = |α| * ‖x‖ ^ (α - 1) := fun x hx => by
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [Du, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), mul_assoc]
    congr 1
    rw [← Real.rpow_add_one hx'.ne', show α - 2 + 1 = α - 1 by ring]
  have hne : ∀ᵐ x ∂μ, x ≠ (0 : E) := by simp [ae_iff, measure_singleton]
  have hmDu : StronglyMeasurable Du :=
    (measurable_const.mul (continuous_norm.measurable.pow_const _)).stronglyMeasurable.smul
      (innerSL ℝ (E := E)).continuous.stronglyMeasurable
  -- local integrability of `u`, `Du` and of the dominating functions
  have hloc : ∀ β : ℝ, -(finrank ℝ E : ℝ) < β → LocallyIntegrable (fun x : E => ‖x‖ ^ β) μ :=
    fun β hβ => locallyIntegrable_of_norm_le_rpow (μ := μ) (C := 1) (α := -β) hn1 (by linarith)
      (ae_of_all _ fun x => by
        rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hlocu := hloc α (by linarith)
  have hloc1 := hloc (α - 1) (by linarith)
  have hlocDu : LocallyIntegrable Du μ :=
    (hloc1.smul |α|).mono hmDu.aestronglyMeasurable (hne.mono fun x hx => by
      rw [hDu x hx, Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg α) (Real.rpow_nonneg (norm_nonneg _) _))])
  refine hasWeakFDeriv_of_tendsto_lintegral (hlocu.locallyIntegrableOn _)
    (hlocDu.locallyIntegrableOn _) fun K hK _ => ?_
  -- the regularizations
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hε : ∀ m, 0 < ε m := fun m => by positivity
  have hε1 : ∀ m, ε m ≤ 1 := fun m => by
    simp only [ε]; rw [div_le_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set g : ℕ → E → ℝ := fun m x => (‖x‖ ^ 2 + ε m ^ 2) ^ (α / 2)
  set Dg : ℕ → E → E →L[ℝ] ℝ := fun m x =>
    (α * (‖x‖ ^ 2 + ε m ^ 2) ^ (α / 2 - 1)) • innerSL ℝ x
  refine ⟨⊤, g, Dg, subset_univ K, Eventually.of_forall fun m => ?_, ?_, ?_⟩
  · have hd := fun x : E => hasFDerivAt_sq_norm_add_sq_rpow (hε m).ne' α x
    have hc : ContDiff ℝ 1 (g m) := ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne
      fun x => by positivity
    have := hasWeakFDeriv_of_contDiff (μ := μ) (Ω := ⊤) hc
    rwa [show fderiv ℝ (g m) = Dg m from funext fun x => (hd x).fderiv] at this
  · -- convergence of the functions
    set b : E → ℝ := fun x => ‖x‖ ^ α + (‖x‖ ^ 2 + 1) ^ (α / 2)
    have hb : IntegrableOn b K μ := (hlocu.integrableOn_isCompact hK).add
      (ContinuousOn.integrableOn_compact hK (Continuous.continuousOn
        (((continuous_norm.pow 2).add continuous_const).rpow_const fun x => Or.inl
          (show ‖x‖ ^ 2 + 1 ≠ 0 by positivity))))
    have h := tendsto_lintegral_norm_of_dominated_convergence (μ := μ.restrict K) (F := g) (f := u)
      (fun m => (((continuous_norm.pow 2).add continuous_const).rpow_const fun x =>
        Or.inl (show ‖x‖ ^ 2 + ε m ^ 2 ≠ 0 by have := hε m; positivity)).aestronglyMeasurable)
      hb.2
      (fun m => ae_restrict_of_ae (hne.mono fun x hx => by
        have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have := rpow_sq_add_sq_le (β := α / 2) hx' (hε m) (hε1 m)
        rwa [sq_norm_rpow_half] at this))
      (ae_restrict_of_ae (hne.mono fun x hx => by
        have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hc : ContinuousAt (fun e : ℝ => (‖x‖ ^ 2 + e ^ 2) ^ (α / 2)) 0 :=
          ((continuous_const.add (continuous_pow 2)).continuousAt).rpow_const
            ((Or.inl (by
              change ‖x‖ ^ (2 : ℕ) + (0 : ℝ) ^ (2 : ℕ) ≠ 0
              rw [zero_pow two_ne_zero, add_zero]
              exact pow_ne_zero 2 hx'.ne')))
        have := hc.tendsto.comp hε0
        simp only [Function.comp_def, zero_pow two_ne_zero, add_zero, sq_norm_rpow_half] at this
        exact this))
    simpa only [ofReal_norm] using h
  · -- convergence of the differentials
    set b : E → ℝ := fun x => |α| * (‖x‖ ^ (α - 1) + (‖x‖ ^ 2 + 1) ^ ((α - 1) / 2))
    have hb : IntegrableOn b K μ := ((hloc1.integrableOn_isCompact hK).add
      (ContinuousOn.integrableOn_compact hK (Continuous.continuousOn
        (((continuous_norm.pow 2).add continuous_const).rpow_const fun x => Or.inl
          (show ‖x‖ ^ 2 + 1 ≠ 0 by positivity))))).const_mul _
    have hDgm : ∀ m, AEStronglyMeasurable (Dg m) (μ.restrict K) := fun m =>
      ((continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
        fun x => Or.inl (show ‖x‖ ^ 2 + ε m ^ 2 ≠ 0 by have := hε m; positivity))).smul
          (innerSL ℝ (E := E)).continuous).aestronglyMeasurable
    have h := tendsto_lintegral_norm_of_dominated_convergence (μ := μ.restrict K) (F := Dg)
      (f := Du) hDgm hb.2
      (fun m => ae_restrict_of_ae (hne.mono fun x hx => by
        have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hpos : 0 < ‖x‖ ^ 2 + ε m ^ 2 := by have := hε m; positivity
        simp only [Dg, b, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hpos.le _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
        have hsq : ‖x‖ ≤ (‖x‖ ^ 2 + ε m ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith [hε m])
        calc (‖x‖ ^ 2 + ε m ^ 2) ^ (α / 2 - 1) * ‖x‖
            ≤ (‖x‖ ^ 2 + ε m ^ 2) ^ (α / 2 - 1) * (‖x‖ ^ 2 + ε m ^ 2) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hpos.le _)
          _ = (‖x‖ ^ 2 + ε m ^ 2) ^ ((α - 1) / 2) := by
              rw [← Real.rpow_add hpos]; congr 1; ring
          _ ≤ _ := by
              have := rpow_sq_add_sq_le (β := (α - 1) / 2) hx' (hε m) (hε1 m)
              rwa [sq_norm_rpow_half] at this))
      (ae_restrict_of_ae (hne.mono fun x hx => by
        have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hc : ContinuousAt (fun e : ℝ => (‖x‖ ^ 2 + e ^ 2) ^ (α / 2 - 1)) 0 :=
          ((continuous_const.add (continuous_pow 2)).continuousAt).rpow_const
            ((Or.inl (by
              change ‖x‖ ^ (2 : ℕ) + (0 : ℝ) ^ (2 : ℕ) ≠ 0
              rw [zero_pow two_ne_zero, add_zero]
              exact pow_ne_zero 2 hx'.ne')))
        have h1 := ((hc.tendsto.comp hε0).const_mul α).smul_const (innerSL ℝ x)
        have e : (‖x‖ ^ 2 + (0 : ℝ) ^ 2) ^ (α / 2 - 1) = ‖x‖ ^ (α - 2) := by
          rw [zero_pow two_ne_zero, add_zero, show α / 2 - 1 = (α - 2) / 2 by ring,
            sq_norm_rpow_half]
        simp only [Function.comp_def, e] at h1
        exact h1))
    simpa only [ofReal_norm] using h

/-- The gradient `α ‖x‖^{α-2} ⟪x, ·⟫` of `‖x‖^α` lies in `Lᵖ(B(0, r))` if `(α - 1) p > -n`. -/
theorem memLp_grad_norm_rpow (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) {α : ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hg : -(finrank ℝ E : ℝ) < (α - 1) * p.toReal) :
    MemLp (fun x : E => (α * ‖x‖ ^ (α - 2)) • innerSL ℝ x) p (μ.restrict (ball 0 r)) := by
  have h1 := ((memLp_norm_rpow_iff μ hn hr (α - 1) hp0 hpt).2 hg).const_mul |α|
  refine h1.of_le ?_ (ae_of_all _ fun x => ?_)
  · exact ((measurable_const.mul (continuous_norm.measurable.pow_const _)).stronglyMeasurable.smul
      (innerSL ℝ (E := E)).continuous.stronglyMeasurable).aestronglyMeasurable
  · rcases eq_or_ne x 0 with rfl | hx
    · simp only [map_zero, smul_zero, norm_zero]
      exact norm_nonneg _
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), mul_assoc]
    rw [← Real.rpow_add_one hx'.ne', show α - 2 + 1 = α - 1 by ring, abs_abs]

/-- **Radial powers in `W^{1,p}`** (Evans, §5.2.2): for `1 ≤ p < ∞`, `α p > -n` and
`(α - 1) p > -n`, `‖x‖^α ∈ W^{1,p}(B(0, r))`, with weak differential `α ‖x‖^{α-2} ⟪x, ·⟫`. -/
theorem memWkp_norm_rpow (hn : 0 < finrank ℝ E) {r : ℝ} (hr : 0 < r) {α : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hu : -(finrank ℝ E : ℝ) < α * p.toReal)
    (hg : -(finrank ℝ E : ℝ) < (α - 1) * p.toReal) :
    MemWkp μ ⟨ball 0 r, isOpen_ball⟩ p 1 (fun x : E => ‖x‖ ^ α) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hnR : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hα : 1 - finrank ℝ E < α := by
    by_contra h
    have : (α - 1) * p.toReal ≤ -(finrank ℝ E : ℝ) := by
      calc (α - 1) * p.toReal ≤ (α - 1) * 1 :=
            mul_le_mul_of_nonpos_left hp1 (by linarith)
        _ ≤ -(finrank ℝ E : ℝ) := by linarith
    linarith
  exact memWkp_one_iff.2 ⟨(memLp_norm_rpow_iff μ hn hr α hp0 hpt).2 hu, _,
    hasWeakFDeriv_norm_rpow hn hα _, memLp_grad_norm_rpow hn hr hp0 hpt hg⟩

/-! ### Translated radial powers and a series with dense singularities -/

/-- **The `Lᵖ` norm of a radial power on a ball**, in closed form (polar coordinates): for
`0 < p < ∞`, `α p > -n` and `R > 0`,
`‖‖x‖^α‖_{Lᵖ(B(0,R))} = (n μ(B(0,1)) R^{n + α p} / (n + α p))^{1/p}`. -/
theorem eLpNorm_norm_rpow_ball (hn : 0 < finrank ℝ E) {R : ℝ} (hR : 0 < R) (α : ℝ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (h : -(finrank ℝ E : ℝ) < α * p.toReal) :
    eLpNorm (fun x : E => ‖x‖ ^ α) p (μ.restrict (ball 0 R)) =
      ENNReal.ofReal ((finrank ℝ E * μ.real (ball (0 : E) 1) *
        R ^ (finrank ℝ E + α * p.toReal) / (finrank ℝ E + α * p.toReal)) ^ (1 / p.toReal)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  set q := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hpt
  have hnb : 0 < (finrank ℝ E : ℝ) + α * q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (measurable_norm.pow_const _).aestronglyMeasurable]
  have hcongr : ∫⁻ x in ball (0 : E) R, ‖‖x‖ ^ α‖ₑ ^ q ∂μ =
      ∫⁻ x in ball (0 : E) R, ‖x‖ₑ ^ (α * q) ∂μ := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg hx0.le _), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos hx0, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx0.le _)
      hq.le, ← Real.rpow_mul hx0.le]
  rw [hcongr, lintegral_ball_norm_rpow μ h hR, ← ofReal_measureReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 2
  ring

end PDEResLib
