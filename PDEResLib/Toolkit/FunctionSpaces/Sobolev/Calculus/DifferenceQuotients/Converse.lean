import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.LpWeakSequentialCompactness
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex

/-!
# Bounded difference quotients give weak derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω : Opens E`
and `1 < p ≤ ∞`. A real function `f ∈ Lᵖ(Ω)` whose translation differences satisfy
`‖f (· + t • v) - f‖_{Lᵖ(Ω ∩ (Ω - t • v))} ≤ C t` for arbitrarily small `t > 0` has a weak
derivative along `v` with `Lᵖ(Ω)` norm at most `C` (Evans §5.8.2, Theorem 3 (ii), and its
`p = ∞` analogue). The bound is only needed on the points `x` with `x, x + t • v ∈ Ω`, along some
sequence `t → 0⁺`.

## Main results

* `PDEResLib.norm_le_of_weakTendsto`: weak limits do not increase a uniform norm bound.
* `PDEResLib.tendsto_integral_mul_slope`, `PDEResLib.setIntegral_indicator_slope_mul_eq`:
  discrete integration by parts against a test function, and its limit.
* `PDEResLib.aestronglyMeasurable_indicator_slope`, `PDEResLib.eLpNorm_indicator_slope`,
  `PDEResLib.eLpNorm_indicator_slope_le`: the cut-off difference quotients
  `1_{Ω ∩ (Ω - t • v)} t⁻¹ (f (· + t • v) - f)` as functions on `Ω`.
* `PDEResLib.hasWeakLineDeriv_of_weakTendsto_slope`: weak `Lᵖ(Ω)` limits of these difference
  quotients are weak derivatives (`μ Ω < ∞`, `1 < p < ∞`).
* On sets of finite measure:
  `PDEResLib.exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le_of_ne_top` (`1 < p < ∞`, weak
  sequential compactness of `Lᵖ`) and
  `PDEResLib.exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le_top_of_ne_top` (`p = ∞`, weak
  limits in `L²` preserve a.e. bounds).
* `PDEResLib.exists_hasWeakLineDeriv_of_forall_inter_ball`: weak derivatives on the pieces
  `Ω ∩ B(0, n)` glue to a weak derivative on `Ω`.
* **Bounded difference quotients give weak derivatives and `W^{1,p}`**, `1 < p ≤ ∞`, any open `Ω`:
  `PDEResLib.exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le` (one direction),
  `PDEResLib.memWkp_one_of_frequently_eLpNorm_sub_le_basis` (the directions of a basis, with
  `‖Df · b i‖_{Lᵖ(Ω)} ≤ C i`) and `PDEResLib.memWkp_one_of_frequently_eLpNorm_sub_le` (all
  directions, with `‖Df · v‖_{Lᵖ(Ω)} ≤ C ‖v‖`).

## Implementation notes

* Weak sequential compactness of bounded sets of `Lᵖ(μ)`, `1 < p < ∞`, `μ` finite, is
  `LpDuality.exists_subseq_weakTendsto` (`Toolkit/FunctionalAnalysis/WeakConvergence`); a general
  `Ω` is exhausted by the bounded pieces `Ω ∩ B(0, n)`. For `p = ∞` the difference quotients are
  bounded in `L²` of the pieces, and the a.e. bound passes to the weak `L²` limit
  (`WeakConv.ae_norm_le_of_weakTendsto`).
* Real values: the weak compactness used is that of real `Lᵖ` spaces.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions

noncomputable section

namespace PDEResLib

/-- Weak limits in a real normed space do not increase a uniform norm bound (Hahn–Banach). -/
theorem norm_le_of_weakTendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} {a : X} (h : WeakConv.WeakTendsto x a) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ‖a‖ ≤ M := by
  rcases eq_or_ne ‖a‖ 0 with ha | ha
  · rw [ha]
    exact (norm_nonneg _).trans (hM 0)
  obtain ⟨ℓ, hℓ, hℓa⟩ := exists_dual_vector ℝ a ha
  have hle : ∀ n, ℓ (x n) ≤ M := fun n ↦ by
    have h₁ := ℓ.le_opNorm (x n)
    rw [hℓ, one_mul, Real.norm_eq_abs] at h₁
    exact (le_abs_self _).trans (h₁.trans (hM n))
  simpa [hℓa] using le_of_tendsto' (h ℓ) hle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Pairing an integrable function with the difference quotients of a `C¹` compactly supported
function: `∫ f(y) t⁻¹ (ψ (y - t • v) - ψ y) dy → -∫ f ∂_v ψ` as `t → 0`. -/
theorem tendsto_integral_mul_slope {f : E → ℝ} (hf : Integrable f μ) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : E) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] 0)) :
    Tendsto (fun n ↦ ∫ y, f y * ((t n)⁻¹ * (ψ (y - t n • v) - ψ y)) ∂μ) atTop
      (𝓝 (-∫ y, f y * fderiv ℝ ψ y v ∂μ)) := by
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc one_ne_zero
  rw [← integral_neg]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖ * (L * ‖v‖))
    (fun n ↦ hf.1.mul (by fun_prop : Continuous fun y ↦ (t n)⁻¹ *
      (ψ (y - t n • v) - ψ y)).aestronglyMeasurable)
    (hf.norm.mul_const _) (fun n ↦ Eventually.of_forall fun y ↦ ?_)
    (Eventually.of_forall fun y ↦ ?_)
  · rw [norm_mul]
    gcongr
    rcases eq_or_ne (t n) 0 with h0 | h0
    · simp only [h0, inv_zero, zero_mul, norm_zero]
      positivity
    rw [norm_mul, norm_inv]
    calc ‖t n‖⁻¹ * ‖ψ (y - t n • v) - ψ y‖ ≤ ‖t n‖⁻¹ * (L * ‖t n • v‖) := by
          gcongr
          simpa [dist_eq_norm] using hL.dist_le_mul (y - t n • v) y
      _ = L * ‖v‖ := by
          rw [norm_smul]
          field_simp
  · have hd : HasDerivAt (ψ ∘ fun s : ℝ ↦ y + s • (-v)) (fderiv ℝ ψ y (-v)) 0 := by
      have h₁ : HasDerivAt (fun s : ℝ ↦ y + s • (-v)) (-v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add y
      have h₂ := (hψ.differentiable one_ne_zero (y + (0 : ℝ) • (-v))).hasFDerivAt
      have := h₂.comp_hasDerivAt (0 : ℝ) h₁
      rwa [zero_smul, add_zero] at this
    have := (hd.tendsto_slope_zero.comp ht).const_mul (f y)
    simpa [Function.comp_def, sub_eq_add_neg, smul_neg, mul_neg] using this

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Discrete integration by parts against a test function: if `x + t • v ∈ Ω` for every `x` with
`dist x (tsupport ψ) ≤ ε` and `‖t • v‖ ≤ ε`, then the pairing of `ψ` with the difference quotient of
`f` on `S = {x ∈ Ω | x + t • v ∈ Ω}` is the pairing of the extension by zero of `f` with the
backward difference quotient of `ψ`. -/
theorem setIntegral_indicator_slope_mul_eq [μ.IsAddLeftInvariant] {Ω : Opens E} {f : E → ℝ}
    (hf : Integrable ((Ω : Set E).indicator f) μ) (ψ : 𝓓(Ω, ℝ)) {ε : ℝ}
    (hε : cthickening ε (tsupport ψ) ⊆ Ω) {t : ℝ} {v : E} (htv : ‖t • v‖ ≤ ε) :
    ∫ x in Ω, {x | x ∈ Ω ∧ x + t • v ∈ Ω}.indicator
        (fun x ↦ t⁻¹ • (f (x + t • v) - f x)) x * ψ x ∂μ =
      ∫ y, (Ω : Set E).indicator f y * (t⁻¹ * (ψ (y - t • v) - ψ y)) ∂μ := by
  set f₀ := (Ω : Set E).indicator f
  have hψb : ∃ c, ∀ x, ‖ψ x‖ ≤ c := ψ.continuous.bounded_above_of_compact_support
    ψ.hasCompactSupport
  obtain ⟨c, hc⟩ := hψb
  have hpt : ∀ x, {x | x ∈ Ω ∧ x + t • v ∈ Ω}.indicator
      (fun x ↦ t⁻¹ • (f (x + t • v) - f x)) x * ψ x =
        t⁻¹ * (ψ x * f₀ (x + t • v) - ψ x * f₀ x) := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxΩ : x ∈ (Ω : Set E) := ψ.tsupport_subset hx
      have hxt : x + t • v ∈ (Ω : Set E) := hε (mem_cthickening_of_dist_le _ x _ _ hx (by
        rwa [dist_eq_norm, add_sub_cancel_left]))
      rw [indicator_of_mem (show x ∈ {x | x ∈ Ω ∧ x + t • v ∈ Ω} from ⟨hxΩ, hxt⟩)]
      simp only [f₀, indicator_of_mem hxΩ, indicator_of_mem hxt, smul_eq_mul]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi₁ : Integrable (fun x ↦ ψ x * f₀ (x + t • v)) μ :=
    (hf.comp_add_right (t • v)).bdd_mul ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall hc)
  have hi₂ : Integrable (fun x ↦ ψ x * f₀ x) μ :=
    hf.bdd_mul ψ.continuous.aestronglyMeasurable (Eventually.of_forall hc)
  have hi₃ : Integrable (fun y ↦ ψ (y - t • v) * f₀ y) μ :=
    hf.bdd_mul (ψ.continuous.comp (continuous_sub_right _)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hc _)
  have hshift : ∫ x, ψ x * f₀ (x + t • v) ∂μ = ∫ y, ψ (y - t • v) * f₀ y ∂μ := by
    rw [← integral_add_right_eq_self (μ := μ) (fun y ↦ ψ (y - t • v) * f₀ y) (t • v)]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h), mul_zero]]
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hi₁ hi₂, hshift, ← integral_sub hi₃ hi₂,
    ← integral_const_mul]
  congr 1
  ext y
  ring

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The cut-off difference quotient `1_S t⁻¹ (f (· + t • v) - f)`, `S = Ω ∩ (Ω - t • v)`, only
involves `f` on `Ω`; it is a.e. strongly measurable on `Ω` if `f` is. -/
theorem aestronglyMeasurable_indicator_slope [μ.IsAddLeftInvariant] {Ω : Opens E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) (t : ℝ) (v : E) :
    AEStronglyMeasurable ({x | x ∈ Ω ∧ x + t • v ∈ Ω}.indicator
      fun x ↦ t⁻¹ • (f (x + t • v) - f x)) (μ.restrict Ω) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hS : MeasurableSet {x | x ∈ Ω ∧ x + t • v ∈ Ω} :=
    hΩm.inter (hΩm.preimage (measurable_add_const _))
  have hsub : {x | x ∈ Ω ∧ x + t • v ∈ Ω} ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
  refine (aestronglyMeasurable_indicator_iff hS).2 ?_
  rw [Measure.restrict_restrict hS, inter_eq_left.2 hsub]
  exact ((AEStronglyMeasurable.comp_add_right_restrict hΩm hf
    fun x (hx : x ∈ {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ↦ hx.2).sub (hf.mono_measure
      (Measure.restrict_mono (fun x (hx : x ∈ {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ↦ hx.1)
        le_rfl))).const_smul t⁻¹

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The `Lᵠ(Ω)` norm of the cut-off difference quotient: for `t ≠ 0`,
`‖1_S t⁻¹ (f (· + t • v) - f)‖_{Lᵠ(Ω)} = |t|⁻¹ ‖f (· + t • v) - f‖_{Lᵠ(S)}`. -/
theorem eLpNorm_indicator_slope {Ω : Opens E} (f : E → ℝ) {t : ℝ} (ht : t ≠ 0) (v : E)
    (q : ℝ≥0∞) :
    eLpNorm ({x | x ∈ Ω ∧ x + t • v ∈ Ω}.indicator fun x ↦ t⁻¹ • (f (x + t • v) - f x)) q
      (μ.restrict Ω) = ‖t‖ₑ⁻¹ * eLpNorm (fun x ↦ f (x + t • v) - f x) q
        (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hS : MeasurableSet {x | x ∈ Ω ∧ x + t • v ∈ Ω} :=
    hΩm.inter (hΩm.preimage (measurable_add_const _))
  have hsub : {x | x ∈ Ω ∧ x + t • v ∈ Ω} ⊆ (Ω : Set E) := fun _ hx ↦ hx.1
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, Measure.restrict_restrict hS,
    inter_eq_left.2 hsub, show (fun x ↦ t⁻¹ • (f (x + t • v) - f x)) =
      t⁻¹ • fun x ↦ f (x + t • v) - f x from rfl, eLpNorm_const_smul, eNorm_inv ht]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A bound `‖f (· + t • v) - f‖_{Lᵠ(S)} ≤ C |t|` bounds the cut-off difference quotient by `C`. -/
theorem eLpNorm_indicator_slope_le {Ω : Opens E} {f : E → ℝ} {t : ℝ} (ht : t ≠ 0) {v : E}
    {q : ℝ≥0∞} {C : ℝ≥0∞} (hC : eLpNorm (fun x ↦ f (x + t • v) - f x) q
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ‖t‖ₑ) :
    eLpNorm ({x | x ∈ Ω ∧ x + t • v ∈ Ω}.indicator fun x ↦ t⁻¹ • (f (x + t • v) - f x)) q
      (μ.restrict Ω) ≤ C := by
  rw [eLpNorm_indicator_slope f ht v q]
  calc ‖t‖ₑ⁻¹ * eLpNorm (fun x ↦ f (x + t • v) - f x) q
        (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ ‖t‖ₑ⁻¹ * (C * ‖t‖ₑ) := by gcongr
    _ = C := by
      rw [mul_comm C, ← mul_assoc, ENNReal.inv_mul_cancel (eNorm_ne_zero.2 ht) eNorm_ne_top,
        one_mul]

/-- A sequence `tₙ → 0⁺` along which a property holds, from `∃ᶠ t in 𝓝[>] 0`. -/
theorem exists_seq_tendsto_of_frequently_nhdsGT {P : ℝ → Prop}
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) ∧ ∀ n, 0 < t n ∧ P (t n) := by
  obtain ⟨t, htl, ht⟩ := Filter.frequently_iff_seq_forall.1
    (h.and_eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0))
  exact ⟨t, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_nhdsWithin_iff.1 htl).1 (Eventually.of_forall fun n ↦ (ht n).2.ne'),
    fun n ↦ ⟨(ht n).2, (ht n).1⟩⟩

omit [μ.IsAddHaarMeasure] in
/-- **Weak limits of difference quotients are weak derivatives**: let `μ Ω < ∞`, `1 < p < ∞`,
`f ∈ Lᵖ(Ω)` and `tₙ → 0`, `tₙ ≠ 0`. If the cut-off difference quotients
`1_{Sₙ} tₙ⁻¹ (f (· + tₙ • v) - f)` converge weakly in `Lᵖ(Ω)` to `G`, then `G` is a weak derivative
of `f` along `v` on `Ω`. -/
theorem hasWeakLineDeriv_of_weakTendsto_slope [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]
    {Ω : Opens E} (hΩ : μ Ω ≠ ⊤) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω))
    {v : E} {t : ℕ → ℝ} (htlim : Tendsto t atTop (𝓝[≠] 0))
    (hQ : ∀ n, MemLp ({x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
      fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)) p (μ.restrict Ω))
    {G : Lp ℝ p (μ.restrict Ω)} (hconv : WeakConv.WeakTendsto (fun n ↦ (hQ n).toLp _) G) :
    HasWeakLineDeriv μ Ω f v G := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.lt_top⟩
  set q := ENNReal.conjExponent p
  have : ENNReal.HolderConjugate p q := inferInstance
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp.lt_top
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  refine ⟨locallyIntegrableOn_of_memLp_restrict hf hp1.le,
    locallyIntegrableOn_of_memLp_restrict (Lp.memLp G) hp1.le, fun ψ ↦ ?_⟩
  set Q : ℕ → E → ℝ := fun n ↦ {x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
    fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)
  set f₀ := (Ω : Set E).indicator f
  have hf₀ : Integrable f₀ μ := (integrable_indicator_iff hΩm).2 (hf.integrable hp1.le)
  have hψq : MemLp ψ q (μ.restrict Ω) :=
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).restrict _
  have hw := (LpDuality.weakTendsto_iff_forall_integral (q := q) hp1 hp _ G).1 hconv
    (hψq.toLp ψ)
  have e1 : ∀ k, ∫ x, ((hQ k).toLp _ : Lp ℝ p (μ.restrict Ω)) x *
      (hψq.toLp ψ : Lp ℝ q (μ.restrict Ω)) x ∂μ.restrict Ω = ∫ x in Ω, Q k x * ψ x ∂μ := fun k ↦
    integral_congr_ae (by
      filter_upwards [(hQ k).coeFn_toLp, hψq.coeFn_toLp] with x h1 h2
      rw [h1, h2])
  have e2 : ∫ x, G x * (hψq.toLp ψ : Lp ℝ q (μ.restrict Ω)) x ∂μ.restrict Ω =
      ∫ x in Ω, G x * ψ x ∂μ :=
    integral_congr_ae (by
      filter_upwards [hψq.coeFn_toLp] with x h
      rw [h])
  have hlim1 : Tendsto (fun k ↦ ∫ x in Ω, Q k x * ψ x ∂μ) atTop
      (𝓝 (∫ x in Ω, G x * ψ x ∂μ)) := by
    simpa only [e1, e2] using hw
  obtain ⟨ε, hε, hεΩ⟩ := ψ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen
    ψ.tsupport_subset
  have hsmall : ∀ᶠ k in atTop, ‖t k • v‖ ≤ ε := by
    have : Tendsto (fun k ↦ t k • v) atTop (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_iff.1 htlim).1.smul_const v
    filter_upwards [this.eventually (closedBall_mem_nhds 0 hε)] with k hk
    simpa using hk
  have hlim2 := tendsto_integral_mul_slope (μ := μ) hf₀ (ψ.contDiff.of_le (by simp))
    ψ.hasCompactSupport v htlim
  have heq : ∫ x in Ω, G x * ψ x ∂μ = -∫ y, f₀ y * fderiv ℝ ψ y v ∂μ :=
    tendsto_nhds_unique hlim1 (hlim2.congr' (hsmall.mono fun k hk ↦
      (setIntegral_indicator_slope_mul_eq hf₀ ψ hεΩ hk).symm))
  have h1 : ∫ x in Ω, fderiv ℝ ψ x v • f x ∂μ = ∫ y, f₀ y * fderiv ℝ ψ y v ∂μ := by
    rw [← integral_indicator hΩm]
    congr 1
    ext y
    by_cases hy : y ∈ (Ω : Set E) <;> simp [f₀, hy, mul_comm]
  have h2 : ∫ x in Ω, ψ x • G x ∂μ = ∫ x in Ω, G x * ψ x ∂μ := by
    simp_rw [smul_eq_mul, mul_comm]
  rw [h1, h2, heq, neg_neg]

/-- **Bounded difference quotients give a weak derivative, on a set of finite measure**: let
`μ Ω < ∞`, `1 < p < ∞` and `f ∈ Lᵖ(Ω)`. If, for arbitrarily small `t > 0`,
`‖f (· + t • v) - f‖_{Lᵖ(Ω ∩ (Ω - t • v))} ≤ C t`, then `f` has a weak derivative `g` along `v` on
`Ω` with `‖g‖_{Lᵖ(Ω)} ≤ C` (a weak limit of the difference quotients). -/
theorem exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le_of_ne_top {Ω : Opens E}
    (hΩ : μ Ω ≠ ⊤) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) {f : E → ℝ}
    (hf : MemLp f p (μ.restrict Ω)) {v : E} {C : ℝ≥0}
    (hC : ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) p
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ‖t‖ₑ) :
    ∃ g : E → ℝ, HasWeakLineDeriv μ Ω f v g ∧ eLpNorm g p (μ.restrict Ω) ≤ C := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.lt_top⟩
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  set q := ENNReal.conjExponent p
  have : ENNReal.HolderConjugate p q := inferInstance
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp.lt_top
  have hqt : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨t, htlim, ht⟩ := exists_seq_tendsto_of_frequently_nhdsGT hC
  have hQb : ∀ n, eLpNorm ({x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
      fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)) p (μ.restrict Ω) ≤ C := fun n ↦
    eLpNorm_indicator_slope_le (ht n).1.ne' (ht n).2
  have hQ : ∀ n, MemLp ({x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
      fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)) p (μ.restrict Ω) := fun n ↦
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp1).ne').2 <|
      (hQb n).trans_lt ENNReal.coe_lt_top
  have hub : ∀ n, ‖((hQ n).toLp _ : Lp ℝ p (μ.restrict Ω))‖ ≤ C := fun n ↦ by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal C.val_nonneg
      ((hQb n).trans_eq (ENNReal.ofReal_coe_nnreal).symm)
  -- weak sequential compactness in `Lᵖ(Ω)`
  obtain ⟨φ, G, hφ, hconv⟩ := LpDuality.exists_subseq_weakTendsto (q := q) hp1 hp hq1 hqt
    (fun n ↦ (hQ n).toLp _) hub
  refine ⟨G, hasWeakLineDeriv_of_weakTendsto_slope hΩ hp1 hp hf
    (htlim.comp hφ.tendsto_atTop) (fun k ↦ hQ (φ k)) hconv, ?_⟩
  have hG : ‖G‖ ≤ C := norm_le_of_weakTendsto hconv fun n ↦ hub (φ n)
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hG

/-- **Bounded `L^∞` difference quotients give a weak derivative, on a set of finite measure**: let
`μ Ω < ∞` and `f ∈ L^∞(Ω)`. If, for arbitrarily small `t > 0`,
`‖f (· + t • v) - f‖_{L^∞(Ω ∩ (Ω - t • v))} ≤ C t`, then `f` has a weak derivative `g` along `v`
on `Ω` with `‖g‖_{L^∞(Ω)} ≤ C` (a weak limit in `L²(Ω)` of the difference quotients). -/
theorem exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le_top_of_ne_top {Ω : Opens E}
    (hΩ : μ Ω ≠ ⊤) {f : E → ℝ} (hf : MemLp f ⊤ (μ.restrict Ω)) {v : E} {C : ℝ≥0}
    (hC : ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) ⊤
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ‖t‖ₑ) :
    ∃ g : E → ℝ, HasWeakLineDeriv μ Ω f v g ∧ eLpNorm g ⊤ (μ.restrict Ω) ≤ C := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.lt_top⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := ENNReal.one_lt_two
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨hp1.le⟩
  set q := ENNReal.conjExponent 2
  have : ENNReal.HolderConjugate 2 q := inferInstance
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt 2 q).mp ENNReal.ofNat_lt_top
  have hqt : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q 2).mpr hp1).ne
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨t, htlim, ht⟩ := exists_seq_tendsto_of_frequently_nhdsGT hC
  have hQb : ∀ n, eLpNorm ({x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
      fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)) ⊤ (μ.restrict Ω) ≤ C := fun n ↦
    eLpNorm_indicator_slope_le (ht n).1.ne' (ht n).2
  have hQi : ∀ n, MemLp ({x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
      fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)) ⊤ (μ.restrict Ω) := fun n ↦
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 <| (hQb n).trans_lt ENNReal.coe_lt_top
  have hQ : ∀ n, MemLp ({x | x ∈ Ω ∧ x + t n • v ∈ Ω}.indicator
      fun x ↦ (t n)⁻¹ • (f (x + t n • v) - f x)) 2 (μ.restrict Ω) := fun n ↦
    (hQi n).mono_exponent le_top
  set M : ℝ≥0∞ := C * μ.restrict Ω univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hub : ∀ n, ‖((hQ n).toLp _ : Lp ℝ 2 (μ.restrict Ω))‖ ≤ M.toReal := fun n ↦ by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hM ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top
      (hQ n).aestronglyMeasurable).trans (mul_le_mul' (hQb n) le_rfl))
  obtain ⟨φ, G, hφ, hconv⟩ := LpDuality.exists_subseq_weakTendsto (q := q) hp1
    ENNReal.ofNat_ne_top hq1 hqt (fun n ↦ (hQ n).toLp _) hub
  refine ⟨G, hasWeakLineDeriv_of_weakTendsto_slope hΩ hp1 ENNReal.ofNat_ne_top
    (hf.mono_exponent le_top) (htlim.comp hφ.tendsto_atTop) (fun k ↦ hQ (φ k)) hconv, ?_⟩
  -- weak limits preserve a.e. bounds
  have hbd := WeakConv.ae_norm_le_of_weakTendsto hconv (C := C) fun k ↦ by
    filter_upwards [(hQ (φ k)).coeFn_toLp, ae_le_eLpNormEssSup (μ := μ.restrict Ω)
      (f := {x | x ∈ Ω ∧ x + t (φ k) • v ∈ Ω}.indicator
        fun x ↦ (t (φ k))⁻¹ • (f (x + t (φ k) • v) - f x))] with x h₁ h₂
    have h₃ := h₂.trans (by
      simpa only [eLpNorm_exponent_top (hQi (φ k)).aestronglyMeasurable] using hQb (φ k))
    rw [h₁]
    exact NNReal.coe_le_coe.2 (eNorm_le_coe.1 h₃)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable G)]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (hbd.mono fun x hx ↦
    eNorm_le_coe.2 (NNReal.coe_le_coe.1 hx))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Local integrability on `Ω` follows from local integrability on the pieces `Ω ∩ B(0, n)`. -/
theorem locallyIntegrableOn_of_forall_inter_ball {F : Type*} [NormedAddCommGroup F]
    {Ω : Opens E} {u : E → F}
    (hu : ∀ n : ℕ, LocallyIntegrableOn u (Ω ⊓ ⟨ball 0 n, isOpen_ball⟩ : Opens E) μ) :
    LocallyIntegrableOn u Ω μ := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hxn : x ∈ (Ω ⊓ ⟨ball 0 n, isOpen_ball⟩ : Opens E) := ⟨hx, mem_ball_zero_iff.2 hn⟩
  have := hu n x hxn
  rwa [nhdsWithin_eq_nhds.2 ((Ω ⊓ ⟨ball 0 n, isOpen_ball⟩ : Opens E).isOpen.mem_nhds hxn),
    ← nhdsWithin_eq_nhds.2 (Ω.isOpen.mem_nhds hx)] at this

omit [μ.IsAddHaarMeasure] in
/-- **Weak derivatives glue along the pieces `Ω ∩ B(0, n)`**: if `g n` is a weak derivative of `f`
along `v` on `Ω ∩ B(0, n)` for every `n`, then some `G` is a weak derivative of `f` along `v` on
`Ω` with `G = g n` a.e. on `Ω ∩ B(0, n)` for every `n`. -/
theorem exists_hasWeakLineDeriv_of_forall_inter_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {Ω : Opens E} {f : E → F} {v : E} {g : ℕ → E → F}
    (hg : ∀ n : ℕ, HasWeakLineDeriv μ (Ω ⊓ ⟨ball 0 n, isOpen_ball⟩) f v (g n)) :
    ∃ G : E → F, HasWeakLineDeriv μ Ω f v G ∧
      ∀ n : ℕ, G =ᵐ[μ.restrict (Ω ⊓ ⟨ball (0 : E) n, isOpen_ball⟩ : Opens E)] g n := by
  set Ωn : ℕ → Opens E := fun n ↦ Ω ⊓ ⟨ball 0 n, isOpen_ball⟩
  have hΩn : ∀ n, Ωn n ≤ Ω := fun n ↦ inf_le_left
  have hmono : Monotone Ωn := fun m n hmn ↦
    inf_le_inf_left _ fun x (hx : x ∈ ball (0 : E) m) ↦
      ball_subset_ball (by exact_mod_cast hmn) hx
  set N : E → ℕ := fun x ↦ ⌈‖x‖⌉₊ + 1
  have hN : ∀ x, ‖x‖ < N x := fun x ↦ (Nat.le_ceil _).trans_lt (by simp [N])
  set G : E → F := fun x ↦ g (N x) x
  have hGn : ∀ n, G =ᵐ[μ.restrict (Ωn n)] g n := by
    intro n
    have hall : ∀ᵐ x ∂μ.restrict (Ωn n), ∀ m, x ∈ Ωn m → g m x = g n x := by
      rw [ae_all_iff]
      intro m
      have h₁ : g m =ᵐ[μ.restrict (Ωn (min n m))] g n :=
        ((hg m).mono (hmono (min_le_right n m))).ae_eq ((hg n).mono (hmono (min_le_left n m)))
      have h₂ := (ae_restrict_iff' (Ωn (min n m)).isOpen.measurableSet).1 h₁
      rw [ae_restrict_iff' (Ωn n).isOpen.measurableSet]
      filter_upwards [h₂] with x hx hxn hxm
      refine hx ?_
      rcases le_total n m with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    filter_upwards [hall, ae_restrict_mem (Ωn n).isOpen.measurableSet] with x hx hxn
    exact hx (N x) ⟨hΩn n hxn, mem_ball_zero_iff.2 (hN x)⟩
  have hGw : ∀ n, HasWeakLineDeriv μ (Ωn n) f v G := fun n ↦
    (hg n).congr_ae (ae_eq_refl _) (hGn n).symm
  refine ⟨G, ⟨locallyIntegrableOn_of_forall_inter_ball fun n ↦ (hGw n).1,
    locallyIntegrableOn_of_forall_inter_ball fun n ↦ (hGw n).2.1, fun ψ ↦ ?_⟩, hGn⟩
  -- a test function on `Ω` is a test function on some piece
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hsub : tsupport ψ ⊆ Ωn n := fun x hx ↦
    ⟨ψ.tsupport_subset hx, ball_subset_ball hn (hR hx)⟩
  let ψ' : 𝓓(Ωn n, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hsub⟩
  have h := (hGw n).2.2 ψ'
  rw [setIntegral_fderiv_testFunction_smul_eq_integral,
    setIntegral_testFunction_smul_eq_integral] at h ⊢
  exact h

/-- **Bounded difference quotients give a weak derivative**: let `1 < p ≤ ∞` and `f ∈ Lᵖ(Ω)`. If,
for arbitrarily small `t > 0`, `‖f (· + t • v) - f‖_{Lᵖ(Ω ∩ (Ω - t • v))} ≤ C t`, then `f` has a
weak derivative `g` along `v` on `Ω` with `‖g‖_{Lᵖ(Ω)} ≤ C`. `Ω` need not have finite measure. -/
theorem exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le {Ω : Opens E} {p : ℝ≥0∞}
    (hp1 : 1 < p) {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω)) {v : E} {C : ℝ≥0}
    (hC : ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) p
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ‖t‖ₑ) :
    ∃ g : E → ℝ, HasWeakLineDeriv μ Ω f v g ∧ eLpNorm g p (μ.restrict Ω) ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  -- the bounded pieces `Ω ∩ B(0, n)`
  set Ωn : ℕ → Opens E := fun n ↦ Ω ⊓ ⟨ball 0 n, isOpen_ball⟩
  have hΩn : ∀ n, Ωn n ≤ Ω := fun n ↦ inf_le_left
  have hmono : Monotone Ωn := fun m n hmn ↦
    inf_le_inf_left _ fun x (hx : x ∈ ball (0 : E) m) ↦
      ball_subset_ball (by exact_mod_cast hmn) hx
  have hfin : ∀ n, μ (Ωn n) ≠ ⊤ := fun n ↦
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hCn : ∀ n, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) p
      (μ.restrict {x | x ∈ Ωn n ∧ x + t • v ∈ Ωn n}) ≤ C * ‖t‖ₑ := fun n ↦
    hC.mono fun t ht ↦ (eLpNorm_mono_measure _ (Measure.restrict_mono
      (fun x (hx : x ∈ {x | x ∈ Ωn n ∧ x + t • v ∈ Ωn n}) ↦
        (⟨hΩn n hx.1, hΩn n hx.2⟩ : x ∈ {x | x ∈ Ω ∧ x + t • v ∈ Ω})) le_rfl)).trans ht
  have hfn : ∀ n, MemLp f p (μ.restrict (Ωn n)) := fun n ↦
    hf.mono_measure (Measure.restrict_mono (hΩn n) le_rfl)
  have hpiece : ∀ n, ∃ g : E → ℝ, HasWeakLineDeriv μ (Ωn n) f v g ∧
      eLpNorm g p (μ.restrict (Ωn n)) ≤ C := fun n ↦ by
    rcases eq_or_ne p ⊤ with rfl | hp
    · exact exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le_top_of_ne_top (hfin n) (hfn n)
        (hCn n)
    · exact exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le_of_ne_top (hfin n) hp1 hp
        (hfn n) (hCn n)
  choose g hg hgC using hpiece
  obtain ⟨G, hG, hGn⟩ := exists_hasWeakLineDeriv_of_forall_inter_ball hg
  refine ⟨G, hG, ?_⟩
  have hU : (Ω : Set E) = ⋃ n, (Ωn n : Set E) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨n, hx, mem_ball_zero_iff.2 hn⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact hΩn n hn
  have hGm := hG.2.1.aestronglyMeasurable
  rw [hU] at hGm ⊢
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [eLpNorm_exponent_top hGm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_iUnion_iff _ _).2 fun n ↦ ?_)
    filter_upwards [hGn n, ae_le_eLpNormEssSup (μ := μ.restrict (Ωn n)) (f := g n)] with x h₁ h₂
    rw [h₁]
    exact h₂.trans ((eLpNorm_exponent_top (hg n).2.1.aestronglyMeasurable).symm.le.trans (hgC n))
  · exact eLpNorm_restrict_iUnion_le hp0 hp (fun n ↦ (Ωn n).isOpen.measurableSet)
      (fun m n hmn ↦ hmono hmn) fun n ↦
        ((eLpNorm_congr_ae (hGn n)).trans_le (hgC n))

/-- **Bounded difference quotients along a basis give `W^{1,p}`** (Evans §5.8.2, Theorem 3 (ii)):
let `b` be a basis of `E`, `1 < p < ∞` and `f ∈ Lᵖ(Ω)` real-valued. If for every `i`, for
arbitrarily small `t > 0`, `‖f (· + t • b i) - f‖_{Lᵖ(Ω ∩ (Ω - t • b i))} ≤ C i t`, then
`f ∈ W^{1,p}(Ω)` and `‖Df · b i‖_{Lᵖ(Ω)} ≤ C i`. -/
theorem memWkp_one_of_frequently_eLpNorm_sub_le_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) {Ω : Opens E} {p : ℝ≥0∞} (hp1 : 1 < p) {f : E → ℝ}
    (hf : MemLp f p (μ.restrict Ω)) {C : ι → ℝ≥0}
    (hC : ∀ i, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • b i) - f x) p
      (μ.restrict {x | x ∈ Ω ∧ x + t • b i ∈ Ω}) ≤ C i * ‖t‖ₑ) :
    MemWkp μ Ω p 1 f ∧
      ∀ i, eLpNorm (fun x ↦ weakFDeriv μ Ω f x (b i)) p (μ.restrict Ω) ≤ C i := by
  have := Fintype.ofFinite ι
  classical
  choose g hg hgC using fun i ↦ exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le hp1 hf
    (hC i)
  have hgL : ∀ i, MemLp (g i) p (μ.restrict Ω) := fun i ↦
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp1).ne').2 <|
      (hgC i).trans_lt ENNReal.coe_lt_top
  -- the weak differential, assembled from the directional derivatives
  set c : ι → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  set Df : E → E →L[ℝ] ℝ := fun x ↦ ∑ i, g i x • c i
  have hDfb : ∀ x j, Df x (b j) = g j x := fun x j ↦ by
    simp [Df, c, Finsupp.single_apply]
  have hDfL : MemLp Df p (μ.restrict Ω) := by
    have := memLp_finsetSum' (μ := μ.restrict Ω) (p := p) Finset.univ
      fun i _ ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (c i)).comp_memLp' (hgL i)
    refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) this
    simp [Df, Finset.sum_apply]
  have hDf : HasWeakFDeriv μ Ω f Df := (hasWeakFDeriv_iff_basis b).2
    ⟨locallyIntegrableOn_of_memLp_restrict hf hp1.le,
      locallyIntegrableOn_of_memLp_restrict hDfL hp1.le, fun j ↦ by
        simpa only [hDfb] using hg j⟩
  refine ⟨memWkp_one_iff.2 ⟨hf, Df, hDf, hDfL⟩, fun i ↦ ?_⟩
  refine (eLpNorm_congr_ae ?_).trans_le (hgC i)
  filter_upwards [hDf.weakFDeriv_ae_eq] with x hx
  rw [hx, hDfb]

/-- **Bounded difference quotients give `W^{1,p}`**, basis-free (Evans §5.8.2, Theorem 3 (ii)):
let `1 < p < ∞` and `f ∈ Lᵖ(Ω)` real-valued. If for every `v ∈ E`, for arbitrarily small `t > 0`,
`‖f (· + t • v) - f‖_{Lᵖ(Ω ∩ (Ω - t • v))} ≤ C ‖t • v‖`, then `f ∈ W^{1,p}(Ω)` and
`‖Df · v‖_{Lᵖ(Ω)} ≤ C ‖v‖` for every `v`. -/
theorem memWkp_one_of_frequently_eLpNorm_sub_le {Ω : Opens E} {p : ℝ≥0∞} (hp1 : 1 < p)
    {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω)) {C : ℝ≥0}
    (hC : ∀ v : E, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) p
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ‖t • v‖ₑ) :
    MemWkp μ Ω p 1 f ∧
      ∀ v, eLpNorm (fun x ↦ weakFDeriv μ Ω f x v) p (μ.restrict Ω) ≤ C * ‖v‖ₑ := by
  have hC' : ∀ v : E, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ f (x + t • v) - f x) p
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ ((C * ‖v‖₊ : ℝ≥0) : ℝ≥0∞) * ‖t‖ₑ := fun v ↦
    (hC v).mono fun t ht ↦ ht.trans_eq (by
      rw [eNorm_smul, ENNReal.coe_mul, ← eNorm_eq_nnNorm]
      ring)
  have hW := (memWkp_one_of_frequently_eLpNorm_sub_le_basis (Module.finBasis ℝ E) hp1 hf
    fun i ↦ hC' _).1
  refine ⟨hW, fun v ↦ ?_⟩
  obtain ⟨g, hg, hgC⟩ := exists_hasWeakLineDeriv_of_frequently_eLpNorm_sub_le hp1 hf (hC' v)
  rw [eLpNorm_congr_ae (((hW.hasWeakFDeriv_weakFDeriv le_rfl).2 v).ae_eq hg)]
  exact hgC.trans_eq (by rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm])

end PDEResLib
