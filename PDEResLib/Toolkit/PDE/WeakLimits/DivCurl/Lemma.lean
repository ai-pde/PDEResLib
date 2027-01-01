import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.WeakConvergence
import PDEResLib.Toolkit.PDE.WeakLimits.Convexity.IntegralLimits
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Localization
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.WholeSpace
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# The div–curl lemma

Let `Ω ⊆ E` be open (`E` a finite-dimensional real inner-product space, any dimension), and let
`uₖ ⇀ u`, `wₖ ⇀ w` weakly in `L²(Ω; E)`. If `(div wₖ)` and the components `(∂ᵢ uₖⱼ - ∂ⱼ uₖᵢ)` of the
curl are relatively compact in `H⁻¹(Ω)`, then `⟪uₖ, wₖ⟫ → ⟪u, w⟫` in the sense of
distributions, although neither sequence need converge strongly (Murat, Tartar).

## Main results

* `PDEResLib.tendsto_setIntegral_mul_inner_of_tendsto_div_curl`: the lemma with convergence of
  `div wₖ` and `curl uₖ` in `H⁻¹(Ω)` and a test function `φ ∈ 𝓓(Ω)`.
* `PDEResLib.div_curl_lemma`: **the div–curl lemma**, with relative compactness in `H⁻¹(Ω)` and
  `φ` continuous with compact support in `Ω`.
* `PDEResLib.div_curl_lemma_local`: the same with all hypotheses local in `Ω`: on every open `V`
  with compact closure in `Ω`.
* `PDEResLib.div_curl_lemma_of_bounded`: on a bounded open set, for `div wₖ` and `curl uₖ` bounded
  in `L²(Ω)`.
* `PDEResLib.div_curl_lemma_gradient`: for `uₖ` weak gradients.
* `PDEResLib.H1Neg.divergence_eq_ofLp`, `PDEResLib.H1Neg.curl_eq_ofLp`: the divergence and the curl
  in `H⁻¹(Ω)` from the integral identity on test functions;
  `PDEResLib.H1Neg.curl_eq_zero_of_hasWeakFDeriv`: a weak gradient has zero curl.

## Implementation notes

For `χ ∈ 𝓓(Ω)` equal to `1` on the support of `φ`,
`∫_Ω φ ⟪uₖ, wₖ⟫ = ⟪χ uₖ, φ wₖ⟫_{L²(E)}`, and by `H1Neg.inner_eq_divergence_add_curl` this is a sum
of inner products in `H⁻¹(E)`, each of a weakly convergent and a strongly convergent sequence.
-/

open MeasureTheory TopologicalSpace Filter Set WeakConv
open scoped ENNReal RealInnerProductSpace Distributions BoundedContinuousFunction Topology

noncomputable section

/-! ### Weak and strong convergence -/

namespace WeakConv

/-- In a Hilbert space, `xₖ ⇀ x` and `yₖ → y` imply `⟪xₖ, yₖ⟫ → ⟪x, y⟫`. -/
theorem WeakTendsto.tendsto_inner_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x y : ℕ → H} {x₀ y₀ : H} (hx : WeakTendsto x x₀)
    (hy : Tendsto y atTop (𝓝 y₀)) : Tendsto (fun k ↦ ⟪x k, y k⟫) atTop (𝓝 ⟪x₀, y₀⟫) := by
  obtain ⟨M, hM⟩ := hx.exists_norm_le
  have h0 : Tendsto (fun k ↦ ⟪x k, y k - y₀⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ M * ‖y k - y₀‖) (fun k ↦ ?_) ?_
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hy).const_mul M
  simpa [inner_sub_right] using h0.add (hx.tendsto_inner y₀)

/-- A weakly convergent sequence in a relatively compact set converges in norm. -/
theorem WeakTendsto.tendsto_of_isCompact_closure {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {x : ℕ → X} {x₀ : X} (hx : WeakTendsto x x₀)
    (hK : IsCompact (closure (range x))) : Tendsto x atTop (𝓝 x₀) :=
  PDEResLib.tendsto_of_totallyBounded_of_forall_dual hK.totallyBounded
    (fun n ↦ subset_closure (mem_range_self n)) hx

end WeakConv

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A test function `χ ∈ 𝓓(Ω)` with values in `[0, 1]`, equal to `1` on a given compact subset
of `Ω`. -/
theorem exists_testFunction_eq_one_on [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), (∀ x ∈ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hs : tsupport χ = closure V := by rw [tsupport, hχs]
  exact ⟨⟨χ, hχ, by rwa [HasCompactSupport, hs], by rwa [hs]⟩,
    fun x hx ↦ (hχ1 x).1 hx, fun x ↦ hχr (mem_range_self x)⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-! ### Divergence and curl from test functions -/

namespace H1Neg

variable [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- If `g ∈ L²(Ω)` is the weak divergence of `w ∈ L²(Ω; E)`, i.e. `∫_Ω Dφ(w) = -∫_Ω φ g` for
`φ ∈ 𝓓(Ω)`, then `div w = g` in `H⁻¹(Ω)`. -/
theorem divergence_eq_ofLp [IsFiniteMeasureOnCompacts μ]
    {w : Lp E 2 (μ.restrict Ω)} {g : Lp ℝ 2 (μ.restrict Ω)}
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, fderiv ℝ φ x (w x) ∂μ = -∫ x in Ω, φ x * g x ∂μ) :
    divergence μ Ω w = HkNeg.ofLp μ Ω 1 ℝ g := by
  ext v
  rw [divergence_apply, HkNeg.ofLp_apply_eq_integral,
    MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg (p := 2) (q := 2) (mem_WkpZero_iff.1 v.property)
      (Lp.memLp w) (Lp.memLp g) h, neg_neg]
  simp only [RCLike.inner_apply, conj_trivial]

omit [μ.IsAddHaarMeasure] in
/-- If `g ∈ L²(Ω)` is the weak curl component of `u ∈ L²(Ω; E)`, i.e.
`∫_Ω (⟪c, u⟫ ∂_a φ - ⟪a, u⟫ ∂_c φ) = -∫_Ω φ g` for `φ ∈ 𝓓(Ω)`, then `curl_{a,c} u = g` in
`H⁻¹(Ω)`. -/
theorem curl_eq_ofLp [IsFiniteMeasureOnCompacts μ]
    {a c : E} {u : Lp E 2 (μ.restrict Ω)} {g : Lp ℝ 2 (μ.restrict Ω)}
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, (⟪c, u x⟫ * fderiv ℝ φ x a - ⟪a, u x⟫ * fderiv ℝ φ x c) ∂μ =
      -∫ x in Ω, φ x * g x ∂μ) :
    curl μ Ω a c u = HkNeg.ofLp μ Ω 1 ℝ g := by
  have hF : MemLp (fun x ↦ ⟪c, u x⟫ • a - ⟪a, u x⟫ • c) 2 (μ.restrict Ω) :=
    ((innerSL ℝ c).smulRight a - (innerSL ℝ a).smulRight c).comp_memLp' (Lp.memLp u)
  ext v
  rw [curl_apply, HkNeg.ofLp_apply_eq_integral,
    MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg (p := 2) (q := 2) (mem_WkpZero_iff.1 v.property)
      hF (Lp.memLp g) (by simpa only [map_sub, map_smul, smul_eq_mul] using h), neg_neg]
  simp only [RCLike.inner_apply, conj_trivial]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Mixed weak derivatives commute**: if `D` is the weak differential of `p`, then
`∫_Ω (D(c) ∂_a φ - D(a) ∂_c φ) = 0` for `φ ∈ 𝓓(Ω)`. -/
theorem _root_.PDEResLib.HasWeakFDeriv.setIntegral_curl_eq_zero {p : E → ℝ}
    {D : E → E →L[ℝ] ℝ} (h : HasWeakFDeriv μ Ω p D) (φ : 𝓓(Ω, ℝ)) (a c : E) :
    ∫ x in Ω, (D x c * fderiv ℝ φ x a - D x a * fderiv ℝ φ x c) ∂μ = 0 := by
  have hint (a c : E) : Integrable (fun x ↦ D x c * fderiv ℝ φ x a) (μ.restrict Ω) :=
    (TestFunction.integrable_smul (testLineDeriv φ a) (h.2 c).2.1).restrict.congr
      (ae_of_all _ fun x ↦ mul_comm (fderiv ℝ φ x a) (D x c))
  have hibp (a c : E) : ∫ x in Ω, D x c * fderiv ℝ φ x a ∂μ =
      -∫ x in Ω, fderiv ℝ (fderiv ℝ φ) x c a * p x ∂μ := by
    have e (x : E) : fderiv ℝ (testLineDeriv φ a) x c = fderiv ℝ (fderiv ℝ φ) x c a := by
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
      change fderiv ℝ (fun y ↦ fderiv ℝ φ y a) x c = _
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
    have h1 := (h.2 c).2.2 (testLineDeriv φ a)
    simp only [e, smul_eq_mul] at h1
    rw [h1, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hsymm (x : E) : fderiv ℝ (fderiv ℝ φ) x c a = fderiv ℝ (fderiv ℝ φ) x a c :=
    (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq c a
  rw [integral_sub (hint a c) (hint c a), hibp, hibp]
  simp only [hsymm, sub_self]

/-- **A weak gradient has zero curl**: if `u ∈ L²(Ω; E)` is the weak gradient of `p`, then
`∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫ = 0` in `H⁻¹(Ω)`. -/
theorem curl_eq_zero_of_hasWeakFDeriv {p : E → ℝ} {u : Lp E 2 (μ.restrict Ω)}
    (h : HasWeakFDeriv μ Ω p fun x ↦ innerSL ℝ (u x)) (a c : E) : curl μ Ω a c u = 0 := by
  rw [← map_zero (HkNeg.ofLp μ Ω 1 ℝ)]
  refine curl_eq_ofLp fun φ ↦ ?_
  have h0 : ∫ x in Ω, φ x * (0 : Lp ℝ 2 (μ.restrict Ω)) x ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ.restrict Ω)] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [h0, neg_zero]
  simpa only [innerSL_apply_apply, real_inner_comm] using h.setIntegral_curl_eq_zero φ a c

/-- On a bounded open set, a bounded sequence of `L²(Ω)` is relatively compact in `H⁻¹(Ω)`. -/
theorem isCompact_closure_range_ofLp (hΩ : Bornology.IsBounded (Ω : Set E))
    {g : ℕ → Lp ℝ 2 (μ.restrict Ω)} {M : ℝ} (hM : ∀ k, ‖g k‖ ≤ M) :
    IsCompact (closure (range fun k ↦ HkNeg.ofLp μ Ω 1 ℝ (g k))) := by
  obtain ⟨K, hK, hsub⟩ := (HkNeg.isCompactOperator_ofLp (μ := μ) (F := ℝ) (k := 1) hΩ
    le_rfl).image_closedBall_subset_compact (f := (HkNeg.ofLp μ Ω 1 ℝ).toLinearMap) M
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨k, rfl⟩
  exact hsub ⟨g k, mem_closedBall_zero_iff.2 (hM k), rfl⟩

end H1Neg

/-! ### The div–curl lemma -/

open H1Neg

section Density

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
/-- `|u| |w|` is integrable for `u ∈ Lᵖ` and `w ∈ L^q`, with integral at most `‖u‖ ‖w‖`. -/
private theorem integral_norm_mul_norm_le (u : Lp E p ν) (w : Lp E q ν) :
    Integrable (fun x ↦ ‖u x‖ * ‖w x‖) ν ∧ ∫ x, ‖u x‖ * ‖w x‖ ∂ν ≤ ‖u‖ * ‖w‖ := by
  have hu := (Lp.memLp u).norm
  have hw := (Lp.memLp w).norm
  have hi : Integrable (fun x ↦ ‖u x‖ * ‖w x‖) ν := memLp_one_iff_integrable.1 (hu.smul hw)
  refine ⟨hi, ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hu.aestronglyMeasurable
    hw.aestronglyMeasurable
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable u), eLpNorm_norm _ (Lp.aestronglyMeasurable w)] at h
  have h1 : ∫ x, ‖u x‖ * ‖w x‖ ∂ν =
      (eLpNorm ((fun x ↦ ‖u x‖) • fun x ↦ ‖w x‖) 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hu.aestronglyMeasurable.smul hw.aestronglyMeasurable),
      ← integral_norm_eq_lintegral_eNorm
        (hu.aestronglyMeasurable.smul hw.aestronglyMeasurable)]
    simp
  rw [h1, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top w)) h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `φ ⟪u, w⟫` is integrable for bounded `φ`, `u ∈ Lᵖ` and `w ∈ L^q`. -/
private theorem integrable_mul_inner {φ : α → ℝ} (hφ : AEStronglyMeasurable φ ν) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) (u : Lp E p ν) (w : Lp E q ν) :
    Integrable (fun x ↦ φ x * ⟪u x, w x⟫) ν := by
  have h : Integrable (fun x ↦ ⟪u x, w x⟫) ν :=
    (integral_norm_mul_norm_le u w).1.mono'
      ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable w))
      (ae_of_all _ fun x ↦ norm_inner_le_norm (u x) (w x))
  exact h.bdd_mul (c := C) hφ (ae_of_all _ hC)

/-- If `(uₖ)` and `(wₖ)` are bounded in `Lᵖ` and `L^q`, `1/p + 1/q = 1`, and
`∫_Ω ψ ⟪uₖ, wₖ⟫ → ∫_Ω ψ ⟪u, w⟫` for all test functions `ψ`, then the same is true for continuous
functions with compact support in `Ω`. -/
theorem tendsto_setIntegral_mul_inner_of_forall_testFunction [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : ℕ → Lp E p (μ.restrict Ω)} {w : ℕ → Lp E q (μ.restrict Ω)}
    {u₀ : Lp E p (μ.restrict Ω)} {w₀ : Lp E q (μ.restrict Ω)} {M N : ℝ} (hM : ∀ k, ‖u k‖ ≤ M)
    (hN : ∀ k, ‖w k‖ ≤ N)
    (h : ∀ ψ : 𝓓(Ω, ℝ), Tendsto (fun k ↦ ∫ x in Ω, ψ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, ψ x * ⟪u₀ x, w₀ x⟫ ∂μ)))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  refine tendsto_of_forall_exists_dist_le fun ε hε ↦ ?_
  set A := max (M * N) (‖u₀‖ * ‖w₀‖) + 1
  have hA : 0 < A := lt_add_of_le_of_pos (le_max_of_le_right (by positivity)) one_pos
  obtain ⟨ψ, hψ⟩ := exists_testFunction_dist_le hφ hφc hφΩ (div_pos hε hA)
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  obtain ⟨C', hC'⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  -- the error is at most `ε ‖u‖ ‖w‖ / A`
  have herr (y : Lp E p (μ.restrict Ω)) (z : Lp E q (μ.restrict Ω)) (hyz : ‖y‖ * ‖z‖ ≤ A) :
      dist (∫ x in Ω, φ x * ⟪y x, z x⟫ ∂μ) (∫ x in Ω, ψ x * ⟪y x, z x⟫ ∂μ) ≤ ε := by
    obtain ⟨hi, hle⟩ := integral_norm_mul_norm_le y z
    rw [dist_eq_norm, ← integral_sub (integrable_mul_inner hφ.aestronglyMeasurable hC y z)
      (integrable_mul_inner ψ.continuous.aestronglyMeasurable hC' y z)]
    simp_rw [← sub_mul]
    refine (norm_integral_le_of_norm_le (hi.const_mul (ε / A)) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · rw [norm_mul, norm_sub_rev]
      exact mul_le_mul (hψ x) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hle.trans hyz) (by positivity)).trans_eq
        (div_mul_cancel₀ ε hA.ne')
  refine ⟨_, _, .of_forall fun k ↦ herr _ _ (le_add_of_le_of_nonneg (le_max_of_le_left ?_)
    zero_le_one), herr _ _ (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one), h ψ⟩
  exact mul_le_mul (hM k) (hN k) (norm_nonneg _) ((norm_nonneg _).trans (hM k))

end Density

omit [FiniteDimensional ℝ E] in
/-- `∫_Ω φ ⟪u, w⟫` as an inner product of cut-off fields in `L²(E; E)`. -/
private theorem setIntegral_mul_inner_eq {φ χ : 𝓓(Ω, ℝ)} (hχ : ∀ x ∈ tsupport φ, χ x = 1)
    (u w : Lp E 2 (μ.restrict Ω)) :
    ∫ x in Ω, φ x * ⟪u x, w x⟫ ∂μ =
      ⟪lpExtMul μ E Ω ⊤ χ.toBoundedContinuousFunction u,
        lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction w⟫ := by
  have h : ⟪lpExtMul μ E Ω ⊤ χ.toBoundedContinuousFunction u,
      lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction w⟫ = ∫ x in (⊤ : Opens E),
        (Ω : Set E).indicator (fun x ↦ φ x * ⟪u x, w x⟫) x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpExtMul Ω ⊤ χ.toBoundedContinuousFunction u,
      coeFn_lpExtMul Ω ⊤ φ.toBoundedContinuousFunction w] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ (Ω : Set E)
    · simp only [indicator_of_mem hx, TestFunction.coe_toBoundedContinuousFunction,
        real_inner_smul_left, real_inner_smul_right]
      by_cases hx' : x ∈ tsupport φ
      · rw [hχ x hx', one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx']
    · simp [indicator_of_notMem hx]
  rw [h, restrict_top_eq, integral_indicator Ω.isOpen.measurableSet]

variable [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]

/-- **The div–curl lemma, for convergent divergence and curl.** Let `uₖ ⇀ u`, `wₖ ⇀ w` in
`L²(Ω; E)`, `div wₖ → div w` in `H⁻¹(Ω)` and `∂ᵢ uₖⱼ - ∂ⱼ uₖᵢ → ∂ᵢ uⱼ - ∂ⱼ uᵢ` in `H⁻¹(Ω)` for the
components in an orthonormal basis. Then `∫_Ω φ ⟪uₖ, wₖ⟫ → ∫_Ω φ ⟪u, w⟫` for `φ ∈ 𝓓(Ω)`. -/
theorem tendsto_setIntegral_mul_inner_of_tendsto_div_curl (b : OrthonormalBasis ι ℝ E)
    {u w : ℕ → Lp E 2 (μ.restrict Ω)} {u₀ w₀ : Lp E 2 (μ.restrict Ω)}
    (hu : WeakTendsto u u₀) (hw : WeakTendsto w w₀)
    (hdiv : Tendsto (fun k ↦ divergence μ Ω (w k)) atTop (𝓝 (divergence μ Ω w₀)))
    (hcurl : ∀ i j, Tendsto (fun k ↦ curl μ Ω (b i) (b j) (u k)) atTop
      (𝓝 (curl μ Ω (b i) (b j) u₀))) (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  obtain ⟨χ, hχ, -⟩ := exists_testFunction_eq_one_on φ.hasCompactSupport φ.tsupport_subset
  simp_rw [setIntegral_mul_inner_eq hχ, inner_eq_divergence_add_curl b]
  have hU := hu.map (lpExtMul μ E Ω ⊤ χ.toBoundedContinuousFunction)
  have hW := hw.map (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction)
  refine ((tendsto_finsetSum _ fun i _ ↦ ?_).add ?_).add
    ((tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_).const_mul _)
  · refine (hU.map ((HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ).comp
      (lpInner _ (b i)))).tendsto_inner_of_tendsto ?_
    simp_rw [lpInner_lpExtMul]
    exact tendsto_ofLp_lpExtMul φ (hw.map (lpInner (μ.restrict Ω) (b i)))
  · exact (hU.map (divergence μ (⊤ : Opens E))).tendsto_inner_of_tendsto
      (tendsto_divergence_lpExtMul φ hw hdiv)
  · have h := (hW.map (curl μ (⊤ : Opens E) (b i) (b j))).tendsto_inner_of_tendsto
      (tendsto_curl_lpExtMul χ (b i) (b j) hu (hcurl i j))
    simpa only [real_inner_comm] using h

/-- **The div–curl lemma** (Murat, Tartar). Let `Ω ⊆ E` be open, `uₖ ⇀ u` and `wₖ ⇀ w` weakly in
`L²(Ω; E)`. If `{div wₖ}` and, for the components in an orthonormal basis, `{∂ᵢ uₖⱼ - ∂ⱼ uₖᵢ}` are
relatively compact in `H⁻¹(Ω)`, then `∫_Ω φ ⟪uₖ, wₖ⟫ → ∫_Ω φ ⟪u, w⟫` for every continuous `φ` with
compact support in `Ω`. -/
theorem div_curl_lemma (b : OrthonormalBasis ι ℝ E)
    {u w : ℕ → Lp E 2 (μ.restrict Ω)} {u₀ w₀ : Lp E 2 (μ.restrict Ω)}
    (hu : WeakTendsto u u₀) (hw : WeakTendsto w w₀)
    (hdiv : IsCompact (closure (range fun k ↦ divergence μ Ω (w k))))
    (hcurl : ∀ i j, IsCompact (closure (range fun k ↦ curl μ Ω (b i) (b j) (u k))))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  obtain ⟨M, hM⟩ := hu.exists_norm_le
  obtain ⟨N, hN⟩ := hw.exists_norm_le
  exact tendsto_setIntegral_mul_inner_of_forall_testFunction hM hN
    (tendsto_setIntegral_mul_inner_of_tendsto_div_curl b hu hw
      ((hw.map (divergence μ Ω)).tendsto_of_isCompact_closure hdiv) fun i j ↦
        (hu.map (curl μ Ω (b i) (b j))).tendsto_of_isCompact_closure (hcurl i j)) hφ hφc hφΩ

/-- **The div–curl lemma, local form.** The hypotheses of `PDEResLib.div_curl_lemma` are only
required on the open sets `V` with compact closure in `Ω`: there `uₖ ⇀ u`, `wₖ ⇀ w` weakly in
`L²(V; E)`, and the divergences of `wₖ` and the curls of `uₖ` are relatively compact in
`H⁻¹(V)`. -/
theorem div_curl_lemma_local (b : OrthonormalBasis ι ℝ E) {u w : ℕ → E → E} {u₀ w₀ : E → E}
    (hu : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      ∃ (h : ∀ k, MemLp (u k) 2 (μ.restrict V)) (h₀ : MemLp u₀ 2 (μ.restrict V)),
        WeakTendsto (fun k ↦ (h k).toLp (u k)) (h₀.toLp u₀) ∧
        ∀ i j, IsCompact (closure (range fun k ↦ curl μ V (b i) (b j) ((h k).toLp (u k)))))
    (hw : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      ∃ (h : ∀ k, MemLp (w k) 2 (μ.restrict V)) (h₀ : MemLp w₀ 2 (μ.restrict V)),
        WeakTendsto (fun k ↦ (h k).toLp (w k)) (h₀.toLp w₀) ∧
        IsCompact (closure (range fun k ↦ divergence μ V ((h k).toLp (w k)))))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  obtain ⟨V', hV', hφV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hφc Ω.isOpen hφΩ
  let V : Opens E := ⟨V', hV'⟩
  obtain ⟨hu1, hu0, huw, hcurl⟩ := hu V hVc hVΩ
  obtain ⟨hw1, hw0, hww, hdiv⟩ := hw V hVc hVΩ
  have key {y z : E → E} (hy : MemLp y 2 (μ.restrict V)) (hz : MemLp z 2 (μ.restrict V)) :
      ∫ x in V, φ x * ⟪hy.toLp y x, hz.toLp z x⟫ ∂μ = ∫ x in Ω, φ x * ⟪y x, z x⟫ ∂μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet
      (subset_closure.trans hVΩ : (V : Set E) ⊆ Ω) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hφV h), zero_mul]]
    refine integral_congr_ae ?_
    filter_upwards [hy.coeFn_toLp, hz.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  simpa only [key] using div_curl_lemma b huw hww hdiv hcurl hφ hφc hφV

/-- **The div–curl lemma, for divergence and curl bounded in `L²`.** Let `Ω` be bounded and open,
`uₖ ⇀ u` and `wₖ ⇀ w` weakly in `L²(Ω; E)`. If the weak divergences of `wₖ` and the weak curls of
`uₖ` are functions bounded in `L²(Ω)`, then `∫_Ω φ ⟪uₖ, wₖ⟫ → ∫_Ω φ ⟪u, w⟫` for every continuous `φ`
with compact support in `Ω`. -/
theorem div_curl_lemma_of_bounded (hΩ : Bornology.IsBounded (Ω : Set E))
    (b : OrthonormalBasis ι ℝ E) {u w : ℕ → Lp E 2 (μ.restrict Ω)}
    {u₀ w₀ : Lp E 2 (μ.restrict Ω)} (hu : WeakTendsto u u₀) (hw : WeakTendsto w w₀)
    {g : ℕ → Lp ℝ 2 (μ.restrict Ω)} {h : ι → ι → ℕ → Lp ℝ 2 (μ.restrict Ω)} {M : ℝ}
    (hg : ∀ k, ‖g k‖ ≤ M) (hh : ∀ i j k, ‖h i j k‖ ≤ M)
    (hdiv : ∀ k, ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, fderiv ℝ φ x (w k x) ∂μ = -∫ x in Ω, φ x * g k x ∂μ)
    (hcurl : ∀ i j k, ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, (⟪b j, u k x⟫ * fderiv ℝ φ x (b i) - ⟪b i, u k x⟫ * fderiv ℝ φ x (b j)) ∂μ =
        -∫ x in Ω, φ x * h i j k x ∂μ)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  refine div_curl_lemma b hu hw ?_ (fun i j ↦ ?_) hφ hφc hφΩ
  · simp_rw [fun k ↦ divergence_eq_ofLp (hdiv k)]
    exact isCompact_closure_range_ofLp hΩ hg
  · simp_rw [fun k ↦ curl_eq_ofLp (hcurl i j k)]
    exact isCompact_closure_range_ofLp hΩ (hh i j)

/-- **The div–curl lemma for gradients.** Let `uₖ ⇀ u` and `wₖ ⇀ w` weakly in `L²(Ω; E)`, where each
`uₖ` is the weak gradient of a function `pₖ`, and let `{div wₖ}` be relatively compact in `H⁻¹(Ω)`.
Then `∫_Ω φ ⟪∇pₖ, wₖ⟫ → ∫_Ω φ ⟪u, w⟫` for every continuous `φ` with compact support in `Ω`. -/
theorem div_curl_lemma_gradient {p : ℕ → E → ℝ} {u w : ℕ → Lp E 2 (μ.restrict Ω)}
    {u₀ w₀ : Lp E 2 (μ.restrict Ω)} (hu : WeakTendsto u u₀) (hw : WeakTendsto w w₀)
    (hp : ∀ k, HasWeakFDeriv μ Ω (p k) fun x ↦ innerSL ℝ (u k x))
    (hdiv : IsCompact (closure (range fun k ↦ divergence μ Ω (w k))))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  refine div_curl_lemma (stdOrthonormalBasis ℝ E) hu hw hdiv (fun i j ↦ ?_) hφ hφc hφΩ
  simp_rw [fun k ↦ curl_eq_zero_of_hasWeakFDeriv (hp k)]
  simp

end PDEResLib
