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

/-- **A weak gradient has zero curl**: if `u ∈ L²(Ω; E)` is the weak gradient of `p`, then
`∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫ = 0` in `H⁻¹(Ω)`. -/
theorem curl_eq_zero_of_hasWeakFDeriv {p : E → ℝ} {u : Lp E 2 (μ.restrict Ω)}
    (h : HasWeakFDeriv μ Ω p fun x ↦ innerSL ℝ (u x)) (a c : E) : curl μ Ω a c u = 0 := by
  have hu (a : E) : MemLp (fun x ↦ ⟪a, u x⟫) 2 (μ.restrict Ω) :=
    (innerSL ℝ a).comp_memLp' (Lp.memLp u)
  rw [← map_zero (HkNeg.ofLp μ Ω 1 ℝ)]
  refine curl_eq_ofLp fun φ ↦ ?_
  have hint (a c : E) : Integrable (fun x ↦ ⟪c, u x⟫ * fderiv ℝ φ x a) (μ.restrict Ω) :=
    (hu c).integrable_mul (q := 2) ((testLineDeriv φ a).continuous.memLp_of_hasCompactSupport
      (testLineDeriv φ a).hasCompactSupport)
  have hibp (a c : E) : ∫ x in Ω, ⟪c, u x⟫ * fderiv ℝ φ x a ∂μ =
      -∫ x in Ω, fderiv ℝ (fderiv ℝ φ) x c a * p x ∂μ := by
    have := (h.2 c).2.2 (testLineDeriv φ a)
    have e (x : E) : fderiv ℝ (testLineDeriv φ a) x c = fderiv ℝ (fderiv ℝ φ) x c a := by
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
      change fderiv ℝ (fun y ↦ fderiv ℝ φ y a) x c = _
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
    simp only [e, smul_eq_mul] at this
    rw [this, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change _ = fderiv ℝ φ x a * ⟪u x, c⟫
    rw [real_inner_comm, mul_comm]
  have hsymm (x : E) : fderiv ℝ (fderiv ℝ φ) x c a = fderiv ℝ (fderiv ℝ φ) x a c :=
    (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq c a
  have h0 : ∫ x in Ω, φ x * (0 : Lp ℝ 2 (μ.restrict Ω)) x ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ.restrict Ω)] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [integral_sub (hint a c) (hint c a), hibp, hibp, h0]
  simp only [hsymm, sub_self, neg_zero]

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

omit [FiniteDimensional ℝ E] in
/-- `x ↦ φ x ⟪u x, w x⟫` is integrable for `u, w ∈ L²` and `φ` bounded and continuous. -/
private theorem integrable_mul_inner {ν : Measure E} {φ : E → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) {u w : E → E} (hu : MemLp u 2 ν) (hw : MemLp w 2 ν) :
    Integrable (fun x ↦ φ x * ⟪u x, w x⟫) ν := by
  have h1 : Integrable (fun x ↦ ‖u x‖ * ‖w x‖) ν := hu.norm.integrable_mul hw.norm
  have h2 : Integrable (fun x ↦ ⟪u x, w x⟫) ν :=
    h1.mono' (hu.aestronglyMeasurable.inner hw.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ norm_inner_le_norm (u x) (w x))
  exact h2.bdd_mul (c := C) hφ.aestronglyMeasurable (ae_of_all _ hC)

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
  have hsmooth := tendsto_setIntegral_mul_inner_of_tendsto_div_curl b hu hw
    ((hw.map (divergence μ Ω)).tendsto_of_isCompact_closure hdiv)
    fun i j ↦ (hu.map (curl μ Ω (b i) (b j))).tendsto_of_isCompact_closure (hcurl i j)
  obtain ⟨M, hM⟩ := hu.exists_norm_le
  obtain ⟨N, hN⟩ := hw.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ
  obtain ⟨χ, hχ1, hχ01⟩ := exists_testFunction_eq_one_on hφc hφΩ
  -- uniform approximation of `φ` by test functions
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ ψ : 𝓓(Ω, ℝ), ∀ x, ‖φ x - ψ x‖ ≤ ε := by
    obtain ⟨g, hg, hgφ⟩ :=
      UniformContinuous.exists_contDiff_dist_le (hφc.uniformContinuous_of_continuous hφ) hε
    refine ⟨⟨fun x ↦ χ x * g x, χ.contDiff.mul hg, χ.hasCompactSupport.mul_right,
      (tsupport_mul_subset_left).trans χ.tsupport_subset⟩, fun x ↦ ?_⟩
    have hx : φ x = χ x * φ x := by
      by_cases h : x ∈ tsupport φ
      · rw [hχ1 x h, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
    change ‖φ x - χ x * g x‖ ≤ ε
    rw [hx, ← mul_sub, norm_mul, Real.norm_of_nonneg (hχ01 x).1]
    have h1 : ‖φ x - g x‖ ≤ ε := by
      rw [← dist_eq_norm, dist_comm]; exact (hgφ x).le
    calc χ x * ‖φ x - g x‖ ≤ 1 * ε :=
          mul_le_mul (hχ01 x).2 h1 (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  -- the error is at most `ε ‖u‖ ‖w‖`
  have herr {ε : ℝ} {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, ‖φ x - ψ x‖ ≤ ε) (y z : Lp E 2 (μ.restrict Ω)) :
      ‖∫ x in Ω, φ x * ⟪y x, z x⟫ ∂μ - ∫ x in Ω, ψ x * ⟪y x, z x⟫ ∂μ‖ ≤ ε * (‖y‖ * ‖z‖) := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hψ 0)
    obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    rw [← integral_sub (integrable_mul_inner hφ hCφ (Lp.memLp y) (Lp.memLp z))
      (integrable_mul_inner ψ.continuous hCψ (Lp.memLp y) (Lp.memLp z))]
    simp_rw [← sub_mul]
    have hyz : Integrable (fun x ↦ ‖y x‖ * ‖z x‖) (μ.restrict Ω) :=
      (Lp.memLp y).norm.integrable_mul (Lp.memLp z).norm
    refine (norm_integral_le_of_norm_le (hyz.const_mul ε) (ae_of_all _ fun x ↦ ?_)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul (hψ x) (norm_inner_le_norm _ _) (norm_nonneg _) hε
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hε
      have h := real_inner_le_norm ((Lp.memLp y).norm.toLp _) ((Lp.memLp z).norm.toLp _)
      rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable y),
        eLpNorm_norm _ (Lp.aestronglyMeasurable z), ← Lp.norm_def, ← Lp.norm_def] at h
      refine le_of_eq_of_le (integral_congr_ae ?_) h
      filter_upwards [(Lp.memLp y).norm.coeFn_toLp, (Lp.memLp z).norm.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A := M * N + ‖u₀‖ * ‖w₀‖ + 1
  have hA : 0 < A := by positivity
  obtain ⟨ψ, hψ⟩ := happrox (ε / (2 * A)) (by positivity)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hsmooth ψ) (ε / 2) (half_pos hε)
  refine ⟨n, fun k hk ↦ ?_⟩
  have h1 := herr hψ (u k) (w k)
  have h2 := herr hψ u₀ w₀
  have h3 := hn k hk
  have h4 : ‖u k‖ * ‖w k‖ ≤ M * N := mul_le_mul (hM k) (hN k) (norm_nonneg _) hM0
  have h5 : ε / (2 * A) * (‖u k‖ * ‖w k‖) + ε / (2 * A) * (‖u₀‖ * ‖w₀‖) < ε / 2 := by
    rw [← mul_add]
    calc ε / (2 * A) * (‖u k‖ * ‖w k‖ + ‖u₀‖ * ‖w₀‖) < ε / (2 * A) * A :=
          mul_lt_mul_of_pos_left (by simp only [A]; linarith) (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq] at h3 ⊢
  rw [Real.norm_eq_abs] at h1 h2
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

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
