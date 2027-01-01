import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Rellich
import Mathlib.Topology.NatEmbedding

/-!
# The solution operator of the resolvent problem on `H^k₀(Ω; F)`

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` open and `F` a real Hilbert space. The **solution operator**
`R : L²(Ω; F) → H^k₀(Ω; F)` sends `f` to the Riesz representer of `v ↦ ⟪f, v⟫_{L²}`, i.e. the
weak solution `u ∈ H^k₀` of `⟪u, v⟫_{H^k} = ⟪f, v⟫_{L²}` for all `v ∈ H^k₀` (for `k = 1`: the
resolvent problem `(1 - Δ) u = f` with Dirichlet conditions). The composite
`S = ι ∘ R : L² → L²` with the inclusion `ι : H^k₀ → L²` is **symmetric**, **positive** and
**injective**, and **compact** for bounded `Ω`, `k ≥ 1` and finite-dimensional `F`
(Rellich–Kondrachov). These are the hypotheses of the spectral theorem for compact self-adjoint
operators used in `Sobolev/Compactness/SpectralBasis/Eigenbasis.lean`.

## Main definitions

* `PDEResLib.HkZero.solutionOperator μ Ω k F : L²(Ω; F) →L[ℝ] H^k₀(Ω; F)` (`R`).
* `PDEResLib.HkZero.solutionOperatorL2 μ Ω k F : L²(Ω; F) →L[ℝ] L²(Ω; F)` (`S = ι ∘ R`).
* `PDEResLib.HkZero.inclusion μ Ω F h : H^{k'}₀ →L[ℝ] H^k₀` for `k ≤ k'`.

## Main results

* `HkZero.inner_solutionOperator`: `⟪R f, v⟫_{H^k} = ⟪f, ι v⟫_{L²}`;
  `HkZero.inner_solutionOperatorL2`: `⟪S f, g⟫_{L²} = ⟪R f, R g⟫_{H^k}`.
* `HkZero.isSymmetric_solutionOperatorL2`, `HkZero.inner_solutionOperatorL2_self_nonneg`.
* `HkZero.isCompactOperator_toLpCLM_of_one_le` (`ι : H^k₀ → L²` is compact for `k ≥ 1`) and
  `HkZero.isCompactOperator_solutionOperatorL2`.
* `HkZero.eq_zero_of_forall_inner_toLpCLM_eq_zero`: `ι(H^k₀)` is dense in `L²(Ω; F)` (an element
  orthogonal to it vanishes, by the fundamental lemma); `HkZero.solutionOperatorL2_injective`.
* `PDEResLib.not_finiteDimensional_Lp_restrict`: `L²(Ω; F)` is infinite-dimensional for `Ω`
  nonempty, `E` and `F` nontrivial.
-/

open MeasureTheory TopologicalSpace Filter Metric Distributions
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Infinite dimensionality of `L²(Ω; F)` -/

section InfiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F]

omit [μ.IsAddHaarMeasure] in
/-- **`L²(Ω; F)` is infinite-dimensional** for a nonempty open set `Ω` of a nontrivial space `E`
and a nontrivial `F`: the indicators of a sequence of pairwise disjoint nonempty open subsets of a
ball in `Ω` form an orthogonal family of nonzero vectors. -/
theorem not_finiteDimensional_Lp_restrict [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ FiniteDimensional ℝ (Lp F 2 (μ.restrict Ω)) := by
  obtain ⟨e, he⟩ := exists_ne (0 : F)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  have : Infinite (ball x r) := (infinite_of_mem_nhds x (ball_mem_nhds x hr)).to_subtype
  obtain ⟨U, hUi, hUo, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (ball x r)
  let A (n : ℕ) : Set E := (↑) '' U n
  have hAo (n : ℕ) : IsOpen (A n) := isOpen_ball.isOpenMap_subtypeVal _ (hUo n)
  have hAb (n : ℕ) : A n ⊆ ball x r := Subtype.coe_image_subset _ _
  have hfin (n : ℕ) : μ.restrict Ω (A n) ≠ ∞ :=
    ((measure_mono ((hAb n).trans ball_subset_closedBall)).trans_lt
      (isCompact_closedBall x r).measure_lt_top).ne
  have hpos (n : ℕ) : μ.restrict Ω (A n) ≠ 0 := by
    rw [Measure.restrict_apply (hAo n).measurableSet, Set.inter_eq_left.2 ((hAb n).trans hball)]
    exact (hAo n).measure_ne_zero μ ((hUi n).nonempty.image _)
  intro _
  have hli : LinearIndependent ℝ fun n : ℕ ↦
      indicatorConstLp 2 (hAo n).measurableSet (hfin n) e := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n h ↦ ?_) fun m n hmn ↦ ?_
    · have := congrArg norm h
      simp [norm_indicatorConstLp, he, measureReal_def, ENNReal.toReal_eq_zero_iff, hpos n,
        hfin n] at this
    · beta_reduce
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := (hAo n).measurableSet)
        (hμs := hfin n) (c := e)] with y h hy
      rw [h, Set.indicator_of_notMem (Set.disjoint_left.1
        ((Set.disjoint_image_iff Subtype.val_injective).2 (hd hmn)) hy), inner_zero_right]
  exact not_finite_iff_infinite.2 inferInstance hli.finite

end InfiniteDimensional

/-! ### The solution operator -/

section Solution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

namespace HkZero

variable (μ Ω k F) in
/-- The **solution operator** `R : L²(Ω; F) → H^k₀(Ω; F)`: `R f` is the Riesz representer of
`v ↦ ⟪f, v⟫_{L²}`, i.e. the weak solution of `⟪R f, v⟫_{H^k} = ⟪f, v⟫_{L²}` for all
`v ∈ H^k₀(Ω; F)`. It has norm at most `1`. -/
def solutionOperator : Lp F 2 (μ.restrict Ω) →L[ℝ] HkZero μ Ω k F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (HkZero.riesz μ Ω k F).symm (HkNeg.ofLp μ Ω k F f)
      map_add' := fun f g ↦ by simp only [map_add]
      map_smul' := fun c f ↦ by
        simp only [map_smul, RingHom.id_apply] }
    1 fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map, one_mul]
      exact (HkNeg.ofLp μ Ω k F).le_of_opNorm_le HkNeg.norm_ofLp_le_one f |>.trans
        (by rw [one_mul])

/-- **The defining identity of the solution operator**: `⟪R f, v⟫_{H^k} = ⟪f, ι v⟫_{L²}`. -/
theorem inner_solutionOperator (f : Lp F 2 (μ.restrict Ω)) (v : HkZero μ Ω k F) :
    ⟪solutionOperator μ Ω k F f, v⟫ = ⟪f, HkZero.toLpCLM ℝ μ Ω k F v⟫ := by
  change ⟪(HkZero.riesz μ Ω k F).symm (HkNeg.ofLp μ Ω k F f), v⟫ = _
  rw [HkZero.inner_riesz_symm_apply, HkNeg.ofLp_apply, HkZero.toLpCLM_apply]

variable (μ Ω k F) in
/-- The operator `S = ι ∘ R : L²(Ω; F) → L²(Ω; F)`, with `ι : H^k₀ → L²` the inclusion. -/
def solutionOperatorL2 : Lp F 2 (μ.restrict Ω) →L[ℝ] Lp F 2 (μ.restrict Ω) :=
  (HkZero.toLpCLM ℝ μ Ω k F).comp (solutionOperator μ Ω k F)

/-- `S f = ι (R f)`. -/
theorem solutionOperatorL2_apply (f : Lp F 2 (μ.restrict Ω)) :
    solutionOperatorL2 μ Ω k F f = HkZero.toLpCLM ℝ μ Ω k F (solutionOperator μ Ω k F f) :=
  rfl

/-- The quadratic form of `S`: `⟪S f, g⟫_{L²} = ⟪R f, R g⟫_{H^k}`. -/
theorem inner_solutionOperatorL2 (f g : Lp F 2 (μ.restrict Ω)) :
    ⟪solutionOperatorL2 μ Ω k F f, g⟫ =
      ⟪solutionOperator μ Ω k F f, solutionOperator μ Ω k F g⟫ := by
  rw [solutionOperatorL2_apply, real_inner_comm, ← inner_solutionOperator, real_inner_comm]

/-- **`S` is symmetric.** -/
theorem isSymmetric_solutionOperatorL2 :
    (solutionOperatorL2 μ Ω k F : Lp F 2 (μ.restrict Ω) →ₗ[ℝ] Lp F 2 (μ.restrict Ω)).IsSymmetric :=
  fun f g ↦ by
    change ⟪solutionOperatorL2 μ Ω k F f, g⟫ = ⟪f, solutionOperatorL2 μ Ω k F g⟫
    rw [inner_solutionOperatorL2, real_inner_comm, ← inner_solutionOperatorL2, real_inner_comm]

/-- **`S` is positive**: `⟪S f, f⟫ = ‖R f‖² ≥ 0`. -/
theorem inner_solutionOperatorL2_self_nonneg (f : Lp F 2 (μ.restrict Ω)) :
    0 ≤ ⟪solutionOperatorL2 μ Ω k F f, f⟫ := by
  rw [inner_solutionOperatorL2]
  exact real_inner_self_nonneg

/-! #### Density of `ι(H^k₀)` in `L²` and injectivity -/

/-- **`ι(H^k₀)` is dense in `L²(Ω; F)`**: an element of `L²(Ω; F)` orthogonal to the classes of
all `v ∈ H^k₀(Ω; F)` vanishes (test with `ψ • e`, `ψ` a scalar test function and `e ∈ F`, and use
the fundamental lemma of the calculus of variations). -/
theorem eq_zero_of_forall_inner_toLpCLM_eq_zero (f : Lp F 2 (μ.restrict Ω))
    (h : ∀ v : HkZero μ Ω k F, ⟪f, HkZero.toLpCLM ℝ μ Ω k F v⟫ = 0) : f = 0 := by
  have hf : LocallyIntegrableOn f Ω μ :=
    locallyIntegrableOn_of_memLp_restrict (Lp.memLp f) (by norm_num)
  have h0 : LocallyIntegrableOn (0 : E → F) Ω μ :=
    locallyIntegrableOn_const (0 : F) (μ := μ) (s := (Ω : Set E))
  -- pairing with `ψ • e`
  have key : ∀ (ψ : 𝓓(Ω, ℝ)) (e : F), ⟪∫ x in Ω, ψ x • f x ∂μ, e⟫ = 0 := by
    intro ψ e
    let φ : 𝓓(Ω, F) := ⟨fun x ↦ ψ x • e, ψ.contDiff.smul contDiff_const,
      ψ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans ψ.tsupport_subset⟩
    let v : HkZero μ Ω k F :=
      ⟨testFunctionToWkpSpace μ Ω 2 k F φ, testFunctionToWkpSpace_mem_WkpZero φ⟩
    have hv := h v
    rw [HkZero.toLpCLM_apply, L2.inner_def] at hv
    rw [real_inner_comm, ← integral_inner (TestFunction.integrable_smul ψ hf).restrict e, ← hv]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testFunctionToWkpSpace (μ := μ) (p := 2) (k := k) φ] with x hx
    change ⟪e, ψ x • f x⟫ = ⟪f x, (testFunctionToWkpSpace μ Ω 2 k F φ : E → F) x⟫
    rw [hx]
    change ⟪e, ψ x • f x⟫ = ⟪f x, ψ x • e⟫
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  have hae : (f : E → F) =ᵐ[μ.restrict Ω] (0 : E → F) := by
    refine ae_eq_of_integral_testFunction_smul_eq hf h0 fun ψ ↦ ?_
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    exact inner_self_eq_zero.1 (key ψ _)
  exact Lp.ext (hae.trans (Lp.coeFn_zero F 2 _).symm)

/-- **`S` is injective**: `S f = 0` forces `‖R f‖² = ⟪S f, f⟫ = 0`, so `f` is orthogonal to
`ι(H^k₀)`, which is dense. -/
theorem solutionOperatorL2_injective :
    Function.Injective (solutionOperatorL2 μ Ω k F) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  have h1 : solutionOperator μ Ω k F f = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← inner_solutionOperatorL2, hf, inner_zero_left]
  refine eq_zero_of_forall_inner_toLpCLM_eq_zero (k := k) f fun v ↦ ?_
  rw [← inner_solutionOperator, h1, inner_zero_left]

/-! #### Compactness -/

variable (μ Ω F) in
/-- The inclusion `H^{k'}₀(Ω; F) → H^k₀(Ω; F)` for `k ≤ k'`, of norm at most `1`. -/
def inclusion {k' : ℕ} (h : k ≤ k') : HkZero μ Ω k' F →L[ℝ] HkZero μ Ω k F :=
  ((WkpSpace.inclusion ℝ μ Ω 2 F h).comp (WkpZero μ Ω 2 k' F).subtypeL).codRestrict _
    fun v ↦ (mem_WkpZero_iff.1 v.property).of_le h

omit [μ.IsAddHaarMeasure] in
/-- The inclusion `H^{k'}₀ → H^k₀` does not change the `L²` class. -/
theorem toLpCLM_inclusion {k' : ℕ} (h : k ≤ k') (v : HkZero μ Ω k' F) :
    HkZero.toLpCLM ℝ μ Ω k F (inclusion μ Ω F h v) = HkZero.toLpCLM ℝ μ Ω k' F v :=
  rfl

omit [μ.IsAddHaarMeasure] in
/-- The inclusion `H^{k'}₀ → H^k₀` does not increase the norm. -/
theorem norm_inclusion_apply_le {k' : ℕ} (h : k ≤ k') (v : HkZero μ Ω k' F) :
    ‖inclusion μ Ω F h v‖ ≤ ‖v‖ :=
  WkpSpace.norm_inclusion_apply_le (𝕜 := ℝ) h (v : WkpSpace μ Ω 2 k' F)

/-- **Rellich–Kondrachov on `H^k₀`, `k ≥ 1`**: for `Ω` bounded and `F` finite-dimensional, the
inclusion `H^k₀(Ω; F) → L²(Ω; F)` is compact. -/
private theorem isCompactOperator_toLpCLM_of_one_le [FiniteDimensional ℝ F]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hk : 1 ≤ k) :
    IsCompactOperator (HkZero.toLpCLM ℝ μ Ω k F) := by
  have : HkZero.toLpCLM ℝ μ Ω k F = (HkZero.toLpCLM ℝ μ Ω 1 F).comp (inclusion μ Ω F hk) := rfl
  rw [this]
  exact (HkZero.isCompactOperator_toLpCLM hΩ).comp_clm _

/-- **`S` is compact** for bounded `Ω`, `k ≥ 1` and finite-dimensional `F`. -/
theorem isCompactOperator_solutionOperatorL2 [FiniteDimensional ℝ F]
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hk : 1 ≤ k) :
    IsCompactOperator (solutionOperatorL2 μ Ω k F) :=
  (isCompactOperator_toLpCLM_of_one_le hΩ hk).comp_clm _

end HkZero

end Solution

end PDEResLib
