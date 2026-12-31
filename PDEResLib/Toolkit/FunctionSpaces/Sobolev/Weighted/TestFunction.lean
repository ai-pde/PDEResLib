import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Density

/-!
# Test functions in weighted Sobolev spaces; extension by continuity

Let `E` be a finite-dimensional real inner-product space with an additive Haar measure `μ`,
`Ω ⊆ E` open, `w` a continuous weight on `Ω` and `F` a real Banach space. Test functions on `Ω`
are weighted Sobolev functions (`memWeightedWkp_testFunction`), which gives the map
`WeightedWkpSpace.ofTestFunction : 𝓓(Ω, F) → W^{k,p}(Ω, w; F)`, `𝕜`-linear for every normed field
`𝕜` acting on `F` (`WeightedWkpSpace.testFunctionToWeightedWkpSpace 𝕜`).

For `Ω = E`, every continuous weight `w` and `1 ≤ p < ∞` its range is dense
(`Sobolev/Weighted/Density.lean`): `W^{k,p}(E, w; F)` is the completion of the test functions
in the weighted Sobolev norm. A bounded `𝕜`-linear map on test
functions therefore extends uniquely to the whole space. For `p = 2` and `F = ℂᵐ` this is the
weighted space `Hᵏ_w(ℝⁿ; ℂᵐ)`, a complex Hilbert space (`WeightedWkpSpace.instInnerProductSpace`).

## Main definitions

* `PDEResLib.WeightedWkpSpace.ofTestFunction φ` and its `𝕜`-linear form
  `PDEResLib.WeightedWkpSpace.testFunctionToWeightedWkpSpace 𝕜 μ w p k F`.
* `PDEResLib.WeightedWkpSpace.extendOfTestFunction 𝕜 T`: the extension by continuity of a bounded
  `𝕜`-linear map `T` on test functions (`LinearMap.extendOfNorm`).

## Main results

* `WeightedWkpSpace.coeFn_ofTestFunction`, `toLp_ofTestFunction`,
  `weakIteratedFDeriv_ofTestFunction_ae_eq`, `coeFn_derivLp_ofTestFunction`: `ofTestFunction φ`
  is represented by `φ`, and its weak differentials are the classical ones;
  `inclusion_ofTestFunction`; `WeightedWkpSpace.ofTestFunction_injective`.
* `WeightedWkpSpace.tendsto_iff_eLpNorm`: convergence in `W^{k,p}(Ω, w; F)` is convergence of
  the weak differentials in `Lᵖ(w μ)`.
* `WeightedWkpSpace.denseRange_ofTestFunction`, `denseRange_testFunctionToWeightedWkpSpace` and
  the bundled form `WeightedWkpSpace.dense_setOf_testFunction`: **density of test functions**.
* `WeightedWkpSpace.ext_ofTestFunction`: continuous linear maps agreeing on test functions are
  equal; `extendOfTestFunction_ofTestFunction` (agreement), `norm_extendOfTestFunction_apply_le`
  (the bound) and `extendOfTestFunction_eq` (uniqueness).
* `WeightedWkpSpace.inner_ofTestFunction`: `⟪φ, ψ⟫ = Σ_{j ≤ k} ∫_Ω w ⟪D^j φ, D^j ψ⟫` over
  `𝕜 = ℝ` or `ℂ`; `WeightedWkpSpace.norm_sq_ofTestFunction_euclidean`: on `ℝⁿ`,
  `‖φ‖² = Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫_Ω w ‖∂_{i 0} ⋯ ∂_{i (j-1)} φ‖²`, and over `𝕜 = ℝ` or `ℂ`
  `WeightedWkpSpace.inner_ofTestFunction_euclidean`:
  `⟪φ, ψ⟫ = Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫_Ω w ⟪∂ᵢ φ, ∂ᵢ ψ⟫`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Function
open scoped ContDiff Topology ENNReal

noncomputable section

namespace PDEResLib

/-! ### Test functions are weighted Sobolev functions -/

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {w : ContinuousWeight Ω} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The derivatives of a test function on `Ω` are in `Lᵖ(w μ)` for every `p`. -/
theorem ContinuousWeight.memLp_iteratedFDeriv_testFunction (w : ContinuousWeight Ω)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (φ : 𝓓(Ω, F)) (j : ℕ) (p : ℝ≥0∞) :
    MemLp (iteratedFDeriv ℝ j φ) p (w.measure μ) :=
  w.memLp_of_hasCompactSupport μ (φ.contDiff.continuous_iteratedFDeriv
    (by exact_mod_cast le_top)) (φ.hasCompactSupport.iteratedFDeriv j)
    ((tsupport_iteratedFDeriv_subset j).trans φ.tsupport_subset) p

/-- **Test functions are weighted Sobolev functions**: `𝓓(Ω) ⊆ W^{k,p}(Ω, w)` for every `p`,
`k` and every continuous weight `w` on `Ω`. -/
theorem memWeightedWkp_testFunction (φ : 𝓓(Ω, F)) : MemWeightedWkp μ w p k φ :=
  ⟨_, hasWeakFTaylorSeriesUpTo_iteratedFDeriv
    (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn,
    fun j _ ↦ w.memLp_iteratedFDeriv_testFunction μ φ j p⟩

end Predicate

/-! ### Test functions in the bundled space -/

namespace WeightedWkpSpace

section Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {w : ContinuousWeight Ω} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A test function on `Ω` as an element of the weighted Sobolev space `W^{k,p}(Ω, w; F)`. -/
def ofTestFunction (φ : 𝓓(Ω, F)) : WeightedWkpSpace μ w p k F :=
  ofMemWeightedWkp (memWeightedWkp_testFunction φ)

/-- `ofTestFunction φ` is represented by `φ`. -/
theorem coeFn_ofTestFunction (φ : 𝓓(Ω, F)) :
    (ofTestFunction φ : WeightedWkpSpace μ w p k F) =ᵐ[w.measure μ] φ :=
  coeFn_ofMemWeightedWkp _

/-- The class in `Lᵖ(w μ)` of `ofTestFunction φ` is that of `φ`. -/
theorem toLp_ofTestFunction (φ : 𝓓(Ω, F)) :
    (ofTestFunction φ : WeightedWkpSpace μ w p k F).toLp =
      (w.memLp_of_hasCompactSupport μ φ.continuous φ.hasCompactSupport φ.tsupport_subset p).toLp
        φ :=
  rfl

/-- The weak derivatives of `ofTestFunction φ` are the classical derivatives of `φ`. -/
theorem weakIteratedFDeriv_ofTestFunction_ae_eq (φ : 𝓓(Ω, F)) (j : ℕ) :
    weakIteratedFDeriv μ Ω j (ofTestFunction φ : WeightedWkpSpace μ w p k F) =ᵐ[μ.restrict Ω]
      iteratedFDeriv ℝ j φ :=
  (weakIteratedFDeriv_congr_ae ((w.ae_measure_iff μ).1 (coeFn_ofTestFunction φ))).trans
    (weakIteratedFDeriv_testFunction_ae_eq φ j)

/-- `ofTestFunction` is additive. -/
theorem ofTestFunction_add (φ ψ : 𝓓(Ω, F)) :
    (ofTestFunction (φ + ψ) : WeightedWkpSpace μ w p k F) =
      ofTestFunction φ + ofTestFunction ψ := by
  refine ext (Lp.ext ?_)
  filter_upwards [coeFn_ofTestFunction (μ := μ) (w := w) (p := p) (k := k) (φ + ψ),
    coeFn_ofTestFunction (μ := μ) (w := w) (p := p) (k := k) φ,
    coeFn_ofTestFunction (μ := μ) (w := w) (p := p) (k := k) ψ,
    Lp.coeFn_add (ofTestFunction φ : WeightedWkpSpace μ w p k F).toLp
      (ofTestFunction ψ : WeightedWkpSpace μ w p k F).toLp] with x h1 h2 h3 h4
  rw [toLp_add, h4, Pi.add_apply]
  rw [coeFn_def] at h1 h2 h3
  rw [h1, h2, h3, FunLike.coe_add, Pi.add_apply]

/-- `ofTestFunction` commutes with scalars of any normed field `𝕜` acting on `F`. -/
theorem ofTestFunction_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (φ : 𝓓(Ω, F)) :
    (ofTestFunction (c • φ) : WeightedWkpSpace μ w p k F) = c • ofTestFunction φ := by
  refine ext (Lp.ext ?_)
  filter_upwards [coeFn_ofTestFunction (μ := μ) (w := w) (p := p) (k := k) (c • φ),
    coeFn_ofTestFunction (μ := μ) (w := w) (p := p) (k := k) φ,
    Lp.coeFn_smul c (ofTestFunction φ : WeightedWkpSpace μ w p k F).toLp] with x h1 h2 h3
  rw [toLp_smul, h3, Pi.smul_apply]
  rw [coeFn_def] at h1 h2
  rw [h1, h2, FunLike.coe_smul, Pi.smul_apply]

/-- `ofTestFunction` is injective: a test function is determined by its class in
`W^{k,p}(Ω, w; F)`. -/
theorem ofTestFunction_injective :
    Function.Injective (ofTestFunction : 𝓓(Ω, F) → WeightedWkpSpace μ w p k F) := by
  intro φ ψ h
  have h1 : (φ : E → F) =ᵐ[μ.restrict Ω] ψ := (w.ae_measure_iff μ).1 <|
    (coeFn_ofTestFunction (μ := μ) (w := w) (p := p) (k := k) φ).symm.trans
      (h ▸ coeFn_ofTestFunction ψ)
  have h2 := Measure.eqOn_open_of_ae_eq h1 Ω.isOpen φ.continuous.continuousOn
    ψ.continuous.continuousOn
  refine TestFunction.ext fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set E)
  · exact h2 hx
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)]

end Algebraic

section Linear

variable (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω : Opens E} {w : ContinuousWeight Ω} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

variable (μ w p k F) in
/-- Test functions as elements of `W^{k,p}(Ω, w; F)`, as a `𝕜`-linear map, for any normed field
`𝕜` acting on `F` (e.g. `ℂ`-linear for complex-valued functions). -/
def testFunctionToWeightedWkpSpace : 𝓓(Ω, F) →ₗ[𝕜] WeightedWkpSpace μ w p k F where
  toFun := ofTestFunction
  map_add' := ofTestFunction_add
  map_smul' := ofTestFunction_smul

/-- `testFunctionToWeightedWkpSpace 𝕜 μ w p k F φ` equals `ofTestFunction φ`. -/
@[simp]
theorem testFunctionToWeightedWkpSpace_apply (φ : 𝓓(Ω, F)) :
    testFunctionToWeightedWkpSpace 𝕜 μ w p k F φ = ofTestFunction φ :=
  rfl

end Linear

/-! ### Convergence, density and extension by continuity -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Convergence in `W^{k,p}(Ω, w; F)`**: `uᵢ → u` iff `D^j uᵢ → D^j u` in `Lᵖ(w μ)` for every
`j ≤ k` (measured pointwise in the operator norm). -/
theorem tendsto_iff_eLpNorm {w : ContinuousWeight Ω} {ι : Type*} {l : Filter ι}
    {u : ι → WeightedWkpSpace μ w p k F} {u₀ : WeightedWkpSpace μ w p k F} :
    Tendsto u l (𝓝 u₀) ↔ ∀ j ≤ k, Tendsto (fun i ↦ eLpNorm (fun x ↦
      weakIteratedFDeriv μ Ω j (u i) x - weakIteratedFDeriv μ Ω j u₀ x) p (w.measure μ))
      l (𝓝 0) := by
  rw [(toPiLpₗᵢ μ w p k F).isometry.isUniformInducing.isInducing.tendsto_nhds_iff,
    (PiLp.homeomorph p _).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  have key : ∀ (j : ℕ) (hj : j ≤ k), Tendsto (fun i ↦ derivLp j hj (u i)) l
      (𝓝 (derivLp j hj u₀)) ↔ Tendsto (fun i ↦ eLpNorm (fun x ↦
        weakIteratedFDeriv μ Ω j (u i) x - weakIteratedFDeriv μ Ω j u₀ x) p (w.measure μ))
        l (𝓝 0) := by
    intro j hj
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine Iff.trans ?_ (tendsto_eLpNorm_toFrobenius_iff
      (fun i ↦ ((u i).memWeightedWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable.sub
        (u₀.memWeightedWkp.memLp_weakIteratedFDeriv hj).aestronglyMeasurable))
    refine tendsto_congr fun i ↦ eLpNorm_congr_ae ?_
    filter_upwards [coeFn_derivLp j hj (u i), coeFn_derivLp j hj u₀] with x h1 h2
    rw [Pi.sub_apply, h1, h2, FrobeniusMultilinear.toFrobenius_sub]
  exact ⟨fun h j hj ↦ (key j hj).1 (h ⟨j, Nat.lt_succ_of_le hj⟩),
    fun h j ↦ (key j (Nat.lt_succ_iff.1 j.isLt)).2 (h j (Nat.lt_succ_iff.1 j.isLt))⟩

variable [μ.IsAddHaarMeasure]

omit [Fact (1 ≤ p)] in
/-- The weak differentials of `ofTestFunction φ`, as elements of `Lᵖ(w μ)`, are the classical
differentials of `φ`. -/
theorem coeFn_derivLp_ofTestFunction {w : ContinuousWeight Ω} (φ : 𝓓(Ω, F)) {j : ℕ}
    (hj : j ≤ k) :
    (derivLp j hj (ofTestFunction φ : WeightedWkpSpace μ w p k F) :
      E → FrobeniusMultilinear E F j) =ᵐ[w.measure μ]
        fun x ↦ FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ j φ x) := by
  filter_upwards [coeFn_derivLp j hj (ofTestFunction φ : WeightedWkpSpace μ w p k F),
    (w.ae_measure_iff μ).2 (weakIteratedFDeriv_ofTestFunction_ae_eq (μ := μ) (w := w) (p := p)
      (k := k) φ j)] with x h1 h2
  rw [h1, h2]

/-- The inclusion `W^{k',p}_w → W^{k,p}_w` (`𝕜`-linear) maps test functions to themselves. -/
@[simp]
theorem inclusion_ofTestFunction {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] {w : ContinuousWeight Ω} {k' : ℕ} (h : k ≤ k') (φ : 𝓓(Ω, F)) :
    inclusion 𝕜 μ w p F h (ofTestFunction φ : WeightedWkpSpace μ w p k' F) =
      ofTestFunction φ :=
  rfl

variable {w : ContinuousWeight (⊤ : Opens E)}

/-- **Test functions are dense in `W^{k,p}(E, w; F)`** for every continuous weight `w` and
`1 ≤ p < ∞`: the weighted Sobolev space is the completion of the test functions in the weighted
Sobolev norm. -/
theorem denseRange_ofTestFunction (hp : p ≠ ⊤) :
    DenseRange (ofTestFunction : 𝓓((⊤ : Opens E), F) → WeightedWkpSpace μ w p k F) := by
  intro u
  obtain ⟨φ, hlim⟩ := u.memWeightedWkp.exists_testFunction_tendsto Fact.out hp
  refine mem_closure_of_tendsto (f := fun n ↦ ofTestFunction (φ n)) (b := atTop) ?_
    (Eventually.of_forall fun n ↦ ⟨φ n, rfl⟩)
  rw [tendsto_iff_eLpNorm]
  intro j hj
  refine (hlim j hj).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [(w.ae_measure_iff μ).2 (weakIteratedFDeriv_ofTestFunction_ae_eq (μ := μ)
    (w := w) (p := p) (k := k) (φ n) j)] with x hx
  rw [hx]

/-- **Test functions are dense in `W^{k,p}(E, w; F)`**, bundled form: for every continuous weight
and `1 ≤ p < ∞`, the elements represented by test functions are dense. -/
theorem dense_setOf_testFunction (hp : p ≠ ⊤) :
    Dense {u : WeightedWkpSpace μ w p k F | ∃ φ : 𝓓((⊤ : Opens E), F),
      (u : E → F) =ᵐ[w.measure μ] φ} :=
  (denseRange_ofTestFunction hp).mono <| by
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ, coeFn_ofTestFunction φ⟩

section Extension

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- `testFunctionToWeightedWkpSpace` has dense range (`denseRange_ofTestFunction`). -/
theorem denseRange_testFunctionToWeightedWkpSpace (hp : p ≠ ⊤) :
    DenseRange (testFunctionToWeightedWkpSpace 𝕜 μ w p k F) :=
  denseRange_ofTestFunction hp

/-- Two continuous linear maps on `W^{k,p}(E, w; F)` that agree on test functions are equal. -/
theorem ext_ofTestFunction (hp : p ≠ ⊤) {A B : WeightedWkpSpace μ w p k F →L[𝕜] G}
    (h : ∀ φ : 𝓓((⊤ : Opens E), F), A (ofTestFunction φ) = B (ofTestFunction φ)) : A = B :=
  ContinuousLinearMap.coeFn_injective <|
    (denseRange_ofTestFunction hp).equalizer A.continuous B.continuous (funext h)

variable [CompleteSpace G]

variable (𝕜) in
/-- **Extension by continuity from test functions**: a `𝕜`-linear map `T` on test functions with
values in a Banach space, bounded in the weighted Sobolev norm (`‖T φ‖ ≤ M ‖φ‖_{W^{k,p}_w}`), as a
continuous linear map on `W^{k,p}(Ω, w; F)` (`LinearMap.extendOfNorm`). For `Ω = E` and
`p < ∞` it extends `T` (`WeightedWkpSpace.extendOfTestFunction_ofTestFunction`), with the same
bound, and is the unique such extension. -/
def extendOfTestFunction {Ω : Opens E} {w : ContinuousWeight Ω} (T : 𝓓(Ω, F) →ₗ[𝕜] G) :
    WeightedWkpSpace μ w p k F →L[𝕜] G :=
  T.extendOfNorm (testFunctionToWeightedWkpSpace 𝕜 μ w p k F)

/-- The extension of `T` agrees with `T` on test functions. -/
theorem extendOfTestFunction_ofTestFunction (hp : p ≠ ⊤) {T : 𝓓((⊤ : Opens E), F) →ₗ[𝕜] G}
    (hT : ∃ M, ∀ φ, ‖T φ‖ ≤ M * ‖(ofTestFunction φ : WeightedWkpSpace μ w p k F)‖)
    (φ : 𝓓((⊤ : Opens E), F)) :
    extendOfTestFunction 𝕜 T (ofTestFunction φ : WeightedWkpSpace μ w p k F) = T φ := by
  have hd := denseRange_testFunctionToWeightedWkpSpace (𝕜 := 𝕜) (μ := μ) (w := w) (k := k) (F := F)
    hp
  exact LinearMap.extendOfNorm_eq (f := T) hd hT φ

/-- The extension of `T` satisfies the bound of `T`. -/
theorem norm_extendOfTestFunction_apply_le (hp : p ≠ ⊤) {T : 𝓓((⊤ : Opens E), F) →ₗ[𝕜] G} {M : ℝ}
    (hT : ∀ φ, ‖T φ‖ ≤ M * ‖(ofTestFunction φ : WeightedWkpSpace μ w p k F)‖)
    (u : WeightedWkpSpace μ w p k F) : ‖extendOfTestFunction 𝕜 T u‖ ≤ M * ‖u‖ := by
  have hd := denseRange_testFunctionToWeightedWkpSpace (𝕜 := 𝕜) (μ := μ) (w := w) (k := k) (F := F)
    hp
  exact LinearMap.norm_extendOfNorm_apply_le (f := T) hd M hT u

/-- **Uniqueness of the extension**: a continuous linear map agreeing with `T` on test functions
is the extension of `T`. -/
theorem extendOfTestFunction_eq (hp : p ≠ ⊤) {T : 𝓓((⊤ : Opens E), F) →ₗ[𝕜] G} {M : ℝ}
    (hT : ∀ φ, ‖T φ‖ ≤ M * ‖(ofTestFunction φ : WeightedWkpSpace μ w p k F)‖)
    (g : WeightedWkpSpace μ w p k F →L[𝕜] G) (hg : ∀ φ, g (ofTestFunction φ) = T φ) :
    extendOfTestFunction 𝕜 T = g := by
  have hd := denseRange_testFunctionToWeightedWkpSpace (𝕜 := 𝕜) (μ := μ) (w := w) (k := k) (F := F)
    hp
  exact LinearMap.extendOfNorm_unique (f := T) hd M hT g (LinearMap.ext hg)

end Extension

end Normed

/-! ### Norms and inner products of test functions in `H^k_w` -/

section InnerProductScalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {w : ContinuousWeight Ω} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- The inner product of `H^k_w` on test functions, over `𝕜 = ℝ` or `ℂ`:
`⟪φ, ψ⟫ = Σ_{j ≤ k} ∫_Ω w ⟪D^j φ, D^j ψ⟫` with the Frobenius inner product of the classical
differentials. -/
theorem inner_ofTestFunction (φ ψ : 𝓓(Ω, F)) :
    inner 𝕜 (ofTestFunction φ : WeightedWkpSpace μ w 2 k F) (ofTestFunction ψ) =
      ∑ j : Fin (k + 1), ∫ x in Ω, (w x : 𝕜) *
        inner 𝕜 (FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ j φ x))
          (FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ j ψ x)) ∂μ := by
  rw [inner_eq_sum_integral_mul_inner]
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_ofTestFunction_ae_eq (μ := μ) (w := w) (p := 2) (k := k) φ j,
    weakIteratedFDeriv_ofTestFunction_ae_eq (μ := μ) (w := w) (p := 2) (k := k) ψ j]
    with x h1 h2
  rw [h1, h2]

end InnerProductScalar

end WeightedWkpSpace

namespace WeightedWkpSpace

section Euclidean

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : ContinuousWeight Ω} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The norm of a test function in coordinates on `ℝⁿ`**:
`‖φ‖²_{H^k_w} = Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫_Ω w ‖∂_{i 0} ⋯ ∂_{i (j-1)} φ‖²`, the classical
partial derivatives being taken along ordered tuples `i` of coordinate directions. -/
theorem norm_sq_ofTestFunction_euclidean (φ : 𝓓(Ω, F)) :
    ‖(ofTestFunction φ : WeightedWkpSpace μ w 2 k F)‖ ^ 2 =
      ∑ j : Fin (k + 1), ∑ i : Fin j → Fin n, ∫ x in Ω, w x *
        ‖iteratedFDeriv ℝ j φ x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_sum_euclidean]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_ofTestFunction_ae_eq (μ := μ) (w := w) (p := 2) (k := k) φ j]
    with x hx
  rw [hx]

end Euclidean

section EuclideanScalar

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : ContinuousWeight Ω} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **The inner product of test functions in coordinates on `ℝⁿ`**, over `𝕜 = ℝ` or `ℂ`:
`⟪φ, ψ⟫ = Σ_{j ≤ k} Σ_{i : Fin j → Fin n} ∫_Ω w ⟪∂_{i 0} ⋯ ∂_{i (j-1)} φ, ∂_{i 0} ⋯ ∂_{i (j-1)} ψ⟫`,
the classical partial derivatives being taken along ordered tuples `i` of coordinate directions. -/
theorem inner_ofTestFunction_euclidean (φ ψ : 𝓓(Ω, F)) :
    inner 𝕜 (ofTestFunction φ : WeightedWkpSpace μ w 2 k F) (ofTestFunction ψ) =
      ∑ j : Fin (k + 1), ∑ i : Fin j → Fin n, ∫ x in Ω, (w x : 𝕜) *
        inner 𝕜 (iteratedFDeriv ℝ j φ x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ)))
          (iteratedFDeriv ℝ j ψ x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))) ∂μ := by
  rw [inner_ofTestFunction]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hint : ∀ i : Fin j → Fin n, Integrable (fun x ↦ (w x : 𝕜) *
      inner 𝕜 (iteratedFDeriv ℝ j φ x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ)))
        (iteratedFDeriv ℝ j ψ x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))))
      (μ.restrict Ω) := by
    intro i
    set e : Fin j → EuclideanSpace ℝ (Fin n) := fun l ↦ EuclideanSpace.single (i l) (1 : ℝ)
    have hφ := memLp_apply_const (w.memLp_iteratedFDeriv_testFunction μ φ j 2) e
    have hψ := memLp_apply_const (w.memLp_iteratedFDeriv_testFunction μ ψ j 2) e
    have h1 : Integrable (fun x ↦ inner 𝕜 (iteratedFDeriv ℝ j φ x e)
        (iteratedFDeriv ℝ j ψ x e)) (w.measure μ) := by
      refine (L2.integrable_inner (𝕜 := 𝕜) (hφ.toLp _) (hψ.toLp _)).congr ?_
      filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    refine ((w.integrable_measure_iff μ).1 h1).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.real_smul_eq_coe_mul]
  have hpt : ∀ x, (w x : 𝕜) *
      inner 𝕜 (FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ j φ x))
        (FrobeniusMultilinear.toFrobenius (iteratedFDeriv ℝ j ψ x)) = ∑ i : Fin j → Fin n,
        (w x : 𝕜) * inner 𝕜 (iteratedFDeriv ℝ j φ x (fun l ↦ EuclideanSpace.single (i l) 1))
          (iteratedFDeriv ℝ j ψ x (fun l ↦ EuclideanSpace.single (i l) (1 : ℝ))) := by
    intro x
    rw [FrobeniusMultilinear.inner_eq_sum_inner_orthonormalBasis b, Finset.mul_sum]
    simp only [b, EuclideanSpace.basisFun_apply]
  simp only [hpt]
  exact integral_finsetSum _ fun i _ ↦ hint i

end EuclideanScalar

end WeightedWkpSpace

end PDEResLib
