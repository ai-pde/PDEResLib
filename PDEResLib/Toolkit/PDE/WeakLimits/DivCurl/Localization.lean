import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Zero.Dual
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert

/-!
# Localisation of divergence and curl by cutoff functions

Let `Ω ⊆ E` be open and `φ ∈ 𝓓(Ω)`. For `w ∈ L²(Ω; E)` the field `φ w`, extended by zero, is in
`L²(E; E)`, and `div (φ w) = φ div w + ∇φ · w`. The first term is controlled by `div w ∈ H⁻¹(Ω)`,
the second is compact in `H⁻¹(E)` by the Rellich–Kondrachov theorem.

## Main definitions

* `PDEResLib.lpExtMul Ω Ω' ψ`: `f ↦ ψ f`, extended by zero, from `L²(Ω)` to `L²(Ω')`, for a bounded
  continuous `ψ`.
* `PDEResLib.H1Zero.testMul φ`: `v ↦ φ v` from `H¹(E)` to `H¹₀(Ω)`, for `φ ∈ 𝓓(Ω)`.

## Main results

* `PDEResLib.H1Neg.lineDeriv_lpExtMul`: `∂_a (φ h) = φ ∂_a h + (∂_a φ) h` in `H⁻¹(E)`.
* `PDEResLib.H1Neg.tendsto_ofLp_lpExtMul`: if `hₖ ⇀ h` in `L²(Ω)`, then `φ hₖ → φ h` in `H⁻¹(E)`.
* `PDEResLib.H1Neg.tendsto_divergence_lpExtMul`, `PDEResLib.H1Neg.tendsto_curl_lpExtMul`: if
  `wₖ ⇀ w` in `L²(Ω; E)` and `div wₖ → div w` in `H⁻¹(Ω)`, then `div (φ wₖ) → div (φ w)` in
  `H⁻¹(E)`; the same for the curl.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal RealInnerProductSpace Distributions BoundedContinuousFunction Topology

noncomputable section

open WeakConv

namespace PDEResLib

/-! ### Multiplication and extension by zero in `L²` -/

section ExtMul

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `f ∈ L²(Ω)` and `ψ` bounded and continuous, `ψ f`, extended by zero, is in `L²(E)`. -/
theorem memLp_indicator_boundedContinuous_smul (Ω Ω' : Opens E) (ψ : E →ᵇ ℝ)
    (f : Lp F 2 (μ.restrict Ω)) :
    MemLp ((Ω : Set E).indicator fun x ↦ ψ x • f x) 2 (μ.restrict Ω') := by
  have h : MemLp (fun x ↦ ψ x • f x) 2 (μ.restrict Ω) :=
    (Lp.memLp f).of_le_mul (c := ‖ψ‖)
      (ψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg _))
  exact ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 h).restrict _

variable (μ F) in
/-- `lpExtMul` as a linear map. -/
private def lpExtMulₗ (Ω Ω' : Opens E) (ψ : E →ᵇ ℝ) :
    Lp F 2 (μ.restrict Ω) →ₗ[ℝ] Lp F 2 (μ.restrict Ω') where
  toFun f := (memLp_indicator_boundedContinuous_smul Ω Ω' ψ f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_restrict_of_ae ?_)
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_add f g)] with x hx
    by_cases h : x ∈ (Ω : Set E)
    · simp only [Set.indicator_of_mem h, hx h, Pi.add_apply, smul_add]
    · simp [Set.indicator_of_notMem h]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_restrict_of_ae ?_)
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_smul c f)] with x hx
    by_cases h : x ∈ (Ω : Set E)
    · simp [Set.indicator_of_mem h, hx h, smul_comm c]
    · simp [Set.indicator_of_notMem h]

/-- `‖ψ f‖_{L²(Ω')} ≤ ‖ψ‖_∞ ‖f‖_{L²(Ω)}`. -/
private theorem norm_lpExtMulₗ_le (Ω Ω' : Opens E) (ψ : E →ᵇ ℝ) (f : Lp F 2 (μ.restrict Ω)) :
    ‖lpExtMulₗ μ F Ω Ω' ψ f‖ ≤ ‖ψ‖ * ‖f‖ := by
  have h : eLpNorm ((Ω : Set E).indicator fun x ↦ ψ x • f x) 2 (μ.restrict Ω') ≤
      ENNReal.ofReal ‖ψ‖ * eLpNorm f 2 (μ.restrict Ω) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (ψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun x ↦ ?_) 2
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg _)
  refine (Lp.norm_toLp _ (memLp_indicator_boundedContinuous_smul Ω Ω' ψ f)).trans_le ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top f)) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), Lp.norm_def]

variable (μ F) in
/-- The continuous linear map `L²(Ω; F) → L²(Ω'; F)`, `f ↦ ψ f` extended by zero outside `Ω`, for a
bounded continuous function `ψ`. -/
def lpExtMul (Ω Ω' : Opens E) (ψ : E →ᵇ ℝ) :
    Lp F 2 (μ.restrict Ω) →L[ℝ] Lp F 2 (μ.restrict Ω') :=
  (lpExtMulₗ μ F Ω Ω' ψ).mkContinuous ‖ψ‖ (norm_lpExtMulₗ_le Ω Ω' ψ)

/-- `lpExtMul Ω Ω' ψ f` is a.e. `ψ f`, extended by zero. -/
theorem coeFn_lpExtMul (Ω Ω' : Opens E) (ψ : E →ᵇ ℝ) (f : Lp F 2 (μ.restrict Ω)) :
    lpExtMul μ F Ω Ω' ψ f =ᵐ[μ.restrict Ω'] (Ω : Set E).indicator fun x ↦ ψ x • f x :=
  (memLp_indicator_boundedContinuous_smul Ω Ω' ψ f).coeFn_toLp

/-- An integral over `Ω'` of an expression in `ψ f` is one over `Ω`, if it vanishes where `ψ` does
and `ψ` vanishes on `Ω \ Ω'`. -/
theorem setIntegral_lpExtMul {Ω Ω' : Opens E} {ψ : E →ᵇ ℝ}
    (hψ : ∀ x ∈ Ω, x ∉ Ω' → ψ x = 0) (f : Lp F 2 (μ.restrict Ω)) (B : E → F → ℝ)
    (hB : ∀ x, B x 0 = 0) :
    ∫ x in Ω', B x (lpExtMul μ F Ω Ω' ψ f x) ∂μ = ∫ x in Ω, B x (ψ x • f x) ∂μ := by
  have hΩ := Ω.isOpen.measurableSet
  have hΩ' := Ω'.isOpen.measurableSet
  have h1 : ∫ x in Ω', B x (lpExtMul μ F Ω Ω' ψ f x) ∂μ =
      ∫ x in Ω', (Ω : Set E).indicator (fun x ↦ B x (ψ x • f x)) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpExtMul Ω Ω' ψ f] with x hx
    rw [hx]
    by_cases h : x ∈ (Ω : Set E)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, hB]
  rw [h1, ← integral_indicator hΩ', ← integral_indicator hΩ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases h : x ∈ (Ω : Set E) <;> by_cases h' : x ∈ (Ω' : Set E)
  · simp [h, h']
  · simp [h, h', hψ x h h', hB]
  · simp [h, h']
  · simp [h, h']

end ExtMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Components commute with multiplication and extension by zero. -/
theorem lpInner_lpExtMul [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (c : E)
    (Ω Ω' : Opens E) (ψ : E →ᵇ ℝ) (w : Lp E 2 (μ.restrict Ω)) :
    lpInner (μ.restrict Ω') c (lpExtMul μ E Ω Ω' ψ w) =
      lpExtMul μ ℝ Ω Ω' ψ (lpInner (μ.restrict Ω) c w) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpInner c (lpExtMul μ E Ω Ω' ψ w), coeFn_lpExtMul Ω Ω' ψ w,
    coeFn_lpExtMul Ω Ω' ψ (lpInner (μ.restrict Ω) c w), ae_restrict_of_ae
      ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (coeFn_lpInner c w))] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases h : x ∈ (Ω : Set E)
  · simp [Set.indicator_of_mem h, h4 h, inner_smul_right]
  · simp [Set.indicator_of_notMem h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-! ### Multiplication by a test function, `H¹(E) → H¹₀(Ω)` -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- A test function has bounded derivatives. -/
theorem _root_.TestFunction.exists_norm_iteratedFDeriv_le [NormedSpace ℝ E] (φ : 𝓓(Ω, ℝ)) (k : ℕ) :
    ∃ M, ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i φ x‖ ≤ M := by
  choose C hC using fun i : ℕ ↦
    (φ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  refine ⟨∑ i ∈ Finset.range (k + 1), C i, fun i hi x _ ↦ (hC i x).trans ?_⟩
  exact Finset.single_le_sum (f := C) (fun j _ ↦ (norm_nonneg _).trans (hC j 0))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

namespace H1Zero

/-- Multiplication by `φ ∈ 𝓓(Ω)`, as a map `H¹(E) → H¹(Ω)`. -/
private def testMulAux (μ : Measure E) [μ.IsAddHaarMeasure] (φ : 𝓓(Ω, ℝ)) :
    H1Zero μ (⊤ : Opens E) ℝ →L[ℝ] WkpSpace μ Ω 2 1 ℝ :=
  (WkpSpace.smulCLM μ Ω 2 1 ℝ (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
    (φ.exists_norm_iteratedFDeriv_le 1).choose_spec).comp
      ((WkpSpace.restrict 2 1 ℝ le_top).comp (WkpZero μ (⊤ : Opens E) 2 1 ℝ).subtypeL)

/-- `testMulAux φ v` is a.e. `φ v`. -/
private theorem coeFn_testMulAux (φ : 𝓓(Ω, ℝ)) (v : H1Zero μ (⊤ : Opens E) ℝ) :
    testMulAux μ φ v =ᵐ[μ.restrict Ω]
      fun x ↦ φ x • (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x := by
  refine (WkpSpace.coeFn_smulCLM
    (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
    (φ.exists_norm_iteratedFDeriv_le 1).choose_spec _).trans ?_
  filter_upwards [WkpSpace.coeFn_restrict (p := 2) (k := 1) (F := ℝ) (le_top : Ω ≤ ⊤)
    (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ)] with x hx
  exact congrArg _ hx

variable (μ) in
/-- **Multiplication by a test function** `φ ∈ 𝓓(Ω)`, as a continuous linear map
`H¹(E) → H¹₀(Ω)`, `v ↦ φ v`. -/
def testMul (φ : 𝓓(Ω, ℝ)) : H1Zero μ (⊤ : Opens E) ℝ →L[ℝ] H1Zero μ Ω ℝ :=
  (testMulAux μ φ).codRestrict _ fun v ↦ by
    refine mem_WkpZero_iff.2 (MemWkpZero.congr_ae ?_ (coeFn_testMulAux φ v).symm)
    exact ((v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ).memWkp.mono_set le_top).memWkpZero_contDiffOn_smul
      one_le_two ENNReal.ofNat_ne_top (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
      φ.hasCompactSupport φ.tsupport_subset

/-- `testMul φ v` is a.e. `φ v`. -/
theorem coeFn_testMul (φ : 𝓓(Ω, ℝ)) (v : H1Zero μ (⊤ : Opens E) ℝ) :
    (testMul μ φ v : WkpSpace μ Ω 2 1 ℝ) =ᵐ[μ.restrict Ω]
      fun x ↦ φ x * (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x :=
  coeFn_testMulAux φ v

/-- The product rule for `testMul φ v`: `D(φ v) a = φ Dv a + (Dφ a) v`. -/
theorem weakFDeriv_testMul_ae_eq (φ : 𝓓(Ω, ℝ)) (v : H1Zero μ (⊤ : Opens E) ℝ) (a : E) :
    (fun x ↦ weakFDeriv μ Ω (testMul μ φ v : WkpSpace μ Ω 2 1 ℝ) x a) =ᵐ[μ.restrict Ω]
      fun x ↦ φ x * weakFDeriv μ (⊤ : Opens E) (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x a +
        fderiv ℝ φ x a * (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x := by
  have h := (((v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ).memWkp.hasWeakFDeriv_weakFDeriv le_rfl).mono
    (le_top : Ω ≤ ⊤)).smul_of_contDiffOn
      (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
  filter_upwards [weakFDeriv_congr_ae (coeFn_testMul (μ := μ) φ v), h.weakFDeriv_ae_eq]
    with x h1 h2
  simp only [smul_eq_mul] at h2
  rw [h1, h2]
  simp

end H1Zero

/-! ### Convergence of cut-off fields in `H⁻¹(E)` -/

namespace H1Neg

/-- Convergence of functionals is preserved by composition with a fixed continuous linear map. -/
private theorem tendsto_comp_right {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ℓ : ℕ → StrongDual ℝ Y} {ℓ₀ : StrongDual ℝ Y}
    (h : Tendsto ℓ atTop (𝓝 ℓ₀)) (T : X →L[ℝ] Y) :
    Tendsto (fun k ↦ (ℓ k).comp T) atTop (𝓝 (ℓ₀.comp T)) :=
  (((ContinuousLinearMap.compL ℝ X Y ℝ).flip T).continuous.tendsto ℓ₀).comp h

/-- `∂_a φ` as a test function. -/
def testLineDeriv (φ : 𝓓(Ω, ℝ)) (a : E) : 𝓓(Ω, ℝ) :=
  ⟨fun x ↦ fderiv ℝ φ x a, (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const,
    φ.hasCompactSupport.fderiv_apply ℝ a,
    (tsupport_fderiv_apply_subset ℝ a).trans φ.tsupport_subset⟩

omit [μ.IsAddHaarMeasure] in
/-- Pairing of `φ h ∈ H⁻¹(E)`, `h ∈ L²(Ω)`, with `v ∈ H¹(E)`. -/
theorem ofLp_lpExtMul_apply (ψ : E →ᵇ ℝ) (h : Lp ℝ 2 (μ.restrict Ω))
    (v : H1Zero μ (⊤ : Opens E) ℝ) :
    HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpExtMul μ ℝ Ω ⊤ ψ h) v =
      ∫ x in Ω, ψ x * h x * (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x ∂μ := by
  rw [HkNeg.ofLp_apply_eq_integral]
  refine (setIntegral_lpExtMul (fun x _ hx ↦ (hx trivial).elim) h
    (fun x y ↦ ⟪y, (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x⟫) fun x ↦ inner_zero_left _).trans ?_
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]

/-- **Product rule in `H⁻¹`**: `∂_a (φ h) = φ ∂_a h + (∂_a φ) h` for `h ∈ L²(Ω)` and `φ ∈ 𝓓(Ω)`,
where `φ ∂_a h ∈ H⁻¹(E)` is `v ↦ ⟨∂_a h, φ v⟩`. -/
theorem lineDeriv_lpExtMul (φ : 𝓓(Ω, ℝ)) (a : E) (h : Lp ℝ 2 (μ.restrict Ω)) :
    lineDeriv μ (⊤ : Opens E) ℝ a (lpExtMul μ ℝ Ω ⊤ φ.toBoundedContinuousFunction h) =
      (lineDeriv μ Ω ℝ a h).comp (H1Zero.testMul μ φ) + HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ
        (lpExtMul μ ℝ Ω ⊤ (testLineDeriv φ a).toBoundedContinuousFunction h) := by
  ext v
  have hh := Lp.memLp h
  have hbdd (χ : 𝓓(Ω, ℝ)) {g : E → ℝ} (hg : MemLp g 2 (μ.restrict Ω)) :
      Integrable (fun x ↦ χ x * h x * g x) (μ.restrict Ω) := by
    have := (hh.integrable_mul hg).bdd_mul (c := ‖χ.toBoundedContinuousFunction‖)
      χ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ χ.toBoundedContinuousFunction.norm_coe_le_norm x)
    simpa only [Pi.mul_apply, mul_assoc] using this
  have hv : MemLp (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) 2 (μ.restrict Ω) :=
    (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ).memWkp.memLp.mono_measure
      (Measure.restrict_mono (fun _ _ ↦ trivial) le_rfl)
  have hDv : MemLp (fun x ↦ weakFDeriv μ (⊤ : Opens E)
      (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x a) 2 (μ.restrict Ω) :=
    ((ContinuousLinearMap.apply ℝ ℝ a).comp_memLp'
      ((v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ).memWkp.memLp_weakFDeriv le_rfl)).mono_measure
      (Measure.restrict_mono (fun _ _ ↦ trivial) le_rfl)
  rw [add_apply, ContinuousLinearMap.comp_apply, ofLp_lpExtMul_apply, lineDeriv_apply,
    lineDeriv_apply]
  have h1 := setIntegral_lpExtMul (ψ := φ.toBoundedContinuousFunction) (Ω' := ⊤)
    (fun x _ hx ↦ (hx trivial).elim) h (fun x y ↦ ⟪y, weakFDeriv μ (⊤ : Opens E)
      (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x a⟫) fun x ↦ inner_zero_left _
  have h2 : ∫ x in Ω, ⟪h x, weakFDeriv μ Ω (H1Zero.testMul μ φ v : WkpSpace μ Ω 2 1 ℝ) x a⟫ ∂μ =
      ∫ x in Ω, (φ x * h x * weakFDeriv μ (⊤ : Opens E) (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x a +
        testLineDeriv φ a x * h x * (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [H1Zero.weakFDeriv_testMul_ae_eq φ v a] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
    change _ = _ + fderiv ℝ φ x a * h x * _
    ring
  rw [h1, h2, integral_add (hbdd φ hDv) (hbdd (testLineDeriv φ a) hv), neg_add,
    TestFunction.coe_toBoundedContinuousFunction, TestFunction.coe_toBoundedContinuousFunction,
    neg_add_cancel_right]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]

/-- **Compactness of the cut-off inclusion `L²(Ω) → H⁻¹(E)`**: if `hₖ ⇀ h` weakly in `L²(Ω)` and
`φ ∈ 𝓓(Ω)`, then `φ hₖ → φ h` in `H⁻¹(E)`. The open set `Ω` may be unbounded. -/
theorem tendsto_ofLp_lpExtMul (φ : 𝓓(Ω, ℝ)) {h : ℕ → Lp ℝ 2 (μ.restrict Ω)}
    {h₀ : Lp ℝ 2 (μ.restrict Ω)} (hh : WeakTendsto h h₀) :
    Tendsto (fun k ↦ HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ
        (lpExtMul μ ℝ Ω ⊤ φ.toBoundedContinuousFunction (h k))) atTop
      (𝓝 (HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ
        (lpExtMul μ ℝ Ω ⊤ φ.toBoundedContinuousFunction h₀))) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball 0
  let B : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let φB : 𝓓(B, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hR⟩
  let one : E →ᵇ ℝ := BoundedContinuousFunction.const E 1
  have key (g : Lp ℝ 2 (μ.restrict Ω)) : HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ
      (lpExtMul μ ℝ Ω ⊤ φ.toBoundedContinuousFunction g) =
        (HkNeg.ofLp μ B 1 ℝ (lpExtMul μ ℝ Ω B one g)).comp (H1Zero.testMul μ φB) := by
    ext v
    rw [ofLp_lpExtMul_apply, ContinuousLinearMap.comp_apply, HkNeg.ofLp_apply_eq_integral]
    have e : ∫ x in B, ⟪lpExtMul μ ℝ Ω B one g x,
        (H1Zero.testMul μ φB v : WkpSpace μ B 2 1 ℝ) x⟫ ∂μ =
        ∫ x in B, (Ω : Set E).indicator
          (fun x ↦ φ x * g x * (v : WkpSpace μ (⊤ : Opens E) 2 1 ℝ) x) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lpExtMul Ω B one g, H1Zero.coeFn_testMul φB v] with x h1 h2
      rw [h1, h2]
      by_cases hx : x ∈ (Ω : Set E)
      · simp only [Set.indicator_of_mem hx, RCLike.inner_apply, conj_trivial]
        change φ x * _ * ((1 : ℝ) • g x) = _
        rw [one_smul]
        ring
      · simp [Set.indicator_of_notMem hx]
    rw [e]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    · rw [integral_indicator Ω.isOpen.measurableSet, TestFunction.coe_toBoundedContinuousFunction]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hR h')
      simp [this]
  simp_rw [key]
  have hc := HkNeg.tendsto_ofLp_of_tendsto_inner (μ := μ) (Ω := B) (k := 1) (F := ℝ)
    Metric.isBounded_ball le_rfl (hh.map (lpExtMul μ ℝ Ω B one)).tendsto_inner
  exact tendsto_comp_right hc (H1Zero.testMul μ φB)

/-- If `hₖ ⇀ h` in `L²(Ω)`, then the lower-order parts of `∂_a (φ hₖ)` converge, so
`∂_a (φ hₖ) - φ ∂_a hₖ` converges in `H⁻¹(E)`. -/
private theorem tendsto_commutator (φ : 𝓓(Ω, ℝ)) (a c : E) {w : ℕ → Lp E 2 (μ.restrict Ω)}
    {w₀ : Lp E 2 (μ.restrict Ω)} (hw : WeakTendsto w w₀) :
    Tendsto (fun k ↦ HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpExtMul μ ℝ Ω ⊤
        (testLineDeriv φ a).toBoundedContinuousFunction (lpInner (μ.restrict Ω) c (w k)))) atTop
      (𝓝 (HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpExtMul μ ℝ Ω ⊤
        (testLineDeriv φ a).toBoundedContinuousFunction (lpInner (μ.restrict Ω) c w₀)))) :=
  tendsto_ofLp_lpExtMul (testLineDeriv φ a) (hw.map (lpInner (μ.restrict Ω) c))

/-- **Localisation of the divergence**: `div (φ w) = φ div w + Σᵢ (∂ᵢ φ) wᵢ` in `H⁻¹(E)`. -/
theorem divergence_lpExtMul (φ : 𝓓(Ω, ℝ)) (w : Lp E 2 (μ.restrict Ω)) :
    divergence μ (⊤ : Opens E) (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction w) =
      (divergence μ Ω w).comp (H1Zero.testMul μ φ) +
        ∑ i, HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpExtMul μ ℝ Ω ⊤
          (testLineDeriv φ (stdOrthonormalBasis ℝ E i)).toBoundedContinuousFunction
          (lpInner (μ.restrict Ω) (stdOrthonormalBasis ℝ E i) w)) := by
  rw [divergence_eq_sum (stdOrthonormalBasis ℝ E), divergence_eq_sum (stdOrthonormalBasis ℝ E),
    ContinuousLinearMap.finsetSum_comp,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lpInner_lpExtMul, lineDeriv_lpExtMul]

/-- **Localisation of the curl**: `curl_{a,c} (φ u) = φ curl_{a,c} u + (∂_a φ) ⟪c, u⟫
- (∂_c φ) ⟪a, u⟫` in `H⁻¹(E)`. -/
theorem curl_lpExtMul (φ : 𝓓(Ω, ℝ)) (a c : E) (u : Lp E 2 (μ.restrict Ω)) :
    curl μ (⊤ : Opens E) a c (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction u) =
      (curl μ Ω a c u).comp (H1Zero.testMul μ φ) +
        (HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpExtMul μ ℝ Ω ⊤
            (testLineDeriv φ a).toBoundedContinuousFunction (lpInner (μ.restrict Ω) c u)) -
          HkNeg.ofLp μ (⊤ : Opens E) 1 ℝ (lpExtMul μ ℝ Ω ⊤
            (testLineDeriv φ c).toBoundedContinuousFunction (lpInner (μ.restrict Ω) a u))) := by
  rw [curl_eq_sub, curl_eq_sub, lpInner_lpExtMul, lpInner_lpExtMul, lineDeriv_lpExtMul,
    lineDeriv_lpExtMul, ContinuousLinearMap.sub_comp]
  abel

/-- If `wₖ ⇀ w` in `L²(Ω; E)` and `div wₖ → div w` in `H⁻¹(Ω)`, then `div (φ wₖ) → div (φ w)` in
`H⁻¹(E)` for `φ ∈ 𝓓(Ω)`. -/
theorem tendsto_divergence_lpExtMul (φ : 𝓓(Ω, ℝ)) {w : ℕ → Lp E 2 (μ.restrict Ω)}
    {w₀ : Lp E 2 (μ.restrict Ω)} (hw : WeakTendsto w w₀)
    (hdiv : Tendsto (fun k ↦ divergence μ Ω (w k)) atTop (𝓝 (divergence μ Ω w₀))) :
    Tendsto (fun k ↦ divergence μ (⊤ : Opens E)
        (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction (w k))) atTop
      (𝓝 (divergence μ (⊤ : Opens E)
        (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction w₀))) := by
  simp_rw [divergence_lpExtMul]
  exact (tendsto_comp_right hdiv (H1Zero.testMul μ φ)).add
    (tendsto_finsetSum _ fun i _ ↦ tendsto_commutator φ _ _ hw)

/-- If `uₖ ⇀ u` in `L²(Ω; E)` and `curl_{a,c} uₖ → curl_{a,c} u` in `H⁻¹(Ω)`, then
`curl_{a,c} (φ uₖ) → curl_{a,c} (φ u)` in `H⁻¹(E)` for `φ ∈ 𝓓(Ω)`. -/
theorem tendsto_curl_lpExtMul (φ : 𝓓(Ω, ℝ)) (a c : E) {u : ℕ → Lp E 2 (μ.restrict Ω)}
    {u₀ : Lp E 2 (μ.restrict Ω)} (hu : WeakTendsto u u₀)
    (hcurl : Tendsto (fun k ↦ curl μ Ω a c (u k)) atTop (𝓝 (curl μ Ω a c u₀))) :
    Tendsto (fun k ↦ curl μ (⊤ : Opens E) a c
        (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction (u k))) atTop
      (𝓝 (curl μ (⊤ : Opens E) a c
        (lpExtMul μ E Ω ⊤ φ.toBoundedContinuousFunction u₀))) := by
  simp_rw [curl_lpExtMul]
  exact (tendsto_comp_right hcurl (H1Zero.testMul μ φ)).add
    ((tendsto_commutator φ _ _ hu).sub (tendsto_commutator φ _ _ hu))

end H1Neg

end PDEResLib
