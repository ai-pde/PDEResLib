import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Defs
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Weak derivatives: basic theory

This file develops the basic theory of the weak derivatives `PDEResLib.HasWeakLineDeriv` and
`PDEResLib.HasWeakFDeriv` defined in `Sobolev/Basic/Defs.lean`. Throughout, `E` is a
finite-dimensional real normed space with its Borel σ-algebra, `Ω : Opens E`, `μ` a measure on
`E` and `F` a real normed space.

## Main results

* `PDEResLib.integrable_fderiv_testFunction_smul` (with Mathlib's `TestFunction.integrable_smul`):
  `φ • f` and `(∂_v φ) • f` are integrable for a test function `φ` on `Ω` and `f` locally
  integrable on `Ω`, so every integral in the definition of a weak derivative is genuine.
* `PDEResLib.ae_eq_of_integral_testFunction_smul_eq`: the fundamental lemma of the calculus of
  variations on `Ω` for test functions in `𝓓(Ω, ℝ)`.
* `PDEResLib.HasWeakLineDeriv.ae_eq`, `PDEResLib.HasWeakFDeriv.ae_eq`: weak derivatives are
  unique up to `μ.restrict Ω`-a.e. equality (for complete `F`).
* Linearity: `HasWeakLineDeriv.add`, `.neg`, `.sub`, `.const_smul`, `hasWeakLineDeriv_zero`,
  finite sums (`PDEResLib.hasWeakLineDeriv_finset_sum`, with
  `PDEResLib.locallyIntegrableOn_finset_sum`), and the same for `HasWeakFDeriv`; linearity in the
  direction (`HasWeakLineDeriv.add_direction`, `HasWeakLineDeriv.smul_direction`,
  `PDEResLib.hasWeakLineDeriv_sum_direction`), and `PDEResLib.hasWeakFDeriv_iff_basis`: a weak
  differential only has to be tested on a basis.
* **Weak derivatives commute**: `PDEResLib.HasWeakLineDeriv.ae_eq_swap` (`∂_v ∂_w f = ∂_w ∂_v f`
  a.e.), from the symmetry of second derivatives of test functions
  (`PDEResLib.fderiv_testFunction_lineDerivOp_comm`).
* `PDEResLib.integral_fderiv_testFunction_smul_eq_neg`: integration by parts against test
  functions for `f ∈ C¹(Ω)` (no regularity across `∂Ω` is needed), and its consequence
  `PDEResLib.hasWeakFDeriv_of_contDiffOn`: the classical differential of `f ∈ C¹(Ω)` is a weak
  differential (for an additive Haar measure `μ`).
* Congruence (`HasWeakLineDeriv.congr_ae`, `HasWeakFDeriv.congr_ae`), restriction to a smaller
  open set (`HasWeakLineDeriv.mono`, `HasWeakFDeriv.mono`), and postcomposition with a continuous
  linear map (`HasWeakLineDeriv.continuousLinearMap_comp`,
  `HasWeakFDeriv.continuousLinearMap_comp`).
* Product rule with a function smooth on `Ω`: `HasWeakLineDeriv.contDiffOn_smul`,
  `HasWeakFDeriv.contDiffOn_smul` (and the `ContDiff` versions).
* `PDEResLib.hasWeakLineDeriv_iff`: the definition with unbundled test functions.
* `PDEResLib.hasWeakFDeriv_const`: constants have weak differential `0` (Haar measure).
* `PDEResLib.locallyIntegrableOn_of_norm_le_add`: a domination `‖g‖ ≤ a + b ‖f‖` preserves local
  integrability on `Ω`.
* `PDEResLib.tendsto_integral_smul_of_tendsto_lintegral` (pairings with a bounded function vanishing
  off `K` pass to `L¹(K)` limits) and the closure criterion
  `PDEResLib.hasWeakFDeriv_of_tendsto_lintegral`, in terms of `L¹` norms
  `PDEResLib.hasWeakFDeriv_of_tendsto_eLpNorm_one`: `Df` is a weak differential of `f` on `Ω` as
  soon as, near every compact `K ⊆ Ω`, `f` and `Df` are `L¹(K)` limits of functions with weak
  differentials.

## Implementation notes

* Value spaces are complete, as in the definitions (`Sobolev/Basic/Defs.lean`): without
  completeness every Bochner integral with values in `F` is `0` and the notion would degenerate.
* Only consistency with classical derivatives uses that `μ` is an additive Haar measure; the
  algebraic rules and the product rule hold for an arbitrary measure `μ`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped ContDiff Topology LineDeriv

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω Ω' : Opens E} {f f' f₁ f₂ g g' g₁ g₂ : E → F} {v w : E}
  {Df Df' Df₁ Df₂ : E → E →L[ℝ] F}

/-! ### Derivatives and products of test functions -/

section SmoothTestFunction

omit [CompleteSpace F] in
/-- The derivative `∂_{v} φ` of a test function is its Fréchet derivative applied to `v`. -/
theorem testFunction_lineDerivOp_apply (φ : 𝓓(Ω, F)) (v x : E) :
    (∂_{v} φ : 𝓓(Ω, F)) x = fderiv ℝ φ x v := by
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ le_top]

/-- The product of a test function with a function smooth on `Ω` is smooth on the whole space. -/
theorem contDiff_testFunction_mul {n : ℕ∞} (φ : 𝓓^{n}(Ω, ℝ)) {ψ : E → ℝ}
    (hψ : ContDiffOn ℝ n ψ Ω) : ContDiff ℝ n (fun x ↦ φ x * ψ x) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set E)
  · exact φ.contDiff.contDiffAt.mul (hψ.contDiffAt (Ω.isOpen.mem_nhds hx))
  · have hφ : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (φ.tsupport_subset h)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hφ.mono fun y hy ↦ by simp [hy])

/-- The product of a test function on `Ω` with a function smooth on `Ω`, as a test function. -/
noncomputable def testFunctionMul (φ : 𝓓(Ω, ℝ)) {ψ : E → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    𝓓(Ω, ℝ) :=
  ⟨fun x ↦ φ x * ψ x, contDiff_testFunction_mul φ hψ, φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans φ.tsupport_subset⟩

/-- If `ψ` is smooth on `Ω`, then `testFunctionMul φ hψ x` equals `φ x * ψ x`. -/
@[simp]
theorem testFunctionMul_apply (φ : 𝓓(Ω, ℝ)) {ψ : E → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) (x : E) :
    testFunctionMul φ hψ x = φ x * ψ x :=
  rfl

/-- Leibniz rule for the derivative of `testFunctionMul`, valid on the whole space. -/
theorem fderiv_testFunctionMul_apply (φ : 𝓓(Ω, ℝ)) {ψ : E → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (x v : E) : fderiv ℝ (testFunctionMul φ hψ) x v =
      fderiv ℝ φ x v * ψ x + φ x * fderiv ℝ ψ x v := by
  by_cases hx : x ∈ (Ω : Set E)
  · have h1 : DifferentiableAt ℝ φ x := (φ.contDiff.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ ψ x :=
      (hψ.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hx)
    have : (testFunctionMul φ hψ : E → ℝ) = (φ : E → ℝ) * ψ := rfl
    rw [this, fderiv_mul h1 h2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hφ : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
    have hφψ : x ∉ tsupport (testFunctionMul φ hψ) := fun h ↦
      hx ((testFunctionMul φ hψ).tsupport_subset h)
    rw [fderiv_of_notMem_tsupport ℝ hφψ, fderiv_of_notMem_tsupport ℝ hφ,
      image_eq_zero_of_notMem_tsupport hφ]
    simp

/-- Derivatives of test functions commute: `∂_w ∂_v φ = ∂_v ∂_w φ`. -/
theorem fderiv_testFunction_lineDerivOp_comm (φ : 𝓓(Ω, ℝ)) (v w x : E) :
    fderiv ℝ (∂_{v} φ : 𝓓(Ω, ℝ)) x w = fderiv ℝ (∂_{w} φ : 𝓓(Ω, ℝ)) x v := by
  have hφ : ContDiff ℝ ∞ (φ : E → ℝ) := φ.contDiff
  have h2 : Differentiable ℝ (fderiv ℝ (φ : E → ℝ)) :=
    (hφ.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have e : ∀ u : E, ((∂_{u} φ : 𝓓(Ω, ℝ)) : E → ℝ) = fun y ↦ fderiv ℝ φ y u := fun u ↦
    funext fun y ↦ testFunction_lineDerivOp_apply φ u y
  rw [e, e, fderiv_clm_apply (h2 x) (differentiableAt_const _),
    fderiv_clm_apply (h2 x) (differentiableAt_const _)]
  simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (ContDiffAt.isSymmSndFDerivAt (hφ.contDiffAt (x := x)) (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).eq w v

end SmoothTestFunction

variable [MeasurableSpace E] {μ : Measure E}

/-! ### Integrals against test functions -/

section TestFunction

omit [CompleteSpace F] in
/-- The integral over `Ω` of `φ • f` for a test function `φ` on `Ω` is its integral over the whole
space. -/
theorem setIntegral_testFunction_smul_eq_integral {n : ℕ∞} (φ : 𝓓^{n}(Ω, ℝ)) (f : E → F) :
    ∫ x in Ω, φ x • f x ∂μ = ∫ x, φ x • f x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), zero_smul]

omit [CompleteSpace F] in
/-- The integral over `Ω` of `(∂_v φ) • f` for a test function `φ` on `Ω` is its integral over the
whole space. -/
theorem setIntegral_fderiv_testFunction_smul_eq_integral (φ : 𝓓(Ω, ℝ)) (v : E) (f : E → F) :
    ∫ x in Ω, fderiv ℝ φ x v • f x ∂μ = ∫ x, fderiv ℝ φ x v • f x ∂μ := by
  simpa only [testFunction_lineDerivOp_apply] using
    setIntegral_testFunction_smul_eq_integral (μ := μ) (∂_{v} φ) f

variable [OpensMeasurableSpace E]

omit [CompleteSpace F] in
/-- For a test function `φ` on `Ω` and `f` locally integrable on `Ω`, `(∂_v φ) • f` is
integrable. -/
theorem integrable_fderiv_testFunction_smul (φ : 𝓓(Ω, ℝ)) (v : E)
    (hf : LocallyIntegrableOn f Ω μ) : Integrable (fun x ↦ fderiv ℝ φ x v • f x) μ := by
  simpa only [testFunction_lineDerivOp_apply] using TestFunction.integrable_smul (∂_{v} φ) hf

end TestFunction

/-! ### Basic API -/

namespace HasWeakLineDeriv

omit [CompleteSpace F] in
/-- A function with a weak derivative is locally integrable. -/
theorem locallyIntegrableOn (h : HasWeakLineDeriv μ Ω f v g) : LocallyIntegrableOn f Ω μ :=
  h.1

omit [CompleteSpace F] in
/-- A weak derivative is locally integrable. -/
theorem locallyIntegrableOn_deriv (h : HasWeakLineDeriv μ Ω f v g) :
    LocallyIntegrableOn g Ω μ :=
  h.2.1

omit [CompleteSpace F] in
/-- The integration-by-parts identity defining a weak derivative. -/
theorem setIntegral_fderiv_smul_eq (h : HasWeakLineDeriv μ Ω f v g) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, fderiv ℝ φ x v • f x ∂μ = -∫ x in Ω, φ x • g x ∂μ :=
  h.2.2 φ

omit [CompleteSpace F] in
/-- The integration-by-parts identity defining a weak derivative, with integrals over the whole
space. -/
theorem integral_fderiv_smul_eq (h : HasWeakLineDeriv μ Ω f v g) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  rw [← setIntegral_fderiv_testFunction_smul_eq_integral,
    ← setIntegral_testFunction_smul_eq_integral]
  exact h.2.2 φ

end HasWeakLineDeriv

namespace HasWeakFDeriv

/-- A function with a weak differential is locally integrable. -/
theorem locallyIntegrableOn (h : HasWeakFDeriv μ Ω f Df) : LocallyIntegrableOn f Ω μ :=
  (h.2 0).1

/-- A weak differential is locally integrable. -/
theorem locallyIntegrableOn_deriv (h : HasWeakFDeriv μ Ω f Df) : LocallyIntegrableOn Df Ω μ :=
  h.1

/-- A weak differential gives a weak derivative along every direction. -/
theorem hasWeakLineDeriv (h : HasWeakFDeriv μ Ω f Df) (v : E) :
    HasWeakLineDeriv μ Ω f v (fun x ↦ Df x v) :=
  h.2 v

/-- A weak differential gives the weak derivative along any linear combination of directions. -/
theorem hasWeakLineDeriv_sum {ι : Type*} (h : HasWeakFDeriv μ Ω f Df) (s : Finset ι)
    (c : ι → ℝ) (v : ι → E) :
    HasWeakLineDeriv μ Ω f (∑ i ∈ s, c i • v i) (fun x ↦ ∑ i ∈ s, c i • Df x (v i)) := by
  simpa only [map_sum, map_smul] using h.hasWeakLineDeriv (∑ i ∈ s, c i • v i)

end HasWeakFDeriv

omit [CompleteSpace F] in
/-- The definition of `HasWeakLineDeriv` with integrals over the whole space. -/
theorem hasWeakLineDeriv_iff_integral :
    HasWeakLineDeriv μ Ω f v g ↔ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, fderiv ℝ φ x v • f x ∂μ = -∫ x, φ x • g x ∂μ := by
  simp only [HasWeakLineDeriv, setIntegral_fderiv_testFunction_smul_eq_integral,
    setIntegral_testFunction_smul_eq_integral]

omit [CompleteSpace F] in
/-- The definition of `HasWeakLineDeriv` with unbundled test functions: smooth compactly supported
functions `φ : E → ℝ` with `tsupport φ ⊆ Ω`. -/
theorem hasWeakLineDeriv_iff :
    HasWeakLineDeriv μ Ω f v g ↔ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, fderiv ℝ φ x v • f x ∂μ = -∫ x in Ω, φ x • g x ∂μ :=
  and_congr_right' <| and_congr_right' ⟨fun h φ hφ hc hs ↦ h ⟨φ, hφ, hc, hs⟩,
    fun h φ ↦ h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset⟩

/-! ### Uniqueness -/

section Uniqueness

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Fundamental lemma of the calculus of variations** on an open set, tested against
`𝓓(Ω, ℝ)`: two functions locally integrable on `Ω` with the same integrals against all test
functions agree `μ`-a.e. on `Ω`. -/
theorem ae_eq_of_integral_testFunction_smul_eq (hf : LocallyIntegrableOn f Ω μ)
    (hg : LocallyIntegrableOn g Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, φ x • f x ∂μ = ∫ x in Ω, φ x • g x ∂μ) :
    f =ᵐ[μ.restrict Ω] g := by
  have key : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → (f - g) x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
      fun ψ hψ hc hs ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hc, hs⟩
    have hφ := h φ
    rw [setIntegral_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
      at hφ
    change ∫ x, φ x • (f - g) x ∂μ = 0
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (TestFunction.integrable_smul φ hf) (TestFunction.integrable_smul φ hg)]
    exact sub_eq_zero.2 hφ
  rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [key] with x hx hxΩ
  exact sub_eq_zero.1 (hx hxΩ)

/-- **Uniqueness of weak derivatives**: two weak derivatives of `f` along `v` on `Ω` agree a.e. on
`Ω`. -/
theorem HasWeakLineDeriv.ae_eq (h₁ : HasWeakLineDeriv μ Ω f v g₁)
    (h₂ : HasWeakLineDeriv μ Ω f v g₂) : g₁ =ᵐ[μ.restrict Ω] g₂ :=
  ae_eq_of_integral_testFunction_smul_eq h₁.2.1 h₂.2.1 fun φ ↦
    neg_injective ((h₁.2.2 φ).symm.trans (h₂.2.2 φ))

/-- **Uniqueness of weak differentials**: two weak differentials of `f` on `Ω` agree a.e. on
`Ω`. -/
theorem HasWeakFDeriv.ae_eq (h₁ : HasWeakFDeriv μ Ω f Df₁) (h₂ : HasWeakFDeriv μ Ω f Df₂) :
    Df₁ =ᵐ[μ.restrict Ω] Df₂ := by
  let b := Module.finBasis ℝ E
  have : ∀ᵐ x ∂μ.restrict Ω, ∀ i, Df₁ x (b i) = Df₂ x (b i) :=
    ae_all_iff.2 fun i ↦ (h₁.2 (b i)).ae_eq (h₂.2 (b i))
  filter_upwards [this] with x hx
  exact ContinuousLinearMap.coe_injective (b.ext hx)

/-- **Weak derivatives commute**: if `g₁ = ∂_w g₀`, `g₁₂ = ∂_v g₁`, `g₂ = ∂_v g₀` and
`g₂₁ = ∂_w g₂` weakly, then `g₁₂ = g₂₁` a.e. on `Ω`. -/
theorem HasWeakLineDeriv.ae_eq_swap {g₀ g₁ g₂ g₁₂ g₂₁ : E → F}
    (h₁ : HasWeakLineDeriv μ Ω g₀ w g₁) (h₁₂ : HasWeakLineDeriv μ Ω g₁ v g₁₂)
    (h₂ : HasWeakLineDeriv μ Ω g₀ v g₂) (h₂₁ : HasWeakLineDeriv μ Ω g₂ w g₂₁) :
    g₁₂ =ᵐ[μ.restrict Ω] g₂₁ := by
  refine ae_eq_of_integral_testFunction_smul_eq h₁₂.2.1 h₂₁.2.1 fun φ ↦ ?_
  have e2 := h₁.2.2 (∂_{v} φ)
  have e4 := h₂.2.2 (∂_{w} φ)
  simp only [testFunction_lineDerivOp_apply] at e2 e4
  simp only [fderiv_testFunction_lineDerivOp_comm φ v w] at e2
  rw [← neg_neg (∫ x in Ω, φ x • g₁₂ x ∂μ), ← h₁₂.2.2 φ, ← neg_neg (∫ x in Ω, φ x • g₂₁ x ∂μ),
    ← h₂₁.2.2 φ, ← e2, ← e4]

end Uniqueness

/-! ### Linearity -/

section Linearity

omit [CompleteSpace F] in
/-- The zero function has weak derivative `0` along every direction. -/
theorem hasWeakLineDeriv_zero : HasWeakLineDeriv μ Ω (0 : E → F) v 0 :=
  ⟨locallyIntegrableOn_zero (ε'' := F), locallyIntegrableOn_zero (ε'' := F), fun φ ↦ by simp⟩

/-- The zero function has weak differential `0`. -/
theorem hasWeakFDeriv_zero : HasWeakFDeriv μ Ω (0 : E → F) 0 :=
  ⟨locallyIntegrableOn_zero (ε'' := E →L[ℝ] F), fun _ ↦ hasWeakLineDeriv_zero⟩

omit [CompleteSpace F] in
/-- Weak derivatives commute with negation. -/
theorem HasWeakLineDeriv.neg (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (-f) v (-g) :=
  ⟨h.1.neg, h.2.1.neg, fun φ ↦ by
    simp only [Pi.neg_apply, smul_neg, integral_neg, h.2.2 φ]⟩

/-- Weak differentials commute with negation. -/
theorem HasWeakFDeriv.neg (h : HasWeakFDeriv μ Ω f Df) : HasWeakFDeriv μ Ω (-f) (-Df) :=
  ⟨h.1.neg, fun v ↦ (h.2 v).neg⟩

omit [CompleteSpace F] in
/-- Weak derivatives commute with multiplication by a constant. -/
theorem HasWeakLineDeriv.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (c • f) v (c • g) :=
  ⟨h.1.smul c, h.2.1.smul c, fun φ ↦ by
    simp only [Pi.smul_apply, smul_comm _ c, integral_smul, h.2.2 φ, smul_neg]⟩

/-- Weak differentials commute with multiplication by a constant. -/
theorem HasWeakFDeriv.const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (c • f) (c • Df) :=
  ⟨h.1.smul c, fun v ↦ (h.2 v).const_smul c⟩

/-! #### Linearity in the direction -/

omit [CompleteSpace F] in
/-- A locally integrable function has weak derivative `0` along the zero vector. -/
theorem hasWeakLineDeriv_zero_direction (hf : LocallyIntegrableOn f Ω μ) :
    HasWeakLineDeriv μ Ω f 0 0 :=
  ⟨hf, locallyIntegrableOn_zero, fun φ ↦ by simp⟩

omit [CompleteSpace F] in
/-- Weak derivatives are homogeneous in the direction: `∂_{c • v} f = c • ∂_v f`. -/
theorem HasWeakLineDeriv.smul_direction (c : ℝ) (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω f (c • v) (c • g) :=
  ⟨h.1, h.2.1.smul c, fun φ ↦ by
    simp only [map_smul, smul_eq_mul, Pi.smul_apply, mul_smul, smul_comm (φ _) c, integral_smul,
      h.2.2 φ, smul_neg]⟩

variable [OpensMeasurableSpace E]

omit [CompleteSpace F] in
/-- Weak derivatives are additive. -/
theorem HasWeakLineDeriv.add (h₁ : HasWeakLineDeriv μ Ω f₁ v g₁)
    (h₂ : HasWeakLineDeriv μ Ω f₂ v g₂) : HasWeakLineDeriv μ Ω (f₁ + f₂) v (g₁ + g₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ by
    simp only [Pi.add_apply, smul_add]
    rw [integral_add (integrable_fderiv_testFunction_smul φ v h₁.1).integrableOn
      (integrable_fderiv_testFunction_smul φ v h₂.1).integrableOn,
      integral_add (TestFunction.integrable_smul φ h₁.2.1).integrableOn
        (TestFunction.integrable_smul φ h₂.2.1).integrableOn, h₁.2.2 φ, h₂.2.2 φ, neg_add]⟩

/-- Weak differentials are additive. -/
theorem HasWeakFDeriv.add (h₁ : HasWeakFDeriv μ Ω f₁ Df₁) (h₂ : HasWeakFDeriv μ Ω f₂ Df₂) :
    HasWeakFDeriv μ Ω (f₁ + f₂) (Df₁ + Df₂) :=
  ⟨LocallyIntegrableOn.add (ε'' := E →L[ℝ] F) h₁.1 h₂.1, fun v ↦ by
    have e : (fun x ↦ (Df₁ + Df₂) x v) = (fun x ↦ Df₁ x v) + fun x ↦ Df₂ x v := by
      ext x; simp
    rw [e]
    exact (h₁.2 v).add (h₂.2 v)⟩

omit [CompleteSpace F] in
/-- Weak derivatives commute with subtraction. -/
theorem HasWeakLineDeriv.sub (h₁ : HasWeakLineDeriv μ Ω f₁ v g₁)
    (h₂ : HasWeakLineDeriv μ Ω f₂ v g₂) : HasWeakLineDeriv μ Ω (f₁ - f₂) v (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Weak differentials commute with subtraction. -/
theorem HasWeakFDeriv.sub (h₁ : HasWeakFDeriv μ Ω f₁ Df₁) (h₂ : HasWeakFDeriv μ Ω f₂ Df₂) :
    HasWeakFDeriv μ Ω (f₁ - f₂) (Df₁ - Df₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

omit [CompleteSpace F] in
/-- Weak derivatives are additive in the direction: `∂_{v + w} f = ∂_v f + ∂_w f`. -/
theorem HasWeakLineDeriv.add_direction (h₁ : HasWeakLineDeriv μ Ω f v g₁)
    (h₂ : HasWeakLineDeriv μ Ω f w g₂) : HasWeakLineDeriv μ Ω f (v + w) (g₁ + g₂) :=
  ⟨h₁.1, h₁.2.1.add h₂.2.1, fun φ ↦ by
    simp only [map_add, add_smul, Pi.add_apply, smul_add]
    rw [integral_add (integrable_fderiv_testFunction_smul φ v h₁.1).integrableOn
      (integrable_fderiv_testFunction_smul φ w h₁.1).integrableOn,
      integral_add (TestFunction.integrable_smul φ h₁.2.1).integrableOn
        (TestFunction.integrable_smul φ h₂.2.1).integrableOn, h₁.2.2 φ, h₂.2.2 φ, neg_add]⟩

omit [CompleteSpace F] in
/-- Weak derivatives are additive in the direction, for finite sums of directions. -/
theorem hasWeakLineDeriv_sum_direction {ι : Type*} {s : Finset ι} {v : ι → E}
    {g : ι → E → F} (hf : LocallyIntegrableOn f Ω μ)
    (h : ∀ i ∈ s, HasWeakLineDeriv μ Ω f (v i) (g i)) :
    HasWeakLineDeriv μ Ω f (∑ i ∈ s, v i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeakLineDeriv_zero_direction hf
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add_direction
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

omit [NormedSpace ℝ E] [OpensMeasurableSpace E] [CompleteSpace F] in
/-- A finite sum of functions locally integrable on `s` is locally integrable on `s`. -/
theorem locallyIntegrableOn_finset_sum {H : Type*} [NormedAddCommGroup H] {ι : Type*}
    (S : Finset ι) {s : Set E} {f : ι → E → H} (h : ∀ i ∈ S, LocallyIntegrableOn (f i) s μ) :
    LocallyIntegrableOn (fun x ↦ ∑ i ∈ S, f i x) s μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact locallyIntegrableOn_zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace F] in
/-- Weak derivatives are additive, for finite sums of functions: `∂_v (Σ fᵢ) = Σ ∂_v fᵢ`. -/
theorem hasWeakLineDeriv_finset_sum {ι : Type*} (S : Finset ι) {f g : ι → E → F}
    (h : ∀ i ∈ S, HasWeakLineDeriv μ Ω (f i) v (g i)) :
    HasWeakLineDeriv μ Ω (fun x ↦ ∑ i ∈ S, f i x) v (fun x ↦ ∑ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasWeakLineDeriv_zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- To check that `Df` is a weak differential of `f`, it suffices to test the directions of a
basis. -/
theorem hasWeakFDeriv_iff_basis {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) :
    HasWeakFDeriv μ Ω f Df ↔ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn Df Ω μ ∧
      ∀ i, HasWeakLineDeriv μ Ω f (b i) (fun x ↦ Df x (b i)) := by
  have := Fintype.ofFinite ι
  refine ⟨fun h ↦ ⟨h.locallyIntegrableOn, h.1, fun i ↦ h.2 (b i)⟩, fun ⟨hf, hDf, h⟩ ↦
    ⟨hDf, fun v ↦ ?_⟩⟩
  have := hasWeakLineDeriv_sum_direction (s := Finset.univ) hf
    fun i _ ↦ (h i).smul_direction (b.repr v i)
  rw [b.sum_repr v] at this
  convert this using 1
  ext x
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]

end Linearity

/-! ### Consistency with classical derivatives -/

section Classical

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- **Integration by parts against test functions** for `f ∈ C¹(Ω)`:
`∫_Ω (∂_v φ) • f = -∫_Ω φ • ∂_v f`. No regularity of `f` across `∂Ω` is needed. -/
theorem integral_fderiv_testFunction_smul_eq_neg (hf : ContDiffOn ℝ 1 f Ω) (φ : 𝓓(Ω, ℝ))
    (v : E) : ∫ x in Ω, fderiv ℝ φ x v • f x ∂μ = -∫ x in Ω, φ x • fderiv ℝ f x v ∂μ := by
  have hfi : LocallyIntegrableOn f Ω μ :=
    hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hDf : LocallyIntegrableOn (fun x ↦ fderiv ℝ f x v) Ω μ :=
    ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const)
      |>.locallyIntegrableOn Ω.isOpen.measurableSet
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral,
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (integrable_fderiv_testFunction_smul φ v
      hfi) (TestFunction.integrable_smul φ hDf) (TestFunction.integrable_smul φ hfi)
      (fun x _ ↦ (φ.contDiff.differentiable (by simp)).differentiableAt)
      (fun x hx ↦ (hf.differentiableOn one_ne_zero).differentiableAt
        (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))), neg_neg]

omit [CompleteSpace F] in
/-- **Consistency**: the classical derivative along `v` of `f ∈ C¹(Ω)` is a weak derivative. -/
theorem hasWeakLineDeriv_of_contDiffOn (hf : ContDiffOn ℝ 1 f Ω) (v : E) :
    HasWeakLineDeriv μ Ω f v (fun x ↦ fderiv ℝ f x v) :=
  ⟨hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const)
      |>.locallyIntegrableOn Ω.isOpen.measurableSet,
    fun φ ↦ integral_fderiv_testFunction_smul_eq_neg hf φ v⟩

/-- **Consistency**: the classical differential of `f ∈ C¹(Ω)` is a weak differential. -/
theorem hasWeakFDeriv_of_contDiffOn (hf : ContDiffOn ℝ 1 f Ω) :
    HasWeakFDeriv μ Ω f (fderiv ℝ f) :=
  ⟨(hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
    Ω.isOpen.measurableSet, hasWeakLineDeriv_of_contDiffOn hf⟩

/-- **Consistency**: the classical differential of `f ∈ C¹` is a weak differential. -/
theorem hasWeakFDeriv_of_contDiff (hf : ContDiff ℝ 1 f) : HasWeakFDeriv μ Ω f (fderiv ℝ f) :=
  hasWeakFDeriv_of_contDiffOn hf.contDiffOn

end Classical

/-! ### Congruence and restriction -/

section Congr

omit [CompleteSpace F] in
/-- Weak derivatives are compatible with a.e. equality on `Ω` of the function and of its
derivative. -/
theorem HasWeakLineDeriv.congr_ae (h : HasWeakLineDeriv μ Ω f v g)
    (hf : f =ᵐ[μ.restrict Ω] f') (hg : g =ᵐ[μ.restrict Ω] g') :
    HasWeakLineDeriv μ Ω f' v g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ ↦ ?_⟩
  have e1 : ∫ x in Ω, fderiv ℝ φ x v • f' x ∂μ = ∫ x in Ω, fderiv ℝ φ x v • f x ∂μ :=
    integral_congr_ae (hf.mono fun x hx ↦ by simp only [hx])
  have e2 : ∫ x in Ω, φ x • g' x ∂μ = ∫ x in Ω, φ x • g x ∂μ :=
    integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])
  rw [e1, e2, h.2.2 φ]

omit [CompleteSpace F] in
/-- Being a weak derivative only depends on the a.e. classes on `Ω`. -/
theorem hasWeakLineDeriv_congr_ae (hf : f =ᵐ[μ.restrict Ω] f') (hg : g =ᵐ[μ.restrict Ω] g') :
    HasWeakLineDeriv μ Ω f v g ↔ HasWeakLineDeriv μ Ω f' v g' :=
  ⟨fun h ↦ h.congr_ae hf hg, fun h ↦ h.congr_ae hf.symm hg.symm⟩

/-- Weak differentials are compatible with a.e. equality on `Ω` of the function and of its
differential. -/
theorem HasWeakFDeriv.congr_ae (h : HasWeakFDeriv μ Ω f Df) (hf : f =ᵐ[μ.restrict Ω] f')
    (hDf : Df =ᵐ[μ.restrict Ω] Df') : HasWeakFDeriv μ Ω f' Df' :=
  ⟨h.1.congr hDf, fun v ↦ (h.2 v).congr_ae hf (hDf.mono fun x hx ↦ by simp only [hx])⟩

/-- Being a weak differential only depends on the a.e. classes on `Ω`. -/
theorem hasWeakFDeriv_congr_ae (hf : f =ᵐ[μ.restrict Ω] f')
    (hDf : Df =ᵐ[μ.restrict Ω] Df') : HasWeakFDeriv μ Ω f Df ↔ HasWeakFDeriv μ Ω f' Df' :=
  ⟨fun h ↦ h.congr_ae hf hDf, fun h ↦ h.congr_ae hf.symm hDf.symm⟩

omit [CompleteSpace F] in
/-- A weak derivative on `Ω` is a weak derivative on every smaller open set. -/
theorem HasWeakLineDeriv.mono (h : HasWeakLineDeriv μ Ω f v g) (hΩ : Ω' ≤ Ω) :
    HasWeakLineDeriv μ Ω' f v g := by
  refine ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, fun φ ↦ ?_⟩
  have := h.integral_fderiv_smul_eq ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩
  rw [setIntegral_fderiv_testFunction_smul_eq_integral, setIntegral_testFunction_smul_eq_integral]
  exact this

/-- A weak differential on `Ω` is a weak differential on every smaller open set. -/
theorem HasWeakFDeriv.mono (h : HasWeakFDeriv μ Ω f Df) (hΩ : Ω' ≤ Ω) :
    HasWeakFDeriv μ Ω' f Df :=
  ⟨h.1.mono_set hΩ, fun v ↦ (h.2 v).mono hΩ⟩

end Congr

/-! ### Postcomposition with a continuous linear map -/

section Comp

variable [OpensMeasurableSpace E]

/-- If `g` is a weak derivative of `f` along `v`, then `A ∘ g` is a weak derivative of `A ∘ f`
along `v` for every continuous linear map `A`. -/
theorem HasWeakLineDeriv.continuousLinearMap_comp (A : F →L[ℝ] G)
    (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x ↦ A (f x)) v (fun x ↦ A (g x)) :=
  ⟨A.locallyIntegrableOn_comp h.1, A.locallyIntegrableOn_comp h.2.1, fun φ ↦ by
    simp only [← A.map_smul]
    rw [A.integral_comp_comm (integrable_fderiv_testFunction_smul φ v h.1).integrableOn,
      A.integral_comp_comm (TestFunction.integrable_smul φ h.2.1).integrableOn, h.2.2 φ,
      map_neg]⟩

/-- If `Df` is a weak differential of `f`, then `A ∘ Df` is a weak differential of `A ∘ f` for every
continuous linear map `A`. -/
theorem HasWeakFDeriv.continuousLinearMap_comp (A : F →L[ℝ] G) (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x ↦ A (f x)) (fun x ↦ A.comp (Df x)) :=
  ⟨(ContinuousLinearMap.compL ℝ E F G A).locallyIntegrableOn_comp h.1,
    fun v ↦ (h.2 v).continuousLinearMap_comp A⟩

end Comp

/-! ### Product rule with a smooth function -/

section ProductRule

variable [OpensMeasurableSpace E] [FiniteDimensional ℝ E]

/-- If `c` is continuous on the open set `s` and `f` is locally integrable on `s`, then so is
`x ↦ B (c x) (f x)` for every continuous bilinear map `B`. -/
theorem locallyIntegrableOn_bilin_of_continuousOn {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {c : E → F₁} {f : E → F₂} {s : Set E}
    (hs : IsOpen s) (hc : ContinuousOn c s) (hf : LocallyIntegrableOn f s μ) :
    LocallyIntegrableOn (fun x ↦ B (c x) (f x)) s μ := by
  rw [locallyIntegrableOn_iff hs.isLocallyClosed] at hf ⊢
  intro k hks hk
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hc.mono hks)
  have hfk := hf k hks hk
  refine Integrable.mono' (hfk.norm.const_mul (‖B‖ * C)) ?_ ?_
  · exact B.aestronglyMeasurable_comp₂ ((hc.mono hks).aestronglyMeasurable hk.measurableSet)
      hfk.1
  · refine ae_restrict_of_forall_mem hk.measurableSet fun x hx ↦ ?_
    calc ‖B (c x) (f x)‖ ≤ ‖B‖ * ‖c x‖ * ‖f x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * C * ‖f x‖ := by gcongr; exact hC x hx

variable {ψ : E → ℝ}

omit [CompleteSpace F] in
/-- **Product rule** for a weak derivative and a function `ψ` smooth on `Ω`:
`∂_v (ψ • f) = ψ • ∂_v f + (∂_v ψ) • f` weakly on `Ω`. -/
theorem HasWeakLineDeriv.contDiffOn_smul (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x ↦ ψ x • f x) v (fun x ↦ ψ x • g x + fderiv ℝ ψ x v • f x) := by
  have hdψ : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ ψ x v) Ω :=
    (hψ.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  refine ⟨h.1.continuousOn_smul hs hψ.continuousOn,
    (h.2.1.continuousOn_smul hs hψ.continuousOn).add (h.1.continuousOn_smul hs hdψ.continuousOn),
    fun φ ↦ ?_⟩
  set χ := testFunctionMul φ hψ
  set ρ := testFunctionMul φ hdψ
  have e1 : (fun x ↦ fderiv ℝ φ x v • ψ x • f x) =
      fun x ↦ fderiv ℝ χ x v • f x - ρ x • f x := by
    ext x
    rw [fderiv_testFunctionMul_apply, testFunctionMul_apply, ← sub_smul, smul_smul]
    simp
  have e2 : (fun x ↦ φ x • (ψ x • g x + fderiv ℝ ψ x v • f x)) =
      fun x ↦ χ x • g x + ρ x • f x := by
    ext x
    simp only [testFunctionMul_apply, smul_add, smul_smul, χ, ρ]
  rw [e1, e2, integral_sub (integrable_fderiv_testFunction_smul χ v h.1).integrableOn
      (TestFunction.integrable_smul ρ h.1).integrableOn,
    integral_add (TestFunction.integrable_smul χ h.2.1).integrableOn
      (TestFunction.integrable_smul ρ h.1).integrableOn, h.2.2 χ, neg_add, sub_eq_add_neg]

omit [CompleteSpace F] in
/-- **Product rule** for a weak derivative and a smooth function `ψ`. -/
theorem HasWeakLineDeriv.contDiff_smul (hψ : ContDiff ℝ ∞ ψ) (h : HasWeakLineDeriv μ Ω f v g) :
    HasWeakLineDeriv μ Ω (fun x ↦ ψ x • f x) v (fun x ↦ ψ x • g x + fderiv ℝ ψ x v • f x) :=
  h.contDiffOn_smul hψ.contDiffOn

/-- **Product rule** for a weak differential and a function `ψ` smooth on `Ω`:
`D (ψ • f) = ψ • Df + Dψ ⊗ f` weakly on `Ω`. -/
theorem HasWeakFDeriv.contDiffOn_smul (hψ : ContDiffOn ℝ ∞ ψ Ω) (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x ↦ ψ x • f x)
      (fun x ↦ ψ x • Df x + (fderiv ℝ ψ x).smulRight (f x)) := by
  have hs : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  refine ⟨LocallyIntegrableOn.add (ε'' := E →L[ℝ] F) (h.1.continuousOn_smul hs hψ.continuousOn)
    (locallyIntegrableOn_bilin_of_continuousOn (StrongDual.smulRightL ℝ E F) Ω.isOpen
      (hψ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)) h.locallyIntegrableOn),
    fun v ↦ ?_⟩
  simpa using (h.2 v).contDiffOn_smul hψ

/-- **Product rule** for a weak differential and a smooth function `ψ`. -/
theorem HasWeakFDeriv.contDiff_smul (hψ : ContDiff ℝ ∞ ψ) (h : HasWeakFDeriv μ Ω f Df) :
    HasWeakFDeriv μ Ω (fun x ↦ ψ x • f x)
      (fun x ↦ ψ x • Df x + (fderiv ℝ ψ x).smulRight (f x)) :=
  h.contDiffOn_smul hψ.contDiffOn

end ProductRule

/-! ### Constants -/

section Const

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- Constants have weak differential `0`. -/
theorem hasWeakFDeriv_const (c : F) : HasWeakFDeriv μ Ω (fun _ ↦ c) 0 := by
  have h := hasWeakFDeriv_of_contDiff (μ := μ) (Ω := Ω) (contDiff_const (c := c))
  convert h using 1
  ext1 x
  simp

end Const

/-! ### Local integrability under a domination -/

section Domination

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- If `‖g‖ ≤ a + b ‖f‖` on `Ω` for `f` locally integrable on `Ω` and `g` a.e. strongly measurable,
then `g` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_of_norm_le_add [IsLocallyFiniteMeasure μ] {F H : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup H] {f : E → F} {g : E → H}
    (hf : LocallyIntegrableOn f Ω μ) (hg : AEStronglyMeasurable g (μ.restrict Ω)) (a b : ℝ)
    (h : ∀ x, ‖g x‖ ≤ a + b * ‖f x‖) : LocallyIntegrableOn g Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed] at hf ⊢
  intro K hKΩ hK
  refine Integrable.mono' ((integrableOn_const hK.measure_lt_top.ne).add
    ((hf K hKΩ hK).norm.const_mul b)) (hg.mono_measure (Measure.restrict_mono hKΩ le_rfl))
    (Eventually.of_forall fun x ↦ h x)

end Domination

/-! ### A closure criterion for weak differentials -/

section Closure

/-- **Pairings and `L¹(K)` convergence**: pairing with a bounded function `ψ` vanishing off `K` is
continuous for `L¹(K)` convergence: if `f i → f₀` in `L¹(K)`, then
`∫ ψ • f i → ∫ ψ • f₀`. `K` need not be measurable. -/
theorem tendsto_integral_smul_of_tendsto_lintegral {α : Type*} {m : MeasurableSpace α}
    {ν : Measure α} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ψ : α → ℝ} {K : Set α}
    (hψK : ∀ x ∉ K, ψ x = 0) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) {ι : Type*} {l : Filter ι}
    {f : ι → α → H} {f₀ : α → H} (hf₀ : AEStronglyMeasurable (fun x ↦ ψ x • f₀ x) ν)
    (hf : ∀ᶠ i in l, Integrable (fun x ↦ ψ x • f i x) ν)
    (h : Tendsto (fun i ↦ ∫⁻ x in K, ‖f i x - f₀ x‖ₑ ∂ν) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, ψ x • f i x ∂ν) l (𝓝 (∫ x, ψ x • f₀ x ∂ν)) := by
  refine tendsto_integral_of_L1 _ hf₀ hf ?_
  have hlim := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := B)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  have hsupp : (Function.support fun x ↦ ‖ψ x • f i x - ψ x • f₀ x‖ₑ) ⊆ K := fun x hx ↦ by
    by_contra hxK
    exact hx (by simp [hψK x hxK])
  calc ∫⁻ x, ‖ψ x • f i x - ψ x • f₀ x‖ₑ ∂ν = ∫⁻ x in K, ‖ψ x • f i x - ψ x • f₀ x‖ₑ ∂ν :=
        (setLIntegral_eq_of_support_subset hsupp).symm
    _ ≤ ∫⁻ x in K, ENNReal.ofReal B * ‖f i x - f₀ x‖ₑ ∂ν := lintegral_mono fun x ↦ by
        rw [← smul_sub, eNorm_smul, ← ofReal_norm]
        gcongr
        exact hB x
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Closure criterion for weak differentials**: let `f` and `Df` be locally integrable on `Ω`.
If near every compact `K ⊆ Ω` (on an open `W ⊇ K`) there are functions `gₙ` with weak
differentials `Dgₙ` such that `gₙ → f` and `Dgₙ → Df` in `L¹(K)`, then `Df` is a weak differential
of `f` on `Ω`. -/
theorem hasWeakFDeriv_of_tendsto_lintegral [OpensMeasurableSpace E] {Ω : Opens E} {f : E → G}
    {Df : E → E →L[ℝ] G} (hf : LocallyIntegrableOn f Ω μ) (hDf : LocallyIntegrableOn Df Ω μ)
    (happrox : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ (W : Opens E) (g : ℕ → E → G)
      (Dg : ℕ → E → E →L[ℝ] G), K ⊆ W ∧ (∀ᶠ n in atTop, HasWeakFDeriv μ W (g n) (Dg n)) ∧
        Tendsto (fun n ↦ ∫⁻ x in K, ‖g n x - f x‖ₑ ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫⁻ x in K, ‖Dg n x - Df x‖ₑ ∂μ) atTop (𝓝 0)) :
    HasWeakFDeriv μ Ω f Df := by
  refine ⟨hDf, fun v ↦ ?_⟩
  have hDfv : LocallyIntegrableOn (fun x ↦ Df x v) Ω μ :=
    (ContinuousLinearMap.apply ℝ G v).locallyIntegrableOn_comp hDf
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨hf, hDfv, fun ψ ↦ ?_⟩
  set K := tsupport ψ
  obtain ⟨W, g, Dg, hKW, hg, hgf, hDg⟩ := happrox K ψ.hasCompactSupport ψ.tsupport_subset
  let ψW : 𝓓(W, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hKW⟩
  have hψK : ∀ x ∉ K, ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hdψK : ∀ x ∉ K, fderiv ℝ ψ x v = 0 := fun x hx ↦ by
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]
  obtain ⟨B, hB⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨B', hB'⟩ := (((ψ.contDiff.continuous_fderiv (by simp)).clm_apply
    continuous_const : Continuous fun x ↦ fderiv ℝ ψ x v)).bounded_above_of_compact_support
    (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  have hL1 : Tendsto (fun n ↦ ∫ x, fderiv ℝ ψ x v • g n x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x v • f x ∂μ)) :=
    tendsto_integral_smul_of_tendsto_lintegral hdψK hB'
      (integrable_fderiv_testFunction_smul ψ v hf).1
      (hg.mono fun n hn ↦ integrable_fderiv_testFunction_smul ψW v hn.locallyIntegrableOn) hgf
  have hDgv : Tendsto (fun n ↦ ∫⁻ x in K, ‖Dg n x v - Df x v‖ₑ ∂μ) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul hDg (Or.inr (eNorm_ne_top (x := v)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← sub_apply, mul_comm]
    exact ContinuousLinearMap.le_opENorm _ _
  have hL2 : Tendsto (fun n ↦ ∫ x, ψ x • Dg n x v ∂μ) atTop (𝓝 (∫ x, ψ x • Df x v ∂μ)) :=
    tendsto_integral_smul_of_tendsto_lintegral hψK hB (TestFunction.integrable_smul ψ hDfv).1
      (hg.mono fun n hn ↦ TestFunction.integrable_smul ψW
        ((hn.hasWeakLineDeriv v).locallyIntegrableOn_deriv)) hDgv
  refine tendsto_nhds_unique hL1 (hL2.neg.congr' ?_)
  filter_upwards [hg] with n hn
  exact ((hn.hasWeakLineDeriv v).integral_fderiv_smul_eq ψW).symm

/-- The closure criterion `hasWeakFDeriv_of_tendsto_lintegral` in terms of `L¹` norms. -/
theorem hasWeakFDeriv_of_tendsto_eLpNorm_one [OpensMeasurableSpace E] {Ω : Opens E} {f : E → G}
    {Df : E → E →L[ℝ] G}
    (hf : LocallyIntegrableOn f Ω μ) (hDf : LocallyIntegrableOn Df Ω μ)
    (happrox : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ (W : Opens E) (g : ℕ → E → G)
      (Dg : ℕ → E → E →L[ℝ] G), K ⊆ W ∧ (∀ᶠ n in atTop, HasWeakFDeriv μ W (g n) (Dg n)) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - f x) 1 (μ.restrict K)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ Dg n x - Df x) 1 (μ.restrict K)) atTop (𝓝 0)) :
    HasWeakFDeriv μ Ω f Df := by
  refine hasWeakFDeriv_of_tendsto_lintegral hf hDf fun K hK hKΩ ↦ ?_
  obtain ⟨W, g, Dg, h1, h2, h3, h4⟩ := happrox K hK hKΩ
  exact ⟨W, g, Dg, h1, h2, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun _ ↦ zero_le) fun _ ↦ lintegral_eNorm_le_eLpNorm_one,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
      fun _ ↦ lintegral_eNorm_le_eLpNorm_one⟩

end Closure

end PDEResLib
