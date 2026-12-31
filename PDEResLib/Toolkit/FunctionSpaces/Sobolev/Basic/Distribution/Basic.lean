import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import Mathlib.Analysis.Distribution.Distribution

/-!
# Locally integrable functions as distributions

A function `f : E → F` which is locally integrable on an open set `Ω` defines the
`F`-valued distribution `T_f ∈ 𝓓'(Ω, F)`, `T_f φ = ∫_Ω φ • f ∂μ`. This file introduces this
distribution, shows that it determines `f` up to `μ`-a.e. equality on `Ω`, and that the weak
derivatives `PDEResLib.HasWeakLineDeriv`, `PDEResLib.HasWeakFDeriv` of `Sobolev/Basic/Defs.lean`
are exactly Mathlib's distributional derivatives (`Distribution.lineDerivCLM`) of `T_f` which are
again given by locally integrable functions.

## Main definitions

* `PDEResLib.toDistribution μ Ω f : 𝓓'^{n}(Ω, F)`: the distribution `φ ↦ ∫_Ω φ • f ∂μ` of order
  at most `n` defined by `f` (the zero distribution if `f` is not locally integrable on `Ω`).

## Main results

* `PDEResLib.toDistribution_apply`: `T_f φ = ∫_Ω φ • f ∂μ` for `f` locally integrable on `Ω`.
* `PDEResLib.norm_toDistribution_apply_le`: the estimate `‖T_f φ‖ ≤ C ∫_K ‖f‖ ∂μ` when
  `tsupport φ ⊆ K` and `|φ| ≤ C`, which underlies the continuity of `T_f`.
* Linearity: `PDEResLib.toDistribution_add`, `toDistribution_smul`, `toDistribution_neg`,
  `toDistribution_sub`, `toDistribution_zero`, and compatibility with `Distribution.mapCLM`
  (`PDEResLib.mapCLM_toDistribution`).
* `PDEResLib.toDistribution_inj`: for `f`, `g` locally integrable on `Ω`, `T_f = T_g` if and only
  if `f = g` `μ`-a.e. on `Ω` (the fundamental lemma of the calculus of variations).
* `PDEResLib.hasWeakLineDeriv_iff_lineDerivCLM_eq`: `g` is a weak derivative of `f` along `v` if
  and only if `f`, `g` are locally integrable on `Ω` and `∂_v T_f = T_g` in `𝓓'(Ω, F)`;
  `PDEResLib.hasWeakFDeriv_iff_lineDerivCLM_eq` is the version for weak differentials.
* `PDEResLib.exists_hasWeakLineDeriv_iff`, `PDEResLib.exists_hasWeakFDeriv_iff`: for `f` locally
  integrable on `Ω`, `f` has a weak derivative along `v` (resp. a weak differential) if and only if
  the distributional derivative `∂_v T_f` (resp. every `∂_v T_f`) is given by a locally
  integrable function.

## Implementation notes

* The distribution `T_f` is Mathlib's `TestFunction.integralAgainstBilinCLM` for the bilinear map
  `(c, y) ↦ c • y`. Its continuity on the LF space `𝓓^{n}(Ω, ℝ)` is obtained there from the
  universal property of the inductive limit topology (`TestFunction.limitCLM`, built on
  `TestFunction.continuous_iff_continuous_comp`): on each `𝓓^{n}_K(E, ℝ)` with `K ⊆ Ω` compact,
  the map is bounded by `(∫_K ‖f‖ ∂μ) · sup ‖φ‖`
  (`ContDiffMapSupportedIn.norm_integralAgainstBilinLM_le`).
* `toDistribution` is a total function with junk value `0` when `f` is not locally integrable on
  `Ω`, so that it can be used freely in equations; every result characterizing it assumes local
  integrability.
* No assumption is made on the measure `μ`: local integrability of `f` on `Ω` is all that is used.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set
open scoped LineDeriv

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} {Ω : Opens E} {n : ℕ∞} {f g : E → F} {v : E} {Df : E → E →L[ℝ] F}

/-! ### The distribution defined by a locally integrable function -/

variable (μ Ω) in
/-- The **distribution `T_f ∈ 𝓓'^{n}(Ω, F)` defined by a function `f` locally integrable on `Ω`**:
`T_f φ = ∫_Ω φ • f ∂μ`. If `f` is not locally integrable on `Ω`, this is the zero distribution
(a junk value). -/
def toDistribution (f : E → F) : 𝓓'^{n}(Ω, F) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ f

/-- The value of `T_f` on a test function, as an integral over the whole space. -/
theorem toDistribution_apply_eq_integral (hf : LocallyIntegrableOn f Ω μ)
    (φ : 𝓓^{n}(Ω, ℝ)) : toDistribution μ Ω f φ = ∫ x, φ x • f x ∂μ :=
  TestFunction.integralAgainstBilinCLM_eq_integral hf

/-- The value of `T_f` on a test function: `T_f φ = ∫_Ω φ • f ∂μ`. -/
theorem toDistribution_apply (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓^{n}(Ω, ℝ)) :
    toDistribution μ Ω f φ = ∫ x in Ω, φ x • f x ∂μ := by
  rw [toDistribution_apply_eq_integral hf, setIntegral_testFunction_smul_eq_integral]

/-- The junk value: `T_f = 0` if `f` is not locally integrable on `Ω`. -/
theorem toDistribution_of_not_locallyIntegrableOn (hf : ¬LocallyIntegrableOn f Ω μ) :
    (toDistribution μ Ω f : 𝓓'^{n}(Ω, F)) = 0 :=
  TestFunction.integralAgainstBilinCLM_eq_zero hf

/-- The estimate behind the continuity of `T_f`: if `tsupport φ ⊆ K`, `f` is integrable on `K` and
`|φ| ≤ C`, then `‖T_f φ‖ ≤ C ∫_K ‖f‖ ∂μ`. -/
theorem norm_toDistribution_apply_le (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓^{n}(Ω, ℝ))
    {K : Set E} (hK : tsupport φ ⊆ K) (hfK : IntegrableOn f K μ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    ‖toDistribution μ Ω f φ‖ ≤ C * ∫ x in K, ‖f x‖ ∂μ := by
  rw [toDistribution_apply_eq_integral hf, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hK h), zero_smul],
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfK.norm.const_mul C) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-! ### Linearity -/

/-- `T_f` only depends on the a.e. class of `f` on `Ω`. -/
theorem toDistribution_congr_ae {f₁ f₂ : E → F} (h : f₁ =ᵐ[μ.restrict Ω] f₂) :
    (toDistribution μ Ω f₁ : 𝓓'^{n}(Ω, F)) = toDistribution μ Ω f₂ := by
  by_cases hf₁ : LocallyIntegrableOn f₁ Ω μ
  · have hf₂ := hf₁.congr h
    ext φ
    rw [toDistribution_apply hf₁, toDistribution_apply hf₂]
    exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  · rw [toDistribution_of_not_locallyIntegrableOn hf₁,
      toDistribution_of_not_locallyIntegrableOn fun hf₂ ↦ hf₁ (hf₂.congr h.symm)]

/-- The zero function defines the zero distribution. -/
@[simp]
theorem toDistribution_zero : (toDistribution μ Ω (0 : E → F) : 𝓓'^{n}(Ω, F)) = 0 := by
  ext φ
  rw [toDistribution_apply (f := (0 : E → F)) (integrableOn_zero.locallyIntegrableOn)]
  simp

/-- `f ↦ T_f` is additive on functions locally integrable on `Ω`. -/
theorem toDistribution_add {f₁ f₂ : E → F} (hf₁ : LocallyIntegrableOn f₁ Ω μ)
    (hf₂ : LocallyIntegrableOn f₂ Ω μ) :
    (toDistribution μ Ω (f₁ + f₂) : 𝓓'^{n}(Ω, F)) =
      toDistribution μ Ω f₁ + toDistribution μ Ω f₂ := by
  ext φ
  rw [add_apply, toDistribution_apply_eq_integral (hf₁.add hf₂),
    toDistribution_apply_eq_integral hf₁, toDistribution_apply_eq_integral hf₂,
    ← integral_add (TestFunction.integrable_smul φ hf₁) (TestFunction.integrable_smul φ hf₂)]
  simp only [Pi.add_apply, smul_add]

/-- `f ↦ T_f` commutes with multiplication by scalars (for all `f`, since `c • f` is locally
integrable if and only if `f` is, when `c ≠ 0`). -/
@[simp]
theorem toDistribution_smul (c : ℝ) (f : E → F) :
    (toDistribution μ Ω (c • f) : 𝓓'^{n}(Ω, F)) = c • toDistribution μ Ω f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : LocallyIntegrableOn f Ω μ
  · ext φ
    rw [smul_apply, toDistribution_apply_eq_integral (hf.smul c),
      toDistribution_apply_eq_integral hf, ← integral_smul]
    simp only [Pi.smul_apply, smul_comm (φ _) c]
  · rw [toDistribution_of_not_locallyIntegrableOn hf, toDistribution_of_not_locallyIntegrableOn,
      smul_zero]
    rwa [locallyIntegrableOn_smul_iff, or_iff_right hc]

/-- `f ↦ T_f` commutes with negation. -/
@[simp]
theorem toDistribution_neg (f : E → F) :
    (toDistribution μ Ω (-f) : 𝓓'^{n}(Ω, F)) = -toDistribution μ Ω f := by
  simpa using toDistribution_smul (μ := μ) (Ω := Ω) (n := n) (-1) f

/-- `f ↦ T_f` is subtractive on functions locally integrable on `Ω`. -/
theorem toDistribution_sub {f₁ f₂ : E → F} (hf₁ : LocallyIntegrableOn f₁ Ω μ)
    (hf₂ : LocallyIntegrableOn f₂ Ω μ) :
    (toDistribution μ Ω (f₁ - f₂) : 𝓓'^{n}(Ω, F)) =
      toDistribution μ Ω f₁ - toDistribution μ Ω f₂ := by
  rw [sub_eq_add_neg, toDistribution_add hf₁ hf₂.neg, toDistribution_neg, sub_eq_add_neg]

/-- `Distribution.mapCLM A` acts on `T_f` by applying `A` pointwise to `f`. -/
theorem mapCLM_toDistribution [CompleteSpace F] [CompleteSpace G] (A : F →L[ℝ] G)
    (hf : LocallyIntegrableOn f Ω μ) :
    Distribution.mapCLM A (toDistribution μ Ω f : 𝓓'^{n}(Ω, F)) =
      toDistribution μ Ω (fun x ↦ A (f x)) := by
  ext φ
  rw [Distribution.mapCLM_apply, toDistribution_apply_eq_integral hf,
    toDistribution_apply_eq_integral (f := fun x ↦ A (f x)) (A.locallyIntegrableOn_comp hf),
    ← A.integral_comp_comm (TestFunction.integrable_smul φ hf)]
  simp only [map_smul]

/-! ### Injectivity -/

section Injectivity

variable [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]

/-- **Injectivity of `f ↦ T_f`**: for `f`, `g` locally integrable on `Ω`, `T_f = T_g` in
`𝓓'^{n}(Ω, F)` if and only if `f = g` `μ`-a.e. on `Ω`. -/
theorem toDistribution_inj (hf : LocallyIntegrableOn f Ω μ) (hg : LocallyIntegrableOn g Ω μ) :
    (toDistribution μ Ω f : 𝓓'^{n}(Ω, F)) = toDistribution μ Ω g ↔ f =ᵐ[μ.restrict Ω] g := by
  refine ⟨fun h ↦ ae_eq_of_integral_testFunction_smul_eq hf hg fun φ ↦ ?_,
    toDistribution_congr_ae⟩
  let ψ : 𝓓^{n}(Ω, ℝ) := ⟨φ, φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top), φ.hasCompactSupport,
    φ.tsupport_subset⟩
  have := DFunLike.congr_fun h ψ
  rwa [toDistribution_apply hf, toDistribution_apply hg] at this

/-- For `f` locally integrable on `Ω`, `T_f = 0` if and only if `f = 0` `μ`-a.e. on `Ω`. -/
theorem toDistribution_eq_zero_iff (hf : LocallyIntegrableOn f Ω μ) :
    (toDistribution μ Ω f : 𝓓'^{n}(Ω, F)) = 0 ↔ f =ᵐ[μ.restrict Ω] 0 := by
  rw [← toDistribution_inj (g := 0) hf integrableOn_zero.locallyIntegrableOn, toDistribution_zero]

end Injectivity

/-! ### Weak derivatives are distributional derivatives -/

section WeakDeriv

/-- The distributional derivative of `T_f` along `v`, evaluated on a test function:
`(∂_v T_f) φ = -∫_Ω (∂_v φ) • f ∂μ`. -/
theorem lineDerivCLM_toDistribution_apply (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓(Ω, ℝ)) :
    Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) φ =
      -∫ x in Ω, fderiv ℝ φ x v • f x ∂μ := by
  rw [Distribution.lineDerivCLM_apply, toDistribution_apply hf]
  simp only [← TestFunction.lineDerivOp_eq_lineDerivCLM, testFunction_lineDerivOp_apply]

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- **Weak derivatives are distributional derivatives**: `g` is a weak derivative of `f` along `v`
on `Ω` if and only if `f` and `g` are locally integrable on `Ω` and the distributional derivative
of `T_f` along `v` is `T_g`. -/
theorem hasWeakLineDeriv_iff_lineDerivCLM_eq :
    HasWeakLineDeriv μ Ω f v g ↔ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) =
        (toDistribution μ Ω g : 𝓓'(Ω, F)) := by
  refine and_congr_right fun hf ↦ and_congr_right fun hg ↦ ⟨fun h ↦ ?_, fun h φ ↦ ?_⟩
  · ext φ
    rw [lineDerivCLM_toDistribution_apply hf, toDistribution_apply hg, h φ, neg_neg]
  · have := DFunLike.congr_fun h φ
    rw [lineDerivCLM_toDistribution_apply hf, toDistribution_apply hg] at this
    rw [← this, neg_neg]

omit [CompleteSpace F] in
/-- `hasWeakLineDeriv_iff_lineDerivCLM_eq` with the notation `∂_{v}` for the derivative of a
distribution. -/
theorem hasWeakLineDeriv_iff_lineDerivOp_eq :
    HasWeakLineDeriv μ Ω f v g ↔ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      ∂_{v} (toDistribution μ Ω f : 𝓓'(Ω, F)) = (toDistribution μ Ω g : 𝓓'(Ω, F)) :=
  hasWeakLineDeriv_iff_lineDerivCLM_eq

omit [CompleteSpace F] in
/-- If `g` is a weak derivative of `f` along `v`, then `∂_v T_f = T_g`. -/
theorem HasWeakLineDeriv.lineDerivCLM_toDistribution (h : HasWeakLineDeriv μ Ω f v g) :
    Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) =
        (toDistribution μ Ω g : 𝓓'(Ω, F)) :=
  (hasWeakLineDeriv_iff_lineDerivCLM_eq.1 h).2.2

/-- **Weak differentials are distributional derivatives**: `Df` is a weak differential of `f` on
`Ω` if and only if `f` and `Df` are locally integrable on `Ω` and, for every direction `v`, the
distributional derivative of `T_f` along `v` is `T_{Df · v}`. -/
theorem hasWeakFDeriv_iff_lineDerivCLM_eq :
    HasWeakFDeriv μ Ω f Df ↔ LocallyIntegrableOn f Ω μ ∧ LocallyIntegrableOn Df Ω μ ∧
      ∀ v, Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) =
        (toDistribution μ Ω (fun x ↦ Df x v) : 𝓓'(Ω, F)) :=
  ⟨fun h ↦ ⟨h.locallyIntegrableOn, h.1, fun v ↦ (h.2 v).lineDerivCLM_toDistribution⟩,
    fun ⟨hf, hDf, h⟩ ↦ ⟨hDf, fun v ↦ hasWeakLineDeriv_iff_lineDerivCLM_eq.2
      ⟨hf, (ContinuousLinearMap.apply ℝ F v).locallyIntegrableOn_comp hDf, h v⟩⟩⟩

/-- If `Df` is a weak differential of `f`, then `∂_v T_f = T_{Df · v}` for every `v`. -/
theorem HasWeakFDeriv.lineDerivCLM_toDistribution (h : HasWeakFDeriv μ Ω f Df) (v : E) :
    Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) =
      (toDistribution μ Ω (fun x ↦ Df x v) : 𝓓'(Ω, F)) :=
  (h.2 v).lineDerivCLM_toDistribution

omit [CompleteSpace F] in
/-- A function `f` locally integrable on `Ω` has a weak derivative along `v` if and only if the
distributional derivative `∂_v T_f` is given by a function locally integrable on `Ω`. -/
theorem exists_hasWeakLineDeriv_iff (hf : LocallyIntegrableOn f Ω μ) :
    (∃ g, HasWeakLineDeriv μ Ω f v g) ↔ ∃ g : E → F, LocallyIntegrableOn g Ω μ ∧
      Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) =
        (toDistribution μ Ω g : 𝓓'(Ω, F)) :=
  exists_congr fun _ ↦ hasWeakLineDeriv_iff_lineDerivCLM_eq.trans (and_iff_right hf)

/-- In finite dimension, `f` has a weak differential on `Ω` as soon as it has a weak derivative
along every direction: the weak derivatives along a basis assemble into a weak differential. -/
theorem exists_hasWeakFDeriv_iff_forall_exists_hasWeakLineDeriv [FiniteDimensional ℝ E] :
    (∃ Df, HasWeakFDeriv μ Ω f Df) ↔ ∀ v, ∃ g, HasWeakLineDeriv μ Ω f v g := by
  refine ⟨fun ⟨Df, h⟩ v ↦ ⟨_, h.hasWeakLineDeriv v⟩, fun h ↦ ?_⟩
  choose g hg using h
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → StrongDual ℝ E := fun i ↦
    LinearMap.toContinuousLinearMap (b.coord i)
  let Df : E → E →L[ℝ] F := fun x ↦ ∑ i, (c i).smulRight (g (b i) x)
  have hDf : ∀ x j, Df x (b j) = g (b j) x := fun x j ↦ by
    simp [Df, c, Module.Basis.coord_apply, Finsupp.single_apply]
  refine ⟨Df, (hasWeakFDeriv_iff_basis b).2 ⟨(hg 0).1, ?_, fun j ↦ ?_⟩⟩
  · have : Df = ∑ i, fun x ↦ StrongDual.smulRightL ℝ E F (c i) (g (b i) x) := by
      ext x : 1
      simp [Df]
    rw [this]
    exact Finset.sum_induction _ (fun D ↦ LocallyIntegrableOn D Ω μ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (by exact integrableOn_zero.locallyIntegrableOn) fun i _ ↦
        (StrongDual.smulRightL ℝ E F (c i)).locallyIntegrableOn_comp (hg (b i)).2.1
  · simpa only [hDf] using hg (b j)

/-- **Weak differentiability is distributional differentiability with locally integrable
derivatives**: in finite dimension, a function `f` locally integrable on `Ω` has a weak
differential if and only if each distributional derivative `∂_v T_f` is given by a function
locally integrable on `Ω`. -/
theorem exists_hasWeakFDeriv_iff [FiniteDimensional ℝ E] (hf : LocallyIntegrableOn f Ω μ) :
    (∃ Df, HasWeakFDeriv μ Ω f Df) ↔ ∀ v, ∃ g : E → F, LocallyIntegrableOn g Ω μ ∧
      Distribution.lineDerivCLM v (toDistribution μ Ω f : 𝓓'(Ω, F)) =
        (toDistribution μ Ω g : 𝓓'(Ω, F)) := by
  rw [exists_hasWeakFDeriv_iff_forall_exists_hasWeakLineDeriv]
  exact forall_congr' fun _ ↦ exists_hasWeakLineDeriv_iff hf

end WeakDeriv

end PDEResLib
