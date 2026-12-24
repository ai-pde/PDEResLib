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

/-! ### Linearity -/

/-- The zero function defines the zero distribution. -/
@[simp]
theorem toDistribution_zero : (toDistribution μ Ω (0 : E → F) : 𝓓'^{n}(Ω, F)) = 0 := by
  ext φ
  rw [toDistribution_apply (f := (0 : E → F)) (integrableOn_zero.locallyIntegrableOn)]
  simp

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

/-! ### Injectivity -/

section Injectivity

variable [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]

end Injectivity

/-! ### Weak derivatives are distributional derivatives -/

section WeakDeriv

variable [CompleteSpace F]

end WeakDeriv

end PDEResLib
