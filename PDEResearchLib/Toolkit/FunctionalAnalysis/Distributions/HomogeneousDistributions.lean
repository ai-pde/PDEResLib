import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.WeakDerivatives.AbsWeakDerivative1D
import PDEResearchLib.Toolkit.FunctionalAnalysis.Contrib.B94.Distributions
import PDEResearchLib.Toolkit.FunctionalAnalysis.HomogeneousDistributions.Library.HomogeneousDistributions
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.Contrib.B278.Ref.WaveUniquenessRef

/-!
# Homogeneous distributions

Distributions on a finite-dimensional real normed space `V` are modelled as linear functionals on
the test functions `C_c^∞(V)` (`TestFn V`). We define the pullback under dilations
`⟨F ∘ S_r, φ⟩ = r^{−d} ⟨F, φ(·/r)⟩` (`d = dim V`), homogeneity of degree `λ`
(`F ∘ S_r = r^λ F` for all `r > 0`), the Dirac mass (homogeneous of degree `−d`), directional
distributional derivatives (lowering the degree by one), the distribution of a locally integrable
function, and the counterexample `T = (1_{(0,∞)} log x)'` on `ℝ`: `T ∘ S_r = r⁻¹T + r⁻¹ log r δ₀`,
so `T` is not homogeneous although it equals `1_{(0,∞)}(x)/x` away from the origin.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Distrib

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Test functions `C_c^∞(V)`. -/
def TestFn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (V → ℝ) :=
  toolkit_formula% (_root_.GraduateBatchB278.Library.Distrib.TestFn V) presenting {
    carrier := {φ | HasCompactSupport φ ∧ ContDiff ℝ ∞ φ}
    zero_mem' := ⟨HasCompactSupport.zero, contDiff_zero_fun⟩
    add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    smul_mem' a f hf := ⟨hf.1.smul_left, contDiff_const.smul hf.2⟩ }

/-- Elements of `TestFn V` can be evaluated as functions of type `V → ℝ`. -/
instance : CoeFun (TestFn V) (fun _ => V → ℝ) :=
  @_root_.GraduateBatchB278.Library.Distrib.instCoeFunSubtypeForallRealMemSubmoduleTestFn V _ _

/-- Distributions: linear functionals on test functions (continuity is not needed for the
algebraic theory of homogeneity). -/
abbrev Dist (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  toolkit_formula% (_root_.GraduateBatchB278.Library.Distrib.Dist V) presenting (
    TestFn V →ₗ[ℝ] ℝ)

/-- Dilation of a test function: `φ ↦ φ(·/r)`. -/
theorem dilate_mem {r : ℝ} (hr : r ≠ 0) {φ : V → ℝ} (hφ : φ ∈ TestFn V) :
    (fun x => φ (r⁻¹ • x)) ∈ TestFn V :=
  _root_.GraduateBatchB278.Library.Distrib.dilate_mem hr hφ

/-- The dilation operator on test functions, `(dilateTest r φ)(x) = φ(x/r)`. -/
noncomputable def dilateTest (r : ℝ) (hr : r ≠ 0) : TestFn V →ₗ[ℝ] TestFn V :=
  toolkit_formula% (_root_.GraduateBatchB278.Library.Distrib.dilateTest r hr) presenting {
    toFun φ := ⟨fun x => φ.1 (r⁻¹ • x), dilate_mem hr φ.2⟩
    map_add' φ ψ := by ext x; simp
    map_smul' a φ := by ext x; simp }

/-- If `r ≠ 0`, then `(dilateTest r hr φ : V → ℝ) x` equals `φ (r⁻¹ • x)`. -/
@[simp] theorem dilateTest_apply (r : ℝ) (hr : r ≠ 0) (φ : TestFn V) (x : V) :
    (dilateTest r hr φ : V → ℝ) x = φ (r⁻¹ • x) :=
  _root_.GraduateBatchB278.Library.Distrib.dilateTest_apply r hr φ x

/-- **Pullback of a distribution under the dilation `S_r(x) = rx`**:
`⟨F ∘ S_r, φ⟩ = r^{−d} ⟨F, φ(·/r)⟩`, `d = dim V`. -/
noncomputable def pullbackScale (r : ℝ) (hr : 0 < r) (F : Dist V) : Dist V :=
  (r ^ (-(Module.finrank ℝ V : ℝ))) • (F ∘ₗ dilateTest r hr.ne')

/-- **Homogeneity of degree `λ`**: `F ∘ S_r = r^λ F` for every `r > 0`. -/
def IsHomogeneous (lam : ℝ) (F : Dist V) : Prop :=
  ∀ r : ℝ, ∀ hr : 0 < r, pullbackScale r hr F = (r ^ lam) • F

/-- The Dirac mass at the origin. -/
def dirac : Dist V :=
  toolkit_formula% (_root_.GraduateBatchB278.Library.Distrib.dirac) presenting {
    toFun φ := φ 0
    map_add' φ ψ := rfl
    map_smul' a φ := rfl }

/-- `dirac φ` equals `φ 0`. -/
@[simp] theorem dirac_apply (φ : TestFn V) : dirac φ = φ 0 :=
  _root_.GraduateBatchB278.Library.Distrib.dirac_apply φ

/-- The directional derivative `x ↦ Dφ(x) v` of a test function is a test function. -/
theorem dirDeriv_mem (v : V) {φ : V → ℝ} (hφ : φ ∈ TestFn V) :
    (fun x => fderiv ℝ φ x v) ∈ TestFn V :=
  _root_.GraduateBatchB278.Library.Distrib.dirDeriv_mem v hφ

/-- Directional derivative of test functions as a linear map. -/
noncomputable def dirDerivTest (v : V) : TestFn V →ₗ[ℝ] TestFn V :=
  toolkit_formula% (_root_.GraduateBatchB278.Library.Distrib.dirDerivTest v) presenting {
    toFun φ := ⟨fun x => fderiv ℝ φ.1 x v, dirDeriv_mem v φ.2⟩
    map_add' φ ψ := by
      apply Subtype.ext; funext x
      have hφd := φ.2.2.differentiable (by decide)
      have hψd := ψ.2.2.differentiable (by decide)
      show fderiv ℝ (φ.1 + ψ.1) x v = fderiv ℝ φ.1 x v + fderiv ℝ ψ.1 x v
      rw [fderiv_add hφd.differentiableAt hψd.differentiableAt]; rfl
    map_smul' a φ := by
      apply Subtype.ext; funext x
      have hφd := φ.2.2.differentiable (by decide)
      show fderiv ℝ (a • φ.1) x v = a • fderiv ℝ φ.1 x v
      rw [fderiv_const_smul hφd.differentiableAt]; rfl }

/-- **Distributional directional derivative** `⟨∂_v F, φ⟩ = −⟨F, ∂_v φ⟩`. -/
noncomputable def dirDeriv (v : V) (F : Dist V) : Dist V := -(F ∘ₗ dirDerivTest v)

/-! ### Distributions of locally integrable functions, and the counterexample on `ℝ` -/

variable [MeasureSpace V] [BorelSpace V]

/-- The distribution `⟨T_g, φ⟩ = ∫ g φ` of a locally integrable `g`. -/
noncomputable def ofLocallyIntegrable (g : V → ℝ) (hg : LocallyIntegrable g volume) : Dist V where
  toFun φ := ∫ x, g x * φ x
  map_add' φ ψ := by
    have hint : ∀ (f : TestFn V), Integrable (fun x => g x * f x) volume := fun f => by
      have h := hg.integrable_smul_right_of_hasCompactSupport f.2.2.continuous f.2.1
      simpa [smul_eq_mul] using h
    show ∫ x, g x * (φ.1 x + ψ.1 x) = (∫ x, g x * φ.1 x) + ∫ x, g x * ψ.1 x
    simp_rw [mul_add]
    exact integral_add (hint φ) (hint ψ)
  map_smul' a φ := by
    show ∫ x, g x * (a * φ.1 x) = a * ∫ x, g x * φ.1 x
    simp_rw [← mul_assoc, mul_comm (g _) a, mul_assoc]
    exact integral_const_mul a _

/-- `g(x) = 1_{(0,∞)}(x) log x` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_indicator_log :
    LocallyIntegrable (fun x : ℝ => if 0 < x then Real.log x else 0) volume :=
  _root_.Library.locallyIntegrable_indicator_log

/-- `T := (1_{(0,∞)} log x)'` in the sense of distributions on `ℝ`. -/
noncomputable def logDeriv : Dist ℝ :=
  dirDeriv 1 (ofLocallyIntegrable _ locallyIntegrable_indicator_log)

end Distrib
