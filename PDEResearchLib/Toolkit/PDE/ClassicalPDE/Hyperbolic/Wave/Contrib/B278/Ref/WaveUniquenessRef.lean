import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Thickening
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

namespace GraduateBatchB278
open _root_.Library

/-! Reference dependency of batch B278: the declarations of the cones of the reference uniqueness, homogeneity and
dimension-reduction theorems for distributional Green functions of the wave equation
(`PDE/Basics/Wave/WaveGreenUniquenessND.lean`, `WaveGreenDimensionReductionND.lean`) missing from the Library,
ported from the reference snapshot with namespaces moved under `Library` (the reference's test-function submodule
`Distrib.TestFn`, and `Wave.IsDistributionalWaveSolution`/`IsGreenDisplacement`/`IsGreenVelocity` renamed with a
`Ref` suffix).
Reuse rationale: the duality proof of uniqueness of continuous distribution-valued wave solutions (Banach–Steinhaus
on `C_K`, Leibniz along bounded paths, smooth compactly supported classical solutions in every dimension) behind
`Contrib/B278/WaveGreenFunctions.lean`; kept in Contrib as reference infrastructure. -/

noncomputable section

/-! ### From `PDE/Background/CalculusMeasureTheory/ConvolutionSmoothFactor.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution Laplacian
namespace ConvolutionSmoothFactorRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
/-- A continuous linear map passes through the convolution integral. -/
theorem clm_comp_convolution [CompleteSpace E] [CompleteSpace E'] (T : E →L[ℝ] E') {f : V → ℝ}
    (hf : LocallyIntegrable f μ) {g : V → E} (hg : Continuous g) (hgc : HasCompactSupport g)
    (x : V) :
    T ((f ⋆[lsmul ℝ ℝ, μ] g) x) = (f ⋆[lsmul ℝ ℝ, μ] (T ∘ g)) x := by
  have hint := hgc.convolutionExists_right (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hf hg x
  rw [convolution_def, convolution_def, ← ContinuousLinearMap.integral_comp_comm T hint]
  congr 1
  funext t
  simp
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `precompR` of scalar multiplication is scalar multiplication. -/
theorem precompR_lsmul :
    (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompR V = (lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E)) := by
  ext u v
  simp [ContinuousLinearMap.precompR]
/-- The derivative of a convolution falls on the `C¹` compactly supported factor. -/
theorem fderiv_convolution_right' {f : V → ℝ} (hf : LocallyIntegrable f μ) {g : V → E}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    fderiv ℝ (f ⋆[lsmul ℝ ℝ, μ] g) = f ⋆[lsmul ℝ ℝ, μ] fderiv ℝ g := by
  funext x
  rw [(hgc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg x).fderiv, precompR_lsmul]
/-- Iterated derivatives of a convolution fall on the smooth compactly supported factor. -/
theorem iteratedFDeriv_convolution_right [CompleteSpace E] {f : V → ℝ} (hf : LocallyIntegrable f μ)
    {g : V → E} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n : ℕ) :
    iteratedFDeriv ℝ n (f ⋆[lsmul ℝ ℝ, μ] g) = f ⋆[lsmul ℝ ℝ, μ] iteratedFDeriv ℝ n g := by
  induction n with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    have := clm_comp_convolution
      (continuousMultilinearCurryFin0 ℝ V E).symm.toLinearIsometry.toContinuousLinearMap hf
      hg.continuous hgc x
    simpa using this
  | succ n ih =>
    funext x
    have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ n g) := hg.iteratedFDeriv_right (mod_cast le_top)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
      Function.comp_apply, fderiv_convolution_right' hf h1 (hgc.iteratedFDeriv n)]
    have := clm_comp_convolution
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) E).symm.toLinearIsometry.toContinuousLinearMap
      hf (h1.continuous_fderiv one_ne_zero) ((hgc.iteratedFDeriv (𝕜 := ℝ) n).fderiv ℝ) x
    simpa using this
/-- The Laplacian of a convolution falls on the smooth compactly supported factor. -/
theorem laplacian_convolution_right {f : V → ℝ} (hf : LocallyIntegrable f μ) {g : V → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : V) :
    Δ (f ⋆[lsmul ℝ ℝ, μ] g) x = (f ⋆[lsmul ℝ ℝ, μ] Δ g) x := by
  set b := stdOrthonormalBasis ℝ V
  let T : (V [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) ℝ ![b i, b i]
  have hT : ∀ h : V → ℝ, ∀ y, Δ h y = T (iteratedFDeriv ℝ 2 h y) := by
    intro h y
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [T, b]
  have hΔg : Δ g = T ∘ iteratedFDeriv ℝ 2 g := funext fun y => hT g y
  rw [hT, iteratedFDeriv_convolution_right hf hg hgc 2,
    clm_comp_convolution T hf (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)) (hgc.iteratedFDeriv 2), hΔg]
end ConvolutionSmoothFactorRef
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/UniformBoundednessCompactSupport.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace PDE.Background.FunctionalAnalysis.UniformBoundednessCompactSupport
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}
/-- Bounded continuous functions `X → ℝ` vanishing outside the set `K`, as an `ℝ`-submodule of
`X →ᵇ ℝ`. -/
def vanishingOutside (K : Set X) : Submodule ℝ (X →ᵇ ℝ) where
  carrier := {g | ∀ x, x ∉ K → g x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]
omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- `g` belongs to `vanishingOutside K` if and only if for every `x`, if `x` lies outside `K`,
then `g x` vanishes. -/
theorem mem_vanishingOutside {K : Set X} {g : X →ᵇ ℝ} :
    g ∈ vanishingOutside K ↔ ∀ x, x ∉ K → g x = 0 := ⟨fun h => h, fun h => h⟩
omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- `C_K` is closed in `X →ᵇ ℝ` (an intersection of kernels of the continuous evaluations). -/
theorem isClosed_vanishingOutside (K : Set X) :
    IsClosed ((vanishingOutside K : Submodule ℝ (X →ᵇ ℝ)) : Set (X →ᵇ ℝ)) := by
  have : ((vanishingOutside K : Submodule ℝ (X →ᵇ ℝ)) : Set (X →ᵇ ℝ))
      = ⋂ x ∈ Kᶜ, {g : X →ᵇ ℝ | g x = 0} := by
    ext g
    simp only [SetLike.mem_coe, mem_vanishingOutside, Set.mem_iInter, Set.mem_setOf_eq,
      Set.mem_compl_iff]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_eq (continuous_eval_const x) continuous_const
omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- `C_K` is a Banach space. -/
instance completeSpace_vanishingOutside (K : Set X) :
    CompleteSpace (vanishingOutside K : Submodule ℝ (X →ᵇ ℝ)) :=
  (isClosed_vanishingOutside K).isComplete.completeSpace_coe
end PDE.Background.FunctionalAnalysis.UniformBoundednessCompactSupport
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/BoundedPathLeibniz.lean` -/
namespace Library
open _root_.Library
open Filter Topology Set Metric
open scoped BoundedContinuousFunction
namespace BoundedPathLeibniz
open PDE.Background.FunctionalAnalysis.UniformBoundednessCompactSupport
/-- `∂_s W(x, s)` as a classical derivative, for jointly `C¹` `W`. -/
theorem hasDerivAt_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : V → ℝ → ℝ} (hW : ContDiff ℝ 1 (Function.uncurry W)) (x : V) (s : ℝ) :
    HasDerivAt (W x) (deriv (W x) s) s :=
  ((hW.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_const s x) (hasDerivAt_id s))).differentiableAt.hasDerivAt
end BoundedPathLeibniz
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/HomogeneousDistributions.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace Distrib
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- Test functions `C_c^∞(V)`. -/
def TestFn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (V → ℝ) where
  carrier := {φ | HasCompactSupport φ ∧ ContDiff ℝ ∞ φ}
  zero_mem' := ⟨HasCompactSupport.zero, contDiff_zero_fun⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' a f hf := ⟨hf.1.smul_left, contDiff_const.smul hf.2⟩
/-- Elements of `TestFn V` can be evaluated as functions of type `V → ℝ`. -/
instance : CoeFun (TestFn V) (fun _ => V → ℝ) := ⟨fun φ => φ.1⟩
/-- Distributions: linear functionals on test functions (continuity is not needed for the
algebraic theory of homogeneity). -/
abbrev Dist (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := TestFn V →ₗ[ℝ] ℝ
/-- Dilation of a test function: `φ ↦ φ(·/r)`. -/
theorem dilate_mem {r : ℝ} (hr : r ≠ 0) {φ : V → ℝ} (hφ : φ ∈ TestFn V) :
    (fun x => φ (r⁻¹ • x)) ∈ TestFn V := by
  refine ⟨?_, ?_⟩
  · have : (fun x => φ (r⁻¹ • x)) = φ ∘ (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr)) := by
      ext x; simp [Homeomorph.smulOfNeZero]
    rw [this]
    exact hφ.1.comp_homeomorph _
  · exact hφ.2.comp (contDiff_const.smul contDiff_id)
/-- The dilation operator on test functions, `(dilateTest r φ)(x) = φ(x/r)`. -/
noncomputable def dilateTest (r : ℝ) (hr : r ≠ 0) : TestFn V →ₗ[ℝ] TestFn V where
  toFun φ := ⟨fun x => φ.1 (r⁻¹ • x), dilate_mem hr φ.2⟩
  map_add' φ ψ := by ext x; simp
  map_smul' a φ := by ext x; simp
/-- If `r ≠ 0`, then `(dilateTest r hr φ : V → ℝ) x` equals `φ (r⁻¹ • x)`. -/
@[simp] theorem dilateTest_apply (r : ℝ) (hr : r ≠ 0) (φ : TestFn V) (x : V) :
    (dilateTest r hr φ : V → ℝ) x = φ (r⁻¹ • x) := rfl
/-- The Dirac mass at the origin. -/
def dirac : Dist V where
  toFun φ := φ 0
  map_add' φ ψ := rfl
  map_smul' a φ := rfl
/-- `dirac φ` equals `φ 0`. -/
@[simp] theorem dirac_apply (φ : TestFn V) : dirac φ = φ 0 := rfl
/-- The directional derivative `x ↦ Dφ(x) v` of a test function is a test function. -/
theorem dirDeriv_mem (v : V) {φ : V → ℝ} (hφ : φ ∈ TestFn V) :
    (fun x => fderiv ℝ φ x v) ∈ TestFn V :=
  ⟨hφ.1.fderiv_apply ℝ v, (hφ.2.fderiv_right le_rfl).clm_apply contDiff_const⟩
/-- Directional derivative of test functions as a linear map. -/
noncomputable def dirDerivTest (v : V) : TestFn V →ₗ[ℝ] TestFn V where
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
    rw [fderiv_const_smul hφd.differentiableAt]; rfl
variable [MeasureSpace V] [BorelSpace V]
end Distrib
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/DistributionAlgebra1D.lean` -/
namespace Library
open _root_.Library
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Distrib
section Locality
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
end Locality
section Line
end Line
section Profile
end Profile
end Distrib
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/HomogeneousDistributionsTempered.lean` -/
namespace Library
open _root_.Library
open Set Filter Topology Metric
open scoped ContDiff SchwartzMap
namespace Distrib
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Derivatives of a dilated function: `‖Dⁱ[f(c·)](y)‖ ≤ |c|ⁱ ‖Dⁱf(c y)‖`. -/
theorem norm_iteratedFDeriv_comp_smul_le {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : ℕ)
    (y : V) :
    ‖iteratedFDeriv ℝ i (fun x => f (c • x)) y‖ ≤ |c| ^ i * ‖iteratedFDeriv ℝ i f (c • y)‖ := by
  set L : V →L[ℝ] V := c • ContinuousLinearMap.id ℝ V with hLdef
  have hL : ∀ x, L x = c • x := fun x => by simp [hLdef]
  have hfun : (fun x => f (c • x)) = f ∘ L := by ext x; simp [hL]
  have hnorm : ‖L‖ ≤ |c| := by
    calc ‖L‖ = ‖c‖ * ‖ContinuousLinearMap.id ℝ V‖ := norm_smul _ _
      _ ≤ ‖c‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = |c| := by simp
  rw [hfun, L.iteratedFDeriv_comp_right (hf.of_le (mod_cast le_top)) y le_rfl]
  calc ‖(iteratedFDeriv ℝ i f (L y)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ i f (L y)‖ * ∏ _j : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i f (L y)‖ * ∏ _j : Fin i, |c| := by
        gcongr with j
    _ = |c| ^ i * ‖iteratedFDeriv ℝ i f (c • y)‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hL, mul_comm]
section Dyadic
variable [FiniteDimensional ℝ V]
end Dyadic
variable [FiniteDimensional ℝ V]
end Distrib
end Library

/-! ### From `PDE/Background/FunctionalAnalysis/SmoothTestFunctionDensity.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution
namespace PDE.Background.FunctionalAnalysis.SmoothTestFunctionDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
end PDE.Background.FunctionalAnalysis.SmoothTestFunctionDensity
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/ConeFourierIntegralSmooth.lean` -/
namespace Library
open _root_.Library
open Real MeasureTheory FourierTransform Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace HalfWaveFourier
section ConeMap
variable {V : Type*} [NormedAddCommGroup V]
end ConeMap
section Pairing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- The real inner product as a continuous bilinear map `V →L[ℝ] V →L[ℝ] ℝ`. -/
def innerL : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
/-- `innerL x y` equals `⟪x, y⟫`. -/
@[simp] theorem innerL_apply (x y : V) : innerL x y = ⟪x, y⟫ := rfl
/-- The bilinear pairing `L (ξ, r) (x, t) = ⟪ξ, x⟫ + r t` on `V × ℝ`. -/
def pairing : (V × ℝ) →L[ℝ] (V × ℝ) →L[ℝ] ℝ :=
  innerL.bilinearComp (ContinuousLinearMap.fst ℝ V ℝ) (ContinuousLinearMap.fst ℝ V ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ V ℝ)
      (ContinuousLinearMap.snd ℝ V ℝ)
/-- `pairing p q` equals `⟪p.1, q.1⟫ + p.2 * q.2`. -/
@[simp] theorem pairing_apply (p q : V × ℝ) : pairing p q = ⟪p.1, q.1⟫ + p.2 * q.2 := by
  simp [pairing, ContinuousLinearMap.bilinearComp_apply]
variable (c : ℝ) {h : V → ℂ}
/-- If `h` is continuous, then `fun ξ : V => 𝐞 (-(⟪ξ, p.1⟫ + c * ‖ξ‖ * p.2)) • h ξ` is continuous.
-/
theorem continuous_integrand (hc : Continuous h) (p : V × ℝ) :
    Continuous fun ξ : V => 𝐞 (-(⟪ξ, p.1⟫ + c * ‖ξ‖ * p.2)) • h ξ := by
  fun_prop
end Pairing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (c : ℝ) {h : V → ℂ}
/-- If `h` is continuous and `fun ξ => ‖h ξ‖` is integrable, then `fun ξ : V => 𝐞 (-(⟪ξ, p.1⟫ + c
* ‖ξ‖ * p.2)) • h ξ` is integrable. -/
theorem integrable_integrand (hc : Continuous h) (hint : Integrable fun ξ => ‖h ξ‖) (p : V × ℝ) :
    Integrable fun ξ : V => 𝐞 (-(⟪ξ, p.1⟫ + c * ‖ξ‖ * p.2)) • h ξ := by
  refine hint.mono' (continuous_integrand c hc p).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
end HalfWaveFourier
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/CosSqrtTemperateGrowth.lean` -/
namespace Library
open _root_.Library
open Real Filter Topology Set
namespace CosSqrt
/-- Coefficients of `cos √s = Σ (-1)ⁿ sⁿ / (2n)!`. -/
def coeff (n : ℕ) : ℝ := (-1) ^ n / ((2 * n).factorial : ℝ)
/-- `coeff n` is nonzero. -/
theorem coeff_ne_zero (n : ℕ) : coeff n ≠ 0 := by
  unfold coeff
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
/-- `‖coeff (n + 1)‖ / ‖coeff n‖` equals `1 / ((2 * n + 1) * (2 * n + 2))`. -/
theorem norm_coeff_succ_div (n : ℕ) :
    ‖coeff (n + 1)‖ / ‖coeff n‖ = 1 / ((2 * n + 1) * (2 * n + 2)) := by
  unfold coeff
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow, abs_neg, abs_one,
    one_pow, one_pow, abs_of_pos (by positivity : (0 : ℝ) < ((2 * n).factorial : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < ((2 * (n + 1)).factorial : ℝ))]
  have h : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  rw [h]
  push_cast
  have hf : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
  field_simp
/-- The power series `Σ (-1)ⁿ sⁿ/(2n)!`. -/
def series : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ coeff
/-- `series.radius` equals `⊤`. -/
theorem series_radius : series.radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall coeff_ne_zero
  · have h : ∀ n : ℕ, ‖coeff n.succ‖ / ‖coeff n‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      rw [Nat.succ_eq_add_one, norm_coeff_succ_div]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (by positivity) hn]
      nlinarith
    refine squeeze_zero (fun n => by positivity) h ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
/-- The entire function `C(s) = Σ (-1)ⁿ sⁿ/(2n)!`, equal to `cos √s` for `s ≥ 0`. -/
def cosSqrt : ℝ → ℝ := series.sum
/-- The power series for the cosine of the square root converges to `cosSqrt` on the entire ball
of infinite radius about zero. -/
theorem hasFPowerSeriesOnBall_cosSqrt : HasFPowerSeriesOnBall cosSqrt series 0 ⊤ := by
  have h := series.hasFPowerSeriesOnBall (by rw [series_radius]; simp)
  rw [series_radius] at h
  exact h
/-- `cosSqrt` is analytic on a neighborhood of `univ`. -/
theorem analyticOnNhd_cosSqrt : AnalyticOnNhd ℝ cosSqrt univ := fun s _ =>
  hasFPowerSeriesOnBall_cosSqrt.analyticAt_of_mem (by simp)
/-- `cosSqrt` is of differentiability order `n`. -/
theorem contDiff_cosSqrt {n : WithTop ℕ∞} : ContDiff ℝ n cosSqrt :=
  analyticOnNhd_cosSqrt.contDiff
/-- `iteratedDeriv k cosSqrt` is differentiable. -/
theorem differentiable_iteratedDeriv (k : ℕ) : Differentiable ℝ (iteratedDeriv k cosSqrt) :=
  contDiff_cosSqrt.differentiable_iteratedDeriv k (WithTop.coe_lt_top _)
section TemperateGrowth
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
end TemperateGrowth
end CosSqrt
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierEvolution.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform Filter Topology Set
open scoped RealInnerProductSpace
namespace FourierEvolution
section Fourier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end Fourier
section ODE
end ODE
end FourierEvolution
end Library

/-! ### From `PDE/Basics/Heat/HeatMaximumPrincipleND.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval
namespace Heat
open _root_.Library.Heat
variable (n : ℕ) (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)
end Heat
end Library

/-! ### From `PDE/Basics/Wave/WaveGeneralSolution1D.lean` -/
namespace Library
open _root_.Library
open Real
namespace Wave
/-- Partial derivative of `u = u(x, t)` in the first (spatial) variable. -/
noncomputable def xderiv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ => u ξ t) x
/-- Partial derivative of `u = u(x, t)` in the second (temporal) variable. -/
noncomputable def tderiv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ => u x τ) t
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveIVP1D.lean` -/
namespace Library
open _root_.Library
open MeasureTheory intervalIntegral
open scoped Interval
namespace Wave
/-- **The D'Alembert expression.** For wave speed `c`, initial displacement `φ`, and
initial velocity `ψ`, this is the right-hand side of D'Alembert's formula
`½ [φ(x+ct) + φ(x-ct)] + (1/2c) ∫_{x-ct}^{x+ct} ψ(s) ds`. -/
noncomputable def dAlembert_ref (c : ℝ) (φ ψ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (φ (x + c * t) + φ (x - c * t)) / 2
    + (1 / (2 * c)) * ∫ s in (x - c * t)..(x + c * t), ψ s
/-- `u` is a classical solution of the initial value problem for the 1D wave
equation on the **closed upper half-plane**: `u` is jointly `C²` on `ℝ × [0,∞)`,
satisfies `u_tt = c² u_xx` for `t > 0`, and takes the initial data `φ`, `ψ` at
`t = 0`. Partial derivatives are the one-variable slices `Wave.xderiv` /
`Wave.tderiv`. (Blueprint block `def:wave-halfplane-solution`.) -/
structure IsSolutionWaveIVPHalfPlane1D (c : ℝ) (φ ψ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  /-- The solution is twice continuously differentiable jointly in `(x, t)` on the
  closed upper half-plane. -/
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ici 0)
  /-- The wave equation `u_tt = c² u_xx` holds on the open upper half-plane. -/
  waveEq : ∀ x t : ℝ, 0 < t →
    tderiv (tderiv u) x t = c ^ 2 * xderiv (xderiv u) x t
  /-- Initial displacement: `u(x, 0) = φ(x)`. -/
  initPos : ∀ x : ℝ, u x 0 = φ x
  /-- One-sided initial velocity: the time slice `τ ↦ u x τ` has derivative
  `ψ x` at `t = 0` from within `[0,∞)`. (Plain `deriv` at the boundary of the
  closed half-plane would be the two-sided junk value; `HasDerivWithinAt`
  pins the genuine one-sided velocity.) -/
  initVel : ∀ x : ℝ, HasDerivWithinAt (fun τ => u x τ) (ψ x) (Set.Ici 0) 0
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveFinitePropagationND.lean` -/
namespace Library
open _root_.Library
namespace Wave
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveFinitePropagationEuclidean.lean` -/
namespace Library
open _root_.Library
namespace Wave
namespace FiniteSpeedND
open GeneralizedDivergenceStandalone Set InnerProductSpace
open scoped Laplacian
/-- `EN m = WithLp 2 (ℝ^m × ℝ)` has dimension `m + 1`. -/
theorem finrank_EN (m : ℕ) : Module.finrank ℝ (EN m) = m + 1 := by
  show Module.finrank ℝ (WithLp 2 (EM m × ℝ)) = m + 1
  rw [(WithLp.linearEquiv 2 ℝ (EM m × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]
/-- A linear isometry equivalence `EuclideanSpace ℝ (Fin (m+1)) ≃ₗᵢ[ℝ] EN m` (coordinates in an
orthonormal basis of `EN m` indexed by `Fin (m+1)`). -/
noncomputable def euclidToEN (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EN m :=
  ((stdOrthonormalBasis ℝ (EN m)).reindex (finCongr (finrank_EN m))).repr.symm
section Transport
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
end Transport
variable {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
section OneDimensional
/-- The real Euclidean space of dimension `1`. -/
local notation "E1" => EuclideanSpace ℝ (Fin 1)
/-- The coordinate embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def coord1 (ξ : ℝ) : E1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => ξ)
/-- `coord1 ξ i` equals `ξ`. -/
@[simp] lemma coord1_apply (ξ : ℝ) (i : Fin 1) : coord1 ξ i = ξ := rfl
end OneDimensional
end FiniteSpeedND
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveFinitePropagationSpeedND.lean` -/
namespace Library
open _root_.Library
open Set InnerProductSpace Function
open scoped Laplacian ContDiff
namespace Wave
namespace FiniteSpeedND
variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
end FiniteSpeedND
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveFourierSchwartzExistenceND.lean` -/
namespace Library
open _root_.Library
open Real MeasureTheory FourierTransform SchwartzMap Filter Topology FourierSchwartz
open scoped RealInnerProductSpace ContDiff Laplacian
namespace Wave
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The wave symbol `cos(2πt‖ξ‖)` (Mathlib's frequency variable), as a complex number. -/
def cosSymbol (t : ℝ) (ξ : V) : ℂ := (Real.cos (2 * π * t * ‖ξ‖) : ℂ)
/-- The time derivative of the wave symbol, `-2π‖ξ‖ sin(2πt‖ξ‖)`. -/
def cosSymbol' (t : ℝ) (ξ : V) : ℂ := ((-(2 * π * ‖ξ‖) * Real.sin (2 * π * t * ‖ξ‖) : ℝ) : ℂ)
/-- `cosSymbol 0 ξ` equals one. -/
@[simp] theorem cosSymbol_zero (ξ : V) : cosSymbol 0 ξ = 1 := by simp [cosSymbol]
/-- `cosSymbol' 0 ξ` vanishes. -/
@[simp] theorem cosSymbol'_zero (ξ : V) : cosSymbol' 0 ξ = 0 := by simp [cosSymbol']
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveGreenDistributionalND.lean` -/
namespace Library
open _root_.Library
open InnerProductSpace Filter Topology Set Function
open scoped Laplacian ContDiff
namespace Distrib
section Laplacian
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- The Laplacian of a test function is a test function. -/
theorem laplacian_mem {φ : V → ℝ} (hφ : φ ∈ TestFn V) : Δ φ ∈ TestFn V := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine ⟨?_, ?_⟩
  · -- compact support
    have h : HasCompactSupport (iteratedFDeriv ℝ 2 φ) := hφ.1.iteratedFDeriv 2
    have hsub : Function.support (fun x => ∑ i, iteratedFDeriv ℝ 2 φ x
        ![(stdOrthonormalBasis ℝ V) i, (stdOrthonormalBasis ℝ V) i]) ⊆
        tsupport (iteratedFDeriv ℝ 2 φ) := by
      intro x hx
      by_contra hx'
      have h0 : iteratedFDeriv ℝ 2 φ x = 0 := image_eq_zero_of_notMem_tsupport hx'
      apply hx
      simp [h0]
    exact h.mono' hsub
  · -- smoothness
    refine ContDiff.sum fun i _ => ?_
    have h2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 φ) := hφ.2.iteratedFDeriv_right (by norm_cast)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) ℝ
      ![(stdOrthonormalBasis ℝ V) i, (stdOrthonormalBasis ℝ V) i]).contDiff.comp h2
/-- **The Laplacian on test functions** `φ ↦ Δφ` (Mathlib's `InnerProductSpace.laplacian`). -/
noncomputable def laplacianTest : TestFn V →ₗ[ℝ] TestFn V where
  toFun φ := ⟨Δ (φ : V → ℝ), laplacian_mem φ.2⟩
  map_add' φ ψ := by
    apply Subtype.ext; funext x
    exact ContDiffAt.laplacian_add (φ.2.2.of_le (by norm_cast)).contDiffAt (ψ.2.2.of_le (by norm_cast)).contDiffAt
  map_smul' a φ := by
    apply Subtype.ext; funext x
    exact laplacian_smul a (φ.2.2.of_le (by norm_cast)).contDiffAt
/-- `(laplacianTest φ : V → ℝ) x` equals `Δ (φ : V → ℝ) x`. -/
@[simp] theorem laplacianTest_apply (φ : TestFn V) (x : V) :
    (laplacianTest φ : V → ℝ) x = Δ (φ : V → ℝ) x := rfl
end Laplacian
section Operations
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Pullback of test functions under a linear isometry `R`: `φ ↦ φ ∘ R`. -/
noncomputable def compIsometryTest (R : V ≃ₗᵢ[ℝ] V) : TestFn V →ₗ[ℝ] TestFn V where
  toFun φ := ⟨fun x => φ (R x), ⟨φ.2.1.comp_homeomorph R.toHomeomorph,
    φ.2.2.comp R.toContinuousLinearEquiv.contDiff⟩⟩
  map_add' φ ψ := by ext x; simp
  map_smul' a φ := by ext x; simp
/-- `(compIsometryTest R φ : V → ℝ) x` equals `φ (R x)`. -/
@[simp] theorem compIsometryTest_apply (R : V ≃ₗᵢ[ℝ] V) (φ : TestFn V) (x : V) :
    (compIsometryTest R φ : V → ℝ) x = φ (R x) := rfl
end Operations
section Cylinder
/-- The coordinate projection `ℝⁿ⁺¹ → ℝⁿ` forgetting the last coordinate, as a continuous
linear map. -/
noncomputable def projInit (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i : Fin n => (EuclideanSpace.proj (Fin.castSucc i)))
/-- `projInit n X i` equals `X (Fin.castSucc i)`. -/
@[simp] theorem projInit_apply (n : ℕ) (X : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    projInit n X i = X (Fin.castSucc i) := rfl
/-- The cylinder test function `X ↦ φ(X') χ(X_{n+1})` on `ℝⁿ⁺¹`, where `X' = (X₁,…,X_n)`. -/
noncomputable def tensorLast {n : ℕ} (φ : TestFn (EuclideanSpace ℝ (Fin n))) (χ : TestFn ℝ) :
    TestFn (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨fun X => φ (projInit n X) * χ (X (Fin.last n)), by
    refine ⟨?_, ?_⟩
    · -- compact support: the support lies in `projInit⁻¹ K₁ ∩ (last)⁻¹ K₂`, a compact set
      have hK := φ.2.1.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      obtain ⟨R₁, hR₁⟩ := hK
      obtain ⟨R₂, hR₂⟩ := χ.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₁ + R₂)) ?_
      intro X hX
      have h1 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) (projInit n X) ≠ 0 := by
        intro h; apply hX; simp [h]
      have h2 : (χ : ℝ → ℝ) (X (Fin.last n)) ≠ 0 := by
        intro h; apply hX; simp [h]
      have hX1 : projInit n X ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ :=
        hR₁ (subset_tsupport _ h1)
      have hX2 : X (Fin.last n) ∈ Metric.closedBall (0 : ℝ) R₂ :=
        hR₂ (subset_tsupport _ h2)
      rw [Metric.mem_closedBall, dist_zero_right] at hX1 hX2 ⊢
      -- `‖X‖ ≤ ‖X'‖ + |X_{n+1}|`
      have hnorm : ‖X‖ ≤ ‖projInit n X‖ + |X (Fin.last n)| := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
        have hA : 0 ≤ ∑ i : Fin n, ‖X (Fin.castSucc i)‖ ^ 2 :=
          Finset.sum_nonneg fun i _ => by positivity
        have hB : (0 : ℝ) ≤ ‖X (Fin.last n)‖ ^ 2 := by positivity
        have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
          intro a b ha hb
          have h := Real.sqrt_le_sqrt (show a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 by
            nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b])
          rwa [Real.sqrt_sq (by positivity)] at h
        calc Real.sqrt (∑ i : Fin n, ‖X (Fin.castSucc i)‖ ^ 2 + ‖X (Fin.last n)‖ ^ 2)
            ≤ Real.sqrt (∑ i : Fin n, ‖X (Fin.castSucc i)‖ ^ 2) + Real.sqrt (‖X (Fin.last n)‖ ^ 2) :=
              hsq _ _ hA hB
          _ = Real.sqrt (∑ i : Fin n, ‖(projInit n X) i‖ ^ 2) + |X (Fin.last n)| := by
              congr 1
              rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]
      calc ‖X‖ ≤ ‖projInit n X‖ + |X (Fin.last n)| := hnorm
        _ ≤ R₁ + R₂ := by
          rw [Real.norm_eq_abs] at hX2
          exact add_le_add hX1 hX2
    · have hlast : ContDiff ℝ ∞ (fun X : EuclideanSpace ℝ (Fin (n + 1)) => X (Fin.last n)) :=
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff
      exact (φ.2.2.comp (projInit n).contDiff).mul (χ.2.2.comp hlast)⟩
/-- `(tensorLast φ χ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) X` equals `φ (projInit n X) * χ (X
(Fin.last n))`. -/
@[simp] theorem tensorLast_apply {n : ℕ} (φ : TestFn (EuclideanSpace ℝ (Fin n))) (χ : TestFn ℝ)
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    (tensorLast φ χ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) X =
      φ (projInit n X) * χ (X (Fin.last n)) := rfl
end Cylinder
end Distrib
namespace Wave
open Distrib
/-- **Distribution-valued solution of the wave equation** on `ℝᵈ × (0,∞)` with initial data
`(a, b)`: `t ↦ G(t) ∈ 𝓓'(ℝᵈ)` is such that for every test function `φ` the pairing
`t ↦ ⟨G(t), φ⟩` is `C²` on `(0,∞)`, satisfies `∂_t² ⟨G(t), φ⟩ = ⟨G(t), Δφ⟩` (i.e.
`G_tt = ΔG` in `𝓓'`), and `⟨G(t), φ⟩ → ⟨a, φ⟩`, `∂_t ⟨G(t), φ⟩ → ⟨b, φ⟩` as `t → 0⁺`. -/
structure IsDistributionalWaveSolutionRef (d : ℕ)
    (G : ℝ → Distrib.Dist (EuclideanSpace ℝ (Fin d)))
    (a b : Distrib.Dist (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- `t ↦ ⟨G(t), φ⟩` is twice continuously differentiable on `(0, ∞)`. -/
  contDiffOn : ∀ φ, ContDiffOn ℝ 2 (fun t => G t φ) (Ioi 0)
  /-- The wave equation `G_tt = ΔG` in the sense of distributions, for `t > 0`. -/
  waveEq : ∀ φ, ∀ t : ℝ, 0 < t → deriv (deriv (fun t => G t φ)) t = G t (laplacianTest φ)
  /-- Initial displacement: `G(t) → a` in `𝓓'` as `t → 0⁺`. -/
  init : ∀ φ, Tendsto (fun t => G t φ) (𝓝[>] 0) (𝓝 (a φ))
  /-- Initial velocity: `G_t(t) → b` in `𝓓'` as `t → 0⁺`. -/
  initVel : ∀ φ, Tendsto (fun t => deriv (fun t => G t φ) t) (𝓝[>] 0) (𝓝 (b φ))
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveGreenDimensionReductionND.lean` -/
namespace Library
open _root_.Library
open Distrib Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff
namespace Wave
section Line
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
end Line
section Cylinder
variable {n : ℕ}
/-- `φ ↦ φ ⊗ χ` as a linear map on test functions. -/
noncomputable def tensorLastLin (χ : TestFn ℝ) :
    TestFn (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] TestFn (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun φ := tensorLast φ χ
  map_add' φ ψ := by
    apply Subtype.ext; funext X
    show ((φ : EuclideanSpace ℝ (Fin n) → ℝ) (projInit n X) + ψ (projInit n X)) * χ (X (Fin.last n))
      = φ (projInit n X) * χ (X (Fin.last n)) + ψ (projInit n X) * χ (X (Fin.last n))
    ring
  map_smul' a φ := by
    apply Subtype.ext; funext X
    show (a * (φ : EuclideanSpace ℝ (Fin n) → ℝ) (projInit n X)) * χ (X (Fin.last n))
      = a * (φ (projInit n X) * χ (X (Fin.last n)))
    ring
/-- `tensorLastLin χ φ` equals `tensorLast φ χ`. -/
@[simp] theorem tensorLastLin_apply (χ : TestFn ℝ) (φ : TestFn (EuclideanSpace ℝ (Fin n))) :
    tensorLastLin χ φ = tensorLast φ χ := rfl
end Cylinder
section FinitePropagation
variable {n : ℕ} {G₁ : ℝ → Distrib.Dist (EuclideanSpace ℝ (Fin (n + 1)))}
end FinitePropagation
section Cutoff
/-- The bump with `rIn = k + 1/2`, `rOut = k + 1`. -/
noncomputable def cutoffBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨k + 1 / 2, k + 1, by positivity, by linarith⟩
/-- A test function on `ℝ` equal to `1` on a neighbourhood of `[−k, k]`. -/
noncomputable def cutoff (k : ℕ) : TestFn ℝ :=
  ⟨cutoffBump k, (cutoffBump k).hasCompactSupport, (cutoffBump k).contDiff⟩
/-- If `|s| ≤ k`, then eventually along `𝓝 s` in the variable `r`, `(cutoff k : ℝ → ℝ) r` equals
one. -/
theorem cutoff_eventually_one (k : ℕ) {s : ℝ} (hs : |s| ≤ k) :
    ∀ᶠ r in 𝓝 s, (cutoff k : ℝ → ℝ) r = 1 := by
  filter_upwards [Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
  apply (cutoffBump k).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  rw [Metric.mem_ball, Real.dist_eq] at hr
  show |r| ≤ k + 1 / 2
  have h1 := abs_lt.mp hr
  have h2 := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Cutoff
section Reduce
variable {n : ℕ}
variable {G₁ : ℝ → Distrib.Dist (EuclideanSpace ℝ (Fin (n + 1)))}
end Reduce
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveScalingHomogeneityND.lean` -/
namespace Library
open _root_.Library
open InnerProductSpace Set Function
open scoped Laplacian
namespace Wave
/-- The real Euclidean space of dimension `n`. -/
local notation "E" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
section Slices
variable {u : (E n) → ℝ → ℝ}
end Slices
section Homogeneity
variable {k : ℝ} {u : (E n) → ℝ → ℝ}
end Homogeneity
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveGreenTimeRelationsND.lean` -/
namespace Library
open _root_.Library
open Distrib Filter Topology Set InnerProductSpace MeasureTheory
open scoped Laplacian ContDiff
namespace Wave
variable {d : ℕ} {G : ℝ → Distrib.Dist (EuclideanSpace ℝ (Fin d))}
  {a b : Distrib.Dist (EuclideanSpace ℝ (Fin d))}
section Aux
variable {f : ℝ → ℝ} {L : ℝ}
end Aux
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveSmoothCompactDataND.lean` -/
namespace Library
open _root_.Library
open InnerProductSpace Set Function Filter Topology Real
open scoped Laplacian ContDiff SchwartzMap
namespace Wave
namespace SmoothCompactData
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end SmoothCompactData
end Wave
end Library

/-! ### From `PDE/Basics/Wave/WaveGreenUniquenessND.lean` -/
namespace Library
open _root_.Library
open Distrib Filter Topology Set InnerProductSpace MeasureTheory Metric ContinuousLinearMap
open scoped Laplacian ContDiff Convolution BoundedContinuousFunction Pointwise
namespace Wave
namespace GreenUniqueness
open PDE.Background.FunctionalAnalysis.UniformBoundednessCompactSupport ConvolutionSmoothFactorRef
  BoundedPathLeibniz
variable {d : ℕ}
/-- A continuous function vanishing outside the compact `K`, as an element of `C_K`. -/
noncomputable def mkVan {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (w : (EuclideanSpace ℝ (Fin d)) → ℝ) (hw : Continuous w)
    (hwK : ∀ x, x ∉ K → w x = 0) : vanishingOutside K :=
  ⟨⟨⟨w, hw⟩, by
      have hc : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact hK
        (fun x hx => by by_contra h; exact hx (hwK x h))
      obtain ⟨C, hC⟩ := hw.bounded_above_of_compact_support hc
      refine ⟨2 * C, fun x y => ?_⟩
      calc dist (w x) (w y) ≤ ‖w x‖ + ‖w y‖ := dist_le_norm_add_norm _ _
        _ ≤ C + C := add_le_add (hC x) (hC y)
        _ = 2 * C := by ring⟩, hwK⟩
/-- Assume `K` is compact, `w` is continuous, and `∀ x, x ∉ K → w x = 0`. Then `((mkVan hK w hw
hwK : (EuclideanSpace ℝ (Fin d)) →ᵇ ℝ) : (EuclideanSpace ℝ (Fin d)) → ℝ) x` equals `w x`. -/
@[simp] theorem mkVan_apply {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (w : (EuclideanSpace ℝ (Fin d)) → ℝ) (hw : Continuous w)
    (hwK : ∀ x, x ∉ K → w x = 0) (x : (EuclideanSpace ℝ (Fin d))) :
    ((mkVan hK w hw hwK : (EuclideanSpace ℝ (Fin d)) →ᵇ ℝ) : (EuclideanSpace ℝ (Fin d)) → ℝ) x = w x := rfl
section Mollify
variable {ρ : (EuclideanSpace ℝ (Fin d)) → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
end Mollify
end GreenUniqueness
variable {d : ℕ}
end Wave
namespace Distrib
variable {d : ℕ}
end Distrib
namespace Wave
namespace GreenUniqueness
open PDE.Background.FunctionalAnalysis.UniformBoundednessCompactSupport ConvolutionSmoothFactorRef
  BoundedPathLeibniz
variable {d : ℕ}
end GreenUniqueness
namespace GreenUniqueness
variable {d : ℕ}
end GreenUniqueness
end Wave
end Library

end

end GraduateBatchB278
