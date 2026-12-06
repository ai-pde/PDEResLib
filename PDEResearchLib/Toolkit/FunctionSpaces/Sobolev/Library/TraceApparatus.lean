import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import Mathlib.Topology.Basic
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyPathConnected
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevEmbeddingApparatus
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1

/-! ## L102: `H¹(Ω)` on domains `Ω ⊆ EN m`: `C¹` classes, the trace inequality, the trace operator by extension, density of `C¹(Ω̄)` on `C¹` domains -/

/-!
# `H¹(Ω)` on domains of `EN m`: `C¹` classes, the trace inequality, the extended trace, density

The construction behind the public trace API of `Library/FunctionSpaces/TraceOperator.lean`
(L103):

* `c1Class` calculus on `H1 Ω hΩ` (inner products and norms of `C¹` classes), the subspace
  `C1Range` of `C¹` classes and its closure `H1Bar`;
* the trace inequality `∫_{∂Ω} |u|^p dS ≤ C ∫_Ω (|Du|^p + |u|^p)` for `C¹` functions
  (`Sobolev.TraceDivergence.exists_trace_const`, through a transversal field and the divergence
  theorem; `TraceBound`, `exists_traceBound`);
* the trace on `C¹` classes (`traceC1`, `traceCLM`), its extension by continuity to `H1Bar`
  (`traceOp`) and, when `H1Bar = ⊤`, to `H¹(Ω)` (`traceOpFull`, `traceOpFull_c1Class`);
* density of `C¹` classes on bounded `C¹` domains: `C1Domain.exists_smooth_approx`,
  `H1Bar_eq_top_of_hasC1Boundary`.

`L2Boundary_ref` is a reducible copy of `Sobolev.DomainEN.L2Boundary` (L103), kept because the
statements here are phrased with it.

Reference: `PDE/FunctionSpaces/SobolevSpace/{H1DomainEN, TraceInequalityLp,
TraceInequalityDivergence, TraceOperatorEN, TraceOperatorH1Full, SmoothApproximationC1Domain,
H1BarDenseC1Domain}.lean`.
-/

namespace Library

noncomputable section

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

/-- Reference: `Sobolev.DomainEN.H1.coeFn_zero` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem H1.coeFn_zero (hΩ : IsOpen Ω) :
    (⇑(0 : H1 Ω hΩ) : RN m → ℝ) =ᵐ[μΩ Ω] 0 :=
  AEEqFun.coeFn_zero

/-! ### Integrability of continuous functions on a bounded domain -/

/-- A continuous function on `ℝⁿ` is integrable on a bounded set.
Reference: `Sobolev.DomainEN.integrableOn_of_continuous` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem integrableOn_of_continuous (hb : IsBounded Ω) {f : EN m → ℝ} (hf : Continuous f) :
    IntegrableOn f Ω :=
  integrableOn_of_continuousOn hb (subset_univ _) hf.continuousOn

/-- The directional derivative `x ↦ Du(x) v` of a `C¹` function is continuous.
Reference: `Sobolev.DomainEN.continuous_fderiv_apply` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem continuous_fderiv_apply {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) (v : EN m) :
    Continuous fun x => fderiv ℝ u x v :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ### Global `C¹` representatives of `C¹(Ω̄)` functions -/

/-! ### Classes of `C¹` functions -/

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)

/-- The weak partial derivatives of `c1Class u` are the directional derivatives of `u` along the
orthonormal basis `enBasis`.
Reference: `Sobolev.DomainEN.c1Class_weakDeriv` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem c1Class_weakDeriv {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin (dN m : ℕ)) :
    (⇑(WkpU.weakDeriv (c1Class hΩ hb hu) 1 le_rfl (fun _ => i)) : RN m → ℝ)
      =ᵐ[μΩ Ω] fun y => fderiv ℝ u ((toPi m).symm y) (enBasis m i) := by
  refine (Sobolev.smoothClass_weakDeriv _ _ _ i).trans (ae_of_all _ fun y => ?_)
  show fderiv ℝ (u ∘ (toPi m).symm) y (Pi.single i 1) = _
  conv_lhs => rw [← (toPi m).apply_symm_apply y]
  rw [fderiv_comp_toPi_symm]

/-- Reference: `Sobolev.DomainEN.c1Class_add` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem c1Class_add {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    c1Class hΩ hb (hu.add hv) = c1Class hΩ hb hu + c1Class hΩ hb hv := by
  refine H1.ext_ae ?_
  filter_upwards [c1Class_coe hΩ hb (hu.add hv), c1Class_coe hΩ hb hu, c1Class_coe hΩ hb hv,
    WkpU.coeFn_add (c1Class hΩ hb hu) (c1Class hΩ hb hv)] with y h1 h2 h3 h4
  rw [h1, h4, h2, h3]
  rfl

/-- Reference: `Sobolev.DomainEN.c1Class_smul` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem c1Class_smul (c : ℝ) {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    c1Class hΩ hb (hu.const_smul c) = c • c1Class hΩ hb hu := by
  refine H1.ext_ae ?_
  filter_upwards [c1Class_coe hΩ hb (hu.const_smul c), c1Class_coe hΩ hb hu,
    WkpU.coeFn_smul c (c1Class hΩ hb hu)] with y h1 h2 h3
  rw [h1, h3, h2]
  rfl

/-- Reference: `Sobolev.DomainEN.c1Class_zero` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem c1Class_zero : c1Class hΩ hb (contDiff_const (c := (0 : ℝ))) = 0 := by
  refine H1.ext_ae ?_
  filter_upwards [c1Class_coe hΩ hb (contDiff_const (c := (0 : ℝ))), H1.coeFn_zero hΩ]
    with y h1 h2
  rw [h1, h2]
  rfl

/-- The `L²` pairing of two classes: `∫ (c1Class u)(c1Class v) dμ = ∫_Ω u v`.
Reference: `Sobolev.DomainEN.integral_c1Class_mul` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem integral_c1Class_mul {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∫ y, (c1Class hΩ hb hu : RN m → ℝ) y * (c1Class hΩ hb hv) y ∂(μΩ Ω)
      = ∫ x in Ω, u x * v x := by
  rw [← setIntegral_image_toPi (fun x => u x * v x) Ω]
  refine integral_congr_ae ?_
  filter_upwards [c1Class_coe hΩ hb hu, c1Class_coe hΩ hb hv] with y h1 h2
  rw [h1, h2]
  rfl

/-- The pairing of the `i`-th weak derivatives: `∫ ∂ᵢ(c1Class u) ∂ᵢ(c1Class v) dμ = ∫_Ω ∂ᵢu ∂ᵢv`
with `∂ᵢ = D(·)(enBasis i)`.
Reference: `Sobolev.DomainEN.integral_weakDeriv_c1Class_mul` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem integral_weakDeriv_c1Class_mul {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (i : Fin (dN m : ℕ)) :
    ∫ y, (WkpU.weakDeriv (c1Class hΩ hb hu) 1 le_rfl (fun _ => i) : RN m → ℝ) y
        * (WkpU.weakDeriv (c1Class hΩ hb hv) 1 le_rfl (fun _ => i) : RN m → ℝ) y
        ∂(μΩ Ω)
      = ∫ x in Ω, fderiv ℝ u x (enBasis m i) * fderiv ℝ v x (enBasis m i) := by
  rw [← setIntegral_image_toPi (fun x => fderiv ℝ u x (enBasis m i) * fderiv ℝ v x (enBasis m i)) Ω]
  refine integral_congr_ae ?_
  filter_upwards [c1Class_weakDeriv hΩ hb hu i, c1Class_weakDeriv hΩ hb hv i] with y h1 h2
  rw [h1, h2]

/-- The gradient pairing: `Σᵢ ∫ ∂ᵢ(c1Class u) ∂ᵢ(c1Class v) dμ = ∫_Ω ⟪∇u, ∇v⟫`.
Reference: `Sobolev.DomainEN.sum_integral_weakDeriv_c1Class` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem sum_integral_weakDeriv_c1Class {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) :
    ∑ i : Fin (dN m : ℕ),
      ∫ y, (WkpU.weakDeriv (c1Class hΩ hb hu) 1 le_rfl (fun _ => i) : RN m → ℝ) y
        * (WkpU.weakDeriv (c1Class hΩ hb hv) 1 le_rfl (fun _ => i) : RN m → ℝ) y
        ∂(μΩ Ω)
      = ∫ x in Ω, ⟪gradient u x, gradient v x⟫ := by
  simp only [integral_weakDeriv_c1Class_mul hΩ hb hu hv]
  rw [← integral_finsetSum]
  · exact setIntegral_congr_fun hΩ.measurableSet fun x _ => (inner_gradient_eq_sum u v x).symm
  · intro i _
    exact integrableOn_of_continuous hb
      ((continuous_fderiv_apply hu _).mul (continuous_fderiv_apply hv _))

/-- Reindexing of first-order multi-indices `Fin 1 → Fin d` by `Fin d`.
Reference: `Sobolev.DomainEN.sum_fin_one_fun` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem sum_fin_one_fun {d : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin 1 → Fin d) → M) :
    ∑ s : Fin 1 → Fin d, F s = ∑ i : Fin d, F (fun _ => i) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun s => ?_
  congr 1
  funext j
  rw [Subsingleton.elim j default]
  rfl

/-- **The `H¹(Ω)` inner product of classical functions is coordinate free**:
`⟪c1Class u, c1Class v⟫ = ∫_Ω u v + ∫_Ω ⟪∇u, ∇v⟫`.
Reference: `Sobolev.DomainEN.inner_c1Class` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem inner_c1Class {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ⟪c1Class hΩ hb hu, c1Class hΩ hb hv⟫
      = (∫ x in Ω, u x * v x) + ∫ x in Ω, ⟪gradient u x, gradient v x⟫ := by
  show HkU.innerFormula _ _ = _
  simp only [HkU.innerFormula, Fin.sum_univ_one]
  rw [integral_c1Class_mul hΩ hb hu hv, ← sum_integral_weakDeriv_c1Class hΩ hb hu hv]
  congr 1
  exact sum_fin_one_fun _

/-- `‖c1Class u‖² = ∫_Ω u² + ∫_Ω ‖∇u‖²`.
Reference: `Sobolev.DomainEN.norm_sq_c1Class` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem norm_sq_c1Class {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    ‖c1Class hΩ hb hu‖ ^ 2 = (∫ x in Ω, u x ^ 2) + ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
  have h := HkU.innerFormula_norm_sq (c1Class hΩ hb hu)
  rw [RCLike.re_to_real] at h
  have h2 : HkU.innerFormula (c1Class hΩ hb hu) (c1Class hΩ hb hu)
      = (∫ x in Ω, u x * u x) + ∫ x in Ω, ⟪gradient u x, gradient u x⟫ :=
    inner_c1Class hΩ hb hu hu
  rw [h, h2]
  congr 1
  · exact setIntegral_congr_fun hΩ.measurableSet fun x _ => (sq _).symm
  · exact setIntegral_congr_fun hΩ.measurableSet fun x _ => real_inner_self_eq_norm_sq _

/-- The subspace of `H¹(Ω)` consisting of the classes of globally `C¹` functions (equivalently,
by `exists_contDiff_eqOn_closure` and `c1Class_congr`, of `C¹(Ω̄)` functions).
Reference: `Sobolev.DomainEN.C1Range` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
def C1Range : Submodule ℝ (H1 Ω hΩ) where
  carrier := {f | ∃ (u : EN m → ℝ) (hu : ContDiff ℝ 1 u), f = c1Class hΩ hb hu}
  zero_mem' := ⟨0, contDiff_const, (c1Class_zero hΩ hb).symm⟩
  add_mem' := by
    rintro f g ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add hv, (c1Class_add hΩ hb hu hv).symm⟩
  smul_mem' := by
    rintro c f ⟨u, hu, rfl⟩
    exact ⟨c • u, hu.const_smul c, (c1Class_smul hΩ hb c hu).symm⟩

/-- Reference: `Sobolev.DomainEN.c1Class_mem_C1Range` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem c1Class_mem_C1Range {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    c1Class hΩ hb hu ∈ C1Range hΩ hb :=
  ⟨u, hu, rfl⟩

/-- **The closure of `C¹(Ω̄)` in `H¹(Ω)`**: the Hilbert space on which the variational theory with
classical test functions runs.
Reference: `Sobolev.DomainEN.H1Bar` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
def H1Bar : Submodule ℝ (H1 Ω hΩ) :=
  (C1Range hΩ hb).topologicalClosure

/-- Reference: `Sobolev.DomainEN.C1Range_le_H1Bar` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem C1Range_le_H1Bar : C1Range hΩ hb ≤ H1Bar hΩ hb :=
  Submodule.le_topologicalClosure _

/-- Reference: `Sobolev.DomainEN.c1Class_mem_H1Bar` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
theorem c1Class_mem_H1Bar {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    c1Class hΩ hb hu ∈ H1Bar hΩ hb :=
  C1Range_le_H1Bar hΩ hb (c1Class_mem_C1Range hΩ hb hu)

/-- The class of a `C¹` function as an element of `H1Bar`.
Reference: `Sobolev.DomainEN.c1ClassBar` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
def c1ClassBar {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) : H1Bar hΩ hb :=
  ⟨c1Class hΩ hb hu, c1Class_mem_H1Bar hΩ hb hu⟩

/-- The inclusion `C1Range → H1Bar` as a continuous linear map (an isometry).
Reference: `Sobolev.DomainEN.C1Range.toH1Bar` (`PDE/FunctionSpaces/SobolevSpace/H1DomainEN.lean`). -/
def C1Range.toH1Bar : C1Range hΩ hb →L[ℝ] H1Bar hΩ hb :=
  LinearMap.mkContinuous (Submodule.inclusion (C1Range_le_H1Bar hΩ hb)) 1 fun f => by
    rw [one_mul]; rfl

end Sobolev.DomainEN

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.Trace

variable {m : ℕ}

/-! ### The trace identity for `|u|^p`, `p > 1` -/

/-- Pointwise: `|t|^{p-2} t s ≤ |t|^{p-1} |s|` for `p > 1`.
Reference: `Sobolev.Trace.abs_rpow_sub_two_mul_le` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityLp.lean`). -/
lemma abs_rpow_sub_two_mul_le {p : ℝ} (hp : 1 < p) (t s : ℝ) :
    |t| ^ (p - 2) * t * s ≤ |t| ^ (p - 1) * |s| := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    have h1 : |t| ^ (p - 1) = |t| ^ (p - 2) * |t| := by
      rw [← Real.rpow_add_one hpos.ne']; ring_nf
    rw [h1]
    calc |t| ^ (p - 2) * t * s ≤ |(|t| ^ (p - 2) * t * s)| := le_abs_self _
      _ = |t| ^ (p - 2) * |t| * |s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]

/-! ### Hölder and Young: the `L^p` trace bounds, `p > 1` -/

/-- The smooth approximation `ψ_ε(t) = √(t² + ε²) − ε` of `|t|`.
Reference: `Sobolev.Trace.sqrtApprox` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityLp.lean`). -/
def sqrtApprox (ε t : ℝ) : ℝ := Real.sqrt (t ^ 2 + ε ^ 2) - ε

/-- [tbnode: ref:2e966371a51e0016c2bab0cf] `|t| ≤ ψ_ε(t) + ε = √(t² + ε²)` for all reals `ε, t`.
Reference: `Sobolev.Trace.abs_le_sqrtApprox_add` (`TraceInequalityLp.lean`, lines 304–307). -/
lemma abs_le_sqrtApprox_add (ε t : ℝ) : |t| ≤ sqrtApprox ε t + ε := by
  unfold sqrtApprox
  have : |t| ≤ Real.sqrt (t ^ 2 + ε ^ 2) := Real.abs_le_sqrt (by nlinarith)
  linarith

/-- Reference: `Sobolev.Trace.hasDerivAt_sqrtApprox` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityLp.lean`). -/
lemma hasDerivAt_sqrtApprox {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (sqrtApprox ε) (t / Real.sqrt (t ^ 2 + ε ^ 2)) t := by
  have hpos : t ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + ε ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).add_const _
  have h2 := (h1.sqrt hpos).sub_const ε
  have h3 : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / (2 * Real.sqrt (t ^ 2 + ε ^ 2))
      = t / Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [← h3]
  exact h2

/-- [tbnode: ref:070729531e183635c3d11a2c] For `ε > 0`, `|t/√(t² + ε²)| ≤ 1`.
Reference: `Sobolev.Trace.abs_deriv_sqrtApprox_le` (`TraceInequalityLp.lean`, lines 322–326). -/
lemma abs_deriv_sqrtApprox_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |t / Real.sqrt (t ^ 2 + ε ^ 2)| ≤ 1 := by
  have hs : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact Real.abs_le_sqrt (by nlinarith)

/-- Reference: `Sobolev.Trace.contDiff_sqrtApprox` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityLp.lean`). -/
lemma contDiff_sqrtApprox {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (sqrtApprox ε) := by
  unfold sqrtApprox
  refine ContDiff.sub ?_ contDiff_const
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by positivity

end Sobolev.Trace

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology
open GeneralizedDivergenceStandalone

namespace Sobolev.TraceDivergence

variable {m : ℕ} {Ω : Set (EN m)}

/-! ### Boundary integrability -/

/-- A function continuous on the (compact) boundary of a bounded `C¹` domain is integrable
there with respect to the surface measure `μHE[m]`.
Reference: `Sobolev.TraceDivergence.integrableOn_frontier_of_continuousOn` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma integrableOn_frontier_of_continuousOn (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {f : EN m → ℝ}
    (hf : ContinuousOn f (frontier Ω)) : IntegrableOn f (frontier Ω) μHE[m] := by
  haveI : IsFiniteMeasure (μHE[m].restrict (frontier Ω)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_frontier_lt_top hm hΩ hb hC1
  obtain ⟨C, hC⟩ := (isCompact_frontier hb).exists_bound_of_continuousOn hf
  refine (integrable_const C).mono'
    (hf.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
  exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx => hC x hx

/-- The boundary has finite surface measure, as an instance for the restricted measure.
Reference: `Sobolev.TraceDivergence.isFiniteMeasure_restrict_frontier` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma isFiniteMeasure_restrict_frontier (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) :
    IsFiniteMeasure (μHE[m].restrict (frontier Ω)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact measure_frontier_lt_top hm hΩ hb hC1

/-! ### Pointwise calculus -/

/-- [tbnode: ref:2fc3687ccf4dc1dcbc563a3b] Young's inequality in the form `p (a^{p-1} b) ≤ (p-1) a^p + b^p` (`a, b ≥ 0`, `p > 1`).
Reference: `Sobolev.TraceDivergence.young_rpow_mul_le` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma young_rpow_mul_le {p : ℝ} (hp : 1 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p * (a ^ (p - 1) * b) ≤ (p - 1) * a ^ p + b ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hY := Real.young_inequality_of_nonneg hb (Real.rpow_nonneg ha (p - 1)) hpq
  have h1 : (a ^ (p - 1)) ^ (p / (p - 1)) = a ^ p := by
    rw [← Real.rpow_mul ha]
    congr 1
    field_simp
  rw [h1] at hY
  have h3 : p * (a ^ p / (p / (p - 1))) = (p - 1) * a ^ p := by
    rw [div_div_eq_mul_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hp0.ne']; ring
  have h4 : p * (b ^ p / p) = b ^ p := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp0.ne']
  calc p * (a ^ (p - 1) * b) = p * (b * a ^ (p - 1)) := by ring
    _ ≤ p * (b ^ p / p + a ^ p / (p / (p - 1))) := mul_le_mul_of_nonneg_left hY hp0.le
    _ = (p - 1) * a ^ p + b ^ p := by rw [mul_add, h3, h4]; ring

/-- `|u|^p` is `C¹` on an open set on which `u` is `C¹` (`p > 1`).
Reference: `Sobolev.TraceDivergence.contDiffOn_abs_rpow` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma contDiffOn_abs_rpow {O : Set (EN m)} {u : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O)
    {p : ℝ} (hp : 1 < p) : ContDiffOn ℝ 1 (fun y => |u y| ^ p) O := by
  have h := (contDiff_norm_rpow (E := ℝ) hp).comp_contDiffOn hu
  refine h.congr fun y _ => ?_
  simp [Function.comp, Real.norm_eq_abs]

/-- Chain rule on an open set: `D(|u|^p) x v = p |u x|^{p-2} u x · Du x v` (`p > 1`).
Reference: `Sobolev.TraceDivergence.fderiv_abs_rpow_apply_of_contDiffOn` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma fderiv_abs_rpow_apply_of_contDiffOn {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 1 u O) {p : ℝ} (hp : 1 < p) {x : EN m} (hx : x ∈ O) (v : EN m) :
    fderiv ℝ (fun y => |u y| ^ p) x v = p * |u x| ^ (p - 2) * u x * fderiv ℝ u x v := by
  have hd : HasFDerivAt (fun y => |u y| ^ p)
      ((p * |u x| ^ (p - 2) * u x) • fderiv ℝ u x) x :=
    (hasDerivAt_abs_rpow (u x) hp).comp_hasFDerivAt x
      (differentiableAt_of_contDiffOn hO hu hx).hasFDerivAt
  rw [hd.fderiv]
  simp [smul_eq_mul, mul_assoc]

/-- `|Du x (α x)| ≤ ‖Du x‖ Aα` whenever `‖α x‖ ≤ Aα`.
Reference: `Sobolev.TraceDivergence.abs_fderiv_apply_le` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma abs_fderiv_apply_le {u : EN m → ℝ} {α : EN m → EN m} {Aα : ℝ} {x : EN m}
    (hA : ‖α x‖ ≤ Aα) : |fderiv ℝ u x (α x)| ≤ ‖fderiv ℝ u x‖ * Aα :=
  calc |fderiv ℝ u x (α x)| = ‖fderiv ℝ u x (α x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖α x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ ‖fderiv ℝ u x‖ * Aα := mul_le_mul_of_nonneg_left hA (norm_nonneg _)

/-- [tbnode: ref:94c24036a5833ab7f078e480] **Pointwise divergence bound, `p > 1`**:
`div(|u|^p α) ≤ (p Aα + Dα)(‖Du‖^p + |u|^p)` where `‖α x‖ ≤ Aα`, `|div α x| ≤ Dα`.
Reference: `Sobolev.TraceDivergence.div_abs_rpow_smul_le` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma div_abs_rpow_smul_le {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 1 u O) {α : EN m → EN m} (hα : ContDiff ℝ 1 α) {p : ℝ} (hp : 1 < p)
    {Aα Dα : ℝ} {x : EN m} (hx : x ∈ O) (hA : ‖α x‖ ≤ Aα) (hD : |div α x| ≤ Dα) :
    div (fun y => |u y| ^ p • α y) x
      ≤ (p * Aα + Dα) * (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
  have hv : DifferentiableAt ℝ (fun y => |u y| ^ p) x :=
    differentiableAt_of_contDiffOn hO (contDiffOn_abs_rpow hu hp) hx
  have hαd : DifferentiableAt ℝ α x := (hα.differentiable one_ne_zero) x
  rw [div_smul_eq hv hαd, inner_gradient_apply, fderiv_abs_rpow_apply_of_contDiffOn hO hu hp hx]
  have hA0 : 0 ≤ Aα := (norm_nonneg _).trans hA
  have hD0 : 0 ≤ Dα := (abs_nonneg _).trans hD
  have hup : 0 ≤ |u x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have hup1 : 0 ≤ |u x| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
  have hDu : 0 ≤ ‖fderiv ℝ u x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have h1 : |u x| ^ (p - 2) * u x * fderiv ℝ u x (α x)
      ≤ |u x| ^ (p - 1) * |fderiv ℝ u x (α x)| :=
    Sobolev.Trace.abs_rpow_sub_two_mul_le hp _ _
  have h2 : |fderiv ℝ u x (α x)| ≤ ‖fderiv ℝ u x‖ * Aα := abs_fderiv_apply_le hA
  have h3 : p * (|u x| ^ (p - 1) * ‖fderiv ℝ u x‖) ≤ (p - 1) * |u x| ^ p + ‖fderiv ℝ u x‖ ^ p :=
    young_rpow_mul_le hp (abs_nonneg _) (norm_nonneg _)
  have h4 : |u x| ^ p * div α x ≤ |u x| ^ p * Dα :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hD) hup
  have h5 : p * |u x| ^ (p - 2) * u x * fderiv ℝ u x (α x)
      ≤ Aα * ((p - 1) * |u x| ^ p + ‖fderiv ℝ u x‖ ^ p) := by
    calc p * |u x| ^ (p - 2) * u x * fderiv ℝ u x (α x)
        = p * (|u x| ^ (p - 2) * u x * fderiv ℝ u x (α x)) := by ring
      _ ≤ p * (|u x| ^ (p - 1) * |fderiv ℝ u x (α x)|) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ p * (|u x| ^ (p - 1) * (‖fderiv ℝ u x‖ * Aα)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hup1) (by linarith)
      _ = Aα * (p * (|u x| ^ (p - 1) * ‖fderiv ℝ u x‖)) := by ring
      _ ≤ Aα * ((p - 1) * |u x| ^ p + ‖fderiv ℝ u x‖ ^ p) := mul_le_mul_of_nonneg_left h3 hA0
  have h6 : 0 ≤ Aα * ‖fderiv ℝ u x‖ ^ p * (p - 1) :=
    mul_nonneg (mul_nonneg hA0 hDu) (by linarith)
  have h7 : 0 ≤ Aα * |u x| ^ p := mul_nonneg hA0 hup
  have h8 : 0 ≤ Dα * ‖fderiv ℝ u x‖ ^ p := mul_nonneg hD0 hDu
  nlinarith [h4, h5, h6, h7, h8]

/-- `0 ≤ ψ_ε(t)` for the approximant `ψ_ε(t) = √(t² + ε²) − ε`, `ε ≥ 0`.
Reference: `Sobolev.TraceDivergence.sqrtApprox_nonneg` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma sqrtApprox_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ Sobolev.Trace.sqrtApprox ε t := by
  unfold Sobolev.Trace.sqrtApprox
  have : ε ≤ Real.sqrt (t ^ 2 + ε ^ 2) := by
    rw [Real.le_sqrt hε (by positivity)]
    nlinarith [sq_nonneg t]
  linarith

/-- `ψ_ε(t) ≤ |t|` for `ε ≥ 0`.
Reference: `Sobolev.TraceDivergence.sqrtApprox_le_abs` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma sqrtApprox_le_abs {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : Sobolev.Trace.sqrtApprox ε t ≤ |t| := by
  unfold Sobolev.Trace.sqrtApprox
  have : Real.sqrt (t ^ 2 + ε ^ 2) ≤ |t| + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs t, abs_nonneg t]
  linarith

/-- **Pointwise divergence bound, `p = 1`** (for the approximant `ψ_ε ∘ u`):
`div(ψ_ε(u) α) ≤ (Aα + Dα)(‖Du‖ + |u|)` where `‖α x‖ ≤ Aα`, `|div α x| ≤ Dα`.
Reference: `Sobolev.TraceDivergence.div_sqrtApprox_smul_le` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma div_sqrtApprox_smul_le {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 1 u O) {α : EN m → EN m} (hα : ContDiff ℝ 1 α) {ε : ℝ} (hε : 0 < ε)
    {Aα Dα : ℝ} {x : EN m} (hx : x ∈ O) (hA : ‖α x‖ ≤ Aα) (hD : |div α x| ≤ Dα) :
    div (fun y => Sobolev.Trace.sqrtApprox ε (u y) • α y) x
      ≤ (Aα + Dα) * (‖fderiv ℝ u x‖ + |u x|) := by
  have hud : DifferentiableAt ℝ u x := differentiableAt_of_contDiffOn hO hu hx
  have hd : HasFDerivAt (fun y => Sobolev.Trace.sqrtApprox ε (u y))
      ((u x / Real.sqrt (u x ^ 2 + ε ^ 2)) • fderiv ℝ u x) x :=
    (Sobolev.Trace.hasDerivAt_sqrtApprox hε (u x)).comp_hasFDerivAt x hud.hasFDerivAt
  have hαd : DifferentiableAt ℝ α x := (hα.differentiable one_ne_zero) x
  rw [div_smul_eq hd.differentiableAt hαd, inner_gradient_apply, hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have hA0 : 0 ≤ Aα := (norm_nonneg _).trans hA
  have hD0 : 0 ≤ Dα := (abs_nonneg _).trans hD
  have hc : |u x / Real.sqrt (u x ^ 2 + ε ^ 2)| ≤ 1 :=
    Sobolev.Trace.abs_deriv_sqrtApprox_le hε _
  have h2 : |fderiv ℝ u x (α x)| ≤ ‖fderiv ℝ u x‖ * Aα := abs_fderiv_apply_le hA
  have h1 : u x / Real.sqrt (u x ^ 2 + ε ^ 2) * fderiv ℝ u x (α x) ≤ ‖fderiv ℝ u x‖ * Aα := by
    calc u x / Real.sqrt (u x ^ 2 + ε ^ 2) * fderiv ℝ u x (α x)
        ≤ |u x / Real.sqrt (u x ^ 2 + ε ^ 2) * fderiv ℝ u x (α x)| := le_abs_self _
      _ = |u x / Real.sqrt (u x ^ 2 + ε ^ 2)| * |fderiv ℝ u x (α x)| := abs_mul _ _
      _ ≤ 1 * (‖fderiv ℝ u x‖ * Aα) := mul_le_mul hc h2 (abs_nonneg _) zero_le_one
      _ = ‖fderiv ℝ u x‖ * Aα := one_mul _
  have hs0 : 0 ≤ Sobolev.Trace.sqrtApprox ε (u x) := sqrtApprox_nonneg hε.le _
  have hs1 : Sobolev.Trace.sqrtApprox ε (u x) ≤ |u x| := sqrtApprox_le_abs hε.le _
  have h3 : Sobolev.Trace.sqrtApprox ε (u x) * div α x ≤ |u x| * Dα := by
    calc Sobolev.Trace.sqrtApprox ε (u x) * div α x
        ≤ Sobolev.Trace.sqrtApprox ε (u x) * Dα :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hD) hs0
      _ ≤ |u x| * Dα := mul_le_mul_of_nonneg_right hs1 hD0
  nlinarith [mul_nonneg hA0 (abs_nonneg (u x)), mul_nonneg hD0 (norm_nonneg (fderiv ℝ u x))]

/-! ### The trace inequality with explicit constant -/

variable {ν : EN m → EN m} {α : EN m → EN m}

/-- [tbnode: ref:f4024f81bbf91ae729d897be] **Trace inequality via the divergence theorem, `1 < p`**: if `‖α‖ ≤ Aα` and
`|div α| ≤ Dα` on `Ω̄` and `α · ν ≥ 1` on `∂Ω`, then for every `u ∈ C¹(O)`, `O ⊇ Ω̄` open,
`∫_{∂Ω} |u|^p dS ≤ (p Aα + Dα) ∫_Ω (‖Du‖^p + |u|^p)`.
Reference: `Sobolev.TraceDivergence.trace_rpow_le_of_bounds_of_one_lt` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
theorem trace_rpow_le_of_bounds_of_one_lt (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) (hν : IsOutwardNormal_ref Ω ν)
    (hα : ContDiff ℝ 1 α) (hαν : ∀ x ∈ frontier Ω, 1 ≤ ⟪α x, ν x⟫) {Aα Dα : ℝ}
    (hA : ∀ x ∈ closure Ω, ‖α x‖ ≤ Aα) (hD : ∀ x ∈ closure Ω, |div α x| ≤ Dα)
    {p : ℝ} (hp : 1 < p) {u : EN m → ℝ} {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) (hu : ContDiffOn ℝ 1 u O) :
    ∫ x in frontier Ω, |u x| ^ p ∂μHE[m]
      ≤ (p * Aα + Dα) * ∫ x in Ω, (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hfr : frontier Ω ⊆ O := frontier_subset_closure.trans hΩO
  have hv : ContDiffOn ℝ 1 (fun y => |u y| ^ p) O := contDiffOn_abs_rpow hu hp
  have hF : ContDiffOn ℝ 1 (fun y => |u y| ^ p • α y) O := hv.smul hα.contDiffOn
  have hDT := divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO hF hν
  -- boundary: |u|^p ≤ |u|^p ⟪α, ν⟫
  have hνc : ContinuousOn ν (frontier Ω) := continuousOn_of_isOutwardNormal_ref hΩ hC1 hν
  have hint1 : IntegrableOn (fun x => |u x| ^ p) (frontier Ω) μHE[m] :=
    integrableOn_frontier_of_continuousOn hm hΩ hb hC1 (hv.continuousOn.mono hfr)
  have hint2 : IntegrableOn (fun x => ⟪|u x| ^ p • α x, ν x⟫) (frontier Ω) μHE[m] :=
    integrableOn_frontier_of_continuousOn hm hΩ hb hC1
      ((hF.continuousOn.mono hfr).inner hνc)
  have hbdry : ∫ x in frontier Ω, |u x| ^ p ∂μHE[m]
      ≤ ∫ x in frontier Ω, ⟪|u x| ^ p • α x, ν x⟫ ∂μHE[m] := by
    refine setIntegral_mono_on hint1 hint2 isClosed_frontier.measurableSet fun x hx => ?_
    rw [real_inner_smul_left]
    exact le_mul_of_one_le_right (Real.rpow_nonneg (abs_nonneg _) _) (hαν x hx)
  -- interior: div F ≤ (p Aα + Dα)(‖Du‖^p + |u|^p)
  have hgc : ContinuousOn (fun x => (p * Aα + Dα) * (‖fderiv ℝ u x‖ ^ p + |u x| ^ p)) O := by
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact (hu.continuousOn_fderiv_of_isOpen hO le_rfl).norm.rpow_const
        fun x _ => Or.inr (by linarith)
    · exact hu.continuousOn.abs.rpow_const fun x _ => Or.inr (by linarith)
  have hint3 : IntegrableOn (div fun y => |u y| ^ p • α y) Ω volume :=
    integrableOn_of_continuousOn hb hΩO (continuousOn_div hO hF)
  have hint4 : IntegrableOn (fun x => (p * Aα + Dα) * (‖fderiv ℝ u x‖ ^ p + |u x| ^ p))
      Ω volume := integrableOn_of_continuousOn hb hΩO hgc
  have hint : ∫ x in Ω, div (fun y => |u y| ^ p • α y) x
      ≤ ∫ x in Ω, (p * Aα + Dα) * (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
    refine setIntegral_mono_on hint3 hint4 hΩ.measurableSet fun x hx => ?_
    exact div_abs_rpow_smul_le hO hu hα hp (hΩsub hx) (hA x (subset_closure hx))
      (hD x (subset_closure hx))
  rw [integral_const_mul] at hint
  linarith [hbdry, hDT, hint]

/-- [tbnode: ref:0dc04ee7c83981f340a9cdf5] **Trace inequality via the divergence theorem, `p = 1`**:
`∫_{∂Ω} |u| dS ≤ (Aα + Dα) ∫_Ω (‖Du‖ + |u|)` (via the approximants `ψ_ε ∘ u` and `ε → 0`).
Reference: `Sobolev.TraceDivergence.trace_abs_le_of_bounds` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
theorem trace_abs_le_of_bounds (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) (hν : IsOutwardNormal_ref Ω ν)
    (hα : ContDiff ℝ 1 α) (hαν : ∀ x ∈ frontier Ω, 1 ≤ ⟪α x, ν x⟫) {Aα Dα : ℝ}
    (hA : ∀ x ∈ closure Ω, ‖α x‖ ≤ Aα) (hD : ∀ x ∈ closure Ω, |div α x| ≤ Dα)
    {u : EN m → ℝ} {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) (hu : ContDiffOn ℝ 1 u O) :
    ∫ x in frontier Ω, |u x| ∂μHE[m]
      ≤ (Aα + Dα) * ∫ x in Ω, (‖fderiv ℝ u x‖ + |u x|) := by
  have hΩsub : Ω ⊆ O := subset_closure.trans hΩO
  have hfr : frontier Ω ⊆ O := frontier_subset_closure.trans hΩO
  have hνc : ContinuousOn ν (frontier Ω) := continuousOn_of_isOutwardNormal_ref hΩ hC1 hν
  haveI : IsFiniteMeasure (μHE[m].restrict (frontier Ω)) :=
    isFiniteMeasure_restrict_frontier hm hΩ hb hC1
  have hintu : IntegrableOn (fun x => |u x|) (frontier Ω) μHE[m] :=
    integrableOn_frontier_of_continuousOn hm hΩ hb hC1 (hu.continuousOn.mono hfr).abs
  -- the interior majorant
  have hgc : ContinuousOn (fun x => (Aα + Dα) * (‖fderiv ℝ u x‖ + |u x|)) O :=
    continuousOn_const.mul
      ((hu.continuousOn_fderiv_of_isOpen hO le_rfl).norm.add hu.continuousOn.abs)
  have hint4 : IntegrableOn (fun x => (Aα + Dα) * (‖fderiv ℝ u x‖ + |u x|)) Ω volume :=
    integrableOn_of_continuousOn hb hΩO hgc
  -- the ε-approximate inequality
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ x in frontier Ω, |u x| ∂μHE[m]
        ≤ (Aα + Dα) * (∫ x in Ω, (‖fderiv ℝ u x‖ + |u x|))
          + ε * μHE[m].real (frontier Ω) := by
    intro ε hε
    have hf : ContDiffOn ℝ 1 (fun y => Sobolev.Trace.sqrtApprox ε (u y)) O :=
      (Sobolev.Trace.contDiff_sqrtApprox hε).comp_contDiffOn hu
    have hF : ContDiffOn ℝ 1 (fun y => Sobolev.Trace.sqrtApprox ε (u y) • α y) O :=
      hf.smul hα.contDiffOn
    have hDT := divergence_theorem_vector_field hm hΩ hb hC1 hO hΩO hF hν
    have hint1 : IntegrableOn (fun x => Sobolev.Trace.sqrtApprox ε (u x)) (frontier Ω) μHE[m] :=
      integrableOn_frontier_of_continuousOn hm hΩ hb hC1 (hf.continuousOn.mono hfr)
    have hint2 : IntegrableOn (fun x => ⟪Sobolev.Trace.sqrtApprox ε (u x) • α x, ν x⟫)
        (frontier Ω) μHE[m] :=
      integrableOn_frontier_of_continuousOn hm hΩ hb hC1
        ((hF.continuousOn.mono hfr).inner hνc)
    have hintc : IntegrableOn (fun _ : EN m => ε) (frontier Ω) μHE[m] := integrable_const ε
    -- step 1: ∫ |u| ≤ ∫ ψ_ε(u) + ε |∂Ω|
    have hstep1 : ∫ x in frontier Ω, |u x| ∂μHE[m]
        ≤ (∫ x in frontier Ω, Sobolev.Trace.sqrtApprox ε (u x) ∂μHE[m])
          + ε * μHE[m].real (frontier Ω) := by
      have hintfe : IntegrableOn (fun x => Sobolev.Trace.sqrtApprox ε (u x) + ε)
          (frontier Ω) μHE[m] := hint1.add hintc
      have h : ∫ x in frontier Ω, |u x| ∂μHE[m]
          ≤ ∫ x in frontier Ω, (Sobolev.Trace.sqrtApprox ε (u x) + ε) ∂μHE[m] :=
        setIntegral_mono_on hintu hintfe isClosed_frontier.measurableSet
          fun x _ => Sobolev.Trace.abs_le_sqrtApprox_add ε (u x)
      rw [integral_add hint1 hintc, setIntegral_const, smul_eq_mul] at h
      linarith [h, mul_comm ε (μHE[m].real (frontier Ω))]
    -- step 2: ∫ ψ_ε(u) ≤ ∫ ψ_ε(u) ⟪α, ν⟫
    have hstep2 : ∫ x in frontier Ω, Sobolev.Trace.sqrtApprox ε (u x) ∂μHE[m]
        ≤ ∫ x in frontier Ω, ⟪Sobolev.Trace.sqrtApprox ε (u x) • α x, ν x⟫ ∂μHE[m] := by
      refine setIntegral_mono_on hint1 hint2 isClosed_frontier.measurableSet fun x hx => ?_
      rw [real_inner_smul_left]
      exact le_mul_of_one_le_right (sqrtApprox_nonneg hε.le _) (hαν x hx)
    -- step 3: ∫_Ω div F_ε ≤ (Aα + Dα) ∫_Ω (‖Du‖ + |u|)
    have hint3 : IntegrableOn (div fun y => Sobolev.Trace.sqrtApprox ε (u y) • α y) Ω volume :=
      integrableOn_of_continuousOn hb hΩO (continuousOn_div hO hF)
    have hstep3 : ∫ x in Ω, div (fun y => Sobolev.Trace.sqrtApprox ε (u y) • α y) x
        ≤ ∫ x in Ω, (Aα + Dα) * (‖fderiv ℝ u x‖ + |u x|) := by
      refine setIntegral_mono_on hint3 hint4 hΩ.measurableSet fun x hx => ?_
      exact div_sqrtApprox_smul_le hO hu hα hε (hΩsub hx) (hA x (subset_closure hx))
        (hD x (subset_closure hx))
    rw [integral_const_mul] at hstep3
    linarith [hstep1, hstep2, hDT, hstep3]
  -- let ε → 0
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hM0 : 0 ≤ μHE[m].real (frontier Ω) := measureReal_nonneg
  have hε : 0 < δ / (μHE[m].real (frontier Ω) + 1) := div_pos hδ (by linarith)
  have h := key _ hε
  have hle : δ / (μHE[m].real (frontier Ω) + 1) * μHE[m].real (frontier Ω) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Trace inequality via the divergence theorem, `1 ≤ p`**, explicit constant `p Aα + Dα`.
Reference: `Sobolev.TraceDivergence.trace_rpow_le_of_bounds` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
theorem trace_rpow_le_of_bounds (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) (hν : IsOutwardNormal_ref Ω ν)
    (hα : ContDiff ℝ 1 α) (hαν : ∀ x ∈ frontier Ω, 1 ≤ ⟪α x, ν x⟫) {Aα Dα : ℝ}
    (hA : ∀ x ∈ closure Ω, ‖α x‖ ≤ Aα) (hD : ∀ x ∈ closure Ω, |div α x| ≤ Dα)
    {p : ℝ} (hp : 1 ≤ p) {u : EN m → ℝ} {O : Set (EN m)} (hO : IsOpen O)
    (hΩO : closure Ω ⊆ O) (hu : ContDiffOn ℝ 1 u O) :
    ∫ x in frontier Ω, |u x| ^ p ∂μHE[m]
      ≤ (p * Aα + Dα) * ∫ x in Ω, (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
  rcases hp.lt_or_eq with hp1 | hp1
  · exact trace_rpow_le_of_bounds_of_one_lt hm hΩ hb hC1 hν hα hαν hA hD hp1 hO hΩO hu
  · subst hp1
    simp only [Real.rpow_one, one_mul]
    exact trace_abs_le_of_bounds hm hΩ hb hC1 hν hα hαν hA hD hO hΩO hu

/-! ### The existence form -/

/-- A `C¹` vector field and its divergence are bounded on the compact set `Ω̄`.
Reference: `Sobolev.TraceDivergence.exists_bounds_closure` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
lemma exists_bounds_closure (hb : Bornology.IsBounded Ω) (hα : ContDiff ℝ 1 α) :
    ∃ Aα Dα : ℝ, (∀ x ∈ closure Ω, ‖α x‖ ≤ Aα) ∧ (∀ x ∈ closure Ω, |div α x| ≤ Dα) := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨A, hA⟩ := hcl.exists_bound_of_continuousOn hα.continuous.continuousOn
  obtain ⟨D, hD⟩ := hcl.exists_bound_of_continuousOn
    ((continuousOn_div isOpen_univ hα.contDiffOn).mono (subset_univ _))
  refine ⟨A, D, hA, fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hD x hx

/-- **Trace inequality on a bounded `C¹` domain (Evans 5.7)**: there is a constant `C`
(independent of `u` and of the open neighbourhood `O ⊇ Ω̄` on which `u` is `C¹`) with
`∫_{∂Ω} |u|^p dS ≤ C ∫_Ω (‖Du‖^p + |u|^p)` for all `u ∈ C¹(Ω̄)`, `1 ≤ p < ∞`.
Reference: `Sobolev.TraceDivergence.exists_trace_const` (`PDE/FunctionSpaces/SobolevSpace/TraceInequalityDivergence.lean`). -/
theorem exists_trace_const (hm : 0 < m) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) (hν : IsOutwardNormal_ref Ω ν)
    (hα : ContDiff ℝ 1 α) (hαν : ∀ x ∈ frontier Ω, 1 ≤ ⟪α x, ν x⟫) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ (u : EN m → ℝ) (O : Set (EN m)), IsOpen O → closure Ω ⊆ O →
      ContDiffOn ℝ 1 u O →
      ∫ x in frontier Ω, |u x| ^ p ∂μHE[m]
        ≤ C * ∫ x in Ω, (‖fderiv ℝ u x‖ ^ p + |u x| ^ p) := by
  obtain ⟨A, D, hA, hD⟩ := exists_bounds_closure hb hα
  exact ⟨p * A + D, fun u O hO hΩO hu =>
    trace_rpow_le_of_bounds hm hΩ hb hC1 hν hα hαν hA hD hp hO hΩO hu⟩

end Sobolev.TraceDivergence

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set Bornology Filter Topology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-! ### `L²` norms as integrals, and the Dirichlet energy -/

/-- `‖toLp φ‖² = ∫ φ²` for `φ ∈ L²(μ)`.
Reference: `Sobolev.DomainEN.norm_toLp_sq_eq_integral_sq` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem norm_toLp_sq_eq_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → ℝ}
    (hφ : MemLp φ 2 μ) : ‖hφ.toLp φ‖ ^ 2 = ∫ x, φ x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)

/-- `L²(∂Ω, dS)`: square-integrable functions on `frontier Ω` for the surface measure `μHE[m]`.
Reference: `Sobolev.DomainEN.L2Boundary_ref` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
abbrev L2Boundary_ref (m : ℕ) (Ω : Set (EN m)) : Type := Lp ℝ 2 (μHE[m].restrict (frontier Ω))

variable (hm : 0 < m) (hC1 : HasC1Boundary Ω)

include hΩ hb hm hC1 in
/-- A continuous function is in `L²(∂Ω)` (bounded on the compact boundary of finite area).
Reference: `Sobolev.DomainEN.memLp_frontier_of_continuous` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem memLp_frontier_of_continuous {u : EN m → ℝ} (hu : Continuous u) :
    MemLp u 2 (μHE[m].restrict (frontier Ω)) := by
  haveI := Sobolev.TraceDivergence.isFiniteMeasure_restrict_frontier hm hΩ hb hC1
  obtain ⟨C, hC⟩ := (isCompact_frontier hb).exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C
    (ae_restrict_of_forall_mem isClosed_frontier.measurableSet hC)

/-- **The trace of a `C¹` function**: its restriction to `∂Ω` as an element of `L²(∂Ω)`.
Reference: `Sobolev.DomainEN.traceC1` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def traceC1 {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) : L2Boundary_ref m Ω :=
  (memLp_frontier_of_continuous hΩ hb hm hC1 hu.continuous).toLp u

/-- Reference: `Sobolev.DomainEN.norm_traceC1_sq` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem norm_traceC1_sq {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    ‖traceC1 hΩ hb hm hC1 hu‖ ^ 2 = ∫ x in frontier Ω, u x ^ 2 ∂μHE[m] :=
  norm_toLp_sq_eq_integral_sq _

/-- Reference: `Sobolev.DomainEN.traceC1_add` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem traceC1_add {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    traceC1 hΩ hb hm hC1 (hu.add hv) = traceC1 hΩ hb hm hC1 hu + traceC1 hΩ hb hm hC1 hv :=
  MemLp.toLp_add _ _

/-- Reference: `Sobolev.DomainEN.traceC1_smul` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem traceC1_smul (c : ℝ) {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    traceC1 hΩ hb hm hC1 (hu.const_smul c) = c • traceC1 hΩ hb hm hC1 hu :=
  MemLp.toLp_const_smul c (memLp_frontier_of_continuous hΩ hb hm hC1 hu.continuous)

/-! ### Well-definedness: the `H¹` class determines the boundary values -/

/-- Two `C¹` functions with the same `H¹(Ω)` class agree on `closure Ω` (a.e. equality of
continuous functions on the open set `Ω` is equality, which extends to the closure).
Reference: `Sobolev.DomainEN.eqOn_closure_of_c1Class_eq` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem eqOn_closure_of_c1Class_eq {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (h : c1Class hΩ hb hu = c1Class hΩ hb hv) : EqOn u v (closure Ω) := by
  have hae : (u ∘ (toPi m).symm : RN m → ℝ) =ᵐ[μΩ Ω] v ∘ (toPi m).symm := by
    have h1 := c1Class_coe hΩ hb hu
    have h2 := c1Class_coe hΩ hb hv
    rw [h] at h1
    exact h1.symm.trans h2
  have hEq : EqOn (u ∘ (toPi m).symm) (v ∘ (toPi m).symm) (toPi m '' Ω) :=
    Measure.eqOn_open_of_ae_eq hae (isOpen_image_toPi hΩ)
      (continuous_comp_toPi_symm hu.continuous).continuousOn
      (continuous_comp_toPi_symm hv.continuous).continuousOn
  have hΩeq : EqOn u v Ω := fun x hx => by
    have := hEq (mem_image_of_mem _ hx)
    simpa using this
  exact hΩeq.of_subset_closure hu.continuous.continuousOn hv.continuous.continuousOn
    subset_closure le_rfl

/-- The trace of a `C¹` function only depends on its `H¹(Ω)` class.
Reference: `Sobolev.DomainEN.traceC1_eq_of_c1Class_eq` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem traceC1_eq_of_c1Class_eq {u v : EN m → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (h : c1Class hΩ hb hu = c1Class hΩ hb hv) :
    traceC1 hΩ hb hm hC1 hu = traceC1 hΩ hb hm hC1 hv :=
  MemLp.toLp_congr _ _ (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun _ hx =>
    eqOn_closure_of_c1Class_eq hΩ hb hu hv h (frontier_subset_closure hx))

/-! ### The trace on the subspace of `C¹` classes -/

/-- A `C¹` representative of an element of `C1Range`.
Reference: `Sobolev.DomainEN.C1Range.rep` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def C1Range.rep (f : C1Range hΩ hb) : EN m → ℝ := Classical.choose f.2

/-- Reference: `Sobolev.DomainEN.C1Range.rep_contDiff` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem C1Range.rep_contDiff (f : C1Range hΩ hb) : ContDiff ℝ 1 (C1Range.rep hΩ hb f) :=
  (Classical.choose_spec f.2).elim fun hu _ => hu

/-- Reference: `Sobolev.DomainEN.C1Range.c1Class_rep` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem C1Range.c1Class_rep (f : C1Range hΩ hb) :
    c1Class hΩ hb (C1Range.rep_contDiff hΩ hb f) = f :=
  (Classical.choose_spec f.2).elim fun _ h => h.symm

/-- The trace on `C1Range`, as a linear map.
Reference: `Sobolev.DomainEN.traceLin` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def traceLin : C1Range hΩ hb →ₗ[ℝ] L2Boundary_ref m Ω where
  toFun f := traceC1 hΩ hb hm hC1 (C1Range.rep_contDiff hΩ hb f)
  map_add' f g := by
    have h : c1Class hΩ hb (C1Range.rep_contDiff hΩ hb (f + g))
        = c1Class hΩ hb ((C1Range.rep_contDiff hΩ hb f).add (C1Range.rep_contDiff hΩ hb g)) := by
      rw [C1Range.c1Class_rep,
        c1Class_add hΩ hb (C1Range.rep_contDiff hΩ hb f) (C1Range.rep_contDiff hΩ hb g),
        C1Range.c1Class_rep, C1Range.c1Class_rep]
      rfl
    rw [traceC1_eq_of_c1Class_eq hΩ hb hm hC1 (C1Range.rep_contDiff hΩ hb (f + g))
      ((C1Range.rep_contDiff hΩ hb f).add (C1Range.rep_contDiff hΩ hb g)) h,
      traceC1_add hΩ hb hm hC1 (C1Range.rep_contDiff hΩ hb f) (C1Range.rep_contDiff hΩ hb g)]
  map_smul' c f := by
    have h : c1Class hΩ hb (C1Range.rep_contDiff hΩ hb (c • f))
        = c1Class hΩ hb ((C1Range.rep_contDiff hΩ hb f).const_smul c) := by
      rw [C1Range.c1Class_rep, c1Class_smul hΩ hb c (C1Range.rep_contDiff hΩ hb f),
        C1Range.c1Class_rep]
      rfl
    rw [traceC1_eq_of_c1Class_eq hΩ hb hm hC1 (C1Range.rep_contDiff hΩ hb (c • f))
      ((C1Range.rep_contDiff hΩ hb f).const_smul c) h,
      traceC1_smul hΩ hb hm hC1 c (C1Range.rep_contDiff hΩ hb f)]
    rfl

/-- Reference: `Sobolev.DomainEN.traceLin_apply` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem traceLin_apply (f : C1Range hΩ hb) :
    traceLin hΩ hb hm hC1 f = traceC1 hΩ hb hm hC1 (C1Range.rep_contDiff hΩ hb f) := rfl

/-! ### The trace inequality as a hypothesis, and the bounded trace -/

/-- **The `L²` trace inequality for `C¹` functions** with constant `C ≥ 0`:
`∫_{∂Ω} u² dS ≤ C (∫_Ω u² + ∫_Ω ‖∇u‖²)` for every `u ∈ C¹(ℝⁿ)`.
Reference: `Sobolev.DomainEN.TraceBound` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def TraceBound (Ω : Set (EN m)) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ u : EN m → ℝ, ContDiff ℝ 1 u →
    ∫ x in frontier Ω, u x ^ 2 ∂μHE[m] ≤ C * ((∫ x in Ω, u x ^ 2) + ∫ x in Ω, ‖gradient u x‖ ^ 2)

/-- The norm of the gradient is the norm of the Fréchet derivative.
Reference: `Sobolev.DomainEN.norm_gradient_eq_norm_fderiv` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem norm_gradient_eq_norm_fderiv (u : EN m → ℝ) (x : EN m) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ :=
  (InnerProductSpace.toDual ℝ (EN m)).symm.norm_map _

/-- The gradient of a `C¹` function is continuous.
Reference: `Sobolev.DomainEN.continuous_gradient_of_contDiff` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem continuous_gradient_of_contDiff {u : EN m → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous fun x => gradient u x :=
  (InnerProductSpace.toDual ℝ (EN m)).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

include hΩ hb hm hC1 in
/-- **The trace inequality from a transversal field**: a `C¹` vector field `α` with `⟪α, ν⟫ ≥ 1` on
`∂Ω` yields `TraceBound Ω C` for some `C` (the divergence-theorem trace inequality
`Sobolev.TraceDivergence.exists_trace_const` with `p = 2`).
Reference: `Sobolev.DomainEN.traceBound_of_transversal` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem traceBound_of_transversal (hν : IsOutwardNormal_ref Ω ν) {α : EN m → EN m}
    (hα : ContDiff ℝ 1 α) (hαν : ∀ x ∈ frontier Ω, 1 ≤ ⟪α x, ν x⟫) :
    ∃ C : ℝ, TraceBound Ω C := by
  obtain ⟨C, hC⟩ := Sobolev.TraceDivergence.exists_trace_const hm hΩ hb hC1 hν hα hαν
    (p := 2) one_le_two
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  have h := hC u univ isOpen_univ (subset_univ _) hu.contDiffOn
  have hL : ∫ x in frontier Ω, |u x| ^ (2 : ℝ) ∂μHE[m] = ∫ x in frontier Ω, u x ^ 2 ∂μHE[m] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ => by
      rw [Real.rpow_two, sq_abs]
  have hR : ∫ x in Ω, (‖fderiv ℝ u x‖ ^ (2 : ℝ) + |u x| ^ (2 : ℝ))
      = (∫ x in Ω, u x ^ 2) + ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
    rw [add_comm, ← integral_add]
    · exact setIntegral_congr_fun hΩ.measurableSet fun x _ => by
        rw [Real.rpow_two, Real.rpow_two, sq_abs, norm_gradient_eq_norm_fderiv, add_comm]
    · exact integrableOn_of_continuous hb ((continuous_gradient_of_contDiff hu).norm.pow 2)
    · exact integrableOn_of_continuous hb (hu.continuous.pow 2)
  rw [hL, hR] at h
  have hnn : 0 ≤ (∫ x in Ω, u x ^ 2) + ∫ x in Ω, ‖gradient u x‖ ^ 2 :=
    add_nonneg (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)

variable {C : ℝ} (hC : TraceBound Ω C)

include hC in
/-- The trace is bounded on `C1Range`: `‖traceLin f‖ ≤ √C ‖f‖`.
Reference: `Sobolev.DomainEN.norm_traceLin_le` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem norm_traceLin_le (f : C1Range hΩ hb) :
    ‖traceLin hΩ hb hm hC1 f‖ ≤ Real.sqrt C * ‖f‖ := by
  have h := hC.2 _ (C1Range.rep_contDiff hΩ hb f)
  rw [← norm_sq_c1Class hΩ hb (C1Range.rep_contDiff hΩ hb f), C1Range.c1Class_rep] at h
  have hsq : ‖traceLin hΩ hb hm hC1 f‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.1, traceLin_apply, norm_traceC1_sq]
    exact h
  calc ‖traceLin hΩ hb hm hC1 f‖
      = Real.sqrt (‖traceLin hΩ hb hm hC1 f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt C * ‖f‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * ‖f‖ := Real.sqrt_sq (by positivity)

/-- The trace on `C1Range` as a continuous linear map.
Reference: `Sobolev.DomainEN.traceCLM` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def traceCLM : C1Range hΩ hb →L[ℝ] L2Boundary_ref m Ω :=
  LinearMap.mkContinuous (traceLin hΩ hb hm hC1) (Real.sqrt C) (norm_traceLin_le hΩ hb hm hC1 hC)

/-- **The trace operator** `H1Bar → L²(∂Ω)`: the unique continuous extension of the restriction
map `u ↦ u|_{∂Ω}` from the dense subspace of `C¹` classes.
Reference: `Sobolev.DomainEN.trace` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def trace : H1Bar hΩ hb →L[ℝ] L2Boundary_ref m Ω :=
  (traceCLM hΩ hb hm hC1 hC).extend (C1Range.toH1Bar hΩ hb)

include hΩ hb hm hC1 in
/-- [tbnode: ref:1b5cdfd2f2d653aed51bcbf7] **The `L²` trace inequality on a bounded `C¹` domain**: `∃ C, TraceBound Ω C`, from the
transversal field `exists_transversal_field` and `traceBound_of_transversal`.
Reference: `Sobolev.DomainEN.exists_traceBound` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem exists_traceBound : ∃ C : ℝ, TraceBound Ω C := by
  obtain ⟨ν, hν⟩ := exists_isOutwardNormal hΩ hC1
  obtain ⟨α, hα, hαν⟩ := exists_transversal_field hΩ hb hC1 hν
  exact traceBound_of_transversal hΩ hb hm hC1 hν hα hαν

/-- A trace constant of `Ω`: some `C` with `TraceBound Ω C`.
Reference: `Sobolev.DomainEN.traceConst` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def traceConst : ℝ := Classical.choose (exists_traceBound hΩ hb hm hC1)

/-- Reference: `Sobolev.DomainEN.traceBound_traceConst` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
theorem traceBound_traceConst : TraceBound Ω (traceConst hΩ hb hm hC1) :=
  Classical.choose_spec (exists_traceBound hΩ hb hm hC1)

/-- **The trace operator** `H1Bar → L²(∂Ω)` on a bounded `C¹` domain (unconditional form of
`trace`).
Reference: `Sobolev.DomainEN.traceOp` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorEN.lean`). -/
def traceOp : H1Bar hΩ hb →L[ℝ] L2Boundary_ref m Ω :=
  trace hΩ hb hm hC1 (traceBound_traceConst hΩ hb hm hC1)

end Sobolev.DomainEN

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)

/-- The identification `H¹(Ω) → H1Bar` when `C¹(Ω̄)` is dense (`H1Bar = ⊤`): `v ↦ ⟨v, _⟩`, an
isometry.
Reference: `Sobolev.DomainEN.toH1Bar` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorH1Full.lean`). -/
def toH1Bar (htop : H1Bar hΩ hb = ⊤) : H1 Ω hΩ →L[ℝ] H1Bar hΩ hb :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨v, htop ▸ Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by rw [one_mul]; exact le_rfl)

/-- **The trace operator `H¹(Ω) → L²(∂Ω)`** on a bounded `C¹` domain in which `C¹(Ω̄)` is dense
in `H¹(Ω)`: the extension by continuity of the restriction to `∂Ω` (`traceOp`), now defined on all
of `H¹(Ω)`. Its boundedness is the trace theorem.
Reference: `Sobolev.DomainEN.traceOpFull` (`PDE/FunctionSpaces/SobolevSpace/TraceOperatorH1Full.lean`). -/
def traceOpFull (htop : H1Bar hΩ hb = ⊤) : H1 Ω hΩ →L[ℝ] L2Boundary_ref m Ω :=
  (traceOp hΩ hb hm hC1).comp (toH1Bar hΩ hb htop)

end Sobolev.DomainEN

end

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set Bornology
open GeneralizedDivergenceStandalone
open scoped ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

namespace C1Domain

variable {m : ℕ} {Ω : Set (EN m)}

end C1Domain

end Sobolev

end Library

namespace Library

noncomputable section

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end

end Library

namespace Library

/-! ### The chain rule for `|u|^p` on any normed space -/

section

end

namespace Sobolev.Trace

end Sobolev.Trace

end Library

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.DomainEN

end Library
