import Mathlib
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheorem
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Library.DirichletLaplacian
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.DifferenceQuotients.Library.DifferenceQuotients
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevC1Extension
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceOperator
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces

namespace GraduateBatchB30
open _root_.Library

/-!
# Sobolev-space toolkit for Dirichlet boundary regularity (test-function density, positive/negative parts and `|u|` in `H¹₀`, weak Laplacian, Poisson weak solutions, chart volume diffeomorphisms, Robin/Laplace interior regularity in `EN m`).

Adapted from the PDE reference snapshot (`../archon_harness/reference_data/source/PDE/`), restricted to the
declarations of the dependency cone of `ref:358d4afbd3ccffe87a974381`
(`Elliptic.DirichletSpectral.exists_positive_eigenfunction_closure`) that the Library lacks.
Reuse rationale: Dirichlet boundary regularity and the variational first eigenvalue are standard
elliptic infrastructure (Evans §6.3, §6.5) used by every eigenfunction-expansion argument on smooth domains.
Source modules, in dependency order:
* `PDE/Background/Calculus/PartitionOfUnity.lean`
* `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean`
* `PDE/Background/FunctionalAnalysis/CompactSymmetricTopEigenvalue.lean`
* `PDE/Background/FunctionalAnalysis/HilbertBoundedSeqWeakSubseq.lean`
* `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean`
* `PDE/FunctionSpaces/SobolevSpace/LpFunctionSpaces.lean`
* `PDE/FunctionSpaces/SobolevSpace/TangentialPointwiseBound.lean`
* `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothBoundary.lean`
* `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothChartPartition.lean`
* `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffExistence.lean`
* `PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean`
* `PDE/Basics/Laplace/MeanValuePropertyND.lean`
* `PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean`
* `PDE/FunctionSpaces/SobolevSpace/ZeroWeakGradientExplicit.lean`
* `PDE/Basics/Laplace/NewtonianPotentialL2WeakFormND.lean`
* `PDE/Basics/Laplace/SuperharmonicMinimumPrincipleEuclidean.lean`
* `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean`
* `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`
* `PDE/FunctionSpaces/SobolevSpace/TestFunctionsDense.lean`
* `PDE/FunctionSpaces/SobolevSpace/ZeroElement.lean`
* `PDE/Equations/Elliptic/DirichletPrinciple.lean`
* `PDE/Equations/Elliptic/DivergenceForm/LaplacePotentialLaxMilgram.lean`
* `PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean`
* `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`
* `PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean`
* `PDE/FunctionSpaces/SobolevSpace/PositivePart.lean`
* `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean`
* `PDE/Equations/Elliptic/DivergenceForm/CaccioppoliWkpU.lean`
* `PDE/Equations/Elliptic/HelmholtzLaxMilgram.lean`
* `PDE/Equations/Elliptic/RayleighQuotient.lean`
* `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`
* `PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean`
* `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean`
* `PDE/FunctionSpaces/SobolevSpace/PoincareCompactEmbedding.lean`
* `PDE/Equations/Elliptic/DirichletPrincipleExplicit.lean`
* `PDE/Equations/Elliptic/DivergenceForm/ConvexSubsolutionsLocal.lean`
* `PDE/Equations/Elliptic/PoissonWeakSolution.lean`
* `PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean`
* `PDE/FunctionSpaces/SobolevSpace/ContDiffOnClosureSobolev.lean`
* `PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`
* `PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean`
* `PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`
* `PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`
* `PDE/FunctionSpaces/SobolevSpace/WeakLaplacianElem.lean`
* `PDE/FunctionSpaces/SobolevSpace/ZeroTraceContinuousRep1D.lean`
* `PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean`
* `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean`
-/

/-! ### Ported from `PDE/Background/Calculus/PartitionOfUnity.lean` -/

namespace Library
open _root_.Library

open Set Filter Topology Metric MeasureTheory Function

open scoped Convolution ContDiff

namespace SmoothCutoff
open _root_.Library.SmoothCutoff

section Topological

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {O : Set X}

end Topological

section Mollified

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E)) (μ : Measure E) (W : Set E)
  [μ.IsAddHaarMeasure]

variable {φ μ W}

end Mollified

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Cutoff

end SmoothCutoff

end Library

/-! ### Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/GeneralizedDivergence.lean` -/

namespace Library
open _root_.Library

noncomputable section

namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone

section

variable (m : ℕ)

variable {m}

variable (f : EM m → ℝ) (U : Set (EM m))

variable {f U}

end

section

open MeasureTheory Measure Module Matrix

open scoped RealInnerProductSpace

variable {m : ℕ} (p : EM m) (c : ℝ)

end

section

open MeasureTheory Measure

open scoped ENNReal NNReal

variable {m : ℕ} (f : EM m → ℝ)

variable {f} {U Q : Set (EM m)} {zQ : EM m} {ε : ℝ}

end

section

open MeasureTheory Measure Set Filter Topology

open scoped ENNReal NNReal

variable {m : ℕ}

section Dyadic

variable {U : Set (EM m)} {σ : ℝ}

end Dyadic

end

section

open MeasureTheory Measure Set

variable {m : ℕ}

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

variable {Ω : Set (EN m)}

namespace CylinderChart
open _root_.Library.GeneralizedDivergenceStandalone.CylinderChart

end CylinderChart

section NormalTheory

variable (c : CylinderChart Ω) {z : (EM m)}

end NormalTheory

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal Topology Manifold

variable {m : ℕ}

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

end Generic

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal Topology

variable {m : ℕ}

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal Topology Manifold

variable {m : ℕ}

variable {Ω : Set (EN m)}

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ}

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal Topology

variable {m : ℕ}

variable {Ω : Set (EN m)}

end

section

open MeasureTheory Set Filter

open scoped RealInnerProductSpace ENNReal NNReal Topology

variable {m : ℕ} {Ω : Set (EN m)}

variable {ν : EN m → EN m}

end

end GeneralizedDivergenceStandalone

end

end Library

/-! ### Ported from `PDE/Background/FunctionalAnalysis/CompactSymmetricTopEigenvalue.lean` -/

namespace Library
open _root_.Library

open scoped InnerProductSpace NNReal ENNReal

namespace CompactSymmetric
open _root_.Library.CompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a positive operator, every eigenvalue is nonnegative.
Reference: `CompactSymmetric.eigenvalue_nonneg_of_nonneg` (`PDE/Background/FunctionalAnalysis/CompactSymmetricTopEigenvalue.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
theorem eigenvalue_nonneg_of_nonneg (T : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) μ) : 0 ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : T v = μ • v := hv.apply_eq_smul
  have h2 : ⟪T v, v⟫_ℝ = μ * ‖v‖ ^ 2 := by
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity [norm_pos_iff.mpr hv.2]
  have := hpos v
  rw [h2] at this
  exact nonneg_of_mul_nonneg_left this hv2

variable [CompleteSpace E]

end CompactSymmetric

end Library

/-! ### Ported from `PDE/Background/FunctionalAnalysis/HilbertBoundedSeqWeakSubseq.lean` -/

namespace Library
open _root_.Library

open Filter Topology

open scoped InnerProductSpace

end Library

/-! ### Ported from `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ContDiff

namespace PDE.Background.FunctionalAnalysis.TestFunctionPairingND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

end PDE.Background.FunctionalAnalysis.TestFunctionPairingND

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LpFunctionSpaces.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open ENNReal

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialPointwiseBound.lean` -/

namespace Library
open _root_.Library

open Finset

namespace Sobolev
open _root_.Library.Sobolev

end Sobolev

end Library

/-! ### Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothBoundary.lean` -/

namespace Library
open _root_.Library

open scoped ContDiff

namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

/-! ### Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothChartPartition.lean` -/

namespace Library
open _root_.Library

open Set Filter Topology

open scoped ContDiff Manifold

namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffExistence.lean` -/

namespace Library
open _root_.Library

open Set

open scoped Manifold ContDiff

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

end Sobolev

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

end Library

/-! ### Ported from `PDE/Basics/Laplace/MeanValuePropertyND.lean` -/

namespace Library
open _root_.Library

namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone

namespace MeanValueND
open _root_.Library.GeneralizedDivergenceStandalone.MeanValueND

open MeasureTheory Set Filter Topology

open scoped RealInnerProductSpace ENNReal Pointwise

variable {m : ℕ}

section MathlibLaplacian

open InnerProductSpace

open scoped Laplacian

end MathlibLaplacian

end MeanValueND

end GeneralizedDivergenceStandalone

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/SobolevSpaces.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open ENNReal

open Filter Topology

open NNReal

section Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ZeroWeakGradientExplicit.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open scoped ENNReal

variable {d : ℕ+}

namespace Mollifier
open _root_.Library.Mollifier

end Mollifier

end Library

/-! ### Ported from `PDE/Basics/Laplace/NewtonianPotentialL2WeakFormND.lean` -/

namespace Library
open _root_.Library

namespace Laplace.NewtonianL2ND
open _root_.Library.Laplace

open MeasureTheory Set Filter Topology InnerProductSpace

open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
  Laplace.RepresentationND

open scoped RealInnerProductSpace ENNReal Laplacian

variable {m : ℕ}

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end Laplacian

end Laplace.NewtonianL2ND

end Library

/-! ### Ported from `PDE/Basics/Laplace/SuperharmonicMinimumPrincipleEuclidean.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set InnerProductSpace

open scoped Laplacian

namespace Laplace.MeanValueEuclidean
open _root_.Library.Laplace
open _root_.Library.Laplace.MeanValueEuclidean

end Laplace.MeanValueEuclidean

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open ENNReal

open Filter Topology

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

/-- `μU d univ = volume` is finite on compacts (reference: the unnamed instance of
`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
instance instIsFiniteMeasureOnCompacts_μU_univ : IsFiniteMeasureOnCompacts (μU d univ) := by
  rw [μU_univ]; infer_instance

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TestFunctionsDense.lean` -/

namespace Library
open _root_.Library

open MeasureTheory ENNReal Filter Topology Metric

open scoped Convolution

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The convolution of a function supported in a compact `K` with a bump of radius `≤ δ` is
supported in the closed `δ`-thickening of `K`.
Reference: `Sobolev.tsupport_convolution_normed_subset` (`PDE/FunctionSpaces/SobolevSpace/TestFunctionsDense.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
theorem tsupport_convolution_normed_subset {K : Set (Fin d → ℝ)} {h : (Fin d → ℝ) → ℝ}
    (hh : Function.support h ⊆ K) (φ : ContDiffBump (0 : Fin d → ℝ)) {δ : ℝ} (hδ : φ.rOut ≤ δ) :
    tsupport (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ.normed volume) ⊆ cthickening δ K := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  have hsub := support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (f := h) (g := φ.normed volume) hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsub
  rw [φ.support_normed_eq] at hb
  refine mem_cthickening_of_dist_le x a δ _ (hh ha) ?_
  rw [← hab, dist_eq_norm, add_sub_cancel_left]
  exact le_trans (le_of_lt (mem_ball_zero_iff.mp hb)) hδ

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ZeroElement.lean` -/

namespace Library
open _root_.Library

open MeasureTheory ENNReal

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DirichletPrinciple.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- `|a(u,w)| ≤ d ‖u‖ ‖w‖` (Cauchy–Schwarz and `‖∂ᵢu‖_{L²} ≤ ‖u‖_{H¹}`).
Reference: `Elliptic.abs_dirichletForm_le` (`PDE/Equations/Elliptic/DirichletPrinciple.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
theorem abs_dirichletForm_le (u w : WkpU d 1 2 U hU) :
    |dirichletForm u w| ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
  unfold dirichletForm
  calc |∑ i, ⟪gradComp u i, gradComp w i⟫_ℝ|
      ≤ ∑ i, |⟪gradComp u i, gradComp w i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖gradComp u i‖ * ‖gradComp w i‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ _i : Fin d, ‖u‖ * ‖w‖ := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul
          (WkpU.norm_derivtoLp_le u 1 le_rfl _)
          (WkpU.norm_derivtoLp_le w 1 le_rfl _)
          (norm_nonneg _) (norm_nonneg _)
    _ = ↑(Fintype.card (Fin d)) * ‖u‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DivergenceForm/LaplacePotentialLaxMilgram.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Filter ParabolicCoeffs

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set

open scoped ENNReal

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal ContDiff

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The multi-index `(i, j)` as a map `Fin 2 → Fin d`.
Reference: `Sobolev.pair` (`PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
def pair (i j : Fin d) : Fin 2 → Fin d := ![i, j]

/-- The second weak derivative `∂ᵢⱼ u ∈ L²(Ω)` of `u ∈ H²(Ω)`.
Reference: `Sobolev.hess` (`PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
noncomputable def hess (u : WkpU d 2 2 U hU) (i j : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 2 le_rfl (pair i j)

end Sobolev

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/PositivePart.lean` -/

namespace Library
open _root_.Library

open MeasureTheory ENNReal Filter Topology

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable [Fact (1 ≤ p)]

end Sobolev

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DivergenceForm/CaccioppoliWkpU.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/HelmholtzLaxMilgram.lean` -/

namespace Library
open _root_.Library

open MeasureTheory InnerProductSpace

open scoped InnerProductSpace ENNReal

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RayleighQuotient.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set

open scoped InnerProductSpace ENNReal

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- Reference: `Elliptic.linear_coeff_eq_zero` (`PDE/Equations/Elliptic/RayleighQuotient.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
theorem linear_coeff_eq_zero {K M : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * K + t ^ 2 * M) :
    K = 0 := by
  by_contra hK
  have h1 := h 1; have hm1 := h (-1)
  have hM : 0 < M := by
    by_contra hM_le; push Not at hM_le; exact hK (by nlinarith)
  have h2 := h (-K / M)
  have hsimp : 2 * (-K / M) * K + (-K / M) ^ 2 * M = -(K ^ 2 / M) := by field_simp; ring
  have hpos : 0 < K ^ 2 / M := div_pos (by positivity) hM
  linarith

end Elliptic

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

variable {U : Set (Fin d → ℝ)} {k : Fin d}

section SobolevFunctions

variable {p : ℝ≥0∞} {hU : IsOpen U}

end SobolevFunctions

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean` -/

namespace Library
open _root_.Library

open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

variable {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Filter Topology

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section toLower

variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂)

end toLower

section derivElem

variable {k : ℕ} {p : ℝ≥0∞}

end derivElem

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/PoincareCompactEmbedding.lean` -/

namespace Library
open _root_.Library

open MeasureTheory ENNReal Filter Topology

open scoped InnerProductSpace

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DirichletPrincipleExplicit.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open scoped ContDiff ENNReal

section TestFunctions

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end TestFunctions

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DivergenceForm/ConvexSubsolutionsLocal.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Filter Topology Set Sobolev 

open scoped ENNReal

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section testElem

variable {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end testElem

section integrability

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}
  {p : Fin d → (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}

end integrability

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℝ}
  {p : Fin d → (Fin d → ℝ) → ℝ}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/PoissonWeakSolution.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

namespace Elliptic
open _root_.Library.Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The Dirichlet form on the Hilbert space `H¹₀(U)`, as a continuous bilinear map.
Reference: `Elliptic.dirichletFormCLM` (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
noncomputable def dirichletFormCLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : H1U0 d U hU => dirichletForm u.val v.val)
      (fun u₁ u₂ v => dirichletForm_add_left u₁.val u₂.val v.val)
      (fun c u v => (dirichletForm_smul_left c u.val v.val).trans (smul_eq_mul c _).symm)
      (fun u v₁ v₂ => dirichletForm_add_right u.val v₁.val v₂.val)
      (fun c u v => (dirichletForm_smul_right u.val c v.val).trans (smul_eq_mul c _).symm))
    (Fintype.card (Fin d))
    (fun u v => by
      show ‖dirichletForm u.val v.val‖ ≤ (Fintype.card (Fin d)) * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs]
      exact abs_dirichletForm_le u.val v.val)

/-- Reference: `Elliptic.dirichletFormCLM_apply` (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
@[simp] theorem dirichletFormCLM_apply (u v : H1U0 d U hU) :
    dirichletFormCLM (hU := hU) u v = dirichletForm u.val v.val := rfl

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean` -/

namespace Library
open _root_.Library

noncomputable section

open MeasureTheory Set Bornology Filter Topology InnerProductSpace

open scoped RealInnerProductSpace ENNReal ContDiff

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN

namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN
open _root_.Library.Sobolev
open _root_.Library.Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)

end Sobolev.DomainEN

namespace GeneralizedDivergenceStandalone
open _root_.Library.GeneralizedDivergenceStandalone

namespace PoissonInterior

variable {m : ℕ}

end PoissonInterior

end GeneralizedDivergenceStandalone

namespace Elliptic.RobinND
open _root_.Library.Elliptic

variable {m : ℕ} {Ω : Set (EN m)}

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)

end Elliptic.RobinND

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ContDiffOnClosureSobolev.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev
open _root_.Library.Sobolev

section Bounded

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end Bounded

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section Elem

variable (hU : IsOpen U) (hb : IsBounded U) {n : ℕ} {u : (Fin d → ℝ) → ℝ}
  (hu : ContDiffOn ℝ n u (closure U))

end Elem

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean` -/

namespace Library
open _root_.Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ContDiff

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

namespace VolDiffeo
open _root_.Library.Sobolev.VolDiffeo

variable (D : VolDiffeo d)

variable {U V : Set (Fin d → ℝ)}

section Pullback

variable {p : ENNReal} [Fact (1 ≤ p)] {hU : IsOpen U}

/-- Pulling back along `Ψ` and then along the inverse structure `D'` (`D'.toFun = Φ`) is the
identity.
Reference: `Sobolev.VolDiffeo.pullback_pullback` (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullback.lean`).
Reuse rationale: reference-cone dependency of `Library.Elliptic.exists_positive_dirichlet_eigenfunction`; kept in Contrib as reference infrastructure. -/
theorem pullback_pullback (D' : VolDiffeo d) (hD' : D'.toFun = D.invFun) (hV : IsOpen V)
    (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U) (hUeq : D'.toFun ⁻¹' V = U)
    (hVb : IsBounded V) (u : WkpU d 1 p U hU) :
    D'.pullback hU hUeq hVb (D.pullback hV hVeq hUb u) = u := by
  apply WkpU.ext_ae
  filter_upwards [D'.pullback_coe hU hUeq hVb (D.pullback hV hVeq hUb u),
    D'.ae_comp hUeq (D.pullback_coe hV hVeq hUb u)] with x h1 h2
  rw [h1, h2, hD', D.right_inv]

end Pullback

section Norm

variable {hU : IsOpen U}

end Norm

end VolDiffeo

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/H2OfWeakSecondDerivatives.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {k : Fin d}

variable {m : ℕ} {p : ℝ≥0∞}

section SecondOrder

variable {hU : IsOpen U}

end SecondOrder

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open scoped ENNReal

namespace MultiIndex
open _root_.Library.MultiIndex

variable {m n : ℕ}

end MultiIndex

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

section NaturalOrder

open scoped ContDiff

end NaturalOrder

variable {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakLaplacianElem.lean` -/

namespace Library
open _root_.Library

open MeasureTheory

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section LaplacianElem

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end LaplacianElem

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ZeroTraceContinuousRep1D.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

namespace SobolevOneDim
open _root_.Library.SobolevOneDim

open Sobolev

variable {a b : ℝ}

end SobolevOneDim

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean` -/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology

open scoped ENNReal ContDiff

namespace Sobolev
open _root_.Library.Sobolev

variable {d : ℕ+}

section DiffQuot

variable {U : Set (Fin d → ℝ)} {k : Fin d} {m : ℕ} {p : ℝ≥0∞}

end DiffQuot

section Cutoff

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Cutoff

section Chart

variable {n k : Fin d}

end Chart

section Operator

variable {U : Set (Fin d → ℝ)} {p : ℝ≥0∞}

end Operator

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean` -/

namespace Library
open _root_.Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ContDiff

open GeneralizedDivergenceStandalone Flattening

namespace Sobolev.ChartFlattening
open _root_.Library.Sobolev
open _root_.Library.Sobolev.ChartFlattening

variable {m : ℕ}

section SmoothBar

variable {d : ℕ+} {V : Set (Fin d → ℝ)}

end SmoothBar

section PullbackBar

variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)

end PullbackBar

section Chart

variable {Ω : Set (EN m)} (c : CylinderChart Ω)

end Chart

end Sobolev.ChartFlattening

end

end Library

end GraduateBatchB30
