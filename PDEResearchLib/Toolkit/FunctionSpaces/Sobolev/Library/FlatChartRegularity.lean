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
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SecondOrderSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.EllipticSystems

/-! ## L192: Flat-chart regularity apparatus for divergence-form equations: natural weak solutions, chart pullbacks, tangential difference quotients, local zero trace, `H^{k+2}` in flat charts and smooth domains -/

/-!
# Flat-chart regularity for divergence-form equations

The Nirenberg difference-quotient method in boundary charts (Evans §6.3.1–§6.3.2), ported from
the PDE reference snapshot (each declaration cites its reference module). Vocabulary:

* `Sobolev.naturalForm`, `Sobolev.naturalRHS`, `Sobolev.IsNaturalWeakSolution`: the bilinear form
  `Σ ∫ Aᵢₗ ∂ᵢu ∂ₗv + Σ ∫ bᵢ u ∂ᵢv + Σ ∫ cᵢ ∂ᵢu v + ∫ e u v` of a divergence-form operator with
  lower-order terms and its weak formulation against a set of test functions;
* `Sobolev.VanishesOutsideCompact`, `Sobolev.IsLocalNaturalWeakSolution`,
  `Sobolev.IsLocalDirichletWeakSolutionN` (zero-trace tests supported in a window `W`),
  `Sobolev.HasLocalZeroTrace`;
* chart transport: `Sobolev.VolDiffeo.pullMat` / `pullVec` / `pullScalar`,
  `Sobolev.VolDiffeo.isNaturalWeakSolution_pullback`, `Sobolev.VolDiffeo.pullMat_elliptic`,
  `Sobolev.VolDiffeo.pullback_mem_WkpU0`; `Sobolev.transferElem` (cut-off transfer between open
  sets); the flattened chart objects `Elliptic.RobinND.flatSolution`, `flatMat`, `flatVec`,
  `flatScalar`, `Elliptic.flatSource`;
* difference quotients: `Sobolev.translate`, `Sobolev.tangentialOp`, `Sobolev.tangentialTestElem`,
  `Sobolev.HasLocalZeroTrace.tangentialTestElem_mem_WkpU0`,
  `Sobolev.exists_weakDeriv_of_diffQuot_seq_bounded`,
  `Sobolev.exists_tangential_weakDeriv_on_window_sobolev` (tangential second derivatives on a
  window);
* smooth cutoffs and charts: `SmoothCutoff.mollifiedIndicator`, `Elliptic.exists_cutoff_eq_one_nhds`,
  `GeneralizedDivergenceStandalone.exists_smooth_partition_of_unity_charts`,
  `Elliptic.PrincipalPairing.exists_finite_smooth_chart_cover`,
  `Sobolev.exists_mem_WkpU_ae_eq_mul_of_restrict` (gluing local regularity).
-/

/-! ### Ported from `PDE/Background/Calculus/PartitionOfUnity.lean` -/

namespace Library

open Set Filter Topology Metric MeasureTheory Function

open scoped Convolution ContDiff

namespace SmoothCutoff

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

noncomputable section

namespace GeneralizedDivergenceStandalone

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

open scoped InnerProductSpace NNReal ENNReal

namespace CompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CompactSymmetric

end Library

/-! ### Ported from `PDE/Background/FunctionalAnalysis/HilbertBoundedSeqWeakSubseq.lean` -/

namespace Library

open Filter Topology

open scoped InnerProductSpace

/-- [tbnode: ref:35a8f76194e69e64b7082a5e] **Weak sequential compactness of the ball** in a separable real Hilbert space: a bounded
sequence `(xₙ)` has a subsequence `x_{s k}` and a limit `a` with `⟪x_{s k}, v⟫ → ⟪a, v⟫` for every
`v`.
Reference: `bounded_seq_weak_subseq` (`PDE/Background/FunctionalAnalysis/HilbertBoundedSeqWeakSubseq.lean`). -/
theorem bounded_seq_weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {x : ℕ → H} {C : ℝ}
    (h_bdd : ∀ n, ‖x n‖ ≤ C) :
    ∃ (s : ℕ → ℕ) (a : H), StrictMono s ∧
      ∀ v : H, Tendsto (fun k => ⟪x (s k), v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ) := by
  by_cases hfd : FiniteDimensional ℝ H
  · haveI := hfd
    have hK : IsCompact (Metric.closedBall (0 : H) C) := isCompact_closedBall 0 C
    obtain ⟨a, -, s, hs, hconv⟩ :=
      hK.tendsto_subseq (x := x) fun n => mem_closedBall_zero_iff.mpr (h_bdd n)
    refine ⟨s, a, hs, fun v => ?_⟩
    have hc : Continuous fun y : H => ⟪y, v⟫_ℝ := continuous_id.inner continuous_const
    exact (hc.tendsto a).comp hconv
  · exact bounded_seq_weak_subseq_in_hilbert hfd h_bdd

end Library

/-! ### Ported from `PDE/Background/FunctionalAnalysis/TestFunctionPairingND.lean` -/

namespace Library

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

open MeasureTheory

open ENNReal

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialPointwiseBound.lean` -/

namespace Library

open Finset

namespace Sobolev

end Sobolev

end Library

/-! ### Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothBoundary.lean` -/

namespace Library

open scoped ContDiff

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

/-! ### Ported from `PDE/Background/CalculusMeasureTheory/DivergenceTheorem/SmoothChartPartition.lean` -/

namespace Library

open Set Filter Topology

open scoped ContDiff Manifold

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)}

end GeneralizedDivergenceStandalone

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/SmoothCutoffExistence.lean` -/

namespace Library

open Set

open scoped Manifold ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

namespace Sobolev

variable {d : ℕ+}

/-- [tbnode: ref:a5dcd092fbfabf2c672c5aab] **Compact neighbourhoods and cutoffs for compact `V ⊆ U`** (Evans (1st ed.) §5, Problem 2):
for a compact set `V` inside an open set `U ⊆ ℝᵈ` there is a compact `V₁` with
`V ⊆ V₁° ⊆ V₁ ⊆ U` and a test function `φ ∈ C_c^∞(U)`, `0 ≤ φ ≤ 1`, with `φ = 1` on `V` and
`φ = 0` outside `V₁` (indeed `tsupport φ ⊆ V₁`).
Reference: `Sobolev.exists_compact_nhd_and_cutoff` (`PDE/FunctionSpaces/SobolevSpace/SmoothCutoffExistence.lean`). -/
theorem exists_compact_nhd_and_cutoff {U V : Set (Fin d → ℝ)} (hU : IsOpen U) (hV : IsCompact V)
    (hVU : V ⊆ U) :
    ∃ V₁ : Set (Fin d → ℝ), IsCompact V₁ ∧ V ⊆ interior V₁ ∧ V₁ ⊆ U ∧
      ∃ φ : (Fin d → ℝ) → ℝ, φ ∈ Cc_inftyU d U ∧ EqOn φ 1 V ∧ tsupport φ ⊆ V₁ ∧
        (∀ x, x ∉ V₁ → φ x = 0) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hV hU hVU
  -- smooth Urysohn: `f = 0` on the closed set `Wᶜ`, `f = 1` on the closed set `V`
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (𝓘(ℝ, Fin d → ℝ)) (M := Fin d → ℝ) (n := (⊤ : ℕ∞)) hW.isClosed_compl hV.isClosed
    (disjoint_compl_left_iff_subset.mpr hVW)
  have hsupp : tsupport f ⊆ closure W := by
    refine closure_mono ?_
    intro x hx
    by_contra hxW
    exact hx (hf0 hxW)
  refine ⟨closure W, hWc, hVW.trans (interior_maximal subset_closure hW), hWU, f,
    ⟨hWc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hWU,
      contMDiff_iff_contDiff.mp f.contMDiff⟩,
    fun x hx => hf1 hx, hsupp, fun x hx => ?_, hf01⟩
  exact image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakDerivative.lean` -/

namespace Library

open MeasureTheory

end Library

/-! ### Ported from `PDE/Basics/Laplace/MeanValuePropertyND.lean` -/

namespace Library

namespace GeneralizedDivergenceStandalone

namespace MeanValueND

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

open MeasureTheory

open ENNReal

open Filter Topology

open NNReal

section Sobolev

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ZeroWeakGradientExplicit.lean` -/

namespace Library

open MeasureTheory

open scoped ENNReal

variable {d : ℕ+}

namespace Mollifier

end Mollifier

end Library

/-! ### Ported from `PDE/Basics/Laplace/NewtonianPotentialL2WeakFormND.lean` -/

namespace Library

namespace Laplace.NewtonianL2ND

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

open MeasureTheory Set InnerProductSpace

open scoped Laplacian

namespace Laplace.MeanValueEuclidean

end Laplace.MeanValueEuclidean

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean` -/

namespace Library

open MeasureTheory

open ENNReal

open Filter Topology

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+}

/-- `μU d univ = volume` is finite on compacts (reference: the unnamed instance of
`PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1.lean`). -/
instance instIsFiniteMeasureOnCompacts_μU_univ : IsFiniteMeasureOnCompacts (μU d univ) := by
  rw [μU_univ]; infer_instance

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TestFunctionsDense.lean` -/

namespace Library

open MeasureTheory ENNReal Filter Topology Metric

open scoped Convolution

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ZeroElement.lean` -/

namespace Library

open MeasureTheory ENNReal

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DirichletPrinciple.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DivergenceForm/LaplacePotentialLaxMilgram.lean` -/

namespace Library

open MeasureTheory Filter ParabolicCoeffs

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ClassicalWeakDerivatives.lean` -/

namespace Library

open MeasureTheory Set

open scoped ENNReal

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/PositivePart.lean` -/

namespace Library

open MeasureTheory ENNReal Filter Topology

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean` -/

namespace Library

open MeasureTheory

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable [Fact (1 ≤ p)]

end Sobolev

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DivergenceForm/CaccioppoliWkpU.lean` -/

namespace Library

open MeasureTheory Set

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The square of a test function is a test function.
Reference: `Sobolev.sq_mem_Cc_inftyU` (`PDE/Equations/Elliptic/DivergenceForm/CaccioppoliWkpU.lean`). -/
theorem sq_mem_Cc_inftyU {η : (Fin d → ℝ) → ℝ} (hη : η ∈ Cc_inftyU d U) :
    (fun x => η x ^ 2) ∈ Cc_inftyU d U := by
  have h := smooth_mul_mem_Cc_inftyU (U := U) hη.2.2 hη
  refine ⟨h.1.mono ?_, ?_, ?_⟩
  · intro x hx; simpa [sq] using hx
  · refine (show tsupport (fun x => η x ^ 2) = tsupport (fun x => η x * η x) by
      congr 1; funext x; ring) ▸ h.2.1
  · exact hη.2.2.pow 2

end Sobolev

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/HelmholtzLaxMilgram.lean` -/

namespace Library

open MeasureTheory InnerProductSpace

open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RayleighQuotient.lean` -/

namespace Library

open MeasureTheory Set

open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

variable {U : Set (Fin d → ℝ)} {k : Fin d}

section SobolevFunctions

variable {p : ℝ≥0∞} {hU : IsOpen U}

/-- The defining identity of the first weak partial derivative `∂ₖu` of `u ∈ W^{1,p}(U)`.
Reference: `Sobolev.WkpU.integral_mul_fderiv_eq_neg` (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`). -/
theorem WkpU.integral_mul_fderiv_eq_neg (u : WkpU d 1 p U hU) (k : Fin d) :
    ∀ φ ∈ Cc_inftyU d U,
      ∫ x, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single k 1) ∂(μU d U)
        = -∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U) := by
  have hspec := WeakmultiderivU_spec U u.val (fun _ : Fin 1 => k) (WkpU.hasWeakDeriv u 1 le_rfl _)
  exact (isWeakMultiDerivU_fin_one_iff k u.val _).mp hspec

end SobolevFunctions

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean` -/

namespace Library

open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

variable {hU : IsOpen U} {p : ℝ≥0∞}

/-- Every `v ∈ W₀^{1,p}(U)` is the limit of a sequence of (classes of) test functions.
Reference: `Sobolev.exists_baseSet_seq_tendsto` (`PDE/FunctionSpaces/SobolevSpace/H1U0Lattice.lean`). -/
theorem exists_baseSet_seq_tendsto [Fact (1 ≤ p)] {v : WkpU d 1 p U hU}
    (hv : v ∈ WkpU0 d 1 p U hU) :
    ∃ w : ℕ → WkpU d 1 p U hU, (∀ n, w n ∈ WkpU0.baseSet d 1 p U hU) ∧
      Tendsto w atTop (𝓝 v) :=
  mem_closure_iff_seq_limit.mp hv

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean` -/

namespace Library

open MeasureTheory Filter Topology

open scoped ENNReal

namespace Sobolev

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

open MeasureTheory ENNReal Filter Topology

open scoped InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DirichletPrincipleExplicit.lean` -/

namespace Library

open MeasureTheory

open scoped ContDiff ENNReal

section TestFunctions

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end TestFunctions

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/DivergenceForm/ConvexSubsolutionsLocal.lean` -/

namespace Library

open MeasureTheory Filter Topology Set Sobolev 

open scoped ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- [tbnode: ref:e280c55db7806b0e8f287de1] A smooth cutoff `χ ∈ C_c^∞(U)`, `0 ≤ χ ≤ 1`, equal to `1` on an open neighbourhood of a
compact `K ⊆ U`.
Reference: `Elliptic.exists_cutoff_eq_one_nhds` (`PDE/Equations/Elliptic/DivergenceForm/ConvexSubsolutionsLocal.lean`). -/
theorem exists_cutoff_eq_one_nhds (hU : IsOpen U) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ χ : (Fin d → ℝ) → ℝ, χ ∈ Cc_inftyU d U ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∃ W : Set (Fin d → ℝ), IsOpen W ∧ K ⊆ W ∧ EqOn χ 1 W := by
  obtain ⟨V₁, hV₁c, hKV₁, hV₁U, -⟩ := exists_compact_nhd_and_cutoff hU hK hKU
  have hsub : closure (interior V₁) ⊆ V₁ := closure_minimal interior_subset hV₁c.isClosed
  have hcl : IsCompact (closure (interior V₁)) := hV₁c.of_isClosed_subset isClosed_closure hsub
  obtain ⟨χ, hχ, hχ1, hχ01⟩ := exists_cutoff_of_subset hU hcl (hsub.trans hV₁U)
  exact ⟨χ, hχ, hχ01, interior V₁, isOpen_interior, hKV₁, hχ1⟩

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

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Bornology Filter Topology InnerProductSpace

open scoped RealInnerProductSpace ENNReal ContDiff

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN

namespace GeneralizedDivergenceStandalone

variable {m : ℕ}

end GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)

end Sobolev.DomainEN

namespace GeneralizedDivergenceStandalone

namespace PoissonInterior

variable {m : ℕ}

end PoissonInterior

end GeneralizedDivergenceStandalone

namespace Elliptic.RobinND

variable {m : ℕ} {Ω : Set (EN m)}

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)

end Elliptic.RobinND

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ContDiffOnClosureSobolev.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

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

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ContDiff

namespace Sobolev

variable {d : ℕ+}

namespace VolDiffeo

variable (D : VolDiffeo d)

variable {U V : Set (Fin d → ℝ)}

section Pullback

variable {p : ENNReal} [Fact (1 ≤ p)] {hU : IsOpen U}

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

open MeasureTheory

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {k : Fin d}

variable {m : ℕ} {p : ℝ≥0∞}

section SecondOrder

variable {hU : IsOpen U}

/-- `∂ₖ(∂ⱼf) = D^{(j,k)} f` weakly, for `f ∈ W^{2,p}(U)`.
Reference: `Sobolev.isWeakMultiDerivU_weakDeriv_weakDeriv` (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`). -/
theorem isWeakMultiDerivU_weakDeriv_weakDeriv (f : WkpU d 2 p U hU) (j k : Fin d) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => k)
      (WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _))
      (WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl ![j, k])) := by
  rw [isWeakMultiDerivU_iff]
  intro ψ hψ
  set χ : (Fin d → ℝ) → ℝ := fun y => fderiv ℝ ψ y (Pi.single k 1) with hχ
  have e0 : ∀ x, iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => k) = χ x := by
    intro x; simp [iteratedFDeriv_one_apply, unitSeq, hχ]
  have hχmem : χ ∈ Cc_inftyU d U := by
    have := FderivCcinfty (fun _ : Fin 1 => k) hψ
    have e : (fun x => iteratedFDeriv ℝ 1 ψ x (unitSeq fun _ : Fin 1 => k)) = χ := funext e0
    rwa [e] at this
  have h1 := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _))) χ hχmem
  have h2 := (isWeakMultiDerivU_iff.mp
    (WeakmultiderivU_spec U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl _))) ψ hψ
  have key : ∀ x, iteratedFDeriv ℝ 2 ψ x (unitSeq ![j, k])
      = iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) := by
    intro x
    rw [iteratedFDeriv_succ_apply_right' hψ.2.2 1 x, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    simp [unitSeq, Fin.init, hχ]
  set Dj := WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _)
    with hDj
  set Djk := WeakmultiderivU U f.val ![j, k] (WkpU.hasWeakDeriv f 2 le_rfl ![j, k]) with hDjk
  simp only [e0]
  have e1 : ∫ x, (Dj : (Fin d → ℝ) → ℝ) x • χ x ∂(μU d U)
      = ∫ x, χ x • (Dj : (Fin d → ℝ) → ℝ) x ∂(μU d U) := by
    congr 1; funext x; simp only [smul_eq_mul]; ring
  rw [e1]
  have h1' : ∫ x, χ x • (Dj : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = -∫ x, (f : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ 1 χ x (unitSeq fun _ : Fin 1 => j) ∂(μU d U) := by
    rw [h1]; simp
  rw [h1']
  simp only [key] at h2
  rw [h2]
  simp

/-- For `f ∈ W^{2,p}(U)`, the weak partial derivative `∂ⱼf` as an element of `W^{1,p}(U)`.
Reference: `Sobolev.WkpU.partialElem` (`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`). -/
noncomputable def WkpU.partialElem (f : WkpU d 2 p U hU) (j : Fin d) : WkpU d 1 p U hU :=
  ⟨WeakmultiderivU U f.val (fun _ : Fin 1 => j) (WkpU.hasWeakDeriv f 1 (by norm_num) _), by
    refine ⟨WkpU.weakDeriv_memLp f 1 (by norm_num) (fun _ => j), fun n hn s => ?_⟩
    have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
    subst h1
    set i : Fin ((1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).pos⟩ with hi
    have hs : s = fun _ => s i := by
      funext a; congr 1
      exact Fin.ext (by have := a.isLt; have := i.isLt; omega)
    rw [hs]
    have hIs := isWeakMultiDerivU_weakDeriv_weakDeriv f j (s i)
    refine ⟨⟨_, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU (fun _ : Fin 1 => s i) _ ⟨_, hIs⟩ _ hIs
    exact (memLp_congr_ae huniq).mpr (WkpU.weakDeriv_memLp f 2 le_rfl ![j, s i])⟩

end SecondOrder

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean` -/

namespace Library

open MeasureTheory

open scoped ENNReal

namespace MultiIndex

variable {m n : ℕ}

end MultiIndex

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- A smooth function is `C^{n+1}` (in the `↑n + 1` spelling used by the peeling lemmas).
Reference: `Sobolev.contDiff_succ_of_top` (`PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`). -/
theorem contDiff_succ_of_top {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (n : ℕ) : ContDiff ℝ (n + 1) φ :=
  hφ.of_le (by exact_mod_cast le_top)

/-- `∂^{![a,b]} ψ x = ∂_a ∂_b ψ x`.
Reference: `Sobolev.iterDerivAlong_two_eq` (`PDE/FunctionSpaces/SobolevSpace/WeakDerivativePermutation.lean`). -/
theorem iterDerivAlong_two_eq {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (a b : Fin d) (x : Fin d → ℝ) :
    iterDerivAlong ψ ![a, b] x =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1) := by
  rw [iterDerivAlong_succ_left (contDiff_succ_of_top hψ 1) ![a, b] x]
  have : iterDerivAlong ψ (Fin.tail ![a, b]) = fun y => fderiv ℝ ψ y (Pi.single b 1) := by
    funext y
    rw [iterDerivAlong_one]
    rfl
  rw [this]
  rfl

section NaturalOrder

open scoped ContDiff

end NaturalOrder

variable {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/WeakLaplacianElem.lean` -/

namespace Library

open MeasureTheory

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section LaplacianElem

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end LaplacianElem

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ZeroTraceContinuousRep1D.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

namespace SobolevOneDim

open Sobolev

variable {a b : ℝ}

end SobolevOneDim

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-- Reference: `Sobolev.continuous_of_norm_sub_le` (`PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean`). -/
theorem continuous_of_norm_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {T : E → F} {C : ℝ} (h : ∀ a b, ‖T a - T b‖ ≤ C * ‖a - b‖) :
    Continuous T := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
  exact (h a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

section DiffQuot

variable {U : Set (Fin d → ℝ)} {k : Fin d} {m : ℕ} {p : ℝ≥0∞}

end DiffQuot

section Cutoff

variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Cutoff

section Chart

variable {n k : Fin d}

/-- A coordinate translate by `t` of a point of `A` lies in the closed `|t|`-neighbourhood of `A`
(sup-metric on `Fin d → ℝ`).
Reference: `Sobolev.add_single_mem_cthickening` (`PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean`). -/
theorem add_single_mem_cthickening {A : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ A) (k : Fin d)
    (t : ℝ) : x + Pi.single k t ∈ Metric.cthickening |t| A :=
  Metric.mem_cthickening_of_dist_le _ _ _ _ hx
    (by rw [dist_self_add_left, Pi.norm_single, Real.norm_eq_abs])

/-- Reference: `Sobolev.add_single_neg_add_single` (`PDE/FunctionSpaces/SobolevSpace/BoundaryRegularityTestFunction.lean`). -/
theorem add_single_neg_add_single (x : Fin d → ℝ) (k : Fin d) (t : ℝ) :
    x + Pi.single k (-t) + Pi.single k t = x := by
  rw [add_single_add_single, neg_add_cancel, Pi.single_zero, add_zero]

end Chart

section Operator

variable {U : Set (Fin d → ℝ)} {p : ℝ≥0∞}

end Operator

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ChartVolDiffeo.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ContDiff

open GeneralizedDivergenceStandalone Flattening

namespace Sobolev.ChartFlattening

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



/-! ### Ported from `PDE/Equations/Elliptic/FirstEigenvalue.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RayleighFirstVariation.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RayleighMinimizerAbs.lean` -/

namespace Library

open MeasureTheory Sobolev

open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/SmallestDirichletEigenvalue.lean` -/

namespace Library

open MeasureTheory

open scoped InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section

end

end Elliptic

end Library



/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

namespace Sobolev

variable {d : ℕ+}

section Integrability

variable {V : Set (Fin d → ℝ)}

/-- A continuous function is a.e. bounded on a bounded open set.
Reference: `Sobolev.exists_ae_bound_of_continuous_muU` (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`). -/
theorem exists_ae_bound_of_continuous_muU (hV : IsOpen V) (hVb : IsBounded V)
    {a : (Fin d → ℝ) → ℝ} (ha : Continuous a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂(μU d V), ‖a z‖ ≤ K := by
  obtain ⟨K, hK⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  exact (ae_restrict_iff' hV.measurableSet).mpr
    (ae_of_all _ fun z hz => (hK z (subset_closure hz)).trans (le_max_left _ _))

end Integrability

section Forms

variable {V : Set (Fin d → ℝ)}

/-- `∂ᵢu` as a function, for `u ∈ H¹(V)`.
Reference: `Sobolev.wdV` (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`). -/
abbrev wdV {hV : IsOpen V} (u : WkpU d 1 2 V hV) (i : Fin d) : (Fin d → ℝ) → ℝ :=
  (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)

/-- The divergence-form bilinear expression
`Σᵢₗ ∫ Aᵢₗ ∂ᵢu ∂ₗv + Σᵢ ∫ bᵢ u ∂ᵢv + Σᵢ ∫ cᵢ ∂ᵢu v + ∫ e u v` on `H¹(V)`.
Reference: `Sobolev.naturalForm` (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`). -/
def naturalForm (hV : IsOpen V) (A : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b c : Fin d → (Fin d → ℝ) → ℝ) (e : (Fin d → ℝ) → ℝ) (u v : WkpU d 1 2 V hV) : ℝ :=
  (∑ i, ∑ l, ∫ z, A i l z * wdV u i z * wdV v l z ∂(μU d V))
  + (∑ i, ∫ z, b i z * (u : (Fin d → ℝ) → ℝ) z * wdV v i z ∂(μU d V))
  + (∑ i, ∫ z, c i z * wdV u i z * (v : (Fin d → ℝ) → ℝ) z ∂(μU d V))
  + ∫ z, e z * (u : (Fin d → ℝ) → ℝ) z * (v : (Fin d → ℝ) → ℝ) z ∂(μU d V)

/-- The right-hand side `∫ F v + Σᵢ ∫ Gᵢ ∂ᵢv`.
Reference: `Sobolev.naturalRHS` (`PDE/FunctionSpaces/SobolevSpace/DiffeoPullbackForms.lean`). -/
def naturalRHS (hV : IsOpen V) (F : (Fin d → ℝ) → ℝ) (G : Fin d → (Fin d → ℝ) → ℝ)
    (v : WkpU d 1 2 V hV) : ℝ :=
  (∫ z, F z * (v : (Fin d → ℝ) → ℝ) z ∂(μU d V)) + ∑ i, ∫ z, G i z * wdV v i z ∂(μU d V)

end Forms

namespace VolDiffeo

variable {U V : Set (Fin d → ℝ)} (D D' : VolDiffeo d) {hU : IsOpen U}

section Terms

variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
  (hD' : D'.toFun = D.invFun) (hUeq : D'.toFun ⁻¹' V = U) (hVb : IsBounded V)

end Terms

section Transport

variable (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (hUb : IsBounded U)
  (hD' : D'.toFun = D.invFun) (hUeq : D'.toFun ⁻¹' V = U) (hVb : IsBounded V)

end Transport

end VolDiffeo

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1U0.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

/-! ### Ported from `PDE/Equations/Elliptic/HelmholtzDirichletStrongHk.lean` -/

namespace Library

open MeasureTheory InnerProductSpace Sobolev

open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

variable {s : ℕ} {K : ℝ}

end Elliptic

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RobinFlattenedChart.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped RealInnerProductSpace ContDiff

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening

namespace Elliptic.RobinND

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

section Natural

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)

end Natural

section Chart

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)

/-- The inverse of the chart shear (`toFun = Φ_c`).
Reference: `Elliptic.RobinND.chartShearInv` (`PDE/Equations/Elliptic/RobinFlattenedChart.lean`). -/
abbrev chartShearInv : VolDiffeo (dN m) := shearVolDiffeo (contDiff_chartGraph c hg)

end Chart

end Elliptic.RobinND

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean` -/

namespace Library

open MeasureTheory Set Filter Topology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-- `fderiv η x v = 0` outside `tsupport η`.
Reference: `Sobolev.fderiv_apply_eq_zero_of_notMem_tsupport_vec` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem fderiv_apply_eq_zero_of_notMem_tsupport_vec {η : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hx : x ∉ tsupport η) (v : Fin d → ℝ) : fderiv ℝ η x v = 0 := by
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)]
  rfl

/-- `tsupport (∂ⱼη) ⊆ tsupport η`.
Reference: `Sobolev.tsupport_fderiv_single_subset` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem tsupport_fderiv_single_subset (η : (Fin d → ℝ) → ℝ) (j : Fin d) :
    tsupport (fun x => fderiv ℝ η x (Pi.single j 1)) ⊆ tsupport η :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (fderiv_apply_eq_zero_of_notMem_tsupport_vec h _)) (isClosed_tsupport η)

section Transfer

variable {U₁ U₂ W : Set (Fin d → ℝ)} {p : ℝ≥0∞}

/-- [tbnode: ref:c66b0478efdbc8f9e6244866] Integrals over `U₁` and `U₂` agree for integrands vanishing off `W`, when `U₁ ∩ W = U₂ ∩ W`.
Reference: `Sobolev.setIntegral_eq_of_inter_eq` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem setIntegral_eq_of_inter_eq (hW : MeasurableSet W) (hUW : U₁ ∩ W = U₂ ∩ W)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ x, x ∉ W → g x = 0) :
    ∫ x in U₁, g x = ∫ x in U₂, g x := by
  have hind : g = W.indicator g := by
    funext x
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hg x hx]
  rw [hind, integral_indicator hW, integral_indicator hW, Measure.restrict_restrict hW,
    Measure.restrict_restrict hW, inter_comm W U₁, hUW, inter_comm]

/-- A smooth function supported in `W` times a test function on `U₂` is a test function on `U₁`.
Reference: `Sobolev.mul_mem_Cc_inftyU_of_tsupport_subset` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem mul_mem_Cc_inftyU_of_tsupport_subset (hUW : U₁ ∩ W = U₂ ∩ W) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψW : tsupport ψ ⊆ W) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U₂) : (fun x => ψ x * φ x) ∈ Cc_inftyU d U₁ := by
  refine ⟨hφ.1.mul_left, fun x hx => ?_, hψ.mul hφ.2.2⟩
  have h1 : x ∈ tsupport ψ := tsupport_mul_subset_left hx
  have h2 : x ∈ tsupport φ := tsupport_mul_subset_right hx
  have : x ∈ U₂ ∩ W := ⟨hφ.2.1 h2, hψW h1⟩
  rw [← hUW] at this
  exact this.1

variable [Fact (1 ≤ p)]

/-- The `L¹_loc(U₂)` class of `1_{U₁} f` for `f ∈ Lᵖ(U₁)`.
Reference: `Sobolev.transferClass` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
noncomputable def transferClass (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) : Lp_locU d 1 U₂ :=
  restrictClassTo hU₂ (subset_univ _) (zeroExtClass hU₁ hf)

/-- Reference: `Sobolev.transferClass_coe` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem transferClass_coe (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) :
    ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U₂] U₁.indicator f := by
  refine (restrictClassTo_coe hU₂ (subset_univ _) _).trans ?_
  exact ae_restrict_of_ae_restrict_of_subset (subset_univ U₂) (zeroExtClass_coe hU₁ hf)

/-- `transferClass_coe` with a representative of `f`.
Reference: `Sobolev.transferClass_coe_of_ae_eq` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem transferClass_coe_of_ae_eq (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) {g : (Fin d → ℝ) → ℝ}
    (hfg : (f : (Fin d → ℝ) → ℝ) =ᵐ[μU d U₁] g) :
    ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U₂] U₁.indicator g := by
  refine (transferClass_coe hU₁ hU₂ hf).trans ?_
  exact ae_restrict_of_ae_restrict_of_subset (subset_univ U₂) (indicator_ae_eq_of_ae_eq_muU hU₁ hfg)

/-- Reference: `Sobolev.eLpNorm_transferClass_le` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem eLpNorm_transferClass_le (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) :
    eLpNorm ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ) p
      (μU d U₂) ≤ eLpNorm f p (μU d U₁) := by
  rw [eLpNorm_congr_ae (transferClass_coe hU₁ hU₂ hf)]
  calc eLpNorm (U₁.indicator f) p (μU d U₂)
      ≤ eLpNorm (U₁.indicator f) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm f p (μU d U₁) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hU₁.measurableSet]; rfl

/-- Reference: `Sobolev.memLp_transferClass` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem memLp_transferClass (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {f : (Fin d → ℝ) →ₘ[μU d U₁] ℝ} (hf : MemLp f p (μU d U₁)) :
    MemLp ((transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ) p
      (μU d U₂) := by
  refine ⟨(transferClass hU₁ hU₂ hf : (Fin d → ℝ) →ₘ[μU d U₂] ℝ).aestronglyMeasurable, ?_⟩
  exact (eLpNorm_transferClass_le hU₁ hU₂ hf).trans_lt hf.eLpNorm_lt_top

variable (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : IsOpen W) (hUW : U₁ ∩ W = U₂ ∩ W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
  (hηW : tsupport η ⊆ W)

include hηc in
/-- The `Lᵖ(U₁)` class `η u`.
Reference: `Sobolev.memLp_globalMulClass_val` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem memLp_globalMulClass_val (u : WkpU d 1 p U₁ hU₁) :
    MemLp ((globalMulClass hη u.val : (Fin d → ℝ) →ₘ[μU d U₁] ℝ) : (Fin d → ℝ) → ℝ) p
      (μU d U₁) :=
  memLp_globalMulClass hη hηc u.val (WkpU.memLp u)

include hηc in
/-- The `Lᵖ(U₁)` class `η ∂ⱼu + ∂ⱼη u`.
Reference: `Sobolev.memLp_globalMulDerivClass_val` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem memLp_globalMulDerivClass_val (u : WkpU d 1 p U₁ hU₁) (j : Fin d) :
    MemLp ((globalMulDerivClass hη u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j :
      (Fin d → ℝ) →ₘ[μU d U₁] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U₁) :=
  memLp_globalMulDerivClass hη hηc u.val _ (WkpU.memLp u)
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)) j

include hW hUW hηW in
/-- **Weak derivative of the transferred function**: `∂ⱼ(1_{U₁} η u) = 1_{U₁}(η ∂ⱼu + ∂ⱼη u)`
weakly on `U₂`.
Reference: `Sobolev.isWeakMultiDerivU_transferClass` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem isWeakMultiDerivU_transferClass (u : WkpU d 1 p U₁ hU₁) (j : Fin d) :
    IsWeakMultiDerivU U₂ (fun _ : Fin 1 => j)
      (transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u))
      (transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j)) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  set u₀ : (Fin d → ℝ) → ℝ := (u : (Fin d → ℝ) → ℝ)
  set Du : (Fin d → ℝ) → ℝ := (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
  have hcoe₀ := transferClass_coe_of_ae_eq hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u)
    (globalMulClass_coe hη u.val)
  have hcoe₁ := transferClass_coe_of_ae_eq hU₁ hU₂
    (memLp_globalMulDerivClass_val hU₁ hη hηc u j) (globalMulDerivClass_coe hη u.val _ j)
  -- the two integrands on `U₂`, as functions vanishing off `W`
  have hmemW : ∀ x ∈ U₂, x ∈ W → x ∈ U₁ := fun x hx hxW => by
    have : x ∈ U₂ ∩ W := ⟨hx, hxW⟩
    rw [← hUW] at this
    exact this.1
  have hη0 : ∀ x, x ∉ W → η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hηW h)
  have hDη0 : ∀ x, x ∉ W → fderiv ℝ η x (Pi.single j 1) = 0 := fun x hx =>
    fderiv_apply_eq_zero_of_notMem_tsupport_vec (fun h => hx (hηW h)) _
  set T₀ : (Fin d → ℝ) → ℝ := ((transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u) :
    (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
  set T₁ : (Fin d → ℝ) → ℝ := ((transferClass hU₁ hU₂
    (memLp_globalMulDerivClass_val hU₁ hη hηc u j) : (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ)
  have e₀ : (fun x => T₀ x * fderiv ℝ φ x (Pi.single j 1)) =ᵐ[μU d U₂]
      fun x => U₁.indicator (fun y => η y * u₀ y) x * fderiv ℝ φ x (Pi.single j 1) :=
    hcoe₀.mono fun x hx => by dsimp only; rw [hx]
  have e₁ : (fun x => T₁ x * φ x) =ᵐ[μU d U₂]
      fun x => U₁.indicator (fun y => η y * Du y + fderiv ℝ η y (Pi.single j 1) * u₀ y) x * φ x :=
    hcoe₁.mono fun x hx => by dsimp only; rw [hx]; rfl
  have hL : ∫ x, T₀ x * fderiv ℝ φ x (Pi.single j 1) ∂(μU d U₂)
      = ∫ x in U₁, η x * u₀ x * fderiv ℝ φ x (Pi.single j 1) := by
    rw [integral_congr_ae e₀]
    rw [setIntegral_eq_of_inter_eq hW.measurableSet hUW
      (g := fun x => η x * u₀ x * fderiv ℝ φ x (Pi.single j 1))
      (fun x hx => by rw [hη0 x hx, zero_mul, zero_mul])]
    refine setIntegral_congr_fun hU₂.measurableSet fun x hx => ?_
    by_cases hxW : x ∈ W
    · simp only [indicator_of_mem (hmemW x hx hxW)]
    · by_cases hx₁ : x ∈ U₁
      · simp only [indicator_of_mem hx₁]
      · simp only [indicator_of_notMem hx₁, hη0 x hxW, zero_mul]
  have hR : ∫ x, T₁ x * φ x ∂(μU d U₂)
      = ∫ x in U₁, (η x * Du x + fderiv ℝ η x (Pi.single j 1) * u₀ x) * φ x := by
    rw [integral_congr_ae e₁]
    rw [setIntegral_eq_of_inter_eq hW.measurableSet hUW
      (g := fun x => (η x * Du x + fderiv ℝ η x (Pi.single j 1) * u₀ x) * φ x)
      (fun x hx => by rw [hη0 x hx, hDη0 x hx]; ring)]
    refine setIntegral_congr_fun hU₂.measurableSet fun x hx => ?_
    by_cases hxW : x ∈ W
    · simp only [indicator_of_mem (hmemW x hx hxW)]
    · by_cases hx₁ : x ∈ U₁
      · simp only [indicator_of_mem hx₁]
      · simp only [indicator_of_notMem hx₁, hη0 x hxW, hDη0 x hxW, zero_mul, add_zero]
  show (∫ x, T₀ x * fderiv ℝ φ x (Pi.single j 1) ∂(μU d U₂)) = -∫ x, T₁ x * φ x ∂(μU d U₂)
  rw [hL, hR]
  -- the weak derivative of `u` on `U₁`, tested with `ηφ ∈ C_c^∞(U₁)`
  have hψ : (fun x => η x * φ x) ∈ Cc_inftyU d U₁ :=
    mul_mem_Cc_inftyU_of_tsupport_subset hUW hη hηW hφ
  have hψ₁ : (fun x => η x * fderiv ℝ φ x (Pi.single j 1)) ∈ Cc_inftyU d U₁ :=
    mul_mem_Cc_inftyU_of_tsupport_subset hUW hη hηW (fderiv_single_mem_Cc_inftyU hφ j)
  have hψ₂ : (fun x => fderiv ℝ η x (Pi.single j 1) * φ x) ∈ Cc_inftyU d U₁ :=
    mul_mem_Cc_inftyU_of_tsupport_subset hUW (contDiff_fderiv_single hη j)
      ((tsupport_fderiv_single_subset η j).trans hηW) hφ
  have hloc : LocallyIntegrableOn u₀ U₁ volume :=
    locallyIntegrableOn_of_memLp hU₁ (Fact.out : 1 ≤ p) (WkpU.memLp u)
  have hDloc : LocallyIntegrableOn Du U₁ volume :=
    locallyIntegrableOn_of_memLp hU₁ (Fact.out : 1 ≤ p) (WkpU.weakDeriv_memLp u 1 le_rfl _)
  have hibp := WkpU.integral_mul_fderiv_eq_neg u j _ hψ
  have hfd : ∀ x, fderiv ℝ (fun x => η x * φ x) x (Pi.single j 1)
      = η x * fderiv ℝ φ x (Pi.single j 1) + fderiv ℝ η x (Pi.single j 1) * φ x := by
    intro x
    have hmul := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.2.2.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (fun x => η x * φ x) = η * φ from rfl, hmul]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [hfd] at hibp
  have hi1 : Integrable (fun x => u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1))) (μU d U₁) :=
    integrable_mul_test hloc hψ₁
  have hi2 : Integrable (fun x => u₀ x * (fderiv ℝ η x (Pi.single j 1) * φ x)) (μU d U₁) :=
    integrable_mul_test hloc hψ₂
  have hi3 : Integrable (fun x => Du x * (η x * φ x)) (μU d U₁) := integrable_mul_test hDloc hψ
  have hsplit : ∫ x, u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1) +
      fderiv ℝ η x (Pi.single j 1) * φ x) ∂(μU d U₁)
      = ∫ x, u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1)) ∂(μU d U₁)
        + ∫ x, u₀ x * (fderiv ℝ η x (Pi.single j 1) * φ x) ∂(μU d U₁) := by
    rw [← integral_add hi1 hi2]
    congr 1; funext x; ring
  rw [hsplit] at hibp
  have hRsplit : ∫ x in U₁, (η x * Du x + fderiv ℝ η x (Pi.single j 1) * u₀ x) * φ x
      = ∫ x, Du x * (η x * φ x) ∂(μU d U₁)
        + ∫ x, u₀ x * (fderiv ℝ η x (Pi.single j 1) * φ x) ∂(μU d U₁) := by
    rw [← integral_add hi3 hi2]
    congr 1; funext x; ring
  rw [hRsplit]
  have : ∫ x in U₁, η x * u₀ x * fderiv ℝ φ x (Pi.single j 1)
      = ∫ x, u₀ x * (η x * fderiv ℝ φ x (Pi.single j 1)) ∂(μU d U₁) := by
    congr 1; funext x; ring
  rw [this]
  linarith [hibp]

include hW hUW hηW in
/-- Reference: `Sobolev.transferClass_mem_WkpU` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem transferClass_mem_WkpU (u : WkpU d 1 p U₁ hU₁) :
    transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u) ∈ WkpU d 1 p U₂ hU₂ :=
  mem_WkpU_one_of_weakDerivs (hU := hU₂) (p := p)
    (transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u))
    (memLp_transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u))
    (fun j => transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j))
    (fun j => isWeakMultiDerivU_transferClass hU₁ hU₂ hW hUW hη hηc hηW u j)
    (fun j => memLp_transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j))

/-- **The transferred element** `1_{U₁} (η u) ∈ W^{1,p}(U₂)` for `u ∈ W^{1,p}(U₁)`.
Reference: `Sobolev.transferElem` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
noncomputable def transferElem (u : WkpU d 1 p U₁ hU₁) : WkpU d 1 p U₂ hU₂ :=
  ⟨transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u),
    transferClass_mem_WkpU hU₁ hU₂ hW hUW hη hηc hηW u⟩

/-- Reference: `Sobolev.transferElem_coe` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem transferElem_coe (u : WkpU d 1 p U₁ hU₁) :
    (⇑(transferElem hU₁ hU₂ hW hUW hη hηc hηW u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U₂] U₁.indicator (fun x => η x * u x) :=
  transferClass_coe_of_ae_eq hU₁ hU₂ _ (globalMulClass_coe hη u.val)

/-- Reference: `Sobolev.weakDeriv_transferElem_ae` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem weakDeriv_transferElem_ae (u : WkpU d 1 p U₁ hU₁) (j : Fin d) :
    (WkpU.weakDeriv (transferElem hU₁ hU₂ hW hUW hη hηc hηW u) 1 le_rfl (fun _ => j) :
      (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U₂] U₁.indicator (fun x =>
        η x * (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x
          + fderiv ℝ η x (Pi.single j 1) * (u : (Fin d → ℝ) → ℝ) x) := by
  have hw := isWeakMultiDerivU_transferClass hU₁ hU₂ hW hUW hη hηc hηW u j
  set v := transferElem hU₁ hU₂ hW hUW hη hηc hηW u
  exact (WeakmultiderivU_unique hU₂ (fun _ => j) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw).trans
    (transferClass_coe_of_ae_eq hU₁ hU₂ _ (globalMulDerivClass_coe hη u.val _ j))

/-- Reference: `Sobolev.transferElem_sub` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem transferElem_sub (a b : WkpU d 1 p U₁ hU₁) :
    transferElem hU₁ hU₂ hW hUW hη hηc hηW (a - b)
      = transferElem hU₁ hU₂ hW hUW hη hηc hηW a - transferElem hU₁ hU₂ hW hUW hη hηc hηW b := by
  apply WkpU.ext_ae_of_coeFn
  have hab : (⇑(a - b) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U₁] fun x => a x - b x := WkpU.coeFn_sub' a b
  have h1 := transferClass_coe_of_ae_eq hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc (a - b))
    ((globalMulClass_coe hη (a - b).val).trans (hab.mono fun x hx => by
      show η x * (a - b) x = η x * (a x - b x); rw [hx]))
  filter_upwards [h1, WkpU.coeFn_sub' (transferElem hU₁ hU₂ hW hUW hη hηc hηW a)
    (transferElem hU₁ hU₂ hW hUW hη hηc hηW b), transferElem_coe hU₁ hU₂ hW hUW hη hηc hηW a,
    transferElem_coe hU₁ hU₂ hW hUW hη hηc hηW b] with x h1 h2 h3 h4
  change ((transferClass hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc (a - b)) :
    (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ) x = _
  rw [h1, h2, h3, h4]
  by_cases hx : x ∈ U₁
  · simp only [indicator_of_mem hx]; ring
  · simp only [indicator_of_notMem hx, sub_zero]

/-- The components of `W^{1,p}` are bounded by the norm.
Reference: `Sobolev.toReal_eLpNorm_coe_le_norm` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem toReal_eLpNorm_coe_le_norm {U : Set (Fin d → ℝ)} {hU : IsOpen U} (v : WkpU d 1 p U hU) :
    (eLpNorm (v : (Fin d → ℝ) → ℝ) p (μU d U)).toReal ≤ ‖v‖ := by
  rw [← WkpU.norm_toLp_eq]; exact WkpU.norm_toLp_le v

/-- Reference: `Sobolev.toReal_eLpNorm_weakDeriv_le_norm` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem toReal_eLpNorm_weakDeriv_le_norm {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (v : WkpU d 1 p U hU) (j : Fin d) :
    (eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p (μU d U)).toReal
      ≤ ‖v‖ :=
  calc _ = ‖WkpU.derivtoLp v 1 le_rfl (fun _ => j)‖ := (WkpU.norm_derivtoLp_eq v 1 le_rfl _).symm
    _ ≤ ‖v‖ := WkpU.norm_derivtoLp_le v 1 le_rfl _

/-- **Operator bound for the transfer**: `‖1_{U₁} η u‖_{W^{1,p}(U₂)} ≤ C ‖u‖_{W^{1,p}(U₁)}`.
Reference: `Sobolev.exists_norm_transferElem_le` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem exists_norm_transferElem_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p U₁ hU₁,
      ‖transferElem hU₁ hU₂ hW hUW hη hηc hηW u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_globalMulElem_le (U := U₁) (hU := hU₁) (p := p) hη hηc
  refine ⟨(1 + d) * C, by positivity, fun u => ?_⟩
  set v := transferElem hU₁ hU₂ hW hUW hη hηc hηW u
  set g := globalMulElem hη hηc u
  have hg : ‖g‖ ≤ C * ‖u‖ := hC u
  -- components of `v` are bounded by the components of `g`
  have h0 : (eLpNorm (v : (Fin d → ℝ) → ℝ) p (μU d U₂)).toReal ≤ ‖g‖ := by
    refine le_trans (ENNReal.toReal_mono (WkpU.memLp g).eLpNorm_ne_top
      (eLpNorm_transferClass_le hU₁ hU₂ (memLp_globalMulClass_val hU₁ hη hηc u)))
      (toReal_eLpNorm_coe_le_norm g)
  have h1 : ∀ j : Fin d,
      (eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p (μU d U₂)).toReal
        ≤ ‖g‖ := by
    intro j
    have hw := isWeakMultiDerivU_transferClass hU₁ hU₂ hW hUW hη hηc hηW u j
    have hae : (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U₂]
        ((transferClass hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j) :
          (Fin d → ℝ) →ₘ[μU d U₂] ℝ) : (Fin d → ℝ) → ℝ) :=
      WeakmultiderivU_unique hU₂ (fun _ => j) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw
    rw [eLpNorm_congr_ae hae]
    have hgj : ((globalMulDerivClass hη u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)) j :
        (Fin d → ℝ) →ₘ[μU d U₁] ℝ) : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d U₁] (WkpU.weakDeriv g 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) :=
      (globalMulDerivClass_coe hη u.val _ j).trans (weakDeriv_globalMulElem_ae hη hηc u j).symm
    refine le_trans (ENNReal.toReal_mono (WkpU.weakDeriv_memLp g 1 le_rfl _).eLpNorm_ne_top
      ((eLpNorm_transferClass_le hU₁ hU₂ (memLp_globalMulDerivClass_val hU₁ hη hηc u j)).trans
        (eLpNorm_congr_ae hgj).le)) (toReal_eLpNorm_weakDeriv_le_norm g j)
  calc ‖v‖ ≤ (eLpNorm (v : (Fin d → ℝ) → ℝ) p (μU d U₂)).toReal +
        ∑ j, (eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p
          (μU d U₂)).toReal := WkpU.norm_le_eLpNorm_add_sum v
    _ ≤ ‖g‖ + ∑ _j : Fin d, ‖g‖ := add_le_add h0 (Finset.sum_le_sum fun j _ => h1 j)
    _ = (1 + d) * ‖g‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (1 + d) * (C * ‖u‖) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (1 + d) * C * ‖u‖ := by ring

/-- Reference: `Sobolev.continuous_transferElem` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem continuous_transferElem :
    Continuous (transferElem hU₁ hU₂ hW hUW hη hηc hηW : WkpU d 1 p U₁ hU₁ → WkpU d 1 p U₂ hU₂) := by
  obtain ⟨C, -, hC⟩ := exists_norm_transferElem_le hU₁ hU₂ hW hUW hη hηc hηW (p := p)
  exact continuous_of_norm_sub_le fun a b => by
    rw [← transferElem_sub]; exact hC _

include hUW hηW in
/-- On `U₂`, `1_{U₁} (η φ) = η φ` (for `tsupport η ⊆ W`, `U₁ ∩ W = U₂ ∩ W`).
Reference: `Sobolev.indicator_mul_eq_on` (`PDE/FunctionSpaces/SobolevSpace/ChartTransfer.lean`). -/
theorem indicator_mul_eq_on (φ : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : x ∈ U₂) :
    U₁.indicator (fun y => η y * φ y) x = η x * φ x := by
  by_cases hxW : x ∈ W
  · have : x ∈ U₂ ∩ W := ⟨hx, hxW⟩
    rw [← hUW] at this
    exact indicator_of_mem this.1 (fun y => η y * φ y)
  · have hxη : x ∉ tsupport η := fun h => hxW (hηW h)
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
    by_cases hx₁ : x ∈ U₁
    · rw [indicator_of_mem hx₁]
    · rw [indicator_of_notMem hx₁, hη0, zero_mul]

end Transfer

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/H1BarDenseC1Domain.lean` -/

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

/-! ### Ported from `PDE/Regularity/Elliptic/DivergenceForm/PrincipalPairingSmoothDomains.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Finset Bornology Sobolev Sobolev.ChartFlattening
  GeneralizedDivergenceStandalone

open scoped ENNReal ContDiff

namespace Elliptic.PrincipalPairing

section Chart

variable {m : ℕ} {Ω : Set (EN m)}

end Chart

section Assembly

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Assembly

end Elliptic.PrincipalPairing

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RobinFlatEllipticity.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ContDiff

namespace Sobolev.VolDiffeo

variable {d : ℕ+} (D D' : VolDiffeo d)

end Sobolev.VolDiffeo

namespace Elliptic.RobinND

open GeneralizedDivergenceStandalone Sobolev Sobolev.ChartFlattening

variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)

end Elliptic.RobinND

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/NormalDerivativeTraceEN.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Bornology Filter Topology

open scoped RealInnerProductSpace ENNReal

open GeneralizedDivergenceStandalone

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)

end Sobolev.DomainEN

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

open ChartFlattening

variable {d : ℕ+}

/-- Translations are compatible with a.e. equality for a translation-invariant measure.
Reference: `Sobolev.translate_ae_eq_of_measurePreserving` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem translate_ae_eq_of_measurePreserving {μ : Measure (Fin d → ℝ)} {k : Fin d} (t : ℝ)
    (hτ : MeasurePreserving (fun x : Fin d → ℝ => x + Pi.single k t) μ μ)
    {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[μ] g) :
    (fun x => f (x + Pi.single k t)) =ᵐ[μ] fun x => g (x + Pi.single k t) :=
  hτ.quasiMeasurePreserving.ae_eq_comp hfg

/-- Reference: `Sobolev.diffQuot_congr_ae_of_measurePreserving` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem diffQuot_congr_ae_of_measurePreserving {μ : Measure (Fin d → ℝ)} {k : Fin d} (h : ℝ)
    (hτ : MeasurePreserving (fun x : Fin d → ℝ => x + Pi.single k h) μ μ)
    {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[μ] g) : diffQuot h k f =ᵐ[μ] diffQuot h k g := by
  filter_upwards [translate_ae_eq_of_measurePreserving h hτ hfg, hfg] with x h1 h2
  simp only [diffQuot, h1, h2]

/-- Reference: `Sobolev.IsTranslationInvariant.diffQuot_congr_ae` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem IsTranslationInvariant.diffQuot_congr_ae {U : Set (Fin d → ℝ)} {k : Fin d} (hU : IsOpen U)
    (hinv : IsTranslationInvariant U k) (h : ℝ) {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[μU d U] g) :
    diffQuot h k f =ᵐ[μU d U] diffQuot h k g :=
  diffQuot_congr_ae_of_measurePreserving h (hinv.measurePreserving hU.measurableSet h) hfg

/-- Reference: `Sobolev.WkpU.coeFn_neg` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem WkpU.coeFn_neg {U : Set (Fin d → ℝ)} {hU : IsOpen U} {m : ℕ} {p : ℝ≥0∞}
    (f : WkpU d m p U hU) : ⇑(-f) =ᵐ[μU d U] fun x => -(f x) := by
  have : -f = (-1 : ℝ) • f := (neg_one_smul ℝ f).symm
  rw [this]
  exact (WkpU.coeFn_smul (-1 : ℝ) f).mono fun x hx => by rw [hx]; simp

/-- [tbnode: ref:eac913a1f323f49b6cbb21be] **Negation of weak derivatives**:
`Dˢ(−f) = −Dˢf` a.e. on `U` for `f ∈ W^{m,p}(U)`, `1 ≤ |s| ≤ m`.
Reference: `Sobolev.WkpU.weakDeriv_neg` (`TangentialTestChart.lean`, lines 103–109). -/
theorem WkpU.weakDeriv_neg {U : Set (Fin d → ℝ)} {hU : IsOpen U} {m : ℕ} {p : ℝ≥0∞}
    (f : WkpU d m p U hU) (n : ℕ+) (hn : n ≤ m) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (-f) n hn s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => -(WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) x := by
  have : -f = (-1 : ℝ) • f := (neg_one_smul ℝ f).symm
  rw [this]
  exact (WkpU.weakDeriv_smul (-1 : ℝ) f n hn s).mono fun x hx => by rw [hx]; simp

section Construction

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W)
  (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)

/-- Reference: `Sobolev.contDiff_sq_of_mem_Cc_inftyU` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem contDiff_sq_of_mem_Cc_inftyU (hζ : ζ ∈ Cc_inftyU d W) : ContDiff ℝ ∞ fun x => ζ x ^ 2 :=
  hζ.2.2.pow 2

/-- Reference: `Sobolev.hasCompactSupport_sq_of_mem_Cc_inftyU` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem hasCompactSupport_sq_of_mem_Cc_inftyU (hζ : ζ ∈ Cc_inftyU d W) :
    HasCompactSupport fun x => ζ x ^ 2 :=
  (sq_mem_Cc_inftyU hζ).1

/-- `ũ = 1_V (η u) ∈ W^{1,2}(H)`.
Reference: `Sobolev.localElem` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
noncomputable abbrev localElem (u : WkpU d 1 2 V hV) : WkpU d 1 2 H hH :=
  transferElem hV hH hW hVH hη hηc hηW u

/-- `ζ² D_k^h ũ ∈ W^{1,2}(H)`.
Reference: `Sobolev.cutDiffElem` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
noncomputable def cutDiffElem (h : ℝ) (u : WkpU d 1 2 V hV) : WkpU d 1 2 H hH :=
  globalMulElem (contDiff_sq_of_mem_Cc_inftyU hζ) (hasCompactSupport_sq_of_mem_Cc_inftyU hζ)
    (diffQuotWkpU hH hinv h (localElem hV hH hW hVH hη hηc hηW u))

/-- `w = −D_k^{−h}(ζ² D_k^h ũ) ∈ W^{1,2}(H)`.
Reference: `Sobolev.testElemH` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
noncomputable def testElemH (h : ℝ) (u : WkpU d 1 2 V hV) : WkpU d 1 2 H hH :=
  -(diffQuotWkpU hH hinv (-h) (cutDiffElem hV hH hinv hW hVH hζ hη hηc hηW h u))

/-- The test function `v = 1_H (η w) ∈ W^{1,2}(V)`.
Reference: `Sobolev.tangentialTestElem` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
noncomputable def tangentialTestElem (h : ℝ) (u : WkpU d 1 2 V hV) : WkpU d 1 2 V hV :=
  transferElem hH hV hW hVH.symm hη hηc hηW (testElemH hV hH hinv hW hVH hζ hη hηc hηW h u)

variable {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

include hN hηN in
/-- Reference: `Sobolev.fderiv_eq_zero_of_mem_N` (`PDE/FunctionSpaces/SobolevSpace/TangentialTestChart.lean`). -/
theorem fderiv_eq_zero_of_mem_N {x : Fin d → ℝ} (hx : x ∈ N) : fderiv ℝ η x = 0 :=
  (hηN.eventuallyEq_of_mem (hN.mem_nhds hx)).fderiv_eq.trans (fderiv_const_apply (1 : ℝ))

end Construction

end Sobolev

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/DirichletRegularityClosedGraph.lean` -/

namespace Library

open MeasureTheory Sobolev Filter Topology

open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

namespace DirichletClosedGraph

variable {s : ℕ} {K : ℝ}

end DirichletClosedGraph

end Elliptic

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimate.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

section L2

variable {U : Set (Fin d → ℝ)} {k : Fin d}

/-- Reference: `Sobolev.memLp_translate` (`PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimate.lean`). -/
theorem memLp_translate (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (μU d U)) :
    MemLp (fun x => f (x + Pi.single k t)) 2 (μU d U) :=
  hf.comp_measurePreserving (hinv.measurePreserving hU.measurableSet t)

/-- Reference: `Sobolev.memLp_diffQuot_of_translationInvariant` (`PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimate.lean`). -/
theorem memLp_diffQuot_of_translationInvariant (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (μU d U)) : MemLp (diffQuot h k f) 2 (μU d U) := by
  have : diffQuot h k f = fun x => h⁻¹ * ((fun x => f (x + Pi.single k h)) x - f x) := rfl
  rw [this]
  exact ((memLp_translate hU hinv h hf).sub hf).const_mul _

/-- **Discrete integration by parts** on a translation-invariant set:
`∫ f · (−D_k^{−h} g) = ∫ (D_k^h f) · g` for `f, g ∈ L²(U)`.
Reference: `Sobolev.integral_mul_neg_diffQuot_neg` (`PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimate.lean`). -/
theorem integral_mul_neg_diffQuot_neg (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    ∫ x, f x * (-(diffQuot (-h) k g x)) ∂(μU d U) = ∫ x, diffQuot h k f x * g x ∂(μU d U) := by
  have hfg : Integrable (fun x => f x * g x) (μU d U) := hf.integrable_mul hg
  have hf' : MemLp (fun x => f (x + Pi.single k h)) 2 (μU d U) := memLp_translate hU hinv h hf
  have hg' : MemLp (fun x => g (x + Pi.single k (-h))) 2 (μU d U) :=
    memLp_translate hU hinv (-h) hg
  have hfg' : Integrable (fun x => f (x + Pi.single k h) * g x) (μU d U) := hf'.integrable_mul hg
  have hfg'' : Integrable (fun x => f x * g (x + Pi.single k (-h))) (μU d U) := hf.integrable_mul hg'
  -- the translation identity
  have hshift : ∫ x, f x * g (x + Pi.single k (-h)) ∂(μU d U)
      = ∫ x, f (x + Pi.single k h) * g x ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet (-h) (fun x => f (x + Pi.single k h) * g x)
    rw [← this]
    congr 1
    funext x
    rw [add_single_neg_add_single]
  have e1 : (fun x => f x * (-(diffQuot (-h) k g x)))
      = fun x => h⁻¹ * (f x * g (x + Pi.single k (-h)) - f x * g x) := by
    funext x
    simp only [diffQuot, inv_neg]
    ring
  have e2 : (fun x => diffQuot h k f x * g x)
      = fun x => h⁻¹ * (f (x + Pi.single k h) * g x - f x * g x) := by
    funext x
    simp only [diffQuot]
    ring
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_sub hfg'' hfg, integral_sub hfg' hfg,
    hshift]

end L2

section Pairing

variable {V H : Set (Fin d → ℝ)}

/-- `∫_V f · 1_H g = ∫_H 1_V f · g`.
Reference: `Sobolev.integral_mul_indicator_comm` (`PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimate.lean`). -/
theorem integral_mul_indicator_comm (hV : IsOpen V) (hH : IsOpen H) (f g : (Fin d → ℝ) → ℝ) :
    ∫ x, f x * H.indicator g x ∂(μU d V) = ∫ x, V.indicator f x * g x ∂(μU d H) := by
  have e1 : (fun x => f x * H.indicator g x) = H.indicator (fun x => f x * g x) := by
    funext x; by_cases hx : x ∈ H <;> simp [hx]
  have e2 : (fun x => V.indicator f x * g x) = V.indicator (fun x => f x * g x) := by
    funext x; by_cases hx : x ∈ V <;> simp [hx]
  rw [e1, e2]
  show ∫ x, H.indicator (fun x => f x * g x) x ∂(volume.restrict V)
    = ∫ x, V.indicator (fun x => f x * g x) x ∂(volume.restrict H)
  rw [integral_indicator hH.measurableSet, integral_indicator hV.measurableSet,
    Measure.restrict_restrict hH.measurableSet, Measure.restrict_restrict hV.measurableSet,
    inter_comm]

end Pairing

section Estimate

open ChartFlattening

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hVb : IsBounded V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k)
  (hW : IsOpen W) (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Estimate

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LocalNaturalWeakSolution.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {V : Set (Fin d → ℝ)}

/-- `v ∈ W^{1,2}(V)` vanishes a.e. (on `V`) outside a compact subset of `W`.
Reference: `Sobolev.VanishesOutsideCompact` (`PDE/FunctionSpaces/SobolevSpace/LocalNaturalWeakSolution.lean`). -/
def VanishesOutsideCompact (hV : IsOpen V) (W : Set (Fin d → ℝ)) (v : WkpU d 1 2 V hV) : Prop :=
  ∃ K : Set (Fin d → ℝ), IsCompact K ∧ K ⊆ W ∧
    ∀ᵐ x ∂(μU d V), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0

variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}

section Tangential

variable {H : Set (Fin d → ℝ)} {k : Fin d}
  (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W) (hVH : V ∩ W = H ∩ W)
  {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Tangential

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialSecondDerivChart.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

open ChartFlattening

variable {d : ℕ+}

section Window

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}

end Window

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LocalDirichletWeakSolution.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {V : Set (Fin d → ℝ)}

section Basic

variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {A : Fin d → Fin d → (Fin d → ℝ) → ℝ}
  {b c : Fin d → (Fin d → ℝ) → ℝ} {e F : (Fin d → ℝ) → ℝ} {G : Fin d → (Fin d → ℝ) → ℝ}
  {u : WkpU d 1 2 V hV}

end Basic

section Tangential

variable {H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W)
  (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Tangential

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChart.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- From `∂^{![a,b]} u = h` and `∂ₐu = g`: `∂_b g = h`.
Reference: `Sobolev.isWeakMultiDerivU_tail_of_pair` (`PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChart.lean`). -/
theorem isWeakMultiDerivU_tail_of_pair {u g h : Lp_locU d 1 U} (a b : Fin d)
    (hab : IsWeakMultiDerivU U ![a, b] u h) (ha : IsWeakMultiDerivU U (fun _ : Fin 1 => a) u g) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => b) g h := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have hψ := fderiv_single_mem_Cc_inftyU hφ b
  have h1 : ∫ x, (u : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single b 1)) x (Pi.single a 1) ∂(μU d U)
      = -∫ x, (g : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single b 1) ∂(μU d U) :=
    (isWeakMultiDerivU_fin_one_iff a u g).mp ha _ hψ
  have h2 := hab φ hφ
  have hiter : ∀ x, (iteratedFDeriv ℝ 2 φ x) (unitSeq ![a, b])
      = fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single b 1)) x (Pi.single a 1) :=
    fun x => iterDerivAlong_two_eq hφ.2.2 a b x
  simp only [hiter, smul_eq_mul, neg_one_sq, one_smul] at h2
  have h3 : ∫ x, φ x * (h : (Fin d → ℝ) → ℝ) x ∂(μU d U)
      = ∫ x, (h : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U) :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  show ∫ x, (g : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single b 1) ∂(μU d U)
    = -∫ x, (h : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U)
  linarith [h1, h2, h3]

/-- **Symmetry of mixed weak derivatives**: if `∂ₐu = gₐ`, `∂_b u = g_b` and `∂ₐ g_b = h`, then
`∂_b gₐ = h`.
Reference: `Sobolev.isWeakMultiDerivU_swap_first_order` (`PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChart.lean`). -/
theorem isWeakMultiDerivU_swap_first_order {u ga gb h : Lp_locU d 1 U} (a b : Fin d)
    (ha : IsWeakMultiDerivU U (fun _ : Fin 1 => a) u ga)
    (hb : IsWeakMultiDerivU U (fun _ : Fin 1 => b) u gb)
    (hab : IsWeakMultiDerivU U (fun _ : Fin 1 => a) gb h) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => b) ga h := by
  have h1 : IsWeakMultiDerivU U ![b, a] u h := by
    refine isWeakMultiDerivU_cons ![b, a] (u := u) (g := gb) (h := h) hb ?_
    rw [show Fin.tail ![b, a] = (fun _ : Fin 1 => a) from by funext i; fin_cases i; rfl]
    exact hab
  have h2 := isWeakMultiDerivU_comp_perm ![b, a] (Equiv.swap (0 : Fin 2) 1) h1
  have h3 : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [h3] at h2
  exact isWeakMultiDerivU_tail_of_pair a b h2 ha

/-- Reference: `Sobolev.memLp_cont_mul_of_memLp` (`PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChart.lean`). -/
theorem memLp_cont_mul_of_memLp (hU : IsOpen U) (hUb : IsBounded U) {a : (Fin d → ℝ) → ℝ}
    (ha : Continuous a) {w : (Fin d → ℝ) → ℝ} (hw : MemLp w 2 (μU d U)) :
    MemLp (fun x => a x * w x) 2 (μU d U) := by
  obtain ⟨K, -, hK⟩ := exists_ae_bound_of_continuous_muU hU hUb ha
  refine MemLp.mono' (hw.norm.const_mul K) (ha.aestronglyMeasurable.mul hw.1) ?_
  filter_upwards [hK] with x hx
  simp only [Real.norm_eq_abs, abs_mul] at hx ⊢
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

section Main

variable (hU : IsOpen U) (hUb : IsBounded U)

end Main

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialDiffQuotEstimateSobolev.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

section Estimate

open ChartFlattening

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k)
  (hW : IsOpen W) (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)
  {δ : ℝ} {N : Set (Fin d → ℝ)} (hN : IsOpen N)
  (hζN : Metric.cthickening δ (tsupport ζ) ⊆ N) (hNW : N ⊆ W) (hηN : EqOn η 1 N)

end Estimate

end Sobolev

end Library

/-! ### Ported from `PDE/Equations/Elliptic/RobinFlatH2.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped RealInnerProductSpace ContDiff ENNReal

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening

namespace Sobolev

variable {d : ℕ+} {U U' : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

end Sobolev

namespace Elliptic.RobinND

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

section Main

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
  (hm : 0 < m) (hC1 : HasC1Boundary Ω)

end Main

end Elliptic.RobinND

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-- The coefficient functions of a finite sum of `L¹_loc(U)` classes.
Reference: `Sobolev.coeFn_finset_sum_locU` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem coeFn_finset_sum_locU {U : Set (Fin d → ℝ)} {ι : Type*} (s : Finset ι)
    (F : ι → Lp_locU d 1 U) :
    ((∑ i ∈ s, F i : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun y => ∑ i ∈ s, (F i : (Fin d → ℝ) → ℝ) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact AEEqFun.coeFn_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := AEEqFun.coeFn_add (F a).1 (∑ i ∈ s, F i : Lp_locU d 1 U).1
    filter_upwards [h, ih] with y hy hy'
    change ((F a).1 + (∑ i ∈ s, F i : Lp_locU d 1 U).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) y = _
    rw [hy, Pi.add_apply, hy', Finset.sum_insert ha]

/-- The coefficient function of `X − Σᵢ Yᵢ − Z` in `L¹_loc(V)`, with `Yᵢ`, `Z` products with
continuous functions.
Reference: `Sobolev.coe_sub_sum_sub` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem coe_sub_sum_sub {V : Set (Fin d → ℝ)} (X : Lp_locU d 1 V)
    {a : Fin d → (Fin d → ℝ) → ℝ} (ha : ∀ i, Continuous (a i)) (Y : Fin d → Lp_locU d 1 V)
    {a₀ : (Fin d → ℝ) → ℝ} (ha₀ : Continuous a₀) (Z : Lp_locU d 1 V) :
    ((X - ∑ i, contMul (U := V) (ha i) (Y i) - contMul (U := V) ha₀ Z : Lp_locU d 1 V) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d V]
      fun x => (X : (Fin d → ℝ) → ℝ) x - ∑ i, a i x * (Y i : (Fin d → ℝ) → ℝ) x
        - a₀ x * (Z : (Fin d → ℝ) → ℝ) x := by
  set S : Lp_locU d 1 V := ∑ i, contMul (U := V) (ha i) (Y i) with hS
  have h1 := AEEqFun.coeFn_sub (X - S).1 (contMul (U := V) ha₀ Z).1
  have h2 := AEEqFun.coeFn_sub X.1 S.1
  have h3 := coeFn_finset_sum_locU Finset.univ (fun i => contMul (U := V) (ha i) (Y i))
  have h4 : ∀ᵐ x ∂(μU d V), ∀ i, ((contMul (U := V) (ha i) (Y i) : (Fin d → ℝ) →ₘ[μU d V] ℝ) :
      (Fin d → ℝ) → ℝ) x = a i x * (Y i : (Fin d → ℝ) → ℝ) x :=
    ae_all_iff.mpr fun i => contMul_coe (U := V) (ha i) (Y i)
  filter_upwards [h1, h2, h3, h4, contMul_coe (U := V) ha₀ Z] with x e1 e2 e3 e4 e5
  change ((X - S).1 - (contMul (U := V) ha₀ Z).1 : (Fin d → ℝ) →ₘ[μU d V] ℝ) x = _
  rw [e1, Pi.sub_apply, e5]
  change (X.1 - S.1 : (Fin d → ℝ) →ₘ[μU d V] ℝ) x - _ = _
  rw [e2, Pi.sub_apply, e3]
  simp only [e4]

/-- If `v ∈ W^{1,p}(U)` vanishes a.e. on an open `O ⊆ U`, so do its weak derivatives.
Reference: `Sobolev.WkpU.weakDeriv_eq_zero_ae_of_eq_zero_ae_on` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem WkpU.weakDeriv_eq_zero_ae_of_eq_zero_ae_on {U O : Set (Fin d → ℝ)} {hU : IsOpen U}
    {p : ℝ≥0∞} (hO : IsOpen O) (hOU : O ⊆ U) (v : WkpU d 1 p U hU)
    (hv : ∀ᵐ x ∂(μU d U), x ∈ O → (v : (Fin d → ℝ) → ℝ) x = 0) (j : Fin d) :
    ∀ᵐ x ∂(μU d U), x ∈ O → (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x = 0 := by
  set v' := WkpU.restrictTo hO hOU v with hv'
  have hv'0 : v' = 0 := by
    apply WkpU.ext_ae_of_coeFn
    have h0 : (⇑(0 : WkpU d 1 p O hO) : (Fin d → ℝ) → ℝ) =ᵐ[μU d O] fun _ => 0 :=
      AEEqFun.coeFn_zero
    filter_upwards [WkpU.restrictTo_coe hO hOU v, ae_restrict_of_ae_restrict_of_subset hOU hv,
      ae_restrict_mem hO.measurableSet, h0] with x h1 h2 h3 h4
    rw [h1, h2 h3, h4]
  have hd : (WkpU.weakDeriv v' 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) =ᵐ[μU d O] fun _ => 0 := by
    have h0 : (0 : ℝ) • v' = v' := by rw [zero_smul, hv'0]
    have h := WkpU.weakDeriv_smul (0 : ℝ) v' 1 le_rfl (fun _ => j)
    rw [h0] at h
    filter_upwards [h] with x hx
    rw [hx]
    simp only [zero_smul]
  have hO' : ∀ᵐ x ∂(μU d O), (WkpU.weakDeriv v 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x = 0 := by
    filter_upwards [hd, WkpU.weakDeriv_restrictTo_ae hO hOU v j] with x h1 h2
    rw [← h2, h1]
  exact ae_restrict_of_ae ((ae_restrict_iff' hO.measurableSet).mp hO')

/-- Cauchy–Schwarz for the pairing: `‖∫ f g‖ ≤ ‖f‖₂ ‖g‖₂`.
Reference: `Sobolev.norm_integral_mul_le_eLpNorm_mul` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem norm_integral_mul_le_eLpNorm_mul {U : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (μU d U)) (hg : MemLp g 2 (μU d U)) :
    ‖∫ x, f x * g x ∂(μU d U)‖ ≤ (eLpNorm f 2 (μU d U) * eLpNorm g 2 (μU d U)).toReal := by
  have hH : eLpNorm (fun x => f x * g x) 1 (μU d U)
      ≤ eLpNorm f 2 (μU d U) * eLpNorm g 2 (μU d U) := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg.1 hf.1
    have e : (f • g) = fun x => f x * g x := by funext x; rfl
    rw [e] at h
    exact h
  calc ‖∫ x, f x * g x ∂(μU d U)‖ ≤ ∫ x, ‖f x * g x‖ ∂(μU d U) := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => f x * g x) 1 (μU d U)).toReal := by
        rw [integral_norm_eq_lintegral_enorm (f := fun x => f x * g x) (hf.1.mul hg.1),
          eLpNorm_one_eq_lintegral_enorm]
    _ ≤ (eLpNorm f 2 (μU d U) * eLpNorm g 2 (μU d U)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hH

/-- **Convergence of the paired difference quotients**: for `f ∈ W^{1,2}(H)`, `H` invariant in
direction `k`, and `g ∈ L²(H)`, `∫_H (D_k^h f) g → ∫_H (∂ₖf) g` as `h → 0`.
Reference: `Sobolev.tendsto_integral_diffQuot_mul` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem tendsto_integral_diffQuot_mul {H : Set (Fin d → ℝ)} {k : Fin d} (hH : IsOpen H)
    (hinv : IsTranslationInvariant H k) (f : WkpU d 1 2 H hH) {g : (Fin d → ℝ) → ℝ}
    (hg : MemLp g 2 (μU d H)) :
    Tendsto (fun h : ℝ => ∫ x, diffQuot h k (f : (Fin d → ℝ) → ℝ) x * g x ∂(μU d H)) (𝓝[≠] 0)
      (𝓝 (∫ x, wdV f k x * g x ∂(μU d H))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hL := WkpU.tendsto_eLpNorm_diffQuot_sub (p := 2) (by norm_num) hinv f
  have hW : MemLp (wdV f k) 2 (μU d H) := WkpU.weakDeriv_memLp f 1 le_rfl _
  have hbound : ∀ h : ℝ,
      ‖(∫ x, diffQuot h k (f : (Fin d → ℝ) → ℝ) x * g x ∂(μU d H))
        - ∫ x, wdV f k x * g x ∂(μU d H)‖
      ≤ (eLpNorm (fun x => diffQuot h k (f : (Fin d → ℝ) → ℝ) x - wdV f k x) 2 (μU d H)
          * eLpNorm g 2 (μU d H)).toReal := by
    intro h
    have hD : MemLp (diffQuot h k (f : (Fin d → ℝ) → ℝ)) 2 (μU d H) :=
      memLp_diffQuot_of_translationInvariant hH hinv h (WkpU.memLp f)
    have i1 : Integrable (fun x => diffQuot h k (f : (Fin d → ℝ) → ℝ) x * g x) (μU d H) :=
      hD.integrable_mul hg
    have i2 : Integrable (fun x => wdV f k x * g x) (μU d H) := hW.integrable_mul hg
    rw [← integral_sub i1 i2]
    have e : (fun x => diffQuot h k (f : (Fin d → ℝ) → ℝ) x * g x - wdV f k x * g x)
        = fun x => (diffQuot h k (f : (Fin d → ℝ) → ℝ) x - wdV f k x) * g x := by
      funext x; ring
    rw [e]
    exact norm_integral_mul_le_eLpNorm_mul (hD.sub hW) hg
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have h2 : Tendsto (fun h : ℝ =>
      eLpNorm (fun x => diffQuot h k (f : (Fin d → ℝ) → ℝ) x - wdV f k x) 2 (μU d H)
        * eLpNorm g 2 (μU d H)) (𝓝[≠] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const hL (Or.inr hg.eLpNorm_ne_top)
    rwa [zero_mul] at this
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rwa [ENNReal.toReal_zero] at h3

section ShiftTest

variable {V H W : Set (Fin d → ℝ)} {k : Fin d} (hV : IsOpen V) (hH : IsOpen H)
  (hinv : IsTranslationInvariant H k) (hW : IsOpen W) (hVH : V ∩ W = H ∩ W)
  {η₃ : (Fin d → ℝ) → ℝ} (hη₃ : ContDiff ℝ ∞ η₃) (hη₃c : HasCompactSupport η₃)
  (hη₃W : tsupport η₃ ⊆ W)

/-- `D_k^{−h} G` vanishes outside `cthickening |h| S` when `G` vanishes outside `S`.
Reference: `Sobolev.mem_cthickening_of_diffQuot_neg_ne_zero` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem mem_cthickening_of_diffQuot_neg_ne_zero {S : Set (Fin d → ℝ)} {G : (Fin d → ℝ) → ℝ}
    (hG : ∀ y, G y ≠ 0 → y ∈ S) {h : ℝ} {x : Fin d → ℝ} (hx : diffQuot (-h) k G x ≠ 0) :
    x ∈ Metric.cthickening |h| S := by
  by_contra hxK
  apply hx
  have h1 : G x = 0 := by
    by_contra h0
    exact hxK (Metric.self_subset_cthickening _ (hG x h0))
  have h2 : G (x + Pi.single k (-h)) = 0 := by
    by_contra h0
    have := add_single_mem_cthickening (hG _ h0) k h
    rw [add_single_neg_add_single] at this
    exact hxK this
  simp only [diffQuot, h1, h2, sub_zero, mul_zero]

/-- The test function `1_H (η₃ · (−D_k^{−h} vH)) ∈ W^{1,2}(V)` for `vH ∈ W^{1,2}(H)`.
Reference: `Sobolev.shiftTestElem` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
def shiftTestElem (h : ℝ) (vH : WkpU d 1 2 H hH) : WkpU d 1 2 V hV :=
  transferElem hH hV hW hVH.symm hη₃ hη₃c hη₃W (-(diffQuotWkpU hH hinv (-h) vH))

variable {N : Set (Fin d → ℝ)} (hN : IsOpen N) (hη₃N : EqOn η₃ 1 N) {S : Set (Fin d → ℝ)}

/-- `−D_k^{−h} vH = −D_k^{−h} g` a.e. on `H` for a representative `g` of `vH`.
Reference: `Sobolev.coe_neg_diffQuotWkpU_neg` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem coe_neg_diffQuotWkpU_neg {h : ℝ} (vH : WkpU d 1 2 H hH) {g : (Fin d → ℝ) → ℝ}
    (hvH : (⇑vH : (Fin d → ℝ) → ℝ) =ᵐ[μU d H] g) :
    (⇑(-(diffQuotWkpU hH hinv (-h) vH)) : (Fin d → ℝ) → ℝ) =ᵐ[μU d H]
      fun x => -(diffQuot (-h) k g x) := by
  filter_upwards [WkpU.coeFn_neg (diffQuotWkpU hH hinv (-h) vH), diffQuotWkpU_coe hH hinv (-h) vH,
    hinv.diffQuot_congr_ae hH (-h) hvH] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Reference: `Sobolev.wdV_neg_diffQuotWkpU_neg` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem wdV_neg_diffQuotWkpU_neg {h : ℝ} (vH : WkpU d 1 2 H hH) (l : Fin d)
    {gl : (Fin d → ℝ) → ℝ} (hvHl : wdV vH l =ᵐ[μU d H] gl) :
    wdV (-(diffQuotWkpU hH hinv (-h) vH)) l =ᵐ[μU d H] fun x => -(diffQuot (-h) k gl x) := by
  filter_upwards [WkpU.weakDeriv_neg (diffQuotWkpU hH hinv (-h) vH) 1 le_rfl (fun _ => l),
    weakDeriv_diffQuotWkpU_ae hH hinv (-h) vH 1 le_rfl (fun _ => l),
    hinv.diffQuot_congr_ae hH (-h) hvHl] with x h1 h2 h3
  show (WkpU.weakDeriv (-(diffQuotWkpU hH hinv (-h) vH)) 1 le_rfl (fun _ => l) :
    (Fin d → ℝ) → ℝ) x = _
  rw [h1, h2]
  exact congrArg Neg.neg h3

include hη₃N in
/-- **The shifted test function on `V`**: `1_H (−D_k^{−h} g)` a.e., for a representative `g` of
`vH` supported in `S` with `cthickening |h| S ⊆ N`, `η₃ = 1` on `N`.
Reference: `Sobolev.shiftTestElem_coe` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem shiftTestElem_coe {h : ℝ} (hSN : Metric.cthickening |h| S ⊆ N) (vH : WkpU d 1 2 H hH)
    {g : (Fin d → ℝ) → ℝ} (hvH : (⇑vH : (Fin d → ℝ) → ℝ) =ᵐ[μU d H] g)
    (hg : ∀ y, g y ≠ 0 → y ∈ S) :
    (⇑(shiftTestElem hV hH hinv hW hVH hη₃ hη₃c hη₃W h vH) : (Fin d → ℝ) → ℝ) =ᵐ[μU d V]
      H.indicator (fun x => -(diffQuot (-h) k g x)) := by
  have h2 : (fun x => η₃ x * (-(diffQuotWkpU hH hinv (-h) vH)) x) =ᵐ[μU d H]
      fun x => -(diffQuot (-h) k g x) := by
    filter_upwards [coe_neg_diffQuotWkpU_neg hH hinv vH hvH] with x hx
    rw [hx]
    by_cases h0 : diffQuot (-h) k g x = 0
    · rw [h0, neg_zero, mul_zero]
    · rw [hη₃N (hSN (mem_cthickening_of_diffQuot_neg_ne_zero hg h0)), Pi.one_apply, one_mul]
  exact (transferElem_coe hH hV hW hVH.symm hη₃ hη₃c hη₃W _).trans
    (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_restrict hH.measurableSet h2))

include hN hη₃N in
/-- **The weak derivatives of the shifted test function on `V`**: `∂ₗ = 1_H (−D_k^{−h} gₗ)` a.e.,
for representatives `g` of `vH` and `gₗ` of `∂ₗvH` supported in `S`.
Reference: `Sobolev.wdV_shiftTestElem` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem wdV_shiftTestElem {h : ℝ} (hSN : Metric.cthickening |h| S ⊆ N) (vH : WkpU d 1 2 H hH)
    {g : (Fin d → ℝ) → ℝ} (hvH : (⇑vH : (Fin d → ℝ) → ℝ) =ᵐ[μU d H] g)
    (hg : ∀ y, g y ≠ 0 → y ∈ S) (l : Fin d) {gl : (Fin d → ℝ) → ℝ}
    (hvHl : wdV vH l =ᵐ[μU d H] gl) (hgl : ∀ y, gl y ≠ 0 → y ∈ S) :
    wdV (shiftTestElem hV hH hinv hW hVH hη₃ hη₃c hη₃W h vH) l =ᵐ[μU d V]
      H.indicator (fun x => -(diffQuot (-h) k gl x)) := by
  have h2 : (fun x => η₃ x * wdV (-(diffQuotWkpU hH hinv (-h) vH)) l x
      + fderiv ℝ η₃ x (Pi.single l 1) * (-(diffQuotWkpU hH hinv (-h) vH)) x) =ᵐ[μU d H]
      fun x => -(diffQuot (-h) k gl x) := by
    filter_upwards [coe_neg_diffQuotWkpU_neg hH hinv vH hvH,
      wdV_neg_diffQuotWkpU_neg hH hinv vH l hvHl] with x hx hx'
    rw [hx, hx']
    by_cases h0 : diffQuot (-h) k gl x = 0
    · rw [h0, neg_zero, mul_zero, zero_add]
      by_cases h0' : diffQuot (-h) k g x = 0
      · rw [h0', neg_zero, mul_zero]
      · rw [fderiv_eq_zero_of_mem_N hN hη₃N
          (hSN (mem_cthickening_of_diffQuot_neg_ne_zero hg h0')),
          ContinuousLinearMap.zero_apply, zero_mul]
    · have hxN : x ∈ N := hSN (mem_cthickening_of_diffQuot_neg_ne_zero hgl h0)
      rw [hη₃N hxN, Pi.one_apply, one_mul, fderiv_eq_zero_of_mem_N hN hη₃N hxN,
        ContinuousLinearMap.zero_apply, zero_mul, add_zero]
  exact (weakDeriv_transferElem_ae hH hV hW hVH.symm hη₃ hη₃c hη₃W _ l).trans
    (ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_restrict hH.measurableSet h2))

end ShiftTest

section Pairings

variable {V V'' H N : Set (Fin d → ℝ)}

/-- `∫_V φ z = ∫_H fH g` when `z = 1_H g` a.e. on `V`, `g` is supported in `N`,
`fH = 1_{V''}(η₃ f'')` a.e. on `H` with `η₃ = 1` on `N`, `f'' = φ` a.e. on `V''`, and
`H ∩ N ⊆ V'' ⊆ V`.
Reference: `Sobolev.integral_mul_eq_of_shift` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem integral_mul_eq_of_shift (hV : IsOpen V) (hH : IsOpen H) (hV'' : IsOpen V'')
    (hV''V : V'' ⊆ V) (hHN : ∀ x ∈ H, x ∈ N → x ∈ V'') {η₃ : (Fin d → ℝ) → ℝ}
    (hη₃N : EqOn η₃ 1 N) {φ f'' fH : (Fin d → ℝ) → ℝ} (hf'' : f'' =ᵐ[μU d V''] φ)
    (hfH : fH =ᵐ[μU d H] V''.indicator (fun x => η₃ x * f'' x))
    {g z : (Fin d → ℝ) → ℝ} (hg : ∀ x, g x ≠ 0 → x ∈ N) (hz : z =ᵐ[μU d V] H.indicator g) :
    ∫ x, φ x * z x ∂(μU d V) = ∫ x, fH x * g x ∂(μU d H) := by
  have s1 : ∫ x, φ x * z x ∂(μU d V) = ∫ x, φ x * H.indicator g x ∂(μU d V) :=
    integral_congr_ae (hz.mono fun x hx => by simp only [hx])
  rw [s1, integral_mul_indicator_comm hV hH]
  refine integral_congr_ae ?_
  have hfφ : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), x ∈ V'' → f'' x = φ x :=
    (ae_restrict_iff' hV''.measurableSet).mp hf''
  filter_upwards [hfH, ae_restrict_of_ae hfφ, ae_restrict_mem hH.measurableSet] with x h1 h2 h3
  by_cases hgx : g x = 0
  · simp only [hgx, mul_zero]
  · have hxN := hg x hgx
    have hxV'' := hHN x h3 hxN
    rw [h1, indicator_of_mem hxV'', indicator_of_mem (hV''V hxV''), hη₃N hxN, Pi.one_apply,
      one_mul, h2 hxV'']

/-- `∫_H (∂ₖfH) · 1_{V''}θ' = ∫_{V''} ψ θ` when `∂ₖfH = 1_{V''}(η₃ ∂ₖf'' + ∂ₖη₃ f'')` a.e. on `H`,
`∂ₖf'' = ψ` a.e. on `V''`, `θ'` is supported in the open `N ⊆ W''` on which `η₃ = 1`,
`θ' = θ` a.e. on `V''`, and `V'' ∩ W'' = H ∩ W''`.
Reference: `Sobolev.integral_wdV_mul_indicator_eq` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem integral_wdV_mul_indicator_eq {W'' : Set (Fin d → ℝ)} {k : Fin d} (hV'' : IsOpen V'')
    (hW'' : IsOpen W'') (hV''H : V'' ∩ W'' = H ∩ W'') (hNW'' : N ⊆ W'')
    (hN : IsOpen N) {η₃ : (Fin d → ℝ) → ℝ} (hη₃N : EqOn η₃ 1 N)
    {Df'' ψ f'' DfH : (Fin d → ℝ) → ℝ} (hDf'' : Df'' =ᵐ[μU d V''] ψ)
    (hDfH : DfH =ᵐ[μU d H] V''.indicator
      (fun x => η₃ x * Df'' x + fderiv ℝ η₃ x (Pi.single k 1) * f'' x))
    {θ' θ : (Fin d → ℝ) → ℝ} (hθ' : ∀ x, θ' x ≠ 0 → x ∈ N) (hθ : θ' =ᵐ[μU d V''] θ) :
    ∫ x, DfH x * V''.indicator θ' x ∂(μU d H) = ∫ x, ψ x * θ x ∂(μU d V'') := by
  have e1 : (fun x => DfH x * V''.indicator θ' x) =ᵐ[μU d H]
      V''.indicator (fun x => Df'' x * θ' x) := by
    filter_upwards [hDfH] with x hx
    rw [hx]
    by_cases hxV : x ∈ V''
    · simp only [indicator_of_mem hxV]
      by_cases hθx : θ' x = 0
      · rw [hθx, mul_zero, mul_zero]
      · have hxN := hθ' x hθx
        rw [hη₃N hxN, Pi.one_apply, one_mul, fderiv_eq_zero_of_mem_N hN hη₃N hxN,
          ContinuousLinearMap.zero_apply, zero_mul, add_zero]
    · simp only [indicator_of_notMem hxV, mul_zero]
  rw [integral_congr_ae e1]
  have e2 : ∫ x, V''.indicator (fun x => Df'' x * θ' x) x ∂(μU d H)
      = ∫ x, Df'' x * θ' x ∂(μU d V'') := by
    show ∫ x, V''.indicator (fun x => Df'' x * θ' x) x ∂(volume.restrict H)
      = ∫ x in V'', Df'' x * θ' x
    rw [integral_indicator hV''.measurableSet, Measure.restrict_restrict hV''.measurableSet]
    refine setIntegral_eq_of_inter_eq hW''.measurableSet ?_ ?_
    · rw [inter_assoc, ← hV''H, ← inter_assoc, inter_self]
    · intro x hx
      have : θ' x = 0 := by
        by_contra h0
        exact hx (hNW'' (hθ' x h0))
      rw [this, mul_zero]
  rw [e2]
  refine integral_congr_ae ?_
  filter_upwards [hDf'', hθ] with x h1 h2
  rw [h1, h2]

end Pairings

/-- `(V ∩ W'') ∩ W'' = H ∩ W''` when `V ∩ W = H ∩ W` and `W'' ⊆ W`.
Reference: `Sobolev.inter_inter_eq_of_inter_eq` (`PDE/FunctionSpaces/SobolevSpace/DerivedNaturalWeakIdentity.lean`). -/
theorem inter_inter_eq_of_inter_eq {V H W W'' : Set (Fin d → ℝ)} (hVH : V ∩ W = H ∩ W)
    (hW''W : W'' ⊆ W) : (V ∩ W'') ∩ W'' = H ∩ W'' := by
  ext x
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨⟨hxV, hxW''⟩, -⟩
    have h : x ∈ V ∩ W := ⟨hxV, hW''W hxW''⟩
    rw [hVH] at h
    exact ⟨h.1, hxW''⟩
  · rintro ⟨hxH, hxW''⟩
    have h : x ∈ H ∩ W := ⟨hxH, hW''W hxW''⟩
    rw [← hVH] at h
    exact ⟨⟨h.1, hxW''⟩, hxW''⟩

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/NormalSecondDerivChartSobolev.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/TangentialSecondDerivChartSobolev.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

open ChartFlattening

variable {d : ℕ+}

section Window

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}

end Window

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/HigherRegularityFlatChart.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/LocalZeroTrace.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

section Preserve

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {U₁ U₂ W : Set (Fin d → ℝ)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : IsOpen W)
  (hUW : U₁ ∩ W = U₂ ∩ W) {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
  (hηW : tsupport η ⊆ W)

/-- Reference: `Sobolev.transferElem_mem_baseSet` (`PDE/FunctionSpaces/SobolevSpace/LocalZeroTrace.lean`). -/
theorem transferElem_mem_baseSet {u : WkpU d 1 p U₁ hU₁} (hu : u ∈ WkpU0.baseSet d 1 p U₁ hU₁) :
    transferElem hU₁ hU₂ hW hUW hη hηc hηW u ∈ WkpU0.baseSet d 1 p U₂ hU₂ := by
  obtain ⟨φ, hφ, huφ⟩ := hu
  refine ⟨fun x => η x * φ x, mul_mem_Cc_inftyU_of_tsupport_subset hUW.symm hη hηW hφ, ?_⟩
  have huφ' : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), x ∈ U₁ → (u : (Fin d → ℝ) → ℝ) x = φ x :=
    (ae_restrict_iff' hU₁.measurableSet).mp huφ
  filter_upwards [transferElem_coe hU₁ hU₂ hW hUW hη hηc hηW u, ae_restrict_of_ae huφ',
    ae_restrict_mem hU₂.measurableSet] with x h1 h2 h3
  rw [h1, ← indicator_mul_eq_on hUW hηW φ h3]
  by_cases hx₁ : x ∈ U₁
  · rw [indicator_of_mem hx₁, indicator_of_mem hx₁, h2 hx₁]
  · rw [indicator_of_notMem hx₁, indicator_of_notMem hx₁]

/-- **The transfer `u ↦ 1_{U₁} (η u)` preserves the zero-trace spaces**:
`W₀^{1,p}(U₁) → W₀^{1,p}(U₂)` when `U₁ ∩ W = U₂ ∩ W` and `tsupport η ⊆ W`.
Reference: `Sobolev.transferElem_mem_WkpU0` (`PDE/FunctionSpaces/SobolevSpace/LocalZeroTrace.lean`). -/
theorem transferElem_mem_WkpU0 {u : WkpU d 1 p U₁ hU₁} (hu : u ∈ WkpU0 d 1 p U₁ hU₁) :
    transferElem hU₁ hU₂ hW hUW hη hηc hηW u ∈ WkpU0 d 1 p U₂ hU₂ := by
  obtain ⟨w, hwb, hwlim⟩ := exists_baseSet_seq_tendsto hu
  exact mem_WkpU0_of_tendsto
    (fun n => subset_closure (transferElem_mem_baseSet hU₁ hU₂ hW hUW hη hηc hηW (hwb n)))
    (((continuous_transferElem hU₁ hU₂ hW hUW hη hηc hηW).tendsto _).comp hwlim)

end Preserve

section LocalZeroTrace

variable {V : Set (Fin d → ℝ)}

variable {hV : IsOpen V} {W : Set (Fin d → ℝ)} {u : WkpU d 1 2 V hV}

end LocalZeroTrace

section Tangential

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
  (hV : IsOpen V) (hH : IsOpen H) (hinv : IsTranslationInvariant H k) (hW : IsOpen W)
  (hVH : V ∩ W = H ∩ W) {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d W)
  {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηW : tsupport η ⊆ W)

end Tangential

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/ChartTransferHigher.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+} {U₁ U₂ W : Set (Fin d → ℝ)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hW : IsOpen W)
  (hUW : U₁ ∩ W = U₂ ∩ W)

end Sobolev

end

end Library

/-! ### Ported from `PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHk.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

variable {V H W : Set (Fin d → ℝ)} {k : Fin d}

end Sobolev

end Library



/-! ### Ported from `PDE/Regularity/Elliptic/DirichletLaplaceInteriorRegularity.lean` -/

namespace Library

open MeasureTheory Sobolev Set

open scoped InnerProductSpace ENNReal ContDiff

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/DirichletLaplaceFlatChart.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff InnerProductSpace

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND

namespace Sobolev

namespace VolDiffeo

variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)

variable {hU : IsOpen U}

end VolDiffeo

end Sobolev

namespace Elliptic

variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
  (hg : ContDiff ℝ ∞ c.g)

end Elliptic

end

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/DirichletLaplaceChartTransport.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff InnerProductSpace

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND

namespace Elliptic

variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)

end Elliptic

end

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/DirichletLaplaceSmoothDomain.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology

open scoped ENNReal ContDiff InnerProductSpace

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND

namespace Sobolev

variable {d : ℕ+} {U U₁ W : Set (Fin d → ℝ)}

end Sobolev

namespace Elliptic

variable {m : ℕ} {Ω : Set (EN m)}

end Elliptic

end

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/DirichletEigenfunctionSpanBounds.lean` -/

namespace Library

open MeasureTheory Set Filter Topology Bornology InnerProductSpace

open scoped InnerProductSpace ENNReal ContDiff Laplacian

open GeneralizedDivergenceStandalone

namespace Sobolev.C1Domain

variable {m : ℕ} {Ω : Set (EN m)}

end Sobolev.C1Domain

namespace Sobolev.DomainEN

variable {m : ℕ} {Ω : Set (EN m)}

variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) {n : ℕ} {g : EN m → ℝ}
  (hg : ContDiffOn ℝ n g (closure Ω))

end Sobolev.DomainEN

namespace Elliptic

open Sobolev Sobolev.DomainEN

variable {m : ℕ} {U : Set (EN m)} {lam : ℕ → ℝ} {φ : ℕ → EN m → ℝ}
  {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))}


end Elliptic

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/DirichletSpectralTheoremSmooth.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology InnerProductSpace

open scoped InnerProductSpace ENNReal ContDiff Laplacian

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Parabolic.ImprovedRegularity


namespace Elliptic.DirichletSpectral

variable {m : ℕ} {U : Set (EN m)}

end Elliptic.DirichletSpectral

end

end Library

/-! ### Ported from `PDE/Regularity/Elliptic/PrincipalEigenfunctionSmoothDomain.lean` -/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology InnerProductSpace Metric

open scoped InnerProductSpace ENNReal ContDiff Laplacian

open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Parabolic.ImprovedRegularity


namespace Laplace

end Laplace

namespace Elliptic.DirichletSpectral

variable {m : ℕ} {Ω : Set (EN m)}

end Elliptic.DirichletSpectral

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

variable {U : Set (Fin d → ℝ)} {p : ℝ≥0∞}

end Sobolev

end

end Library
