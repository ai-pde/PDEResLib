import Mathlib
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.C1DomainGeometry
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.Library.SmoothBoundaryInclusions
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.DirichletBoundaryRegularityApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Library.DirichletLaplacian
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FlatChartRegularity
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.HelmholtzDirichletHk
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.NeumannRegularityApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.WeakDirichletProblems
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.DifferenceQuotients.Library.DifferenceQuotients
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FractionalSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.GradientInterpolationLp.Library.GradientInterpolationLp
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevC1Extension
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevWeakConvergence
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TraceOperator
import PDEResearchLib.Toolkit.MeasureTheory.Library.StandardMollifiers

namespace GraduateBatchB305
open _root_.Library

/-! Reference dependency of batch B305: the declarations of the cones of the reference smooth Dirichlet spectral
theorem, eigenfunction derivative bounds and heat-trace summability
(`PDE/Regularity/Elliptic/DirichletSpectral*.lean`, `DirichletEigenfunction*Bounds.lean`) missing from the Library,
ported from the reference snapshot with namespaces moved under `Library`
(`IsSmoothDirichletEigenbasis` ↦ `IsSmoothDirichletEigenbasisRef`).
Reuse rationale: the elliptic-regularity apparatus behind smooth Dirichlet eigenbases of `−Δ` on bounded smooth domains
(eigenfunctions in `C^∞(Ū)`, polynomial derivative bounds, eigenvalue counting); kept in Contrib as reference
infrastructure behind `Contrib/B305/EigenfunctionRegularity.lean`. -/

noncomputable section

/-! ### From `PDE/Background/FunctionalAnalysis/SequentialCompactOperator.lean` -/
namespace Library
open _root_.Library
open Filter Topology Metric
namespace CompactOperator
section SeqDef
variable {E F G : Type*}
/-- **Sequential definition of a compact operator.** A map `T : E → F` from a normed group to a
topological space is *sequentially compact* if every bounded sequence `(xₙ)` in `E` (i.e.
`‖xₙ‖ ≤ M` for all `n` and some `M`) admits a strictly increasing `m : ℕ → ℕ` and a point `y ∈ F`
with `T (x (m j)) → y`: the image sequence `(T xₙ)` has a convergent subsequence. -/
def IsSeqCompactOperator [NormedAddCommGroup E] [TopologicalSpace F] (T : E → F) : Prop :=
  ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
    ∃ (m : ℕ → ℕ) (y : F), StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y)
/-- A compact continuous linear map between normed spaces satisfies the sequential definition: it
maps the closed ball of radius `M` into a compact, hence sequentially compact, set. -/
theorem _root_.GraduateBatchB305.IsCompactOperator.isSeqCompactOperator {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) : IsSeqCompactOperator T := by
  intro x M hx
  obtain ⟨K, hK, hKT⟩ := hT.image_closedBall_subset_compact (f := (T : E →ₗ[𝕜] F)) M
  have hmem : ∀ n, T (x n) ∈ K := fun n =>
    hKT ⟨x n, mem_closedBall_zero_iff.mpr (hx n), rfl⟩
  obtain ⟨y, -, m, hm, hconv⟩ := hK.isSeqCompact hmem
  exact ⟨m, y, hm, hconv⟩

end SeqDef
end CompactOperator
end Library

/-! ### From `PDE/Basics/Laplace/DirichletSymmetry.lean` -/
namespace Library
open _root_.Library
open InnerProductSpace Laplacian Set
namespace Laplace
open _root_.Library.Laplace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace IsBoundedHarmonic
variable {D B V : Set E}
end IsBoundedHarmonic
end Laplace
end Library

/-! ### From `PDE/Basics/Laplace/NewtonianPotentialL2WeakFormND.lean` -/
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

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ZeroTraceGradientH2.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end Library

/-! ### From `PDE/Equations/Elliptic/ClampedLaplaceEigenbasis.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Sobolev 
open scoped ENNReal InnerProductSpace
namespace Elliptic.ClampedEigen
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable (hb : Bornology.IsBounded U)
end Elliptic.ClampedEigen
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HkSpaces.lean` -/
namespace Library
open _root_.Library
open MeasureTheory
open ENNReal
open Filter Topology
/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/WeakDerivCLM.lean` -/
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

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ZeroTraceContinuousRep1D.lean` -/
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

/-! ### From `PDE/FunctionSpaces/SobolevSpace/IntegrationByPartsH1U0.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LaplacianHessianIdentity.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ENNReal
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The second weak derivative `∂ᵢⱼ u ∈ L²(Ω)` of `u ∈ H²(Ω)`. -/
noncomputable def hess (u : WkpU d 2 2 U hU) (i j : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 2 le_rfl (pair i j)
/-- The weak Laplacian `Δu = Σᵢ ∂ᵢᵢu ∈ L²(Ω)`. -/
noncomputable def weakLaplacian (u : WkpU d 2 2 U hU) : Lp ℝ 2 (μU d U) := ∑ i, hess u i i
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

/-! ### From `PDE/FunctionSpaces/SobolevSpace/LowerOrderInclusion.lean` -/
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

/-! ### From `PDE/FunctionSpaces/SobolevSpace/WeakLaplacianElem.lean` -/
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

/-! ### From `PDE/Equations/Elliptic/HelmholtzDirichletStrongHk.lean` -/
namespace Library
open _root_.Library
open MeasureTheory InnerProductSpace Sobolev
open scoped InnerProductSpace ENNReal
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {s : ℕ} {K : ℝ}
end Elliptic
end Library

/-! ### From `PDE/Equations/Elliptic/PoissonWeakSolution.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace Elliptic
open _root_.Library.Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Elliptic
end Library

/-! ### From `PDE/Equations/Elliptic/RobinInteriorRegularityEN.lean` -/
namespace Library
open _root_.Library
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
open _root_.Library.Elliptic.RobinND
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hm : 0 < m) (hC1 : HasC1Boundary Ω)
end Elliptic.RobinND
end Library

/-! ### From `PDE/Equations/Parabolic/DirichletHeatEigenfunctionSeries.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology InnerProductSpace
open scoped InnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ}
/-- **Dirichlet eigenbasis with smooth eigenfunctions** of `−Δ` on `U ⊆ ℝⁿ`: `φⱼ ∈ C^∞(Ū)`
(`ContDiffOn ℝ ∞ (φ j) (closure U)`: Evans's `C^∞(Ū)`, all derivatives continuous up to the
boundary — the intrinsic notion, which does not assert an extension across `∂U`), `−Δφⱼ = λⱼ φⱼ`
in `U` (Mathlib's `Δ`), `φⱼ = 0` on `∂U`, `0 < λ₀ ≤ λ₁ ≤ ⋯`, `λⱼ → ∞`, and the `L²(U)`-classes of
the `φⱼ` are the Hilbert basis `B` of `L²(U)`. -/
structure IsSmoothDirichletEigenbasisRef (U : Set (EN m)) (lam : ℕ → ℝ) (φ : ℕ → EN m → ℝ)
    (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))) : Prop where
  /-- `B j` is the `L²(U)`-class of `φ j`. -/
  ae_eq : ∀ j, (B j : EN m → ℝ) =ᵐ[volume.restrict U] φ j
  /-- `φ j ∈ C^∞(Ū)`: `C^∞` on `closure U` in the sense of `ContDiffOn`. -/
  smooth : ∀ j, ContDiffOn ℝ ∞ (φ j) (closure U)
  /-- `−Δ φ j = λ j φ j` in `U`. -/
  eigen : ∀ j, ∀ x ∈ U, -Δ (φ j) x = lam j * φ j x
  /-- `φ j = 0` on `∂U`. -/
  bc : ∀ j, ∀ x ∈ frontier U, φ j x = 0
  /-- `0 < λ₀`. -/
  pos : 0 < lam 0
  /-- `λ₀ ≤ λ₁ ≤ ⋯`. -/
  mono : Monotone lam
  /-- `λ j → ∞`. -/
  tendsto_atTop : Tendsto lam atTop atTop
namespace IsSmoothDirichletEigenbasisRef
variable {U : Set (EN m)} {lam : ℕ → ℝ} {φ : ℕ → EN m → ℝ}
  {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))}
end IsSmoothDirichletEigenbasisRef
/-- **Spectral theorem for the Dirichlet Laplacian with `C^∞(Ū)` eigenfunctions**: on every
nonempty bounded open `U ⊆ ℝⁿ` with smooth boundary there is a Dirichlet eigenbasis
`IsSmoothDirichletEigenbasisRef U lam φ B`. -/
def DirichletSpectralTheoremSmooth : Prop :=
  ∀ (m : ℕ) (U : Set (EN m)), IsOpen U → IsBounded U → HasSmoothBoundary U → U.Nonempty →
    ∃ (lam : ℕ → ℝ) (φ : ℕ → EN m → ℝ) (B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))),
      IsSmoothDirichletEigenbasisRef U lam φ B
end Elliptic
namespace Parabolic.DirichletHeatSeries
open _root_.Library.Parabolic
open Elliptic
variable {m : ℕ} {U : Set (EN m)} {lam : ℕ → ℝ} {φ : ℕ → EN m → ℝ}
  {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))}
end Parabolic.DirichletHeatSeries
end Library

/-! ### From `PDE/Equations/Parabolic/DirichletHeatTraceCounting.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal
open GeneralizedDivergenceStandalone
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {U : Set (EN m)}
end Elliptic
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/PoincareCompactEmbedding.lean` -/
namespace Library
open _root_.Library
open MeasureTheory ENNReal Filter Topology
open scoped InnerProductSpace
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ContDiffOnClosureSobolev.lean` -/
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

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DirichletFlatChartHk.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
variable {V H W : Set (Fin d → ℝ)} {k : Fin d}
/-- **The derived Dirichlet weak identity**: if `u` is a local Dirichlet weak solution on `(V, W)`
with smooth coefficients and `W^{1,2}` data, `V ∩ W = H ∩ W` with `H` translation invariant in
direction `k`, `W'' ⋐ W` and `u ∈ W^{2,2}(V ∩ W'')`, then `∂ₖu` is a local Dirichlet weak solution on
`(V ∩ W'', W'')` with the same coefficients and the derived data `derivedF`, `derivedG`. -/
theorem IsLocalDirichletWeakSolution.partialElem_restrict (hV : IsOpen V) (hH : IsOpen H)
    (hinv : IsTranslationInvariant H k) (hW : IsOpen W) (hVH : V ∩ W = H ∩ W)
    {A : Fin d → Fin d → (Fin d → ℝ) → ℝ} (hA : ∀ i l, ContDiff ℝ ∞ (A i l))
    {b c : Fin d → (Fin d → ℝ) → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    {e : (Fin d → ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (F : WkpU d 1 2 V hV) (G : Fin d → WkpU d 1 2 V hV) {u : WkpU d 1 2 V hV}
    (hu : IsLocalDirichletWeakSolution hV W A b c e (⇑F) (fun i => ⇑(G i)) u)
    {W'' : Set (Fin d → ℝ)} (hW'' : IsOpen W'') (hW''c : IsCompact (closure W''))
    (hW''W : closure W'' ⊆ W)
    (hu2 : (WkpU.restrictTo (hV.inter hW'') inter_subset_left u).val
      ∈ WkpU d 2 2 (V ∩ W'') (hV.inter hW'')) :
    IsLocalDirichletWeakSolution (hV.inter hW'') W'' A b c e
      (derivedF (hV.inter hW'') hc he (WkpU.restrictTo (hV.inter hW'') inter_subset_left F)
        ⟨_, hu2⟩ k : (Fin d → ℝ) → ℝ)
      (fun l => (derivedG (hV.inter hW'') hA hb
        (fun i => WkpU.restrictTo (hV.inter hW'') inter_subset_left (G i)) ⟨_, hu2⟩ k l :
          (Fin d → ℝ) → ℝ))
      (WkpU.partialElem ⟨_, hu2⟩ k) := by
  intro v hv hv0
  refine partialElem_restrict_identity_of_shiftTest hV hH hinv hW hVH hA hb hc he F G hW'' hW''c
    hW''W hu2 v hv ?_
  intro η hη η₃ hη₃ hη₃W h hvan
  refine hu _ hvan ?_
  -- the shifted test function has zero trace
  unfold shiftTestElem
  refine transferElem_mem_WkpU0 hH hV hW hVH.symm hη₃.2.2 hη₃.1 hη₃W (Submodule.neg_mem _ ?_)
  refine diffQuotWkpU_mem_WkpU0 hH hinv (-h) ?_
  exact transferElem_mem_WkpU0 (hV.inter hW'') hH hW'' _ hη.2.2 hη.1 hη.2.1 hv0
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/H1BarDenseC1Domain.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev.DomainEN
open _root_.Library.Sobolev
open _root_.Library.Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
end Sobolev.DomainEN
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/RellichKondrachovLp.lean` -/
namespace Library
open _root_.Library
open MeasureTheory ENNReal Filter Topology Set Bornology
open scoped Convolution NNReal BoundedContinuousFunction
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+}
section Exponent
variable {p : ℝ≥0∞}
end Exponent
section W1p
variable {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
end W1p
/-- `μU d (Set.univ : Set (Fin d → ℝ))` equals `volume`. -/
theorem μU_univ_eq_volume : μU d (Set.univ : Set (Fin d → ℝ)) = volume := by
  rw [μU, Measure.restrict_univ]
section Bounds
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
end Bounds
section ArzelaAscoli
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
end ArzelaAscoli
section Main
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
end Main
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/PoincareWirtingerC1Domain.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone
namespace Sobolev
open _root_.Library.Sobolev
variable {m : ℕ} {Ω : Set (EN m)}
/-- **Compactly supported bounded extensions on `C¹` domains**: there are `C` and `ρ` such that every
`u ∈ W^{1,p}(Ω)` has an extension `v ∈ W^{1,p}(ℝⁿ)` with `v = u` a.e. on `Ω`, `v = 0` a.e. outside
the ball of radius `ρ`, and `‖v‖ ≤ C ‖u‖`. -/
theorem exists_extension_compactSupport_of_hasC1Boundary (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C ρ : ℝ, ∀ u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ),
      ∃ v : WkpU (dN m) 1 p Set.univ isOpen_univ,
        (⇑v : RN m → ℝ) =ᵐ[μU (dN m) (toPi m '' Ω)] ⇑u ∧
        (∀ᵐ x ∂(μU (dN m) Set.univ), ρ ≤ ‖x‖ → (v : RN m → ℝ) x = 0) ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨E, C, K, hK, -, hE⟩ :=
    C1Domain.exists_extension_operator (p := p) hΩ hb hC1 isOpen_univ (subset_univ _)
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0 : RN m)
  refine ⟨C, ρ + 1, fun u => ⟨E u, (hE u).1, ?_, (hE u).2.2⟩⟩
  have h := (hE u).2.1
  have hle : μU (dN m) Set.univ ≤ volume := le_of_eq μU_univ_eq_volume
  refine (h.filter_mono (ae_mono hle)).mono fun x hx hρx => hx fun hxK => ?_
  have := hρ hxK
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingC0C1Domain.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology
open GeneralizedDivergenceStandalone
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- **Trading a derivative for integrability**: if every `W^{1,p}(U)` function lies in `L^q(U)`,
then `W^{k+1,p}(U) ⊆ W^{k,q}(U)`. -/
theorem mem_WkpU_of_forall_memLp {p q : ℝ≥0∞}
    (h : ∀ v : WkpU d 1 p U hU, MemLp (v : (Fin d → ℝ) → ℝ) q (μU d U)) :
    ∀ (k : ℕ) {f : Lp_locU d 1 U}, f ∈ WkpU d (k + 1) p U hU → f ∈ WkpU d k q U hU := by
  intro k
  induction k with
  | zero =>
    intro f hf
    exact mem_WkpU_zero_iff.mpr (h ⟨f, hf⟩)
  | succ k ih =>
    intro f hf
    refine mem_WkpU_succ_of_forall (h ⟨f, WkpU.mem_of_le (by omega) hf⟩) fun i => ?_
    set u : WkpU d (k + 1 + 1) p U hU := ⟨f, hf⟩ with hu
    exact ⟨(WkpU.derivElem u i).val, ih (WkpU.derivElem u i).property,
      WkpU.isWeakMultiDerivU_derivElem u i⟩
namespace C1Domain
open _root_.Library.Sobolev.C1Domain
variable {m : ℕ} {Ω : Set (EN m)}
/-- **One Gagliardo–Nirenberg–Sobolev step on a bounded `C¹` domain**:
`W^{k+1,p}(Ω) ⊆ W^{k,p*}(Ω)` for `1 ≤ p < n`, `p* = np/(n−p)`. -/
theorem mem_WkpU_sobolevConjugate (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hpn : p.toReal < (m : ℝ) + 1) (k : ℕ)
    {f : Lp_locU (dN m) 1 (toPi m '' Ω)}
    (hf : f ∈ WkpU (dN m) (k + 1) p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    f ∈ WkpU (dN m) k (ENNReal.ofReal (Inequalities.sobolevConjugate (m + 1) p.toReal))
      (toPi m '' Ω) (isOpen_image_toPi hΩ) :=
  mem_WkpU_of_forall_memLp
    (fun v => memLp_sobolevConjugate_of_hasC1Boundary hΩ hb hC1 hpt (by simpa [dN] using hpn) v) k hf
/-- The exponent arithmetic of one GNS step: for `1 < p < n` with `(k+2) p > n`, the conjugate
`p* = np/(n−p)` satisfies `1 < p*` and `(k+1) p* > n`. -/
theorem one_lt_sobolevConjugate_and_lt {p : ℝ} (k : ℕ) (hp1 : 1 < p)
    (hpn : p < (m : ℝ) + 1) (hk : (m : ℝ) + 1 < ((k : ℝ) + 2) * p) :
    1 < Inequalities.sobolevConjugate (m + 1) p ∧
      (m : ℝ) + 1 < ((k : ℝ) + 1) * Inequalities.sobolevConjugate (m + 1) p := by
  unfold Inequalities.sobolevConjugate
  push_cast
  have hnp : 0 < (m : ℝ) + 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · rw [lt_div_iff₀ hnp]
    nlinarith
  · rw [mul_div_assoc', lt_div_iff₀ hnp]
    nlinarith
/-- **The exponent chase** (Evans §5.6.3, proof of Theorem 6): on a bounded `C¹` domain, for
`1 < p < ∞` with `(k+1) p > n`, every `u ∈ W^{k+1,p}(Ω)` lies in `W^{1,q}(Ω)` for some finite
`q > n`. -/
theorem exists_mem_WkpU_one_of_mem (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) :
    ∀ (k : ℕ) (p : ℝ≥0∞), 1 < p → p ≠ ⊤ → (m : ℝ) + 1 < ((k : ℝ) + 1) * p.toReal →
    ∀ {f : Lp_locU (dN m) 1 (toPi m '' Ω)},
      f ∈ WkpU (dN m) (k + 1) p (toPi m '' Ω) (isOpen_image_toPi hΩ) →
      ∃ q : ℝ≥0∞, 1 < q ∧ q ≠ ⊤ ∧ (m : ℝ) + 1 < q.toReal ∧
        f ∈ WkpU (dN m) 1 q (toPi m '' Ω) (isOpen_image_toPi hΩ) := by
  intro k
  induction k with
  | zero =>
    intro p hp1 hpt hk f hf
    exact ⟨p, hp1, hpt, by simpa using hk, hf⟩
  | succ k ih =>
    intro p hp1 hpt hk f hf
    by_cases hpn : (m : ℝ) + 1 < p.toReal
    · exact ⟨p, hp1, hpt, hpn, WkpU.mem_of_le (by omega) hf⟩
    push Not at hpn
    push_cast at hk
    have hp1' : 1 < p.toReal := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp1
      rwa [ENNReal.toReal_one] at h
    set n : ℝ := (m : ℝ) + 1 with hn
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    set p' : ℝ := (max 1 (n / ((k : ℝ) + 2)) + p.toReal) / 2 with hp'
    have hmax : max 1 (n / ((k : ℝ) + 2)) < p.toReal := by
      refine max_lt hp1' ?_
      rw [div_lt_iff₀ hk2]
      linarith
    have hp'1 : 1 < p' := by
      have := le_max_left 1 (n / ((k : ℝ) + 2))
      rw [hp']; linarith
    have hp'lt : p' < p.toReal := by rw [hp']; linarith
    have hp'n : p' < n := lt_of_lt_of_le hp'lt hpn
    have hkp' : n < ((k : ℝ) + 2) * p' := by
      have h2 : n / ((k : ℝ) + 2) < p' := by
        have := le_max_right 1 (n / ((k : ℝ) + 2))
        rw [hp']; linarith
      rwa [div_lt_iff₀ hk2, mul_comm] at h2
    set P' : ℝ≥0∞ := ENNReal.ofReal p' with hP'
    haveI : Fact (1 ≤ P') := ⟨ENNReal.one_le_ofReal.mpr hp'1.le⟩
    have hP't : P' ≠ ⊤ := ENNReal.ofReal_ne_top
    have hP'r : P'.toReal = p' := ENNReal.toReal_ofReal (by linarith)
    have hP'p : P' ≤ p := ENNReal.ofReal_le_of_le_toReal hp'lt.le
    have hf' : f ∈ WkpU (dN m) (k + 1 + 1) P' (toPi m '' Ω) (isOpen_image_toPi hΩ) :=
      mem_WkpU_of_le_exponent (isBounded_image_toPi hb) hP'p hf
    have hf'' := mem_WkpU_sobolevConjugate hΩ hb hC1 hP't (by rw [hP'r]; exact hp'n) (k + 1) hf'
    rw [hP'r] at hf''
    obtain ⟨hq1, hkq⟩ := one_lt_sobolevConjugate_and_lt k hp'1 hp'n hkp'
    refine ih (ENNReal.ofReal (Inequalities.sobolevConjugate (m + 1) p')) ?_ ENNReal.ofReal_ne_top
      ?_ hf''
    · exact ENNReal.one_lt_ofReal.mpr hq1
    · rw [ENNReal.toReal_ofReal (by linarith)]
      exact hkq
/-- **`W^{1,q}(Ω) ⊂ C⁰` for `n < q < ∞` on bounded `C¹` domains** (Morrey through the extension
operator): `u ∈ W^{1,q}(Ω)` agrees a.e. on `Ω` with the coordinate expression of a function
continuous on all of `EN m`. -/
theorem exists_continuous_rep_of_mem_WkpU_one (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hC1 : HasC1Boundary Ω) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : (m : ℝ) + 1 < q.toReal)
    (u : WkpU (dN m) 1 q (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    ∃ g : EN m → ℝ, Continuous g ∧
      (fun y => g ((toPi m).symm y)) =ᵐ[μU (dN m) (toPi m '' Ω)] (u : RN m → ℝ) := by
  obtain ⟨C, ρ, hE⟩ := exists_extension_compactSupport_of_hasC1Boundary hΩ hb hC1 q
  obtain ⟨v, hvu, -, -⟩ := hE u
  have hq' : (((dN m : ℕ+) : ℕ) : ℝ) < q.toReal := by
    simp only [dN, PNat.mk_coe]
    push_cast
    exact hq
  obtain ⟨ũ, -, -, hcont, hae, -, -, -, -⟩ :=
    Morrey.exists_continuous_representative_of_test_approx hq' v
  refine ⟨ũ ∘ toPi m, hcont.comp (toPi m).continuous, ?_⟩
  have hfun : (fun y => (ũ ∘ toPi m) ((toPi m).symm y)) = ũ := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfun]
  have hae' : ũ =ᵐ[μU (dN m) (toPi m '' Ω)] (v : RN m → ℝ) :=
    ae_mono (Measure.restrict_mono (subset_univ _) le_rfl) hae
  exact hae'.trans hvu
/-- **`H^r(Ω) ⊂ C⁰` for `2r > n` on bounded `C¹` domains** (Evans §5.6.3 Theorem 6): every
`u ∈ H^r(Ω)` agrees a.e. on `Ω` with the coordinate expression of a function `g : EN m → ℝ`
continuous on all of `EN m` (in particular on `closure Ω`). -/
theorem exists_continuous_rep_of_mem_Hk (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω)
    {r : ℕ} (hr : ((m + 1 : ℕ) : ℝ) < 2 * (r : ℝ))
    (u : HkU (dN m) r (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    ∃ g : EN m → ℝ, Continuous g ∧
      (fun y => g ((toPi m).symm y)) =ᵐ[μU (dN m) (toPi m '' Ω)] (u : RN m → ℝ) := by
  push_cast at hr
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases r with
  | zero =>
    exfalso
    push_cast at hr
    linarith
  | succ k =>
    have hk : (m : ℝ) + 1 < ((k : ℝ) + 1) * (2 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_ofNat]
      push_cast at hr
      linarith
    obtain ⟨q, hq1, hqt, hqn, hf⟩ :=
      exists_mem_WkpU_one_of_mem hΩ hb hC1 k 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top hk u.property
    haveI : Fact (1 ≤ q) := ⟨hq1.le⟩
    obtain ⟨g, hg, hae⟩ := exists_continuous_rep_of_mem_WkpU_one hΩ hb hC1 hqn ⟨u.val, hf⟩
    exact ⟨g, hg, hae⟩
end C1Domain
end Sobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SobolevEmbeddingC0Quantitative.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology Filter Topology
open GeneralizedDivergenceStandalone
open scoped ENNReal
namespace Sobolev.C1Domain
open _root_.Library.Sobolev
open _root_.Library.Sobolev.C1Domain
variable {m : ℕ} {Ω : Set (EN m)}
section AnonSec1
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {r : ℕ}
  (hr : ((m + 1 : ℕ) : ℝ) < 2 * (r : ℝ))
/-- A continuous representative (on `EN m`) of `u ∈ H^r(Ω)`, `2r > n`. -/
noncomputable def contRep (u : HkU (dN m) r (toPi m '' Ω) (isOpen_image_toPi hΩ)) : EN m → ℝ :=
  Classical.choose (exists_continuous_rep_of_mem_Hk hΩ hb hC1 hr u)
/-- `contRep hΩ hb hC1 hr u` is continuous. -/
theorem continuous_contRep (u : HkU (dN m) r (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    Continuous (contRep hΩ hb hC1 hr u) :=
  (Classical.choose_spec (exists_continuous_rep_of_mem_Hk hΩ hb hC1 hr u)).1
/-- The map `fun y => contRep hΩ hb hC1 hr u ((toPi m).symm y)` agrees with `(u : RN m → ℝ)`
almost everywhere with respect to `μU (dN m) (toPi m '' Ω)`. -/
theorem contRep_ae (u : HkU (dN m) r (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    (fun y => contRep hΩ hb hC1 hr u ((toPi m).symm y)) =ᵐ[μU (dN m) (toPi m '' Ω)]
      (u : RN m → ℝ) :=
  (Classical.choose_spec (exists_continuous_rep_of_mem_Hk hΩ hb hC1 hr u)).2
/-- Any representative continuous on `closure Ω` agrees with `contRep` on `closure Ω`. -/
theorem eqOn_contRep (u : HkU (dN m) r (toPi m '' Ω) (isOpen_image_toPi hΩ)) {g : EN m → ℝ}
    (hg : ContinuousOn g (closure Ω))
    (hae : (fun y => g ((toPi m).symm y)) =ᵐ[μU (dN m) (toPi m '' Ω)] (u : RN m → ℝ)) :
    EqOn g (contRep hΩ hb hC1 hr u) (closure Ω) :=
  eqOn_closure_of_ae_eq hΩ hg (continuous_contRep hΩ hb hC1 hr u).continuousOn
    (hae.trans (contRep_ae hΩ hb hC1 hr u).symm)
variable [CompactSpace (closure Ω)]
/-- The representative map `H^r(Ω) → C(closure Ω, ℝ)` as a linear map. -/
noncomputable def repLinearMap :
    HkU (dN m) r (toPi m '' Ω) (isOpen_image_toPi hΩ) →ₗ[ℝ] C(closure Ω, ℝ) where
  toFun u := ⟨fun x => contRep hΩ hb hC1 hr u x,
    (continuous_contRep hΩ hb hC1 hr u).comp continuous_subtype_val⟩
  map_add' u v := by
    ext ⟨x, hx⟩
    have h := eqOn_contRep hΩ hb hC1 hr (u + v)
      (g := fun x => contRep hΩ hb hC1 hr u x + contRep hΩ hb hC1 hr v x)
      ((continuous_contRep hΩ hb hC1 hr u).add (continuous_contRep hΩ hb hC1 hr v)).continuousOn
      (by
        have e : ⇑(u + v) =ᵐ[μU (dN m) (toPi m '' Ω)] fun y => u y + v y :=
          AEEqFun.coeFn_add u.val.val v.val.val
        filter_upwards [contRep_ae hΩ hb hC1 hr u, contRep_ae hΩ hb hC1 hr v, e] with y e1 e2 e3
        simp only [e3]
        rw [e1, e2]) hx
    simpa using h.symm
  map_smul' c u := by
    ext ⟨x, hx⟩
    have h := eqOn_contRep hΩ hb hC1 hr (c • u)
      (g := fun x => c * contRep hΩ hb hC1 hr u x)
      ((continuous_contRep hΩ hb hC1 hr u).const_smul c).continuousOn
      (by
        have e : ⇑(c • u) =ᵐ[μU (dN m) (toPi m '' Ω)] fun y => c * u y := by
          filter_upwards [AEEqFun.coeFn_smul c u.val.val] with y hy
          exact hy
        filter_upwards [contRep_ae hΩ hb hC1 hr u, e] with y e1 e2
        simp only [e2]
        rw [e1]) hx
    simpa using h.symm
end AnonSec1
end Sobolev.C1Domain
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SobolevOneDim.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology ENNReal
namespace SobolevOneDim
open _root_.Library.SobolevOneDim
variable {a b : ℝ}
end SobolevOneDim
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/WeakDerivative1DBridge.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
namespace SobolevOneDim
open _root_.Library.SobolevOneDim
variable {a b : ℝ}
end SobolevOneDim
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/ZeroExtensionW0.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
section IBP
variable [Fact (1 ≤ p)]
end IBP
section ZeroExt
variable [Fact (1 ≤ p)]
end ZeroExt
end Sobolev
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceFlatChart.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Sobolev
open _root_.Library.Sobolev
namespace VolDiffeo
open _root_.Library.Sobolev.VolDiffeo
variable {d : ℕ+} {U V : Set (Fin d → ℝ)} (D : VolDiffeo d)
variable {hU : IsOpen U}
end VolDiffeo
end Sobolev
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (hΩ : IsOpen Ω) (hb : IsBounded Ω) (c : CylinderChart Ω)
  (hg : ContDiff ℝ ∞ c.g)
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceChartTransport.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω) (hg : ContDiff ℝ ∞ c.g)
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω)
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceSmoothDomain.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff InnerProductSpace
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Sobolev.ChartFlattening
  Elliptic.RobinND
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U U₁ W : Set (Fin d → ℝ)}
end Sobolev
namespace Elliptic
open _root_.Library.Elliptic
variable {m : ℕ} {Ω : Set (EN m)}
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletEigenfunctionSpanBounds.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology InnerProductSpace
open scoped InnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace Sobolev.C1Domain
open _root_.Library.Sobolev
open _root_.Library.Sobolev.C1Domain
variable {m : ℕ} {Ω : Set (EN m)}
end Sobolev.C1Domain
namespace Sobolev.DomainEN
open _root_.Library.Sobolev
open _root_.Library.Sobolev.DomainEN
variable {m : ℕ} {Ω : Set (EN m)}
variable (hΩ : IsOpen Ω) (hb : IsBounded Ω) {n : ℕ} {g : EN m → ℝ}
  (hg : ContDiffOn ℝ n g (closure Ω))
end Sobolev.DomainEN
namespace Elliptic
open _root_.Library.Elliptic
open Sobolev Sobolev.DomainEN
variable {m : ℕ} {U : Set (EN m)} {lam : ℕ → ℝ} {φ : ℕ → EN m → ℝ}
  {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))}
/-- `Σ_{j∈S} cⱼ φⱼ`, an element of the spectral subspace spanned by the `φⱼ`, `j ∈ S`. -/
def spanFun (φ : ℕ → EN m → ℝ) (S : Finset ℕ) (c : ℕ → ℝ) : EN m → ℝ :=
  fun x => ∑ j ∈ S, c j * φ j x
/-- If `IsSmoothDirichletEigenbasisRef U lam φ B`, then `spanFun φ S c` is smooth on `closure U`.
-/
theorem contDiffOn_spanFun (E : IsSmoothDirichletEigenbasisRef U lam φ B) (S : Finset ℕ) (c : ℕ → ℝ) :
    ContDiffOn ℝ ∞ (spanFun φ S c) (closure U) :=
  ContDiffOn.sum fun j _ => contDiffOn_const.mul (E.smooth j)
/-- If `IsSmoothDirichletEigenbasisRef U lam φ B`, then `spanFun φ S c` is of differentiability
order `n` on `closure U`. -/
theorem contDiffOn_spanFun_nat (E : IsSmoothDirichletEigenbasisRef U lam φ B) (S : Finset ℕ)
    (c : ℕ → ℝ) (n : ℕ) : ContDiffOn ℝ n (spanFun φ S c) (closure U) :=
  (contDiffOn_spanFun E S c).of_le (WithTop.coe_le_coe.mpr le_top)
variable (hU : IsOpen U) (hb : IsBounded U) (E : IsSmoothDirichletEigenbasisRef U lam φ B)
/-- `Σ cⱼ φⱼ` as an element of `Hⁿ(U)`. -/
noncomputable def spanElem (n : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :
    HkU (dN m) n (toPi m '' U) (isOpen_image_toPi hU) :=
  enElem hU hb (contDiffOn_spanFun_nat E S c n)
end Elliptic
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletEigenfunctionDerivativeBounds.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology InnerProductSpace
open scoped InnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone
namespace ContinuousMultilinearMap
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
end ContinuousMultilinearMap
namespace Sobolev
open _root_.Library.Sobolev
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Sobolev
namespace Elliptic
open _root_.Library.Elliptic
open Sobolev Sobolev.DomainEN
variable {m : ℕ} {U : Set (EN m)} {lam : ℕ → ℝ} {φ : ℕ → EN m → ℝ}
  {B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))}
variable (hU : IsOpen U) (hb : IsBounded U) (E : IsSmoothDirichletEigenbasisRef U lam φ B)
end Elliptic
end Library

/-! ### From `PDE/Regularity/Parabolic/ImprovedRegularityDivergenceForm.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
open GeneralizedDivergenceStandalone
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
end Parabolic.ImprovedRegularity
end Library

/-! ### From `PDE/Regularity/Parabolic/ImprovedRegularityCoefficients.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The form only depends on the coefficients a.e. on `U`. -/
theorem principalForm_congr_ae {a a' : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (h : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a' i j x) (u v : H1U0 d U hU) :
    principalForm a u v = principalForm a' u v := by
  unfold principalForm
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [hx]
/-- Symmetry `B[u,v] = B[v,u]` for a.e.-symmetric coefficients. -/
theorem principalForm_symm {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (h : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x) (u v : H1U0 d U hU) :
    principalForm a u v = principalForm a v u := by
  unfold principalForm
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hx j i]; ring
namespace IsSmoothSymmetricElliptic
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} {lam Lam : ℝ}
end IsSmoothSymmetricElliptic
end Parabolic.ImprovedRegularity
end Library

/-! ### From `PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open _root_.Library.Parabolic
open _root_.Library.Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section FormCLM
variable (a : Fin d → Fin d → (Fin d → ℝ) → ℝ) (ha : ∀ i j, Measurable (a i j)) (Λ : ℝ)
variable {a Λ}
/-- `principalFormCLM a u v = B[u, v]` for a.e.-symmetric coefficients. -/
theorem principalFormCLM_apply_of_symm (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    (hsym : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a j i x) (u v : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ u v = principalForm a u v := by
  rw [principalFormCLM_apply ha hΛ, principalForm_symm hsym]
end FormCLM
section Resolvent
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ} (hB : IsCoercive B)
end Resolvent
section Eigenbasis
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ}
end Eigenbasis
namespace DirichletEigenbasisH1
open _root_.Library.Parabolic.ImprovedRegularity.DirichletEigenbasisH1
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} (E : DirichletEigenbasisH1 a U hU)
/-- The eigenbasis of `a` is an eigenbasis of any `a'` agreeing with `a` a.e. on `U`. -/
def congr {a' : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (h : ∀ᵐ x ∂(μU d U), ∀ i j, a i j x = a' i j x) : DirichletEigenbasisH1 a' U hU where
  φ := E.φ
  μ := E.μ
  orthonormal_L2 := E.orthonormal_L2
  dense_L2 := E.dense_L2
  dense_H1 := E.dense_H1
  pos := E.pos
  exists_lowerBound := E.exists_lowerBound
  weakEigen := fun k v => by rw [← principalForm_congr_ae h]; exact E.weakEigen k v

end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletLaplaceEigenbasisH1.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal RealInnerProductSpace
open Sobolev
namespace Elliptic.DirichletLaplaceEigen
open _root_.Library.Elliptic
open Parabolic.ImprovedRegularity
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
/-- The coefficients `a i j = δᵢⱼ` of the Laplacian. -/
def deltaCoeff (d : ℕ+) : Fin d → Fin d → (Fin d → ℝ) → ℝ := fun i j _ => if i = j then 1 else 0
/-- `deltaCoeff d i j` is measurable. -/
theorem deltaCoeff_measurable (i j : Fin d) : Measurable (deltaCoeff d i j) := measurable_const
/-- For almost every `x` with respect to `μU d U`, the absolute value of `deltaCoeff d i j x` is
bounded above by `1`. -/
theorem deltaCoeff_abs_le (i j : Fin d) : ∀ᵐ x ∂(μU d U), |deltaCoeff d i j x| ≤ 1 :=
  ae_of_all _ fun _ => by
    simp only [deltaCoeff]
    split_ifs <;> simp
/-- For almost every `x` with respect to `μU d U`, for every `i j`, `deltaCoeff d i j x` equals
`deltaCoeff d j i x`. -/
theorem deltaCoeff_ae_symm : ∀ᵐ x ∂(μU d U), ∀ i j, deltaCoeff d i j x = deltaCoeff d j i x :=
  ae_of_all _ fun _ i j => by simp only [deltaCoeff, eq_comm]
namespace DirichletEigenbasisH1
variable (E : DirichletEigenbasisH1 (deltaCoeff d) U hU)
/-- The coercive bilinear form of `δ`. -/
abbrev formCLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  principalFormCLM (hU := hU) (deltaCoeff d) deltaCoeff_measurable 1
/-- `formCLM (hU := hU) u v` equals `principalForm (deltaCoeff d) u v`. -/
theorem formCLM_apply (u v : H1U0 d U hU) : formCLM (hU := hU) u v = principalForm (deltaCoeff d) u v :=
  principalFormCLM_apply_of_symm deltaCoeff_measurable (fun i j => deltaCoeff_abs_le i j)
    deltaCoeff_ae_symm u v
end DirichletEigenbasisH1
section Reenumeration
end Reenumeration
end Elliptic.DirichletLaplaceEigen
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletSpectralTheoremSmooth.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology InnerProductSpace
open scoped InnerProductSpace ENNReal ContDiff Laplacian
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN Parabolic.ImprovedRegularity
open Elliptic.DirichletLaplaceEigen Elliptic.DirichletLaplaceEigen.DirichletEigenbasisH1
namespace Elliptic.DirichletSpectral
open _root_.Library.Elliptic
variable {m : ℕ} {U : Set (EN m)}
end Elliptic.DirichletSpectral
end Library

/-! ### From `PDE/Regularity/Elliptic/DirichletSpectralOneDim.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open GeneralizedDivergenceStandalone Sobolev Sobolev.DomainEN SobolevOneDim
namespace Elliptic.DirichletSpectral
open _root_.Library.Elliptic
end Elliptic.DirichletSpectral
end Library

end

end GraduateBatchB305
