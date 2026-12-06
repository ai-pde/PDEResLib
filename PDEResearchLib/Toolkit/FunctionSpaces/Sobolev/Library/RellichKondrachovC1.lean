import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.OrderClosed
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
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevC1Extension
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevLipschitzDomains
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.WeakConvergence

/-! ## L101: Rellich–Kondrachov `H¹ ⊂⊂ L²` on balls and bounded `C¹` domains; Poincaré inequalities on closed subspaces of `H¹(U)` -/

/-!
# Rellich–Kondrachov on balls and `C¹` domains; Poincaré inequalities on closed subspaces

* `CompactEmbeddingH1L2 U`: bounded sequences in `H¹(U)` have `L²(U)`-convergent subsequences;
  it holds on Euclidean balls (`rellich_kondrachov_ball`, `compactEmbeddingH1L2_ball`,
  `compactEmbeddingH1L2_ball_general`), on bounded sets admitting a bounded `W^{1,2}` extension
  (`HasBoundedW1Extension`, `compactEmbeddingH1L2_of_extension`), hence on bounded `C¹` domains
  (`compactEmbeddingH1L2_of_hasC1Boundary`);
* **`exists_poincare_const_of_closed_subspace`**: for connected `U` with the compact embedding and
  a closed subspace `V ⊆ H¹(U)` containing no nonzero a.e.-constant function,
  `‖v‖²_{L²} ≤ C ∑ᵢ ‖∂ᵢv‖²_{L²}` on `V`; with `oneH1` (the constant `1`),
  `eq_smul_oneH1_of_ae_eq_const` and `exists_poincare_const_of_ker_trace` (Poincaré on the kernel
  of a linear map that is nonzero on constants, e.g. a trace or the mean);
* `W^{1,p}(Ω) ⋐ Lᵖ(Ω)` (`CompactEmbeddingW1pLq _ _ p p`) on bounded Lipschitz domains for every
  `1 ≤ p ≤ ∞` (`compactEmbeddingW1pLq_self_of_hasLipschitzBoundary_all`; the `p < ∞` clause is
  `compactEmbeddingW1pLq_self_of_hasLipschitzBoundary`);
* continuity/Lipschitz facts for `WkpU.toLp`, `WkpU.derivtoLp`;
* under `CompactEmbeddingH1L2 U`: `H^{k+1}(U) ⋐ Hᵏ(U)` (`isCompactOperator_toLowerCLM`), Ehrling's
  inequality `‖u‖_{Hᵏ} ≤ ε ‖u‖_{H^{k+1}} + C ‖u‖_{L¹}` in the multi-index norms
  (`ehrling_multiNorm_toLower_le`) and the equivalent norm
  `(Σ_{|α|=k+1} ‖Dᵅu‖² + ‖u‖²_{L¹})^{1/2}` (`exists_multiNorm_equiv_top_add_L1`);
* for bounded `U`, the Gelfand map `L²(U) → H⁻¹(U)` is compact (`isCompactOperator_L2ToHinvCLM`).

Reference: `PDE/Inequalities/RellichKondrachov{Ball,GeneralBall}.lean`,
`PDE/FunctionSpaces/SobolevSpace/{PoincareClosedSubspace, PoincareCompactEmbedding,
RellichKondrachovFromExtension, RellichKondrachovC1Domain, HkCompactLowerOrder,
HkNormEquivalenceL1, GelfandTripleGradientNorm}.lean`.
-/

namespace Library

open MeasureTheory ENNReal Filter Topology Set
open scoped InnerProductSpace

namespace Sobolev

variable {d : ℕ+}

/-! ## Auxiliary `Lp` bookkeeping -/

/-! ## Poincaré–Wirtinger on the ball -/

/-- Reference: `Sobolev.WkpU.derivtoLp_smul` (`PDE/Inequalities/RellichKondrachovBall.lean`). -/
theorem WkpU.derivtoLp_smul {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    [Fact (1 ≤ p)] (c : ℝ) (u : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    WkpU.derivtoLp (c • u) n hn s = c • WkpU.derivtoLp u n hn s := by
  simp only [WkpU.derivtoLp]
  apply Lp.ext
  filter_upwards [(WkpU.weakDeriv_memLp (c • u) n hn s).coeFn_toLp,
    (WkpU.weakDeriv_memLp u n hn s).coeFn_toLp,
    Lp.coeFn_smul c ((WkpU.weakDeriv_memLp u n hn s).toLp _),
    WkpU.weakDeriv_smul c u n hn s] with x h1 h2 h3 h4
  simp only [h3, Pi.smul_apply, smul_eq_mul, h1, h4, h2]

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section Components

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- `‖toLp g‖ = ‖g‖_{L^p}`.
Reference: `Sobolev.WkpU.norm_toLp_eq` (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`). -/
theorem WkpU.norm_toLp_eq (g : WkpU d k p U hU) :
    ‖WkpU.toLp g‖ = (eLpNorm (g : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def, WkpU.toLp, eLpNorm_congr_ae (WkpU.memLp g).coeFn_toLp]

omit [Fact (1 ≤ p)] in
/-- `‖derivtoLp g n hn s‖ = ‖D^s g‖_{L^p}`.
Reference: `Sobolev.WkpU.norm_derivtoLp_eq` (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`). -/
theorem WkpU.norm_derivtoLp_eq (g : WkpU d k p U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖WkpU.derivtoLp g n hn s‖ =
      (eLpNorm (WkpU.weakDeriv g n hn s : (Fin d → ℝ) → ℝ) p (μU d U)).toReal := by
  rw [Lp.norm_def, WkpU.derivtoLp, eLpNorm_congr_ae (WkpU.weakDeriv_memLp g n hn s).coeFn_toLp]

end Components

/-- **Compact embedding `H¹(U) ↪ L²(U)`** (as a hypothesis): every bounded sequence in
`H¹(U)` has a subsequence whose `L²` projections converge in `L²(U)`.
Reference: `Sobolev.CompactEmbeddingH1L2` (`PDE/FunctionSpaces/SobolevSpace/PoincareClosedSubspace.lean`). -/
def CompactEmbeddingH1L2 (U : Set (Fin d → ℝ)) (hU : IsOpen U) : Prop :=
  ∀ v : ℕ → WkpU d 1 2 U hU, (∃ M : ℝ, ∀ j, ‖v j‖ ≤ M) →
    ∃ (g : Lp ℝ 2 (μU d U)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => WkpU.toLp (v (φ j))) atTop (𝓝 g)

end Sobolev

end Library

namespace Library

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

section Norms

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Norms

section GradNorm

variable {p : ℝ≥0∞}

end GradNorm

end Sobolev

end

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology
open scoped InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ## The model ball -/

/-! ## The abstract Poincaré inequality by compactness -/

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set
open Sobolev.Affine

namespace Sobolev

variable {d : ℕ+}

/-! ## Balls and boxes as affine images of the unit ball -/

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set Bornology

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set Bornology
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {m : ℕ}

end Sobolev

end Library

namespace Library

open MeasureTheory Filter Sobolev
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### The mean functional and the mean-zero subspace -/

variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]

end Elliptic

end Library

namespace Library

open MeasureTheory Filter Sobolev
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

/-! ### Exponent lowering in `W^{k,p}(U)`; limits with vanishing weak gradient -/

section
open MeasureTheory Filter Topology Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {k : ℕ} {p q : ℝ≥0∞}

/-- **Exponent lowering** `W^{k,p}(U) → W^{k,q}(U)`, `q ≤ p`, on a bounded open `U`: the same
element of `L¹_loc(U)` (same function, same weak derivatives), member of `W^{k,q}(U)` by Hölder on
the finite-measure set `U` (`Library.Sobolev.mem_WkpU_of_le_exponent`).
`⇑(toLowerExp u) = ⇑u`, `weakDeriv (toLowerExp u) = weakDeriv u` and linearity hold by `rfl`.
Reference: `Sobolev.WkpU.toLowerExp` (`PDE/FunctionSpaces/SobolevSpace/ExponentLoweringWkpU.lean`). -/
noncomputable def WkpU.toLowerExp (hb : IsBounded U) (hqp : q ≤ p) (u : WkpU d k p U hU) :
    WkpU d k q U hU :=
  ⟨u.val, mem_WkpU_of_le_exponent hb hqp u.property⟩

end Sobolev

end

/-! ### Rellich–Kondrachov `W^{1,p} ⋐ L^q` on bounded Lipschitz and `C¹` domains -/

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {m : ℕ}

end Sobolev

end

/-! ### Poincaré inequalities by compactness -/

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal InnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {m : ℕ}

end Sobolev

end

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal InnerProductSpace
open GeneralizedDivergenceStandalone

namespace Sobolev


end Sobolev

end

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {m : ℕ}

/-- [tbnode: ref:827fd0d876644e487a2dba04] **Sobolev inequality on bounded `C¹` domains** (Evans
§5.6, Theorem 2): let `Ω ⊆ ℝⁿ = EN m` (`n = m + 1`) be bounded and open with `C¹` boundary,
`1 ≤ p < n` and `p* = np/(n − p)` (`Library.Inequalities.sobolevConjugate`). There is a finite
`C` with `‖u‖_{L^{p*}(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}` for every `u ∈ W^{1,p}(Ω)` (Sobolev functions on
the coordinate image `toPi m '' Ω`).
Encoding: the `ℝ≥0∞` form `C ≠ ⊤`, `eLpNorm ≤ C * ‖u‖ₑ` of the Library's subcritical sibling
`Library.Sobolev.exists_eLpNorm_le_enorm_W1p_of_hasLipschitzBoundary`, so the two compose.
Reference: `Sobolev.exists_sobolev_inequality_of_hasC1Boundary`
(`PDE/FunctionSpaces/SobolevSpace/RellichKondrachovC1DomainLp.lean`, lines 42–94).
[uses: Library.Sobolev.C1Domain.exists_extension_operator, Library.Sobolev.mem_WkpU0_univ,
Library.Inequalities.exists_eLpNorm_le_sum_weakDeriv_of_mem_WkpU0,
Library.Sobolev.WkpU.eLpNorm_weakDeriv_le_enorm_Lp, Library.Inequalities.sobolevConjugate] -/
theorem exists_sobolev_inequality_of_hasC1Boundary {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hpn : p.toReal < ((dN m : ℕ) : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ),
      eLpNorm (u : RN m → ℝ)
          (ENNReal.ofReal (Inequalities.sobolevConjugate (dN m : ℕ) p.toReal))
          (μU (dN m) (toPi m '' Ω)) ≤ C * ‖u‖ₑ := by
  obtain ⟨E, C₁, K, -, -, hE⟩ := C1Domain.exists_extension_operator (p := p) hΩ hb hC1
    isOpen_univ (subset_univ _)
  obtain ⟨C₂, -, hgns⟩ := Inequalities.exists_eLpNorm_le_sum_weakDeriv_of_mem_WkpU0
    (d := dN m) hpt hpn
  refine ⟨ENNReal.ofReal C₂ * ((((dN m : ℕ+) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C₁ 0)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top), fun u => ?_⟩
  obtain ⟨hvu, -, hv₀⟩ := hE u
  set v := E u
  have hv : ‖v‖ ≤ max C₁ 0 * ‖u‖ :=
    hv₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hle : μU (dN m) (toPi m '' Ω) ≤ μU (dN m) univ :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hD : ∀ i, eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : RN m → ℝ) p
      (μU (dN m) univ) ≤ ENNReal.ofReal ‖v‖ := fun i =>
    (WkpU.eLpNorm_weakDeriv_le_enorm_Lp v 1 le_rfl _).trans_eq (ofReal_norm _).symm
  calc eLpNorm (u : RN m → ℝ) _ (μU (dN m) (toPi m '' Ω))
      = eLpNorm (v : RN m → ℝ) _ (μU (dN m) (toPi m '' Ω)) := eLpNorm_congr_ae hvu.symm
    _ ≤ eLpNorm (v : RN m → ℝ) _ (μU (dN m) univ) := eLpNorm_mono_measure _ hle
    _ ≤ ENNReal.ofReal C₂ * ∑ i, eLpNorm (WkpU.weakDeriv v 1 le_rfl (fun _ => i) : RN m → ℝ) p
          (μU (dN m) univ) := hgns univ isOpen_univ v (mem_WkpU0_univ hpt v)
    _ ≤ ENNReal.ofReal C₂ * ∑ _i : Fin ((dN m : ℕ+) : ℕ), ENNReal.ofReal ‖v‖ :=
        by gcongr with i; exact hD i
    _ = ENNReal.ofReal C₂ * ((((dN m : ℕ+) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ‖v‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal C₂ * ((((dN m : ℕ+) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C₁ 0 * ‖u‖)) := by
        gcongr
    _ = ENNReal.ofReal C₂ * ((((dN m : ℕ+) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C₁ 0)) * ‖u‖ₑ := by
        have hu : ENNReal.ofReal ‖u‖ = ‖u‖ₑ := ofReal_norm u
        rw [ENNReal.ofReal_mul (le_max_right _ _), hu]
        ring


/-- [tbnode: ref:01bcb6d8ceac7be0fe19b3a3] **`W^{1,p}(Ω) ⊆ L^{p*}(Ω)` on bounded `C¹` domains**:
for `Ω ⊆ ℝⁿ = EN m` bounded open with `C¹` boundary and `1 ≤ p < n`, every `u ∈ W^{1,p}(Ω)` lies
in `L^{p*}(Ω)`, `p* = np/(n − p)`.
Reference: `Sobolev.memLp_sobolevConjugate_of_hasC1Boundary`
(`PDE/FunctionSpaces/SobolevSpace/RellichKondrachovC1DomainLp.lean`, lines 97–103).
[uses: exists_sobolev_inequality_of_hasC1Boundary] -/
theorem memLp_sobolevConjugate_of_hasC1Boundary {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hpn : p.toReal < ((dN m : ℕ) : ℝ))
    (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    MemLp (u : RN m → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate (dN m : ℕ) p.toReal))
      (μU (dN m) (toPi m '' Ω)) := by
  obtain ⟨C, hC, hCu⟩ := exists_sobolev_inequality_of_hasC1Boundary hΩ hb hC1 hpt hpn
  exact ⟨WkpU.aestronglyMeasurable u,
    lt_of_le_of_lt (hCu u) (ENNReal.mul_lt_top hC.lt_top enorm_lt_top)⟩


end Sobolev

end

noncomputable section

open MeasureTheory Filter Topology Bornology
open scoped ENNReal InnerProductSpace

/-! ### Consequences of Rellich–Kondrachov: Lipschitz domains, higher orders, Ehrling, `L² ⋐ H⁻¹`

* `Sobolev.compactEmbeddingH1L2_of_hasLipschitzBoundary` — `H¹(Ω) ⋐ L²(Ω)` on bounded Lipschitz
  domains, in the class-level encoding `CompactEmbeddingH1L2`;
* `Sobolev.exists_subseq_components_tendsto`, `Sobolev.exists_subseq_tendsto_toLower_of_lt` —
  `H^{k₂}(U) ⋐ H^{k₁}(U)` for `k₁ < k₂` under `H¹(U) ⋐ L²(U)` (componentwise and in norm);
* `Sobolev.ehrling_norm_toLower_le_toLp` — Ehrling's inequality
  `‖u‖_{Hᵏ} ≤ ε ‖u‖_{H^{k+1}} + C_ε ‖u‖_{L²}`;
* `Sobolev.tendsto_norm_L2ToHinvCLM_of_tendsto_inner` — the Gelfand map `L²(U) → H⁻¹(U)` sends
  weakly null sequences to norm-null ones.
-/

namespace Sobolev

open GeneralizedDivergenceStandalone

variable {m : ℕ}

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-! ### Tails and tightness in `Lᵖ`: compactness on unbounded domains

* `lintegral_tail_le_of_decay_ae` — an a.e. pointwise decay bound `|u| ≤ K ρ^{−β}` on `{ρ ≥ R}`
  turns `L²` control into `L^q` control of the tail, `q ≥ 2`;
* `exists_subseq_cauchySeq_of_tight` — local relative compactness on a family of sets plus
  uniformly small tails give a Cauchy (hence convergent) subsequence in `Lᵖ(μ)`; the route from
  local Rellich theorems to compactness on unbounded domains.
-/

end

end Library

namespace Library

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal
open GeneralizedDivergenceStandalone

namespace Sobolev

variable {m : ℕ}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Filter Topology Set Bornology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

end Library
