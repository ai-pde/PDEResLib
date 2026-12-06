import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Clopen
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
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension

/-! ## L100: The `W^{1,p}` extension operator on bounded `C¹` domains: `C¹` pullbacks, chart flattening, reflection across the flattened boundary, gluing -/

/-!
# The `W^{1,p}` extension operator on bounded `C¹` domains

* pullback of `W^{1,p}` along a `C¹` diffeomorphism with bounded Jacobians
  (`Sobolev.C1MeasDiffeo.pullback`, `weakDeriv_pullback_ae`, `exists_norm_pullback_le`);
* the flattening of a cylinder chart (`Sobolev.ChartFlattening`), even reflection of `W^{1,p}`
  across the flattened boundary (`reflectExtElem`, `norm_reflectExtElem_le`), gluing of local
  extension pieces (`IsLocalExtensionPiece`, `glue_isExtension`);
* **`Sobolev.C1Domain.exists_extension_operator`**: for a bounded open `Ω ⊆ EN m` with `C¹`
  boundary and an open `V ⊇ Ω̄` there is a bounded linear `E : W^{1,p}(Ω) → W^{1,p}(ℝⁿ)` with
  `E u = u` a.e. on `Ω` and `E u = 0` outside a fixed compact `K ⊆ V` (interior and boundary
  pieces `exists_interior_piece`, `exists_boundary_piece`).

Reference: `PDE/FunctionSpaces/SobolevSpace/{C1DiffeoPullback, ChartFlatteningGeometry,
ReflectionExtensionElem, ExtensionGluing, SobolevExtensionC1Domain}.lean`.
-/

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

namespace C1MeasDiffeo

variable (D : C1MeasDiffeo d) {U V : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}

/-- Reference: `Sobolev.C1MeasDiffeo.differentiable_toFun` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem differentiable_toFun : Differentiable ℝ D.toFun := D.contDiff.differentiable one_ne_zero

/-- [tbnode: ref:f24fa1b5467c4b25276446ba] Change of variables on an image: `∫_{Ψ K} F = ∫_K F ∘ Ψ`.
Reference: `Sobolev.C1MeasDiffeo.setIntegral_image` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem setIntegral_image (K : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ) :
    ∫ x in D.toFun '' K, F x = ∫ z in K, F (D.toFun z) :=
  D.measurePreserving.setIntegral_image_emb D.measurableEmbedding F K

/-- Integrability transports along `Ψ`: `g ∈ L¹(Ψ K)` gives `g ∘ Ψ ∈ L¹(K)`.
Reference: `Sobolev.C1MeasDiffeo.integrableOn_comp_image` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem integrableOn_comp_image {K : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hg : IntegrableOn g (D.toFun '' K)) : IntegrableOn (fun z => g (D.toFun z)) K :=
  ((D.measurePreserving.restrict_image_emb D.measurableEmbedding K).integrable_comp_emb
    D.measurableEmbedding).mpr hg

/-- [tbnode: ref:be07787bfef68d637dfc52e1] `g ∘ Ψ` is locally integrable on `V = Ψ⁻¹(U)` when `g` is locally integrable on `U`.
Reference: `Sobolev.C1MeasDiffeo.locallyIntegrableOn_comp` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem locallyIntegrableOn_comp (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    {g : (Fin d → ℝ) → ℝ} (hg : LocallyIntegrableOn g U volume) :
    LocallyIntegrableOn (fun z => g (D.toFun z)) V volume := by
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  have h1 : IntegrableOn g (D.toFun '' K) volume :=
    hg.integrableOn_compact_subset (D.image_subset_of_preimage_eq hVeq hKV)
      (hK.image D.continuous_toFun)
  exact D.integrableOn_comp_image h1

/-! ### Pullback on `L¹_loc` -/

/-- The Jacobian coefficient `∂ᵢΨⱼ(z) = DΨ(z) eᵢ · eⱼ`.
Reference: `Sobolev.C1MeasDiffeo.jac` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
def jac (i j : Fin d) (z : Fin d → ℝ) : ℝ := fderiv ℝ D.toFun z (Pi.single i 1) j

/-- Reference: `Sobolev.C1MeasDiffeo.continuous_jac` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem continuous_jac (i j : Fin d) : Continuous (D.jac i j) := by
  have h : Continuous fun z => fderiv ℝ D.toFun z := D.contDiff.continuous_fderiv one_ne_zero
  exact (continuous_apply j).comp (h.clm_apply continuous_const)

/-- A continuous linear functional on `ℝᵈ` is determined by its values on the basis.
Reference: `Sobolev.C1MeasDiffeo.clm_apply_eq_sum_single` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem clm_apply_eq_sum_single (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Pi.single j (v j) : Fin d → ℝ) = v j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

/-- [tbnode: ref:7685c2db4af38ee1d9d17572] **Classical chain rule** in coordinates: `∂ᵢ(g ∘ Ψ)(z) = Σⱼ ∂ᵢΨⱼ(z) ∂ⱼg(Ψ z)`.
Reference: `Sobolev.C1MeasDiffeo.fderiv_comp_apply` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem fderiv_comp_apply {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (z : Fin d → ℝ)
    (i : Fin d) :
    fderiv ℝ (g ∘ D.toFun) z (Pi.single i 1)
      = ∑ j, D.jac i j z * fderiv ℝ g (D.toFun z) (Pi.single j 1) := by
  rw [fderiv_comp z (hg _) (D.differentiable_toFun z), ContinuousLinearMap.comp_apply,
    clm_apply_eq_sum_single]
  rfl

/-! ### The candidate weak derivative -/

/-- The candidate for `∂ᵢ(u ∘ Ψ)`: `Σⱼ ∂ᵢΨⱼ · (∂ⱼu ∘ Ψ)`.
Reference: `Sobolev.C1MeasDiffeo.pullDeriv` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
def pullDeriv (u : WkpU d 1 p U hU) (i : Fin d) (z : Fin d → ℝ) : ℝ :=
  ∑ j, D.jac i j z * (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)

/-- Reference: `Sobolev.C1MeasDiffeo.locallyIntegrableOn_pullDeriv` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem locallyIntegrableOn_pullDeriv (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    LocallyIntegrableOn (D.pullDeriv u i) V volume := by
  have hterm : ∀ j, LocallyIntegrableOn (fun z => D.jac i j z *
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) V volume := by
    intro j
    have h1 : LocallyIntegrableOn
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) U volume :=
      LplocLocallyIntegU d 1 le_rfl U hU (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)).2
    exact (D.locallyIntegrableOn_comp hV hVeq h1).continuousOn_mul
      (D.continuous_jac i j).continuousOn hV.isLocallyClosed
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  exact integrable_finset_sum _ fun j _ => (hterm j).integrableOn_compact_subset hKV hK

/-- The candidate weak derivative as an `L¹_loc(V)` class.
Reference: `Sobolev.C1MeasDiffeo.pullDerivClass` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
def pullDerivClass (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    (i : Fin d) : Lp_locU d 1 V :=
  Lp_locU.ofLocallyIntegrableOn hV (D.locallyIntegrableOn_pullDeriv hV hVeq u i)

/-- Reference: `Sobolev.C1MeasDiffeo.pullDerivClass_coe` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem pullDerivClass_coe (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    (i : Fin d) :
    ((D.pullDerivClass hV hVeq u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] D.pullDeriv u i :=
  Lp_locU.ofLocallyIntegrableOn_coe hV _

/-! ### The limit lemma -/

/-- **Transport of `L¹` convergence under `Ψ`**: if `∫_{Ψ K} |gₙ − g₀| → 0`, then
`∫_K (gₙ ∘ Ψ) h → ∫_K (g₀ ∘ Ψ) h` for every bounded a.e.-strongly measurable `h`.
Reference: `Sobolev.C1MeasDiffeo.tendsto_setIntegral_comp_mul` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem tendsto_setIntegral_comp_mul {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {g : ℕ → (Fin d → ℝ) → ℝ} {g₀ : (Fin d → ℝ) → ℝ}
    (hg : ∀ n, IntegrableOn (g n) (D.toFun '' K)) (hg₀ : IntegrableOn g₀ (D.toFun '' K))
    (hconv : Tendsto (fun n => ∫ x in D.toFun '' K, |g n x - g₀ x|) atTop (𝓝 0))
    {h : (Fin d → ℝ) → ℝ} (hh : AEStronglyMeasurable h (volume.restrict K)) {B : ℝ}
    (hB : ∀ z, |h z| ≤ B) :
    Tendsto (fun n => ∫ z in K, g n (D.toFun z) * h z) atTop
      (𝓝 (∫ z in K, g₀ (D.toFun z) * h z)) := by
  have hgK : ∀ n, IntegrableOn (fun z => g n (D.toFun z)) K := fun n =>
    D.integrableOn_comp_image (hg n)
  have hg₀K : IntegrableOn (fun z => g₀ (D.toFun z)) K := D.integrableOn_comp_image hg₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hBn : ∀ᵐ z ∂(volume.restrict K), ‖h z‖ ≤ B :=
    ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z
  have hint : ∀ n, Integrable (fun z => g n (D.toFun z) * h z) (volume.restrict K) := fun n =>
    (hgK n).mul_bdd hh hBn
  have hint₀ : Integrable (fun z => g₀ (D.toFun z) * h z) (volume.restrict K) :=
    hg₀K.mul_bdd hh hBn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hconv.const_mul B)
  calc ‖(∫ z in K, g n (D.toFun z) * h z) - ∫ z in K, g₀ (D.toFun z) * h z‖
      = ‖∫ z in K, (g n (D.toFun z) - g₀ (D.toFun z)) * h z‖ := by
        rw [← integral_sub (hint n) hint₀]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        ring
    _ ≤ ∫ z in K, ‖(g n (D.toFun z) - g₀ (D.toFun z)) * h z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in K, B * |g n (D.toFun z) - g₀ (D.toFun z)| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _)
          (((hgK n).sub hg₀K).abs.const_mul B) (ae_of_all _ fun z => ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)
    _ = B * ∫ x in D.toFun '' K, |g n x - g₀ x| := by
        rw [integral_const_mul, D.setIntegral_image K fun x => |g n x - g₀ x|]

/-! ### The weak chain rule -/

/-- **Sobolev chain rule under a `C¹` measure-preserving diffeomorphism**:
`∂ᵢ(u ∘ Ψ) = Σⱼ ∂ᵢΨⱼ · (∂ⱼu ∘ Ψ)` weakly on `V = Ψ⁻¹(U)`.
Reference: `Sobolev.C1MeasDiffeo.isWeakMultiDerivU_pullLoc` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem isWeakMultiDerivU_pullLoc [Fact (1 ≤ p)] (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V)
    (u : WkpU d 1 p U hU) (i : Fin d) :
    IsWeakMultiDerivU V (fun _ : Fin 1 => i) (D.pullLoc hVeq u.1)
      (D.pullDerivClass hV hVeq u i) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  obtain ⟨hφc, hφs, hφsm⟩ := id hφ
  -- Step 0: replace the classes by functions
  have hL : ∫ z in V, ((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) z
        * fderiv ℝ φ z (Pi.single i 1)
      = ∫ z in V, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [D.pullLoc_coe hVeq u.1] with z hz
    rw [hz]
  have hR : ∫ z in V, ((D.pullDerivClass hV hVeq u i : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) z * φ z
      = ∫ z in V, D.pullDeriv u i z * φ z := by
    refine integral_congr_ae ?_
    filter_upwards [D.pullDerivClass_coe hV hVeq u i] with z hz
    rw [hz]
  rw [hL, hR]
  -- Step 1: everything lives on the compact support `K` of `φ`
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  have hKV : K ⊆ V := hφs
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hVm : MeasurableSet V := hV.measurableSet
  have hdφ0 : ∀ z, z ∉ K → fderiv ℝ φ z (Pi.single i 1) = 0 := fun z hz => by
    rw [fderiv_of_notMem_tsupport ℝ hz]; rfl
  have hφ0 : ∀ z, z ∉ K → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hred : ∀ g h : (Fin d → ℝ) → ℝ, (∀ z, z ∉ K → h z = 0) →
      ∫ z in V, g z * h z = ∫ z in K, g z * h z := fun g h hh =>
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hVm hKV fun z hz => by
      rw [hh z hz.2, mul_zero]
  rw [hred _ _ hdφ0, hred _ _ hφ0]
  -- Step 2: the compact `K' = Ψ(K) ⊆ U` and a safety margin `δ`
  set K' := D.toFun '' K with hK'
  have hK'c : IsCompact K' := hKc.image D.continuous_toFun
  have hK'U : K' ⊆ U := D.image_subset_of_preimage_eq hVeq hKV
  obtain ⟨δ, hδ, hδU⟩ := hK'c.exists_cthickening_subset_open hU hK'U
  -- Step 3: the mollifications `uₙ`
  set un : ℕ → (Fin d → ℝ) → ℝ := fun n => mollify (Mollifier.stdBumpSeq n) U u.val.val
    with hun
  have hun_c1 : ∀ n, ContDiff ℝ 1 (un n) := fun n => by
    have h := mollify_contDiff (Mollifier.stdBumpSeq n) hU (WkpU.memLp u) (n := 1)
    exact_mod_cast h
  have hun_cont : ∀ n, Continuous (un n) := fun n => (hun_c1 n).continuous
  -- bounds for the test function and its derivative
  obtain ⟨B, hB⟩ := exists_abs_le_of_hasCompactSupport
    (fderiv_single_mem_Cc_inftyU hφ i).2.2.continuous (fderiv_single_mem_Cc_inftyU hφ i).1
  have hdφm : AEStronglyMeasurable (fun z => fderiv ℝ φ z (Pi.single i 1)) (volume.restrict K) :=
    (fderiv_single_mem_Cc_inftyU hφ i).2.2.continuous.aestronglyMeasurable
  -- integrability facts on `K'`
  have hu_loc : LocallyIntegrableOn (u : (Fin d → ℝ) → ℝ) U volume :=
    LplocLocallyIntegU d 1 le_rfl U hU u.1.2
  have hu_K' : IntegrableOn (u : (Fin d → ℝ) → ℝ) K' := hu_loc.integrableOn_compact_subset hK'U hK'c
  have hun_K' : ∀ n, IntegrableOn (un n) K' := fun n =>
    (hun_cont n).continuousOn.integrableOn_compact hK'c
  have hDu_loc : ∀ j, LocallyIntegrableOn
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) U volume := fun j =>
    LplocLocallyIntegU d 1 le_rfl U hU (WkpU.weakDerivClass u 1 le_rfl (fun _ => j)).2
  have hDu_K' : ∀ j, IntegrableOn
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) K' := fun j =>
    (hDu_loc j).integrableOn_compact_subset hK'U hK'c
  have hmDu_cont : ∀ n j, Continuous
      (mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j))) := fun n j => by
    have h := mollify_contDiff (Mollifier.stdBumpSeq n) hU
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => j)) (n := 0)
    exact h.continuous
  have hmDu_K' : ∀ n j, IntegrableOn
      (mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j))) K' :=
    fun n j => (hmDu_cont n j).continuousOn.integrableOn_compact hK'c
  -- Step 4: the classical identity for each `n`
  have hclass : ∀ n, ∫ z in K, un n (D.toFun z) * fderiv ℝ φ z (Pi.single i 1)
      = -∫ z in K, (∑ j, D.jac i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z := by
    intro n
    have hcomp : ContDiffOn ℝ 1 (un n ∘ D.toFun) V := ((hun_c1 n).comp D.contDiff).contDiffOn
    have h1 := integral_mul_fderiv_eq_neg_of_contDiffOn hV hcomp hφ (Pi.single i 1)
    rw [hred _ _ hdφ0, hred _ _ hφ0] at h1
    simp only [Function.comp_apply] at h1
    rw [h1]
    congr 1
    refine setIntegral_congr_fun hKm fun z _ => ?_
    rw [D.fderiv_comp_apply ((hun_c1 n).differentiable one_ne_zero) z i]
  -- Step 5: convergence of the left-hand sides
  have hconv0 : Tendsto (fun n => ∫ x in K', |un n x - (u : (Fin d → ℝ) → ℝ) x|) atTop (𝓝 0) :=
    tendsto_setIntegral_abs_mollify_sub hU hu_loc hK'c hK'U
  have hlimL : Tendsto (fun n => ∫ z in K, un n (D.toFun z) * fderiv ℝ φ z (Pi.single i 1)) atTop
      (𝓝 (∫ z in K, (u : (Fin d → ℝ) → ℝ) (D.toFun z) * fderiv ℝ φ z (Pi.single i 1))) :=
    D.tendsto_setIntegral_comp_mul hKc hun_K' hu_K' hconv0 hdφm hB
  -- Step 6: convergence of the right-hand sides, term by term
  have hjφ_bound : ∀ j, ∃ B' : ℝ, ∀ z, |D.jac i j z * φ z| ≤ B' := fun j =>
    exists_abs_le_of_hasCompactSupport ((D.continuous_jac i j).mul hφsm.continuous)
      (hφc.mul_left)
  have hjφ_meas : ∀ j, AEStronglyMeasurable (fun z => D.jac i j z * φ z) (volume.restrict K) :=
    fun j => ((D.continuous_jac i j).mul hφsm.continuous).aestronglyMeasurable
  have hlimR : ∀ j, Tendsto (fun n => ∫ z in K,
      mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
        * (D.jac i j z * φ z)) atTop
      (𝓝 (∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)
        * (D.jac i j z * φ z))) := by
    intro j
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact D.tendsto_setIntegral_comp_mul hKc (hmDu_K' · j) (hDu_K' j)
      (tendsto_setIntegral_abs_mollify_sub hU (hDu_loc j) hK'c hK'U) (hjφ_meas j) hB'
  -- the mollified derivatives are eventually the classical derivatives of `uₙ` on `K'`
  have hev : ∀ᶠ n in atTop, ∀ x ∈ K', ∀ j, fderiv ℝ (un n) x (Pi.single j 1)
      = mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) x := by
    filter_upwards [(Mollifier.tendsto_stdBumpSeq_rOut (d := d)).eventually (gt_mem_nhds hδ)]
      with n hn x hx j
    refine fderiv_mollify_eq_mollify_weakDeriv _ u j x ?_
    exact (Metric.closedBall_subset_closedBall hn.le).trans
      ((Metric.closedBall_subset_cthickening hx δ).trans hδU)
  -- integrability of the limit terms on `K`
  have hint_lim : ∀ j, Integrable (fun z =>
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)
        * (D.jac i j z * φ z)) (volume.restrict K) := fun j => by
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (D.integrableOn_comp_image (hDu_K' j)).mul_bdd (hjφ_meas j)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' z)
  have hint_n : ∀ n j, Integrable (fun z =>
      mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
        * (D.jac i j z * φ z)) (volume.restrict K) := fun n j => by
    obtain ⟨B', hB'⟩ := hjφ_bound j
    exact (D.integrableOn_comp_image (hmDu_K' n j)).mul_bdd (hjφ_meas j)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' z)
  -- the right-hand sides of `hclass` eventually equal the sums of the converging integrals
  have hRsum : ∀ᶠ n in atTop,
      -∫ z in K, (∑ j, D.jac i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z
      = -∑ j, ∫ z in K,
          mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
            * (D.jac i j z * φ z) := by
    filter_upwards [hev] with n hn
    congr 1
    rw [← integral_finsetSum _ fun j _ => hint_n n j]
    refine setIntegral_congr_fun hKm fun z hz => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn (D.toFun z) (mem_image_of_mem _ hz) j]
    ring
  have hlimR' : Tendsto (fun n =>
      -∫ z in K, (∑ j, D.jac i j z * fderiv ℝ (un n) (D.toFun z) (Pi.single j 1)) * φ z) atTop
      (𝓝 (-∫ z in K, D.pullDeriv u i z * φ z)) := by
    have h1 : Tendsto (fun n => -∑ j, ∫ z in K,
        mollify (Mollifier.stdBumpSeq n) U (WkpU.weakDeriv u 1 le_rfl (fun _ => j)) (D.toFun z)
          * (D.jac i j z * φ z)) atTop
        (𝓝 (-∑ j, ∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
          (D.toFun z) * (D.jac i j z * φ z))) :=
      (tendsto_finset_sum _ fun j _ => hlimR j).neg
    have h2 : -∑ j, ∫ z in K, (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
        (D.toFun z) * (D.jac i j z * φ z) = -∫ z in K, D.pullDeriv u i z * φ z := by
      congr 1
      rw [← integral_finsetSum _ fun j _ => hint_lim j]
      refine setIntegral_congr_fun hKm fun z _ => ?_
      simp only [pullDeriv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h2] at h1
    exact h1.congr' (hRsum.mono fun n hn => hn.symm)
  -- Step 7: conclude by uniqueness of limits
  exact tendsto_nhds_unique (hlimL.congr hclass) hlimR'

/-! ### The pullback on `W^{1,p}` -/

/-- Reference: `Sobolev.C1MeasDiffeo.memLp_pullLoc` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem memLp_pullLoc (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU) :
    MemLp ((D.pullLoc hVeq u.1 : Lp_locU d 1 V) : (Fin d → ℝ) → ℝ) p (μU d V) :=
  (memLp_congr_ae (D.pullLoc_coe hVeq u.1)).mpr
    ((WkpU.memLp u).comp_measurePreserving (D.measurePreserving_restrict hVeq))

/-- Reference: `Sobolev.C1MeasDiffeo.memLp_weakDeriv_comp` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem memLp_weakDeriv_comp (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU) (j : Fin d) :
    MemLp (fun z => (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p
      (μU d V) :=
  (WkpU.weakDeriv_memLp u 1 le_rfl _).comp_measurePreserving (D.measurePreserving_restrict hVeq)

/-- `Lᵖ` bound for one term of the candidate derivative under a Jacobian bound on `V`.
Reference: `Sobolev.C1MeasDiffeo.eLpNorm_jac_mul_le` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem eLpNorm_jac_mul_le (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (i j : Fin d) :
    eLpNorm (fun z => D.jac i j z *
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V)
      ≤ ENNReal.ofReal M *
        eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  have h1 : eLpNorm (fun z => D.jac i j z *
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V)
      ≤ eLpNorm (M • fun z =>
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V) := by
    refine eLpNorm_mono_ae ?_
    unfold μU
    rw [ae_restrict_iff' hV.measurableSet]
    refine ae_of_all _ fun z hz => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM z hz i j) (abs_nonneg _)
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hM0] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  exact eLpNorm_comp_measurePreserving (WkpU.weakDeriv_memLp u 1 le_rfl _).aestronglyMeasurable
    (D.measurePreserving_restrict hVeq)

/-- Reference: `Sobolev.C1MeasDiffeo.memLp_pullDeriv` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem memLp_pullDeriv (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) (u : WkpU d 1 p U hU)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (i : Fin d) :
    MemLp (D.pullDeriv u i) p (μU d V) := by
  have hterm : ∀ j, MemLp (fun z => D.jac i j z *
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V) := by
    intro j
    refine MemLp.of_le ((D.memLp_weakDeriv_comp hVeq u j).const_mul M)
      ((D.continuous_jac i j).aestronglyMeasurable.mul
        (D.memLp_weakDeriv_comp hVeq u j).aestronglyMeasurable) ?_
    unfold μU
    rw [ae_restrict_iff' hV.measurableSet]
    refine ae_of_all _ fun z hz => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM z hz i j) (abs_nonneg _)
  exact memLp_finset_sum _ fun j _ => hterm j

/-- **The pullback `u ∘ Ψ ∈ W^{1,p}(V)`**, for `V = Ψ⁻¹(U)` and a Jacobian bound `|∂ᵢΨⱼ| ≤ M`
on `V`.
Reference: `Sobolev.C1MeasDiffeo.pullback` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
def pullback [Fact (1 ≤ p)] (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (u : WkpU d 1 p U hU) : WkpU d 1 p V hV :=
  ⟨D.pullLoc hVeq u.1,
    mem_WkpU_one_of_weakDerivs _ (D.memLp_pullLoc hVeq u) (fun i => D.pullDerivClass hV hVeq u i)
      (fun i => D.isWeakMultiDerivU_pullLoc hV hVeq u i)
      (fun i => (memLp_congr_ae (D.pullDerivClass_coe hV hVeq u i)).mpr
        (D.memLp_pullDeriv hV hVeq u hM0 hM i))⟩

variable [Fact (1 ≤ p)]

/-- Reference: `Sobolev.C1MeasDiffeo.pullback_coe` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem pullback_coe (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (u : WkpU d 1 p U hU) :
    (⇑(D.pullback hV hVeq hM0 hM u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun z => (u : (Fin d → ℝ) → ℝ) (D.toFun z) :=
  D.pullLoc_coe hVeq u.1

/-- [tbnode: ref:19f244cc73e7e53d788a25a6] Reference: `Sobolev.C1MeasDiffeo.weakDeriv_pullback_ae` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem weakDeriv_pullback_ae (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (D.pullback hV hVeq hM0 hM u) 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] D.pullDeriv u i :=
  (WeakmultiderivU_unique hV (fun _ => i) (D.pullback hV hVeq hM0 hM u).val
    (WkpU.hasWeakDeriv _ 1 le_rfl _) (D.pullDerivClass hV hVeq u i)
    (D.isWeakMultiDerivU_pullLoc hV hVeq u i)).trans (D.pullDerivClass_coe hV hVeq u i)

/-- Reference: `Sobolev.C1MeasDiffeo.pullback_add` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem pullback_add (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (u v : WkpU d 1 p U hU) :
    D.pullback hV hVeq hM0 hM (u + v) = D.pullback hV hVeq hM0 hM u + D.pullback hV hVeq hM0 hM v := by
  refine WkpU.ext_ae_of_coeFn ?_
  have h1 := D.ae_comp hVeq (WkpU.coeFn_add u v)
  filter_upwards [D.pullback_coe hV hVeq hM0 hM (u + v), D.pullback_coe hV hVeq hM0 hM u,
    D.pullback_coe hV hVeq hM0 hM v, h1,
    WkpU.coeFn_add (D.pullback hV hVeq hM0 hM u) (D.pullback hV hVeq hM0 hM v)]
    with z h₁ h₂ h₃ h₄ h₅
  rw [h₅, h₁, h₂, h₃]
  exact h₄

/-- Reference: `Sobolev.C1MeasDiffeo.pullback_smul` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem pullback_smul (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) (a : ℝ) (u : WkpU d 1 p U hU) :
    D.pullback hV hVeq hM0 hM (a • u) = a • D.pullback hV hVeq hM0 hM u := by
  refine WkpU.ext_ae_of_coeFn ?_
  have h1 := D.ae_comp hVeq (WkpU.coeFn_smul a u)
  filter_upwards [D.pullback_coe hV hVeq hM0 hM (a • u), D.pullback_coe hV hVeq hM0 hM u, h1,
    WkpU.coeFn_smul a (D.pullback hV hVeq hM0 hM u)] with z h₁ h₂ h₃ h₄
  rw [h₄, h₁, h₂]
  exact h₃

/-- [tbnode: ref:830fa16365081f364c347797] **Boundedness of the pullback**:
`‖u ∘ Ψ‖_{W^{1,p}(V)} ≤ C ‖u‖_{W^{1,p}(U)}` with `C` depending only on `d` and the Jacobian
bound `M`.
Reference: `Sobolev.C1MeasDiffeo.exists_norm_pullback_le` (`PDE/FunctionSpaces/SobolevSpace/C1DiffeoPullback.lean`). -/
theorem exists_norm_pullback_le (hV : IsOpen V) (hVeq : D.toFun ⁻¹' U = V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ V, ∀ i j, |D.jac i j z| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU d 1 p U hU, ‖D.pullback hV hVeq hM0 hM u‖ ≤ C * ‖u‖ := by
  set N : ℝ := ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, (1 : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun _ _ => zero_le_one
  set B : ℝ := 1 + (d : ℝ) * M with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨N * B, mul_nonneg hN0 hB0, fun u => ?_⟩
  set v := D.pullback hV hVeq hM0 hM u with hv
  have hcomp : ∀ (n : Fin 2) (s : Fin n.val → Fin d),
      (WkpU.derivELpNorm v n.val s).toReal ≤ B * ‖u‖ := by
    intro n s
    have hu0 : eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) ≤ WkpU.eNorm 1 p u :=
      WkpU.derivELpNorm_zero_le_eNorm u
    have hu1 : ∀ j : Fin d, eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) p
        (μU d U) ≤ WkpU.eNorm 1 p u := fun j =>
      (WkpU.eLpNorm_weakDeriv_eq u 1 le_rfl _).le.trans (WkpU.derivELpNorm_le_eNorm u 1 le_rfl _)
    have hfin : ENNReal.ofReal B * WkpU.eNorm 1 p u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (WkpU.eNorm_ne_top u)
    have key : WkpU.derivELpNorm v n.val s ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u := by
      rcases n with ⟨m, hm⟩
      match m, hm with
      | 0, _ =>
        simp only [WkpU.derivELpNorm]
        have e : eLpNorm (fun z => (u : (Fin d → ℝ) → ℝ) (D.toFun z)) p (μU d V)
            = eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) :=
          eLpNorm_comp_measurePreserving (WkpU.memLp u).aestronglyMeasurable
            (D.measurePreserving_restrict hVeq)
        rw [eLpNorm_congr_ae (D.pullback_coe hV hVeq hM0 hM u), e]
        calc eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U)
            = 1 * eLpNorm (⇑u : (Fin d → ℝ) → ℝ) p (μU d U) := (one_mul _).symm
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u := by
              refine mul_le_mul ?_ hu0 bot_le bot_le
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by
                rw [hB]
                have : (0 : ℝ) ≤ (d : ℕ) := Nat.cast_nonneg _
                nlinarith [mul_nonneg this hM0])
      | 1, _ =>
        rw [WkpU.derivELpNorm_one_eq,
          show WkpU.weakDeriv v 1 le_rfl s = WkpU.weakDeriv v 1 le_rfl (fun _ => s 0) from
            congrArg _ (fin_one_fun_eq s).symm,
          eLpNorm_congr_ae (D.weakDeriv_pullback_ae hV hVeq hM0 hM u (s 0))]
        have hsum : eLpNorm (D.pullDeriv u (s 0)) p (μU d V)
            ≤ ∑ j, eLpNorm (fun z => D.jac (s 0) j z *
                (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p
                (μU d V) := by
          have h := eLpNorm_sum_le (μ := μU d V) (p := p) (s := Finset.univ)
            (f := fun j z => D.jac (s 0) j z *
              (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z))
            (fun j _ => (D.continuous_jac (s 0) j).aestronglyMeasurable.mul
              (D.memLp_weakDeriv_comp hVeq u j).aestronglyMeasurable) Fact.out
          refine le_trans (le_of_eq ?_) h
          congr 1
          funext z
          simp only [pullDeriv, Finset.sum_apply]
        calc eLpNorm (D.pullDeriv u (s 0)) p (μU d V)
            ≤ ∑ j, eLpNorm (fun z => D.jac (s 0) j z *
                (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (D.toFun z)) p
                (μU d V) := hsum
          _ ≤ ∑ _j : Fin d, ENNReal.ofReal M * WkpU.eNorm 1 p u :=
              Finset.sum_le_sum fun j _ =>
                (D.eLpNorm_jac_mul_le hV hVeq u hM0 hM (s 0) j).trans
                  (mul_le_mul' le_rfl (hu1 j))
          _ = (d : ℝ≥0∞) * (ENNReal.ofReal M * WkpU.eNorm 1 p u) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal B * WkpU.eNorm 1 p u := by
              rw [← mul_assoc]
              refine mul_le_mul' ?_ le_rfl
              have hd : ((d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by
                rw [ENNReal.ofReal_natCast]
              rw [hd, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (by rw [hB]; linarith)
    have h1 := ENNReal.toReal_mono hfin key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at h1
  calc ‖v‖ ≤ ∑ n : Fin 2, ∑ s : Fin n.val → Fin d, (WkpU.derivELpNorm v n.val s).toReal :=
        WkpU.norm_le_sum_derivELpNorm v
    _ ≤ ∑ n : Fin 2, ∑ _s : Fin n.val → Fin d, B * ‖u‖ :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hcomp n s
    _ = N * B * ‖u‖ := by
        rw [hN, mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [one_mul]

end C1MeasDiffeo

end Sobolev

end

end Library

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology
open scoped ContDiff
open GeneralizedDivergenceStandalone Flattening

namespace Sobolev.ChartFlattening

variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω)

/-- Reference: `Sobolev.ChartFlattening.mem_flatCyl_iff` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem mem_flatCyl_iff (z : RN m) :
    z ∈ flatCyl c ↔
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.init z)‖ < c.r ∧ |z (Fin.last m)| < c.ht := by
  rw [flatCyl, mem_preimage, mem_image_toPi_iff, cylinder, mem_setOf_eq, horiz_unflatten,
    vert_unflatten, horiz_unflatten]
  simp only [add_sub_cancel_right]

/-- Reference: `Sobolev.ChartFlattening.isBounded_flatCyl` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem isBounded_flatCyl : IsBounded (flatCyl c) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : RN m)]
  refine ⟨max c.r c.ht, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_flatCyl_iff c z).mp hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_left c.hr.le)]
  intro i
  rw [Real.norm_eq_abs]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h2.le.trans (le_max_right _ _)
  · have h3 : |z (Fin.castSucc j)| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.init z)‖ := by
      set v := (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.init z) with hv
      have hvj : v j = z (Fin.castSucc j) := rfl
      rw [EuclideanSpace.norm_eq v]
      refine Real.abs_le_sqrt ?_
      have hle : ‖v j‖ ^ 2 ≤ ∑ k, ‖v k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ j)
      rwa [hvj, Real.norm_eq_abs, sq_abs] at hle
    exact h3.trans (h1.le.trans (le_max_left _ _))

/-- Reference: `Sobolev.ChartFlattening.init_reflect_last` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem init_reflect_last (z : RN m) :
    Fin.init (reflect (d := dN m) (Fin.last m) 0 z) = Fin.init z := by
  funext j
  exact reflect_apply_of_ne _ _ _ (Fin.castSucc_lt_last j).ne

/-- Reference: `Sobolev.ChartFlattening.reflect_last_apply_last` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem reflect_last_apply_last (z : RN m) :
    reflect (d := dN m) (Fin.last m) 0 z (Fin.last m) = -z (Fin.last m) := by
  have h := reflect_apply_self (d := dN m) (Fin.last m) 0 z
  rw [h]; ring

/-- Reference: `Sobolev.ChartFlattening.reflect_last_mem_flatCyl_iff` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem reflect_last_mem_flatCyl_iff (z : RN m) :
    reflect (d := dN m) (Fin.last m) 0 z ∈ flatCyl c ↔ z ∈ flatCyl c := by
  rw [mem_flatCyl_iff, mem_flatCyl_iff, init_reflect_last, reflect_last_apply_last, abs_neg]

/-- Reference: `Sobolev.ChartFlattening.flatCyl_inter_upper_subset_reflect_image` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem flatCyl_inter_upper_subset_reflect_image :
    flatCyl c ∩ {x : RN m | 0 < (1 : ℝ) * (x (Fin.last m) - 0)} ⊆
      reflect (d := dN m) (Fin.last m) 0 '' (flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0}) := by
  rintro x ⟨hx, hpos⟩
  refine ⟨reflect (d := dN m) (Fin.last m) 0 x, ⟨(reflect_last_mem_flatCyl_iff c x).mpr hx, ?_⟩,
    reflect_reflect _ _ _⟩
  simp only [mem_setOf_eq, sub_zero, one_mul] at hpos ⊢
  rw [reflect_last_apply_last]
  linarith

/-- The Jacobian entries of a `C¹` map are bounded on bounded sets.
Reference: `Sobolev.ChartFlattening.exists_fderiv_bound_of_contDiff` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem exists_fderiv_bound_of_contDiff {F : RN m → RN m} (hF : ContDiff ℝ 1 F)
    {S : Set (RN m)} (hS : IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ∀ i j : Fin (dN m : ℕ), |fderiv ℝ F z (Pi.single i 1) j| ≤ M := by
  have hcont : ∀ i j : Fin (dN m : ℕ), Continuous fun z => fderiv ℝ F z (Pi.single i 1) j :=
    fun i j => (continuous_apply j).comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hb : ∀ ij : Fin (dN m : ℕ) × Fin (dN m : ℕ), ∃ B : ℝ, ∀ z ∈ closure S,
      ‖fderiv ℝ F z (Pi.single ij.1 1) ij.2‖ ≤ B := fun ij =>
    hS.isCompact_closure.exists_bound_of_continuousOn (hcont ij.1 ij.2).continuousOn
  choose B hB using hb
  refine ⟨∑ ij, |B ij|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z hz i j => ?_⟩
  calc |fderiv ℝ F z (Pi.single i 1) j| ≤ B (i, j) := hB (i, j) z (subset_closure hz)
    _ ≤ |B (i, j)| := le_abs_self _
    _ ≤ ∑ ij, |B ij| := Finset.single_le_sum (f := fun ij => |B ij|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))

/-- Reference: `Sobolev.ChartFlattening.exists_fderiv_chartMap_bound` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem exists_fderiv_chartMap_bound {S : Set (RN m)} (hS : IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ∀ i j : Fin (dN m : ℕ),
      |fderiv ℝ (chartMap c) z (Pi.single i 1) j| ≤ M :=
  exists_fderiv_bound_of_contDiff (contDiff_chartMap c) hS

/-- Reference: `Sobolev.ChartFlattening.exists_fderiv_chartMapInv_bound` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem exists_fderiv_chartMapInv_bound {S : Set (RN m)} (hS : IsBounded S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ i j : Fin (dN m : ℕ),
      |fderiv ℝ (chartMapInv c) x (Pi.single i 1) j| ≤ M :=
  exists_fderiv_bound_of_contDiff (contDiff_chartMapInv c) hS

/-! ### Images and preimages of the flat cylinder -/

/-- Reference: `Sobolev.ChartFlattening.isBounded_image_toPi_chartU` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem isBounded_image_toPi_chartU : IsBounded (toPi m '' c.U) := by
  rw [← image_chartMap_flatCyl]
  exact ((isBounded_flatCyl c).isCompact_closure.image
    (contDiff_chartMap c).continuous).isBounded.subset (Set.image_mono subset_closure)

/-- Reference: `Sobolev.ChartFlattening.isOpen_lowerFlatCyl` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem isOpen_lowerFlatCyl :
    IsOpen (flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0}) :=
  (isOpen_flatCyl c).inter (isOpen_lt (by fun_prop) continuous_const)

/-- Reference: `Sobolev.ChartFlattening.reflect_last_eq_self_of_last_eq_zero` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem reflect_last_eq_self_of_last_eq_zero {z : RN m} (hz : z (Fin.last m) = 0) :
    reflect (d := dN m) (Fin.last m) 0 z = z := by
  funext j
  by_cases hj : j = Fin.last m
  · subst hj
    rw [reflect_last_apply_last, hz, neg_zero]
  · exact reflect_apply_of_ne _ _ _ hj

/-- Reference: `Sobolev.ChartFlattening.reflect_preimage_lowerFlatCyl_upper` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
theorem reflect_preimage_lowerFlatCyl_upper :
    reflect (d := dN m) (Fin.last m) 0 ⁻¹'
        (flatCyl c ∩ {x : RN m | 0 < (1 : ℝ) * (x (Fin.last m) - 0)})
      ⊆ flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0} := by
  rintro x ⟨hx, hpos⟩
  refine ⟨(reflect_last_mem_flatCyl_iff c x).mp hx, ?_⟩
  simp only [mem_setOf_eq, sub_zero, one_mul] at hpos ⊢
  rw [reflect_last_apply_last] at hpos
  linarith

/-! ### The chart map as a `C¹` measure-preserving diffeomorphism -/

/-- Reference: `Sobolev.ChartFlattening.chartDiffeoInv_toFun` (`PDE/FunctionSpaces/SobolevSpace/ChartFlatteningGeometry.lean`). -/
@[simp] theorem chartDiffeoInv_toFun : (chartDiffeoInv c).toFun = chartMapInv c := rfl

end Sobolev.ChartFlattening

end

end Library

namespace Library

open MeasureTheory ENNReal Filter Topology Set
open scoped ContDiff

namespace Sobolev

variable {d : ℕ+}

/-- The two-sided reflected function: `F` on `{σ(xᵢ−c) < 0}` and `F ∘ reflect` on
`{σ(xᵢ−c) > 0}` (and `0` on the hyperplane).
Reference: `Sobolev.reflectExtFun` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
noncomputable def reflectExtFun (i : Fin d) (c σ : ℝ) (F : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => {x | σ * (x i - c) < 0}.indicator F x
    + {x | 0 < σ * (x i - c)}.indicator (fun y => F (reflect i c y)) x

/-- The reflected function with a sign `a` on the reflected side (used for the weak derivatives,
`a = refSign i j`).
Reference: `Sobolev.reflectExtFunS` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
noncomputable def reflectExtFunS (i : Fin d) (c σ a : ℝ) (F : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  fun x => {x | σ * (x i - c) < 0}.indicator F x
    + {x | 0 < σ * (x i - c)}.indicator (fun y => a * F (reflect i c y)) x

/-- Reference: `Sobolev.reflectExtFun_eq_reflectExtFunS` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtFun_eq_reflectExtFunS (i : Fin d) (c σ : ℝ) (F : (Fin d → ℝ) → ℝ) :
    reflectExtFun i c σ F = reflectExtFunS i c σ 1 F := by
  funext x; simp [reflectExtFun, reflectExtFunS]

/-- Reference: `Sobolev.reflectExtFun_add` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtFun_add (i : Fin d) (c σ : ℝ) (F G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    reflectExtFun i c σ (fun y => F y + G y) x = reflectExtFun i c σ F x + reflectExtFun i c σ G x := by
  simp only [reflectExtFun, indicator_apply]
  split_ifs <;> ring

/-- Reference: `Sobolev.reflectExtFun_smul` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtFun_smul (i : Fin d) (c σ a : ℝ) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    reflectExtFun i c σ (fun y => a • F y) x = a • reflectExtFun i c σ F x := by
  simp only [reflectExtFun, indicator_apply, smul_eq_mul]
  split_ifs <;> ring

section ReflectElem

variable {V : Set (Fin d → ℝ)} {i : Fin d} {c σ : ℝ}

/-- `Lᵖ` bound for the reflected function: `‖F̃‖_{Lᵖ(V)} ≤ (1 + |a|) ‖F‖_{Lᵖ(V ∩ H)}`.
Reference: `Sobolev.memLp_reflectExtFunS` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem memLp_reflectExtFunS {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {F : (Fin d → ℝ) → ℝ} (a : ℝ) (hF : MemLp F p (μU d (V ∩ {x | σ * (x i - c) < 0}))) :
    MemLp (reflectExtFunS i c σ a F) p (μU d V) ∧
    eLpNorm (reflectExtFunS i c σ a F) p (μU d V)
      ≤ (1 + ENNReal.ofReal |a|) * eLpNorm F p (μU d (V ∩ {x | σ * (x i - c) < 0})) := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)} with hH'
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hH'o : IsOpen H' := isOpen_lt continuous_const (by fun_prop)
  have hHm : MeasurableSet H := hHo.measurableSet
  have hH'm : MeasurableSet H' := hH'o.measurableSet
  have hpre : reflect i c ⁻¹' (H' ∩ V) ⊆ V ∩ H := by
    rw [inter_comm]; exact preimage_posPart_subset hVR
  have h1 : MemLp (H.indicator F) p (μU d V) := by
    rw [memLp_indicator_iff_restrict hHm, μU, Measure.restrict_restrict hHm, inter_comm]
    exact hF
  have h2' : MemLp (fun y => a * F (reflect i c y)) p (volume.restrict (H' ∩ V)) := by
    have h3 : MemLp F p (volume.restrict (reflect i c ⁻¹' (H' ∩ V))) :=
      hF.mono_measure (Measure.restrict_mono hpre le_rfl)
    have h4 := h3.comp_measurePreserving (measurePreserving_reflect_restrict i c (H' ∩ V))
    exact h4.const_mul a
  have h2 : MemLp (H'.indicator (fun y => a * F (reflect i c y))) p (μU d V) := by
    rw [memLp_indicator_iff_restrict hH'm, μU, Measure.restrict_restrict hH'm]
    exact h2'
  refine ⟨h1.add h2, ?_⟩
  have e1 : eLpNorm (H.indicator F) p (μU d V) = eLpNorm F p (μU d (V ∩ H)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hHm, μU, Measure.restrict_restrict hHm, inter_comm]
    rfl
  have e2 : eLpNorm (H'.indicator (fun y => a * F (reflect i c y))) p (μU d V)
      ≤ ENNReal.ofReal |a| * eLpNorm F p (μU d (V ∩ H)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hH'm, μU, Measure.restrict_restrict hH'm]
    have e3 : (fun y => a * F (reflect i c y)) = a • (F ∘ reflect i c) := by
      funext y; simp
    have e4 := eLpNorm_const_smul a (F ∘ reflect i c) p (volume.restrict (H' ∩ V))
    have e5 : eLpNorm (F ∘ reflect i c) p (volume.restrict (H' ∩ V))
        = eLpNorm F p (volume.restrict (reflect i c ⁻¹' (H' ∩ V))) :=
      eLpNorm_comp_measurePreserving
        (hF.mono_measure (Measure.restrict_mono hpre le_rfl)).aestronglyMeasurable
        (measurePreserving_reflect_restrict i c (H' ∩ V))
    rw [e3, e4, e5, Real.enorm_eq_ofReal_abs]
    exact mul_le_mul_right (eLpNorm_mono_measure F (Measure.restrict_mono hpre le_rfl)) _
  calc eLpNorm (reflectExtFunS i c σ a F) p (μU d V)
      ≤ eLpNorm (H.indicator F) p (μU d V)
        + eLpNorm (H'.indicator (fun y => a * F (reflect i c y))) p (μU d V) :=
        eLpNorm_add_le h1.aestronglyMeasurable h2.aestronglyMeasurable hp1
    _ ≤ eLpNorm F p (μU d (V ∩ H)) + ENNReal.ofReal |a| * eLpNorm F p (μU d (V ∩ H)) :=
        add_le_add e1.le e2
    _ = (1 + ENNReal.ofReal |a|) * eLpNorm F p (μU d (V ∩ H)) := by ring

/-- Reference: `Sobolev.memLp_reflectExtFun` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem memLp_reflectExtFun {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {F : (Fin d → ℝ) → ℝ} (hF : MemLp F p (μU d (V ∩ {x | σ * (x i - c) < 0}))) :
    MemLp (reflectExtFun i c σ F) p (μU d V) ∧
    eLpNorm (reflectExtFun i c σ F) p (μU d V)
      ≤ 2 * eLpNorm F p (μU d (V ∩ {x | σ * (x i - c) < 0})) := by
  rw [reflectExtFun_eq_reflectExtFunS]
  obtain ⟨h1, h2⟩ := memLp_reflectExtFunS hp1 hVR 1 hF
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [abs_one, ENNReal.ofReal_one, one_add_one_eq_two]

/-- Transport of a.e. equalities on `A = V ∩ {σ(xᵢ−c) < 0}` to the reflected functions on `V`.
Reference: `Sobolev.reflectExtFun_ae_congr` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtFun_ae_congr
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' (V ∩ {x | σ * (x i - c) < 0}))
    {F G : (Fin d → ℝ) → ℝ} (h : F =ᵐ[μU d (V ∩ {x | σ * (x i - c) < 0})] G) :
    reflectExtFun i c σ F =ᵐ[μU d V] reflectExtFun i c σ G := by
  set H : Set (Fin d → ℝ) := {x | σ * (x i - c) < 0} with hH
  set H' : Set (Fin d → ℝ) := {x | 0 < σ * (x i - c)} with hH'
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hH'o : IsOpen H' := isOpen_lt continuous_const (by fun_prop)
  have hHm : MeasurableSet H := hHo.measurableSet
  have hH'm : MeasurableSet H' := hH'o.measurableSet
  have hpre : reflect i c ⁻¹' (H' ∩ V) ⊆ V ∩ H := by
    rw [inter_comm]; exact preimage_posPart_subset hVR
  -- on `H`
  have hA : ∀ᵐ x ∂(μU d V), x ∈ H → F x = G x := by
    rw [← ae_restrict_iff' hHm, μU, Measure.restrict_restrict hHm, inter_comm]
    exact h
  -- on `H'`
  have hB : ∀ᵐ x ∂(μU d V), x ∈ H' → F (reflect i c x) = G (reflect i c x) := by
    rw [← ae_restrict_iff' hH'm, μU, Measure.restrict_restrict hH'm]
    have h1 : F =ᵐ[volume.restrict (reflect i c ⁻¹' (H' ∩ V))] G :=
      ae_mono (Measure.restrict_mono hpre le_rfl) h
    exact (measurePreserving_reflect_restrict i c (H' ∩ V)).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [hA, hB] with x hxA hxB
  simp only [reflectExtFun, indicator_apply]
  split_ifs with h1 h2 h2
  · rw [hxA h1, hxB h2]
  · rw [hxA h1]
  · rw [hxB h2]
  · rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Local integrability on `V` of the reflected function of `u ∈ W^{1,p}(A)`.
Reference: `Sobolev.locallyIntegrableOn_reflectExtFun` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem locallyIntegrableOn_reflectExtFun (hVb : Bornology.IsBounded V)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) {hAo : IsOpen A}
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) :
    LocallyIntegrableOn (reflectExtFun i c σ (⇑u : (Fin d → ℝ) → ℝ)) V volume := by
  subst hA
  haveI : IsFiniteMeasure (μU d V) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  exact IntegrableOn.locallyIntegrableOn
    ((memLp_reflectExtFun (Fact.out : 1 ≤ p) hVR (WkpU.memLp u)).1.integrable Fact.out)

/-- Local integrability on `V` of the reflected weak derivative.
Reference: `Sobolev.locallyIntegrableOn_reflectExtFunS_weakDeriv` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem locallyIntegrableOn_reflectExtFunS_weakDeriv (hVb : Bornology.IsBounded V)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) {hAo : IsOpen A}
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) (j : Fin d) :
    LocallyIntegrableOn (reflectExtFunS i c σ (refSign i j)
      (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)) V volume := by
  subst hA
  haveI : IsFiniteMeasure (μU d V) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  exact IntegrableOn.locallyIntegrableOn ((memLp_reflectExtFunS (Fact.out : 1 ≤ p) hVR _
    (WkpU.weakDeriv_memLp u 1 le_rfl _)).1.integrable Fact.out)

/-- The reflected weak derivative as an `L¹_loc(V)` class.
Reference: `Sobolev.reflectExtDerivClass` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
noncomputable def reflectExtDerivClass (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) {hAo : IsOpen A}
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) (j : Fin d) :
    Lp_locU d 1 V :=
  Lp_locU.ofLocallyIntegrableOn hV (locallyIntegrableOn_reflectExtFunS_weakDeriv hVb hA hVR u j)

/-- Reference: `Sobolev.reflectExtDerivClass_coe` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtDerivClass_coe (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) {hAo : IsOpen A}
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) (j : Fin d) :
    ((reflectExtDerivClass hV hVb hA hVR u j : (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] reflectExtFunS i c σ (refSign i j)
        (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) :=
  Lp_locU.ofLocallyIntegrableOn_coe hV _

/-- The reflected function as an `L¹_loc(V)` class.
Reference: `Sobolev.reflectExtClass` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
noncomputable def reflectExtClass (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) {hAo : IsOpen A}
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) :
    Lp_locU d 1 V :=
  Lp_locU.ofLocallyIntegrableOn hV (locallyIntegrableOn_reflectExtFun hVb hA hVR u)

/-- Reference: `Sobolev.reflectExtClass_coe` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtClass_coe (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0}) {hAo : IsOpen A}
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) :
    ((reflectExtClass hV hVb hA hVR u : (Fin d → ℝ) →ₘ[μU d V] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] reflectExtFun i c σ (⇑u : (Fin d → ℝ) → ℝ) :=
  Lp_locU.ofLocallyIntegrableOn_coe hV _

/-- [tbnode: ref:7717d7e4a16535adb0168dee] **Weak derivatives of the reflected class** (display (11)).
Reference: `Sobolev.isWeakMultiDerivU_reflectExtClass` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem isWeakMultiDerivU_reflectExtClass (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hσ : σ = 1 ∨ σ = -1) {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0})
    {hAo : IsOpen A} (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A)
    (u : WkpU d 1 p A hAo) (j : Fin d) :
    IsWeakMultiDerivU V (fun _ : Fin 1 => j) (reflectExtClass hV hVb hA hVR u)
      (reflectExtDerivClass hV hVb hA hVR u j) := by
  rw [isWeakMultiDerivU_fin_one_iff]
  intro φ hφ
  have e1 : ∫ x in V, ((reflectExtClass hV hVb hA hVR u : (Fin d → ℝ) →ₘ[μU d V] ℝ) :
        (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1)
      = ∫ x in V, reflectExtFun i c σ (⇑u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1) := by
    refine integral_congr_ae ?_
    filter_upwards [reflectExtClass_coe hV hVb hA hVR u] with x hx
    rw [hx]
  have e2 : ∫ x in V, ((reflectExtDerivClass hV hVb hA hVR u j : (Fin d → ℝ) →ₘ[μU d V] ℝ) :
        (Fin d → ℝ) → ℝ) x * φ x
      = ∫ x in V, reflectExtFunS i c σ (refSign i j)
          (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [reflectExtDerivClass_coe hV hVb hA hVR u j] with x hx
    rw [hx]
  rw [e1, e2]
  subst hA
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  haveI : IsFiniteMeasure (μU d (V ∩ {x | σ * (x i - c) < 0})) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact (hVb.subset inter_subset_left).measure_lt_top⟩
  have hf : IntegrableOn (⇑u : (Fin d → ℝ) → ℝ) (V ∩ {x | σ * (x i - c) < 0}) :=
    (WkpU.memLp u).integrable hp1
  have hg : IntegrableOn (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ)
      (V ∩ {x | σ * (x i - c) < 0}) := (WkpU.weakDeriv_memLp u 1 le_rfl _).integrable hp1
  have hw : ∀ φ ∈ Cc_inftyU d (V ∩ {x | σ * (x i - c) < 0}),
      ∫ x in V ∩ {x | σ * (x i - c) < 0}, (⇑u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single j 1)
        = -∫ x in V ∩ {x | σ * (x i - c) < 0},
            (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x * φ x :=
    (isWeakMultiDerivU_fin_one_iff j u.val _).mp
      (WeakmultiderivU_spec _ u.val (fun _ => j) (WkpU.hasWeakDeriv u 1 le_rfl _))
  exact integral_reflectExt_eq hV i c σ hσ hVR hf hg j hw hφ

/-- **The reflected extension** `Rw ∈ W^{1,p}(V)` of `w ∈ W^{1,p}(A)`,
`A = V ∩ {σ(xᵢ−c) < 0}`: `Rw = w` on `A`, `Rw = w ∘ reflect` on `V ∩ {σ(xᵢ−c) > 0}`.
Reference: `Sobolev.reflectExtElem` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
noncomputable def reflectExtElem (hV : IsOpen V) (hVb : Bornology.IsBounded V) (i : Fin d)
    (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {A : Set (Fin d → ℝ)}
    (hA : A = V ∩ {x | σ * (x i - c) < 0}) (hAo : IsOpen A)
    (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A) (u : WkpU d 1 p A hAo) :
    WkpU d 1 p V hV :=
  ⟨reflectExtClass hV hVb hA hVR u,
    mem_WkpU_one_of_weakDerivs _
      ((memLp_congr_ae (reflectExtClass_coe hV hVb hA hVR u)).mpr (by
        subst hA
        exact (memLp_reflectExtFun (Fact.out : 1 ≤ p) hVR (WkpU.memLp u)).1))
      (fun j => reflectExtDerivClass hV hVb hA hVR u j)
      (fun j => isWeakMultiDerivU_reflectExtClass hV hVb hσ hA hVR u j)
      (fun j => (memLp_congr_ae (reflectExtDerivClass_coe hV hVb hA hVR u j)).mpr (by
        subst hA
        exact (memLp_reflectExtFunS (Fact.out : 1 ≤ p) hVR _
          (WkpU.weakDeriv_memLp u 1 le_rfl _)).1))⟩

variable (hV : IsOpen V) (hVb : Bornology.IsBounded V) (i : Fin d) (c σ : ℝ)
  (hσ : σ = 1 ∨ σ = -1) {A : Set (Fin d → ℝ)} (hA : A = V ∩ {x | σ * (x i - c) < 0})
  (hAo : IsOpen A) (hVR : V ∩ {x | 0 < σ * (x i - c)} ⊆ reflect i c '' A)

/-- The function of `Rw`, in the `reflectExtFun` spelling.
Reference: `Sobolev.reflectExtElem_coe'` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtElem_coe' (u : WkpU d 1 p A hAo) :
    (⇑(reflectExtElem hV hVb i c σ hσ hA hAo hVR u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] reflectExtFun i c σ (⇑u : (Fin d → ℝ) → ℝ) :=
  reflectExtClass_coe hV hVb hA hVR u

/-- Reference: `Sobolev.reflectExtElem_coe` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtElem_coe (u : WkpU d 1 p A hAo) :
    (⇑(reflectExtElem hV hVb i c σ hσ hA hAo hVR u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun x => {x | σ * (x i - c) < 0}.indicator (⇑u : (Fin d → ℝ) → ℝ) x
        + {x | 0 < σ * (x i - c)}.indicator
            (fun y => (⇑u : (Fin d → ℝ) → ℝ) (reflect i c y)) x :=
  reflectExtClass_coe hV hVb hA hVR u

/-- Reference: `Sobolev.weakDeriv_reflectExtElem_ae` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem weakDeriv_reflectExtElem_ae (u : WkpU d 1 p A hAo) (j : Fin d) :
    (WkpU.weakDeriv (reflectExtElem hV hVb i c σ hσ hA hAo hVR u) 1 le_rfl (fun _ => j) :
        (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] fun x => {x | σ * (x i - c) < 0}.indicator
          (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) x
        + {x | 0 < σ * (x i - c)}.indicator (fun y => refSign i j *
            (WkpU.weakDeriv u 1 le_rfl (fun _ => j) : (Fin d → ℝ) → ℝ) (reflect i c y)) x :=
  (WeakmultiderivU_unique hV (fun _ : Fin 1 => j)
    (reflectExtElem hV hVb i c σ hσ hA hAo hVR u).val
    (WkpU.hasWeakDeriv _ 1 le_rfl _) (reflectExtDerivClass hV hVb hA hVR u j)
    (isWeakMultiDerivU_reflectExtClass hV hVb hσ hA hVR u j)).trans
    (reflectExtDerivClass_coe hV hVb hA hVR u j)

/-- `Rw = w` a.e. on `A`.
Reference: `Sobolev.reflectExtElem_ae_eq_on` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtElem_ae_eq_on (u : WkpU d 1 p A hAo) :
    (⇑(reflectExtElem hV hVb i c σ hσ hA hAo hVR u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d A] (⇑u : (Fin d → ℝ) → ℝ) := by
  have h1 := reflectExtElem_coe hV hVb i c σ hσ hA hAo hVR u
  have hsub : A ⊆ V := by rw [hA]; exact inter_subset_left
  have h2 : (⇑(reflectExtElem hV hVb i c σ hσ hA hAo hVR u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d A] fun x => {x | σ * (x i - c) < 0}.indicator (⇑u : (Fin d → ℝ) → ℝ) x
        + {x | 0 < σ * (x i - c)}.indicator
            (fun y => (⇑u : (Fin d → ℝ) → ℝ) (reflect i c y)) x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h1
  filter_upwards [h2, ae_restrict_mem hAo.measurableSet] with x hx hxA
  rw [hx]
  have hxH : x ∈ {x | σ * (x i - c) < 0} := (hA ▸ hxA).2
  have hxH' : x ∉ {x | 0 < σ * (x i - c)} := by
    intro h
    have h1' : σ * (x i - c) < 0 := hxH
    have h2' : 0 < σ * (x i - c) := h
    linarith
  simp only [indicator_of_mem hxH, indicator_of_notMem hxH', add_zero]

/-- [tbnode: ref:2464576e4e78925bf54a0b85] `‖Rw‖_{W^{1,p}(V)} ≤ 2 ‖w‖_{W^{1,p}(A)}`.
Reference: `Sobolev.norm_reflectExtElem_le` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem norm_reflectExtElem_le (u : WkpU d 1 p A hAo) :
    ‖reflectExtElem hV hVb i c σ hσ hA hAo hVR u‖ ≤ 2 * ‖u‖ := by
  have hcoe := reflectExtElem_coe hV hVb i c σ hσ hA hAo hVR u
  have hder := weakDeriv_reflectExtElem_ae hV hVb i c σ hσ hA hAo hVR u
  refine WkpU.norm_le_of_derivELpNorm_le _ u (by norm_num) fun n s => ?_
  rw [ENNReal.ofReal_ofNat]
  match n with
  | 0 =>
    simp only [WkpU.derivELpNorm]
    rw [eLpNorm_congr_ae hcoe]
    subst hA
    exact (memLp_reflectExtFun (Fact.out : 1 ≤ p) hVR (WkpU.memLp u)).2
  | 1 =>
    rw [WkpU.derivELpNorm_one_eq, WkpU.derivELpNorm_one_eq]
    have e1 : WkpU.weakDeriv (reflectExtElem hV hVb i c σ hσ hA hAo hVR u) 1 le_rfl s
        = WkpU.weakDeriv (reflectExtElem hV hVb i c σ hσ hA hAo hVR u) 1 le_rfl (fun _ => s 0) :=
      congrArg _ (fin_one_fun_eq s).symm
    have e2 : WkpU.weakDeriv u 1 le_rfl s = WkpU.weakDeriv u 1 le_rfl (fun _ => s 0) :=
      congrArg _ (fin_one_fun_eq s).symm
    rw [e1, e2, eLpNorm_congr_ae (hder (s 0))]
    subst hA
    have h := (memLp_reflectExtFunS (Fact.out : 1 ≤ p) hVR (refSign i (s 0))
      (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => s 0))).2
    rwa [abs_refSign, ENNReal.ofReal_one, one_add_one_eq_two] at h
  | m + 2 =>
    rw [WkpU.derivELpNorm_succ_succ]
    exact bot_le

/-- Additivity of the reflected extension.
Reference: `Sobolev.reflectExtElem_add` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtElem_add (u v : WkpU d 1 p A hAo) :
    reflectExtElem hV hVb i c σ hσ hA hAo hVR (u + v)
      = reflectExtElem hV hVb i c σ hσ hA hAo hVR u + reflectExtElem hV hVb i c σ hσ hA hAo hVR v := by
  refine WkpU.ext_ae_of_coeFn ?_
  have h1 : reflectExtFun i c σ (⇑(u + v) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] reflectExtFun i c σ (fun x => (⇑u : (Fin d → ℝ) → ℝ) x + (⇑v : (Fin d → ℝ) → ℝ) x) := by
    subst hA
    exact reflectExtFun_ae_congr hVR (WkpU.coeFn_add u v)
  filter_upwards [reflectExtElem_coe' hV hVb i c σ hσ hA hAo hVR (u + v),
    reflectExtElem_coe' hV hVb i c σ hσ hA hAo hVR u,
    reflectExtElem_coe' hV hVb i c σ hσ hA hAo hVR v,
    h1, WkpU.coeFn_add (reflectExtElem hV hVb i c σ hσ hA hAo hVR u)
      (reflectExtElem hV hVb i c σ hσ hA hAo hVR v)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₅, h₂, h₃, h₁, h₄, reflectExtFun_add]

/-- Homogeneity of the reflected extension.
Reference: `Sobolev.reflectExtElem_smul` (`PDE/FunctionSpaces/SobolevSpace/ReflectionExtensionElem.lean`). -/
theorem reflectExtElem_smul (a : ℝ) (u : WkpU d 1 p A hAo) :
    reflectExtElem hV hVb i c σ hσ hA hAo hVR (a • u)
      = a • reflectExtElem hV hVb i c σ hσ hA hAo hVR u := by
  refine WkpU.ext_ae_of_coeFn ?_
  have h1 : reflectExtFun i c σ (⇑(a • u) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d V] reflectExtFun i c σ (fun x => a • (⇑u : (Fin d → ℝ) → ℝ) x) := by
    subst hA
    exact reflectExtFun_ae_congr hVR (WkpU.coeFn_smul a u)
  filter_upwards [reflectExtElem_coe' hV hVb i c σ hσ hA hAo hVR (a • u),
    reflectExtElem_coe' hV hVb i c σ hσ hA hAo hVR u, h1,
    WkpU.coeFn_smul a (reflectExtElem hV hVb i c σ hσ hA hAo hVR u)] with x h₁ h₂ h₃ h₄
  rw [h₄, h₂, h₁, h₃, reflectExtFun_smul]

end ReflectElem

end Sobolev

end Library

namespace Library

open MeasureTheory Set Filter
open scoped ENNReal

namespace Sobolev

section abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **Operator-norm bound for a finite sum of bounded operators.**
Reference: `Sobolev.norm_finset_sum_apply_le` (`PDE/FunctionSpaces/SobolevSpace/ExtensionGluing.lean`). -/
theorem norm_finset_sum_apply_le {ι : Type*} (s : Finset ι) (E : ι → X →L[ℝ] Y) (C : ι → ℝ)
    (hC : ∀ i ∈ s, ∀ u, ‖E i u‖ ≤ C i * ‖u‖) (u : X) :
    ‖(∑ i ∈ s, E i) u‖ ≤ (∑ i ∈ s, C i) * ‖u‖ := by
  rw [ContinuousLinearMap.sum_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hC i hi u)

end abstract

variable {d : ℕ+} {U V : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A **local extension piece** for the cut-off `ψ`: `Eᵢ u = ψ u` a.e. on `U` and `Eᵢ u = 0` a.e.
outside `V`.
Reference: `Sobolev.IsLocalExtensionPiece` (`PDE/FunctionSpaces/SobolevSpace/ExtensionGluing.lean`). -/
def IsLocalExtensionPiece (E : WkpU d 1 p U hU →L[ℝ] WkpU d 1 p univ isOpen_univ) (ψ : (Fin d → ℝ) → ℝ)
    (V : Set (Fin d → ℝ)) : Prop :=
  ∀ u : WkpU d 1 p U hU,
    (⇑(E u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (fun x => ψ x * (⇑u : (Fin d → ℝ) → ℝ) x) ∧
    ∀ᵐ x, x ∉ V → (⇑(E u) : (Fin d → ℝ) → ℝ) x = 0

/-- Coercion commutes (a.e.) with finite sums of `WkpU` elements.
Reference: `Sobolev.coeFn_finset_sum` (`PDE/FunctionSpaces/SobolevSpace/ExtensionGluing.lean`). -/
lemma coeFn_finset_sum {k : ℕ} {U' : Set (Fin d → ℝ)} {hU' : IsOpen U'}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → WkpU d k p U' hU') :
    (⇑(∑ i ∈ s, f i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U']
      fun x => ∑ i ∈ s, (⇑(f i) : (Fin d → ℝ) → ℝ) x := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact AEEqFun.coeFn_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [WkpU.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, hx2]

/-- **Gluing**: if `Σᵢ ψᵢ = 1` on `U`, the sum of local pieces is an extension operator:
`(Σ Eᵢ) u = u` a.e. on `U` and `(Σ Eᵢ) u = 0` a.e. outside `V`.
Reference: `Sobolev.glue_isExtension` (`PDE/FunctionSpaces/SobolevSpace/ExtensionGluing.lean`). -/
theorem glue_isExtension {N : ℕ} (E : Fin N → WkpU d 1 p U hU →L[ℝ] WkpU d 1 p univ isOpen_univ)
    (ψ : Fin N → (Fin d → ℝ) → ℝ) (hpiece : ∀ i, IsLocalExtensionPiece (E i) (ψ i) V)
    (hsum : ∀ x ∈ U, ∑ i, ψ i x = 1) (u : WkpU d 1 p U hU) :
    (⇑((∑ i, E i) u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (⇑u : (Fin d → ℝ) → ℝ) ∧
      ∀ᵐ x, x ∉ V → (⇑((∑ i, E i) u) : (Fin d → ℝ) → ℝ) x = 0 := by
  -- Rewrite the operator sum to a sum of applications
  simp only [ContinuousLinearMap.sum_apply]
  -- Coercion of the sum is a.e. the pointwise sum (on μU d univ)
  have hCS : (⇑(∑ i : Fin N, E i u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d univ]
      fun x => ∑ i : Fin N, (⇑(E i u) : (Fin d → ℝ) → ℝ) x :=
    coeFn_finset_sum Finset.univ (fun i => E i u)
  -- Transfer to μU d U (restrict U ≤ restrict univ)
  have hCS_U : (⇑(∑ i : Fin N, E i u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => ∑ i : Fin N, (⇑(E i u) : (Fin d → ℝ) → ℝ) x :=
    ae_mono (Measure.restrict_mono (subset_univ U) le_rfl) hCS
  -- Extract piece-wise a.e. equalities
  have hae : ∀ i, (⇑(E i u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => ψ i x * (⇑u : (Fin d → ℝ) → ℝ) x := fun i => (hpiece i u).1
  have hvan : ∀ i, ∀ᵐ x, x ∉ V → (⇑(E i u) : (Fin d → ℝ) → ℝ) x = 0 :=
    fun i => (hpiece i u).2
  constructor
  · -- Part 1: ⇑(∑ i, E i u) =ᵐ[μU d U] ⇑u
    have h_all : ∀ᵐ x ∂μU d U, ∀ i, (⇑(E i u) : (Fin d → ℝ) → ℝ) x =
        ψ i x * (⇑u : (Fin d → ℝ) → ℝ) x :=
      Filter.eventually_all.mpr hae
    filter_upwards [hCS_U, h_all, ae_restrict_mem hU.measurableSet] with x hx_sum hx_piece hxU
    rw [hx_sum]
    simp_rw [hx_piece]
    rw [← Finset.sum_mul, hsum x hxU, one_mul]
  · -- Part 2: ∀ᵐ x, x ∉ V → ⇑(∑ i, E i u) x = 0
    -- Convert μU d univ to volume
    have hCS_vol : (⇑(∑ i : Fin N, E i u) : (Fin d → ℝ) → ℝ) =ᵐ[volume]
        fun x => ∑ i : Fin N, (⇑(E i u) : (Fin d → ℝ) → ℝ) x := by
      have hμ : μU d (univ : Set (Fin d → ℝ)) = volume := Measure.restrict_univ
      rw [← hμ]; exact hCS
    have hvan_all : ∀ᵐ x, ∀ i, x ∉ V → (⇑(E i u) : (Fin d → ℝ) → ℝ) x = 0 :=
      Filter.eventually_all.mpr hvan
    filter_upwards [hCS_vol, hvan_all] with x hx_sum hx_van hxV
    rw [hx_sum]
    exact Finset.sum_eq_zero fun i _ => hx_van i hxV

end Sobolev

end Library

namespace Library

noncomputable section

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Sobolev

/-! ### Extension by zero of a compactly supported element, as a map -/

section ZeroExt

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Almost-everywhere statements for `μU d univ` are statements for `volume`.
Reference: `Sobolev.ae_muU_univ_iff` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem ae_muU_univ_iff {P : (Fin d → ℝ) → Prop} :
    (∀ᵐ x ∂(μU d (univ : Set (Fin d → ℝ))), P x) ↔ ∀ᵐ x ∂volume, P x := by
  unfold μU
  rw [Measure.restrict_univ]

/-- The extension by zero of `v ∈ W^{1,p}(U)` vanishing a.e. outside a compact `K ⊆ U`
(the source's "zero extension of a compactly supported `W^{1,∞}(O)` function").
Reference: `Sobolev.zeroExtOf` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def zeroExtOf (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0) :
    WkpU d 1 p univ isOpen_univ :=
  Classical.choose
    (exists_zeroExt hU v hK hKU hv0 fun j => weakDeriv_ae_zero_outside v hK.isClosed hv0 j)

/-- [tbnode: ref:0db9481458b60a70d6419e3b] Reference: `Sobolev.zeroExtOf_spec` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem zeroExtOf_spec (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0) :
    (⇑(zeroExtOf v hK hKU hv0) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] ⇑v ∧
      (∀ᵐ x ∂(μU d univ), x ∉ U → (zeroExtOf v hK hKU hv0 : (Fin d → ℝ) → ℝ) x = 0) ∧
      ‖zeroExtOf v hK hKU hv0‖ ≤ ‖v‖ :=
  Classical.choose_spec
    (exists_zeroExt hU v hK hKU hv0 fun j => weakDeriv_ae_zero_outside v hK.isClosed hv0 j)

/-- Reference: `Sobolev.norm_zeroExtOf_le` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem norm_zeroExtOf_le (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0) :
    ‖zeroExtOf v hK hKU hv0‖ ≤ ‖v‖ :=
  (zeroExtOf_spec v hK hKU hv0).2.2

/-- The zero extension is a.e. the indicator of `U` times `v`.
Reference: `Sobolev.zeroExtOf_coe` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem zeroExtOf_coe (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0) :
    (⇑(zeroExtOf v hK hKU hv0) : (Fin d → ℝ) → ℝ) =ᵐ[volume] U.indicator (⇑v) := by
  obtain ⟨h1, h2, -⟩ := zeroExtOf_spec v hK hKU hv0
  have h1' : ∀ᵐ x ∂volume, x ∈ U →
      (zeroExtOf v hK hKU hv0 : (Fin d → ℝ) → ℝ) x = (v : (Fin d → ℝ) → ℝ) x :=
    (ae_restrict_iff' hU.measurableSet).mp h1
  have h2' : ∀ᵐ x ∂volume, x ∉ U → (zeroExtOf v hK hKU hv0 : (Fin d → ℝ) → ℝ) x = 0 :=
    ae_muU_univ_iff.mp h2
  filter_upwards [h1', h2'] with x hx1 hx2
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]; exact hx1 hxU
  · rw [indicator_of_notMem hxU]; exact hx2 hxU

/-- Reference: `Sobolev.zeroExtOf_ae_zero_outside` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem zeroExtOf_ae_zero_outside (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0) :
    ∀ᵐ x ∂volume, x ∉ K → (zeroExtOf v hK hKU hv0 : (Fin d → ℝ) → ℝ) x = 0 := by
  have hv0' : ∀ᵐ x ∂volume, x ∈ U → x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0 :=
    (ae_restrict_iff' hU.measurableSet).mp hv0
  filter_upwards [zeroExtOf_coe v hK hKU hv0, hv0'] with x hx hx0 hxK
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]; exact hx0 hxU hxK
  · rw [indicator_of_notMem hxU]

/-- `zeroExtOf` is additive (the two hypotheses may differ, the result does not).
Reference: `Sobolev.zeroExtOf_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem zeroExtOf_add (v w : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0)
    (hw0 : ∀ᵐ x ∂(μU d U), x ∉ K → (w : (Fin d → ℝ) → ℝ) x = 0)
    (hvw0 : ∀ᵐ x ∂(μU d U), x ∉ K → ((v + w : WkpU d 1 p U hU) : (Fin d → ℝ) → ℝ) x = 0) :
    zeroExtOf (v + w) hK hKU hvw0 = zeroExtOf v hK hKU hv0 + zeroExtOf w hK hKU hw0 := by
  refine WkpU.ext_ae_of_coeFn (ae_muU_univ_iff.mpr ?_)
  have hind : U.indicator (⇑(v + w) : (Fin d → ℝ) → ℝ)
      =ᵐ[volume] U.indicator fun x => (v : (Fin d → ℝ) → ℝ) x + (w : (Fin d → ℝ) → ℝ) x :=
    indicator_ae_eq_of_ae_eq_restrict hU.measurableSet (WkpU.coeFn_add v w)
  have hsum := ae_muU_univ_iff.mp (WkpU.coeFn_add (zeroExtOf v hK hKU hv0) (zeroExtOf w hK hKU hw0))
  filter_upwards [zeroExtOf_coe (v + w) hK hKU hvw0, zeroExtOf_coe v hK hKU hv0,
    zeroExtOf_coe w hK hKU hw0, hind, hsum] with x h₁ h₂ h₃ h₄ h₅
  rw [h₅, h₁, h₂, h₃, h₄]
  by_cases hxU : x ∈ U
  · simp only [indicator_of_mem hxU]
  · simp only [indicator_of_notMem hxU, add_zero]

/-- Reference: `Sobolev.zeroExtOf_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem zeroExtOf_smul (a : ℝ) (v : WkpU d 1 p U hU) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0)
    (hav0 : ∀ᵐ x ∂(μU d U), x ∉ K → ((a • v : WkpU d 1 p U hU) : (Fin d → ℝ) → ℝ) x = 0) :
    zeroExtOf (a • v) hK hKU hav0 = a • zeroExtOf v hK hKU hv0 := by
  refine WkpU.ext_ae_of_coeFn (ae_muU_univ_iff.mpr ?_)
  have hind : U.indicator (⇑(a • v) : (Fin d → ℝ) → ℝ)
      =ᵐ[volume] U.indicator fun x => a • (v : (Fin d → ℝ) → ℝ) x :=
    indicator_ae_eq_of_ae_eq_restrict hU.measurableSet (WkpU.coeFn_smul a v)
  have hsm := ae_muU_univ_iff.mp (WkpU.coeFn_smul a (zeroExtOf v hK hKU hv0))
  filter_upwards [zeroExtOf_coe (a • v) hK hKU hav0, zeroExtOf_coe v hK hKU hv0, hind, hsm]
    with x h₁ h₂ h₃ h₄
  rw [h₄, h₁, h₂, h₃]
  by_cases hxU : x ∈ U
  · simp only [indicator_of_mem hxU]
  · simp only [indicator_of_notMem hxU, smul_zero]

end ZeroExt

/-! ### The interior piece -/

section Interior

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- [tbnode: ref:8b4fc4f91bbe60a2bf6c2400] **Cutoff products vanish off the cutoff's support**: for
`ζ ∈ C_c^∞(U)` and `u ∈ W^{1,p}(U)`, `cutoffMulElem hζ u` vanishes a.e. on `U` outside `tsupport ζ`.
Reference: `Sobolev.cutoffMulElem_ae_zero_outside` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem cutoffMulElem_ae_zero_outside {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : WkpU d 1 p U hU) :
    ∀ᵐ x ∂(μU d U), x ∉ tsupport ζ → (cutoffMulElem hζ u : (Fin d → ℝ) → ℝ) x = 0 := by
  filter_upwards [cutoffMulElem_coe hζ u] with x hx hxs
  rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]

/-- The interior piece `E₀ u = (ψ₀ u)⁰` (zero extension of the cut-off product).
Reference: `Sobolev.interiorPiece` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def interiorPiece {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    WkpU d 1 p univ isOpen_univ :=
  zeroExtOf (cutoffMulElem hζ u) hζ.1 hζ.2.1 (cutoffMulElem_ae_zero_outside hζ u)

/-- Reference: `Sobolev.interiorPiece_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem interiorPiece_add {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u v : WkpU d 1 p U hU) :
    interiorPiece hζ (u + v) = interiorPiece hζ u + interiorPiece hζ v := by
  unfold interiorPiece
  have h : cutoffMulElem hζ (u + v) = cutoffMulElem hζ u + cutoffMulElem hζ v := by
    refine WkpU.ext_ae_of_coeFn ?_
    filter_upwards [cutoffMulElem_coe hζ (u + v), cutoffMulElem_coe hζ u, cutoffMulElem_coe hζ v,
      WkpU.coeFn_add u v, WkpU.coeFn_add (cutoffMulElem hζ u) (cutoffMulElem hζ v)]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₅, h₁, h₂, h₃, h₄]
    ring
  rw [← zeroExtOf_add (cutoffMulElem hζ u) (cutoffMulElem hζ v) hζ.1 hζ.2.1
    (cutoffMulElem_ae_zero_outside hζ u) (cutoffMulElem_ae_zero_outside hζ v)
    (h ▸ cutoffMulElem_ae_zero_outside hζ (u + v))]
  congr 1

/-- Reference: `Sobolev.interiorPiece_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem interiorPiece_smul {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (a : ℝ)
    (u : WkpU d 1 p U hU) :
    interiorPiece hζ (a • u) = a • interiorPiece hζ u := by
  unfold interiorPiece
  have h : cutoffMulElem hζ (a • u) = a • cutoffMulElem hζ u := by
    refine WkpU.ext_ae_of_coeFn ?_
    filter_upwards [cutoffMulElem_coe hζ (a • u), cutoffMulElem_coe hζ u,
      WkpU.coeFn_smul a u, WkpU.coeFn_smul a (cutoffMulElem hζ u)] with x h₁ h₂ h₃ h₄
    rw [h₄, h₁, h₂, h₃]
    simp only [smul_eq_mul]
    ring
  rw [← zeroExtOf_smul a (cutoffMulElem hζ u) hζ.1 hζ.2.1 (cutoffMulElem_ae_zero_outside hζ u)
    (h ▸ cutoffMulElem_ae_zero_outside hζ (a • u))]
  congr 1

/-- Reference: `Sobolev.interiorPiece_ae_eq` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem interiorPiece_ae_eq {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) (u : WkpU d 1 p U hU) :
    (⇑(interiorPiece hζ u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x :=
  (zeroExtOf_spec (cutoffMulElem hζ u) hζ.1 hζ.2.1 (cutoffMulElem_ae_zero_outside hζ u)).1.trans
    (cutoffMulElem_coe hζ u)

/-- Reference: `Sobolev.interiorPiece_ae_zero_outside` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem interiorPiece_ae_zero_outside {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U)
    (u : WkpU d 1 p U hU) :
    ∀ᵐ x ∂volume, x ∉ tsupport ζ → (interiorPiece hζ u : (Fin d → ℝ) → ℝ) x = 0 :=
  zeroExtOf_ae_zero_outside (cutoffMulElem hζ u) hζ.1 hζ.2.1 (cutoffMulElem_ae_zero_outside hζ u)

/-- **The interior piece as a bounded linear operator** (source display (15)): for
`ζ ∈ C_c^∞(U)` there are `E₀ : W^{1,p}(U) →L W^{1,p}(ℝᵈ)` and `C₀` with `‖E₀ u‖ ≤ C₀ ‖u‖`,
`E₀ u = ζ u` a.e. on `U` and `E₀ u = 0` a.e. outside `tsupport ζ`.
Reference: `Sobolev.exists_interior_piece` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem exists_interior_piece {ζ : (Fin d → ℝ) → ℝ} (hζ : ζ ∈ Cc_inftyU d U) :
    ∃ (E : WkpU d 1 p U hU →L[ℝ] WkpU d 1 p univ isOpen_univ) (C : ℝ), 0 ≤ C ∧
      (∀ u, ‖E u‖ ≤ C * ‖u‖) ∧
      ∀ u : WkpU d 1 p U hU,
        (⇑(E u) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (fun x => ζ x * (u : (Fin d → ℝ) → ℝ) x) ∧
        ∀ᵐ x ∂volume, x ∉ tsupport ζ → (E u : (Fin d → ℝ) → ℝ) x = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cutoffMulElem_le (p := p) (hU := hU) hζ
  let T : WkpU d 1 p U hU →ₗ[ℝ] WkpU d 1 p univ isOpen_univ :=
    { toFun := interiorPiece hζ
      map_add' := interiorPiece_add hζ
      map_smul' := interiorPiece_smul hζ }
  have hbound : ∀ u, ‖T u‖ ≤ C * ‖u‖ := fun u =>
    (norm_zeroExtOf_le (cutoffMulElem hζ u) hζ.1 hζ.2.1
      (cutoffMulElem_ae_zero_outside hζ u)).trans (hC u)
  refine ⟨T.mkContinuous C hbound, C, hC0, fun u => hbound u, fun u => ⟨?_, ?_⟩⟩
  · exact interiorPiece_ae_eq hζ u
  · exact interiorPiece_ae_zero_outside hζ u

end Interior

/-! ### The boundary piece of a cylinder chart -/

/-- Transport of an a.e. statement along a measure-preserving map.
Reference: `Sobolev.ae_comp_of_measurePreserving` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem ae_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {P : β → Prop}
    (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) := by
  refine ae_of_ae_map hf.measurable.aemeasurable ?_
  rw [hf.map_eq]
  exact h

/-- Reference: `Sobolev.zeroExtOf_congr` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem zeroExtOf_congr {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {v v' : WkpU d 1 p U hU} (h : v = v') {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv0 : ∀ᵐ x ∂(μU d U), x ∉ K → (v : (Fin d → ℝ) → ℝ) x = 0)
    (hv0' : ∀ᵐ x ∂(μU d U), x ∉ K → (v' : (Fin d → ℝ) → ℝ) x = 0) :
    zeroExtOf v hK hKU hv0 = zeroExtOf v' hK hKU hv0' := by
  subst h
  rfl

namespace C1Domain

open GeneralizedDivergenceStandalone ChartFlattening

variable {m : ℕ} {Ω : Set (EN m)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The lower half `{zₙ < 0}` of the flattened chart cylinder `Φ_c(cylinder)`; in the flattened
chart this is `Φ_c(T⁻¹(Ω ∩ c.U))` (`flatSet_inter_flatCyl`).
Reference: `Sobolev.C1Domain.lowerCyl` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
abbrev lowerCyl (c : CylinderChart Ω) : Set (RN m) :=
  flatCyl c ∩ {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0}

/-- The support of the reflected local piece in the original coordinates:
`Θ_c (S ∪ reflect S)` for `S = Θ_c⁻¹ (tsupport ζ)`.
Reference: `Sobolev.C1Domain.pieceSupport` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def pieceSupport (c : CylinderChart Ω) (ζ : RN m → ℝ) : Set (RN m) :=
  chartMap c '' (chartMapInv c '' tsupport ζ ∪
    reflect (d := dN m) (Fin.last m) 0 '' (chartMapInv c '' tsupport ζ))

/-- Reference: `Sobolev.C1Domain.mem_image_chartMapInv_iff` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem mem_image_chartMapInv_iff (c : CylinderChart Ω) {T : Set (RN m)} {z : RN m} :
    z ∈ chartMapInv c '' T ↔ chartMap c z ∈ T := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [chartMap_chartMapInv]
  · intro h
    exact ⟨chartMap c z, h, chartMapInv_chartMap c z⟩

/-- Reference: `Sobolev.C1Domain.image_chartMapInv_subset_flatCyl` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem image_chartMapInv_subset_flatCyl (c : CylinderChart Ω) {ζ : RN m → ℝ}
    (hζU : tsupport ζ ⊆ toPi m '' c.U) : chartMapInv c '' tsupport ζ ⊆ flatCyl c := by
  intro z hz
  rw [mem_image_chartMapInv_iff] at hz
  rw [← chartMap_preimage_image_chartU c]
  exact hζU hz

/-- Reference: `Sobolev.C1Domain.pieceSupport_isCompact` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem pieceSupport_isCompact (c : CylinderChart Ω) {ζ : RN m → ℝ} (hζc : HasCompactSupport ζ) :
    IsCompact (pieceSupport c ζ) := by
  have hS : IsCompact (chartMapInv c '' tsupport ζ) := hζc.image (contDiff_chartMapInv c).continuous
  exact (hS.union (hS.image (continuous_reflect _ _))).image (contDiff_chartMap c).continuous

/-- Reference: `Sobolev.C1Domain.pieceSupport_subset` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem pieceSupport_subset (c : CylinderChart Ω) {ζ : RN m → ℝ}
    (hζU : tsupport ζ ⊆ toPi m '' c.U) : pieceSupport c ζ ⊆ toPi m '' c.U := by
  rw [← image_chartMap_flatCyl c]
  refine image_mono (union_subset (image_chartMapInv_subset_flatCyl c hζU) ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact (reflect_last_mem_flatCyl_iff c z).mpr (image_chartMapInv_subset_flatCyl c hζU hz)

/-- Reference: `Sobolev.C1Domain.pieceSupport_eq` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem pieceSupport_eq (c : CylinderChart Ω) (ζ : RN m → ℝ) :
    pieceSupport c ζ = tsupport ζ ∪
      (fun x => chartMap c (reflect (d := dN m) (Fin.last m) 0 (chartMapInv c x))) '' tsupport ζ := by
  unfold pieceSupport
  rw [image_union, image_image, image_image, image_image]
  congr 1
  refine (image_congr fun x _ => ?_).trans (image_id _)
  exact chartMap_chartMapInv c x

/-- Reference: `Sobolev.C1Domain.isOpen_inter_chartU` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem isOpen_inter_chartU (hΩ : IsOpen Ω) (c : CylinderChart Ω) :
    IsOpen (toPi m '' Ω ∩ toPi m '' c.U) :=
  (isOpen_image_toPi hΩ).inter (isOpen_image_toPi c.isOpen_U)

section Piece

variable (hΩ : IsOpen Ω) (c : CylinderChart Ω) {ζ : RN m → ℝ} (hζ : ContDiff ℝ ∞ ζ)
  (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ toPi m '' c.U) {M₁ M₂ : ℝ}
  (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ z ∈ lowerCyl c, ∀ i j, |(chartDiffeo c).jac i j z| ≤ M₁)
  (hM₂0 : 0 ≤ M₂) (hM₂ : ∀ x ∈ toPi m '' c.U, ∀ i j, |(chartDiffeoInv c).jac i j x| ≤ M₂)

/-- Stage 2: the localised function `ψ u` restricted to `U ∩ c.U`.
Reference: `Sobolev.C1Domain.stage2` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def stage2 (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    WkpU (dN m) 1 p (toPi m '' Ω ∩ toPi m '' c.U) (isOpen_inter_chartU hΩ c) :=
  WkpU.restrictTo (isOpen_inter_chartU hΩ c) inter_subset_left (globalMulElem hζ hζc u)

/-- Stage 3: pulled back to the lower half of the flattened chart (display (16)).
Reference: `Sobolev.C1Domain.stage3` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def stage3 (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    WkpU (dN m) 1 p (lowerCyl c) (isOpen_lowerFlatCyl c) :=
  (chartDiffeo c).pullback (isOpen_lowerFlatCyl c) (chartMap_preimage_inter c hΩ) hM₁0 hM₁
    (stage2 hΩ c hζ hζc u)

/-- Stage 4: reflected across `{zₙ = 0}` to the whole flattened cylinder (display (10)).
Reference: `Sobolev.C1Domain.stage4` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def stage4 (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    WkpU (dN m) 1 p (flatCyl c) (isOpen_flatCyl c) :=
  reflectExtElem (isOpen_flatCyl c) (isBounded_flatCyl c) (Fin.last m) 0 1 (Or.inl rfl) rfl
    (isOpen_lowerFlatCyl c) (flatCyl_inter_upper_subset_reflect_image c)
    (stage3 hΩ c hζ hζc hM₁0 hM₁ u)

/-- Stage 5: pushed back to the chart neighbourhood `c.U`.
Reference: `Sobolev.C1Domain.stage5` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def stage5 (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    WkpU (dN m) 1 p (toPi m '' c.U) (isOpen_image_toPi c.isOpen_U) :=
  (chartDiffeoInv c).pullback (isOpen_image_toPi c.isOpen_U) (chartMapInv_preimage_flatCyl c)
    hM₂0 hM₂ (stage4 hΩ c hζ hζc hM₁0 hM₁ u)

omit [Fact (1 ≤ p)] in
/-- Reference: `Sobolev.C1Domain.stage2_coe` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage2_coe (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    (⇑(stage2 hΩ c hζ hζc u) : RN m → ℝ) =ᵐ[μU (dN m) (toPi m '' Ω ∩ toPi m '' c.U)]
      fun x => ζ x * (u : RN m → ℝ) x :=
  (WkpU.restrictTo_coe _ _ _).trans
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (globalMulElem_coe hζ hζc u))

/-- Reference: `Sobolev.C1Domain.stage3_coe` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage3_coe (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    (⇑(stage3 hΩ c hζ hζc hM₁0 hM₁ u) : RN m → ℝ) =ᵐ[μU (dN m) (lowerCyl c)]
      fun z => ζ (chartMap c z) * (u : RN m → ℝ) (chartMap c z) :=
  ((chartDiffeo c).pullback_coe _ _ hM₁0 hM₁ _).trans
    ((chartDiffeo c).ae_comp (chartMap_preimage_inter c hΩ) (stage2_coe hΩ c hζ hζc u))

/-- Reference: `Sobolev.C1Domain.stage4_ae_eq_lower` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage4_ae_eq_lower (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    (⇑(stage4 hΩ c hζ hζc hM₁0 hM₁ u) : RN m → ℝ) =ᵐ[μU (dN m) (lowerCyl c)]
      fun z => ζ (chartMap c z) * (u : RN m → ℝ) (chartMap c z) :=
  (reflectExtElem_ae_eq_on _ _ _ _ _ _ _ _ _ _).trans (stage3_coe hΩ c hζ hζc hM₁0 hM₁ u)

/-- Reference: `Sobolev.C1Domain.measurableSet_upperHalfSet` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem measurableSet_upperHalfSet :
    MeasurableSet {x : RN m | 0 < (1 : ℝ) * (x (Fin.last m) - 0)} :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- The reflected function vanishes outside `S ∪ reflect S`, `S = Θ_c⁻¹(tsupport ζ)`.
Reference: `Sobolev.C1Domain.stage4_ae_zero_outside` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage4_ae_zero_outside (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    ∀ᵐ z ∂(μU (dN m) (flatCyl c)),
      z ∉ chartMapInv c '' tsupport ζ ∪
          reflect (d := dN m) (Fin.last m) 0 '' (chartMapInv c '' tsupport ζ) →
        (stage4 hΩ c hζ hζc hM₁0 hM₁ u : RN m → ℝ) z = 0 := by
  set H : Set (RN m) := {x : RN m | (1 : ℝ) * (x (Fin.last m) - 0) < 0} with hH
  set H' : Set (RN m) := {x : RN m | 0 < (1 : ℝ) * (x (Fin.last m) - 0)} with hH'
  have hFm : MeasurableSet (flatCyl c) := (isOpen_flatCyl c).measurableSet
  have hAm : MeasurableSet (lowerCyl c) := (isOpen_lowerFlatCyl c).measurableSet
  have hcoe : (⇑(stage4 hΩ c hζ hζc hM₁0 hM₁ u) : RN m → ℝ) =ᵐ[μU (dN m) (flatCyl c)] fun x =>
      H.indicator (⇑(stage3 hΩ c hζ hζc hM₁0 hM₁ u) : RN m → ℝ) x
        + H'.indicator (fun y => (stage3 hΩ c hζ hζc hM₁0 hM₁ u : RN m → ℝ)
            (reflect (d := dN m) (Fin.last m) 0 y)) x :=
    reflectExtElem_coe (isOpen_flatCyl c) (isBounded_flatCyl c) (Fin.last m) 0 1
      (Or.inl rfl) rfl (isOpen_lowerFlatCyl c) (flatCyl_inter_upper_subset_reflect_image c)
      (stage3 hΩ c hζ hζc hM₁0 hM₁ u)
  have hcoe' := (ae_restrict_iff' hFm).mp hcoe
  -- the lower-half identity, as a `volume`-a.e. statement
  have h3 : ∀ᵐ z ∂volume, z ∈ lowerCyl c →
      (stage3 hΩ c hζ hζc hM₁0 hM₁ u : RN m → ℝ) z
        = ζ (chartMap c z) * (u : RN m → ℝ) (chartMap c z) :=
    (ae_restrict_iff' hAm).mp (stage3_coe hΩ c hζ hζc hM₁0 hM₁ u)
  -- the upper-half identity, transported through the reflection
  have h3' : ∀ᵐ z ∂(volume.restrict (flatCyl c ∩ H')),
      (stage3 hΩ c hζ hζc hM₁0 hM₁ u : RN m → ℝ) (reflect (d := dN m) (Fin.last m) 0 z)
        = ζ (chartMap c (reflect (d := dN m) (Fin.last m) 0 z))
          * (u : RN m → ℝ) (chartMap c (reflect (d := dN m) (Fin.last m) 0 z)) := by
    have hmp := measurePreserving_reflect_restrict (d := dN m) (Fin.last m) 0 (flatCyl c ∩ H')
    have h := ae_mono (Measure.restrict_mono (reflect_preimage_lowerFlatCyl_upper c) le_rfl)
      (stage3_coe hΩ c hζ hζc hM₁0 hM₁ u)
    exact ae_comp_of_measurePreserving hmp h
  have h3'' := (ae_restrict_iff' (hFm.inter measurableSet_upperHalfSet)).mp h3'
  refine (ae_restrict_iff' hFm).mpr ?_
  filter_upwards [hcoe', h3, h3''] with z hz hz3 hz3' hzF hzS
  rw [hz hzF]
  by_cases hzH : z ∈ H
  · have hzH' : z ∉ H' := by
      intro h
      have h1 : (1 : ℝ) * (z (Fin.last m) - 0) < 0 := hzH
      have h2 : 0 < (1 : ℝ) * (z (Fin.last m) - 0) := h
      linarith
    rw [indicator_of_mem hzH, indicator_of_notMem hzH', add_zero, hz3 ⟨hzF, hzH⟩]
    have hns : chartMap c z ∉ tsupport ζ := fun h =>
      hzS (Or.inl ((mem_image_chartMapInv_iff c).mpr h))
    rw [image_eq_zero_of_notMem_tsupport hns, zero_mul]
  · rw [indicator_of_notMem hzH, zero_add]
    by_cases hzH' : z ∈ H'
    · rw [indicator_of_mem hzH', hz3' ⟨hzF, hzH'⟩]
      have hns : chartMap c (reflect (d := dN m) (Fin.last m) 0 z) ∉ tsupport ζ := fun h =>
        hzS (Or.inr ⟨reflect (d := dN m) (Fin.last m) 0 z, (mem_image_chartMapInv_iff c).mpr h,
          reflect_reflect _ _ z⟩)
      rw [image_eq_zero_of_notMem_tsupport hns, zero_mul]
    · rw [indicator_of_notMem hzH']

/-- Reference: `Sobolev.C1Domain.stage5_coe` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage5_coe (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    (⇑(stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u) : RN m → ℝ) =ᵐ[μU (dN m) (toPi m '' c.U)]
      fun x => (stage4 hΩ c hζ hζc hM₁0 hM₁ u : RN m → ℝ) (chartMapInv c x) :=
  (chartDiffeoInv c).pullback_coe _ _ hM₂0 hM₂ _

/-- Reference: `Sobolev.C1Domain.stage5_ae_zero_outside` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage5_ae_zero_outside (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    ∀ᵐ x ∂(μU (dN m) (toPi m '' c.U)), x ∉ pieceSupport c ζ →
      (stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u : RN m → ℝ) x = 0 := by
  have h4 := ae_comp_of_measurePreserving
    ((chartDiffeoInv c).measurePreserving_restrict (chartMapInv_preimage_flatCyl c))
    (stage4_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ u)
  filter_upwards [stage5_coe hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u, h4] with x hx hx4 hxK
  rw [hx]
  refine hx4 fun hmem => hxK ?_
  exact ⟨chartMapInv c x, hmem, chartMap_chartMapInv c x⟩

/-- Reference: `Sobolev.C1Domain.stage5_ae_eq_on_domain` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage5_ae_eq_on_domain (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    ∀ᵐ x ∂volume, x ∈ toPi m '' Ω ∩ toPi m '' c.U →
      (stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u : RN m → ℝ) x = ζ x * (u : RN m → ℝ) x := by
  have h := (chartDiffeoInv c).ae_comp (chartMapInv_preimage_lowerFlatCyl c hΩ)
    (stage4_ae_eq_lower hΩ c hζ hζc hM₁0 hM₁ u)
  have h5 : (⇑(stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u) : RN m → ℝ)
      =ᵐ[μU (dN m) (toPi m '' Ω ∩ toPi m '' c.U)]
        fun x => (stage4 hΩ c hζ hζc hM₁0 hM₁ u : RN m → ℝ) ((chartDiffeoInv c).toFun x) :=
    ae_mono (Measure.restrict_mono
      (inter_subset_right : toPi m '' Ω ∩ toPi m '' c.U ⊆ toPi m '' c.U) le_rfl)
      (stage5_coe hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u)
  have h6 := (ae_restrict_iff' (isOpen_inter_chartU hΩ c).measurableSet).mp (h5.trans h)
  filter_upwards [h6] with x hx hxmem
  rw [hx hxmem]
  simp only [chartDiffeoInv_toFun, chartMap_chartMapInv]

/-- The boundary piece `Eᵢ u`: the zero extension of the reflected, pushed-back local piece.
Reference: `Sobolev.C1Domain.boundaryPiece` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def boundaryPiece (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    WkpU (dN m) 1 p univ isOpen_univ :=
  zeroExtOf (stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u) (pieceSupport_isCompact c hζc)
    (pieceSupport_subset c hζU) (stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u)

/-- Reference: `Sobolev.C1Domain.boundaryPiece_ae_eq` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem boundaryPiece_ae_eq (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    (⇑(boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u) : RN m → ℝ)
      =ᵐ[μU (dN m) (toPi m '' Ω)] fun x => ζ x * (u : RN m → ℝ) x := by
  have hcoe : (⇑(boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u) : RN m → ℝ) =ᵐ[volume]
      (toPi m '' c.U).indicator (⇑(stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u) : RN m → ℝ) :=
    zeroExtOf_coe (stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u) (pieceSupport_isCompact c hζc)
      (pieceSupport_subset c hζU) (stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u)
  have h5 := stage5_ae_eq_on_domain hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u
  refine (ae_restrict_iff' (isOpen_image_toPi hΩ).measurableSet).mpr ?_
  filter_upwards [hcoe, h5] with x hx hx5 hxΩ
  rw [hx]
  by_cases hxU : x ∈ toPi m '' c.U
  · rw [indicator_of_mem hxU, hx5 ⟨hxΩ, hxU⟩]
  · rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport fun h => hxU (hζU h), zero_mul]

/-- Reference: `Sobolev.C1Domain.boundaryPiece_ae_zero_outside` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem boundaryPiece_ae_zero_outside (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    ∀ᵐ x ∂volume, x ∉ pieceSupport c ζ →
      (boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u : RN m → ℝ) x = 0 :=
  zeroExtOf_ae_zero_outside _ _ _ _

omit [Fact (1 ≤ p)] in
/-- Reference: `Sobolev.C1Domain.stage2_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage2_add (u v : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage2 hΩ c hζ hζc (u + v) = stage2 hΩ c hζ hζc u + stage2 hΩ c hζ hζc v := by
  unfold stage2
  rw [globalMulElem_add]
  exact WkpU.restrictTo_add _ _ _ _

omit [Fact (1 ≤ p)] in
/-- Reference: `Sobolev.C1Domain.stage2_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage2_smul (a : ℝ) (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage2 hΩ c hζ hζc (a • u) = a • stage2 hΩ c hζ hζc u := by
  unfold stage2
  rw [globalMulElem_smul]
  exact WkpU.restrictTo_smul _ _ _ _

/-- Reference: `Sobolev.C1Domain.stage3_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage3_add (u v : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage3 hΩ c hζ hζc hM₁0 hM₁ (u + v) = stage3 hΩ c hζ hζc hM₁0 hM₁ u + stage3 hΩ c hζ hζc hM₁0 hM₁ v := by
  unfold stage3
  rw [stage2_add]
  exact C1MeasDiffeo.pullback_add _ _ _ _ _ _ _

/-- Reference: `Sobolev.C1Domain.stage3_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage3_smul (a : ℝ) (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage3 hΩ c hζ hζc hM₁0 hM₁ (a • u) = a • stage3 hΩ c hζ hζc hM₁0 hM₁ u := by
  unfold stage3
  rw [stage2_smul]
  exact C1MeasDiffeo.pullback_smul _ _ _ _ _ _ _

/-- Reference: `Sobolev.C1Domain.stage4_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage4_add (u v : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage4 hΩ c hζ hζc hM₁0 hM₁ (u + v) = stage4 hΩ c hζ hζc hM₁0 hM₁ u + stage4 hΩ c hζ hζc hM₁0 hM₁ v := by
  unfold stage4
  rw [stage3_add]
  exact reflectExtElem_add _ _ _ _ _ _ _ _ _ _ _

/-- Reference: `Sobolev.C1Domain.stage4_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage4_smul (a : ℝ) (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage4 hΩ c hζ hζc hM₁0 hM₁ (a • u) = a • stage4 hΩ c hζ hζc hM₁0 hM₁ u := by
  unfold stage4
  rw [stage3_smul]
  exact reflectExtElem_smul _ _ _ _ _ _ _ _ _ _ _

/-- Reference: `Sobolev.C1Domain.stage5_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage5_add (u v : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ (u + v)
      = stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u + stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ v := by
  unfold stage5
  rw [stage4_add]
  exact C1MeasDiffeo.pullback_add _ _ _ _ _ _ _

/-- Reference: `Sobolev.C1Domain.stage5_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem stage5_smul (a : ℝ) (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ (a • u) = a • stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u := by
  unfold stage5
  rw [stage4_smul]
  exact C1MeasDiffeo.pullback_smul _ _ _ _ _ _ _

/-- Reference: `Sobolev.C1Domain.boundaryPiece_add` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem boundaryPiece_add (u v : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ (u + v)
      = boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u
        + boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ v := by
  unfold boundaryPiece
  rw [zeroExtOf_congr (stage5_add hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u v) (pieceSupport_isCompact c hζc)
    (pieceSupport_subset c hζU) _
    ((stage5_add hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u v) ▸
      stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ (u + v))]
  exact zeroExtOf_add _ _ _ _ (stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u)
    (stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ v) _

/-- Reference: `Sobolev.C1Domain.boundaryPiece_smul` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem boundaryPiece_smul (a : ℝ) (u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ)) :
    boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ (a • u)
      = a • boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u := by
  unfold boundaryPiece
  rw [zeroExtOf_congr (stage5_smul hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ a u) (pieceSupport_isCompact c hζc)
    (pieceSupport_subset c hζU) _
    ((stage5_smul hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ a u) ▸
      stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ (a • u))]
  exact zeroExtOf_smul a _ _ _ (stage5_ae_zero_outside hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u) _

/-- **Operator bound for the boundary piece** (display (17)): the constant is the product of the
constants of the five local operations.
Reference: `Sobolev.C1Domain.exists_norm_boundaryPiece_le` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem exists_norm_boundaryPiece_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ),
      ‖boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_globalMulElem_le (p := p) (hU := isOpen_image_toPi hΩ) hζ hζc
  obtain ⟨C₃, hC₃0, hC₃⟩ := (chartDiffeo c).exists_norm_pullback_le (p := p)
    (hU := isOpen_inter_chartU hΩ c) (isOpen_lowerFlatCyl c) (chartMap_preimage_inter c hΩ) hM₁0 hM₁
  obtain ⟨C₅, hC₅0, hC₅⟩ := (chartDiffeoInv c).exists_norm_pullback_le (p := p)
    (hU := isOpen_flatCyl c) (isOpen_image_toPi c.isOpen_U) (chartMapInv_preimage_flatCyl c) hM₂0 hM₂
  refine ⟨C₅ * (2 * (C₃ * C₁)), by positivity, fun u => ?_⟩
  calc ‖boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁ hM₂0 hM₂ u‖
      ≤ ‖stage5 hΩ c hζ hζc hM₁0 hM₁ hM₂0 hM₂ u‖ := norm_zeroExtOf_le _ _ _ _
    _ ≤ C₅ * ‖stage4 hΩ c hζ hζc hM₁0 hM₁ u‖ := hC₅ _
    _ ≤ C₅ * (2 * ‖stage3 hΩ c hζ hζc hM₁0 hM₁ u‖) := by
        gcongr
        exact norm_reflectExtElem_le _ _ _ _ _ _ _ _ _ _
    _ ≤ C₅ * (2 * (C₃ * ‖stage2 hΩ c hζ hζc u‖)) := by
        gcongr
        exact hC₃ _
    _ ≤ C₅ * (2 * (C₃ * ‖globalMulElem hζ hζc u‖)) := by
        gcongr
        exact WkpU.norm_restrictTo_le _ _ _
    _ ≤ C₅ * (2 * (C₃ * (C₁ * ‖u‖))) := by
        gcongr
        exact hC₁ u
    _ = C₅ * (2 * (C₃ * C₁)) * ‖u‖ := by ring

end Piece

/-- [tbnode: ref:5d089ef4641f5ca3947bd5f0] **The boundary piece as a bounded linear operator** (displays (16)–(17)): for a cylinder
chart `c` and a smooth compactly supported cut-off `ζ` with `tsupport ζ ⊆ c.U` (in coordinates),
there is `E : W^{1,p}(U) →L W^{1,p}(ℝⁿ)` with `‖E u‖ ≤ C ‖u‖`, `E u = ζ u` a.e. on `U`, and
`E u = 0` a.e. outside the compact set `pieceSupport c ζ ⊆ c.U`.
Reference: `Sobolev.C1Domain.exists_boundary_piece` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem exists_boundary_piece (hΩ : IsOpen Ω) (c : CylinderChart Ω) {ζ : RN m → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ toPi m '' c.U) :
    ∃ (E : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ) →L[ℝ]
          WkpU (dN m) 1 p univ isOpen_univ) (C : ℝ), 0 ≤ C ∧
      (∀ u, ‖E u‖ ≤ C * ‖u‖) ∧
      ∀ u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ),
        (⇑(E u) : RN m → ℝ) =ᵐ[μU (dN m) (toPi m '' Ω)] (fun x => ζ x * (u : RN m → ℝ) x) ∧
        ∀ᵐ x ∂volume, x ∉ pieceSupport c ζ → (E u : RN m → ℝ) x = 0 := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_fderiv_chartMap_bound c (isBounded_flatCyl c)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_fderiv_chartMapInv_bound c (isBounded_image_toPi_chartU c)
  have hM₁' : ∀ z ∈ lowerCyl c, ∀ i j, |(chartDiffeo c).jac i j z| ≤ M₁ :=
    fun z hz i j => hM₁ z hz.1 i j
  have hM₂' : ∀ x ∈ toPi m '' c.U, ∀ i j, |(chartDiffeoInv c).jac i j x| ≤ M₂ :=
    fun x hx i j => hM₂ x hx i j
  obtain ⟨C, hC0, hC⟩ := exists_norm_boundaryPiece_le (p := p) hΩ c hζ hζc hζU hM₁0 hM₁' hM₂0 hM₂'
  let T : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ) →ₗ[ℝ]
      WkpU (dN m) 1 p univ isOpen_univ :=
    { toFun := boundaryPiece hΩ c hζ hζc hζU hM₁0 hM₁' hM₂0 hM₂'
      map_add' := boundaryPiece_add hΩ c hζ hζc hζU hM₁0 hM₁' hM₂0 hM₂'
      map_smul' := boundaryPiece_smul hΩ c hζ hζc hζU hM₁0 hM₁' hM₂0 hM₂' }
  exact ⟨T.mkContinuous C hC, C, hC0, hC, fun u =>
    ⟨boundaryPiece_ae_eq hΩ c hζ hζc hζU hM₁0 hM₁' hM₂0 hM₂' u,
      boundaryPiece_ae_zero_outside hΩ c hζ hζc hζU hM₁0 hM₁' hM₂0 hM₂' u⟩⟩

/-! ### Chart neighbourhoods inside `V` and the partition of unity -/

/-- The chart reflection `ρ_c = Θ_c ∘ reflect ∘ Θ_c⁻¹` in the original coordinates of `EN m`.
Reference: `Sobolev.C1Domain.chartReflect` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def chartReflect (c : CylinderChart Ω) (x : EN m) : EN m :=
  (toPi m).symm (chartMap c (reflect (d := dN m) (Fin.last m) 0 (chartMapInv c (toPi m x))))

/-- Reference: `Sobolev.C1Domain.continuous_chartReflect` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem continuous_chartReflect (c : CylinderChart Ω) : Continuous (chartReflect c) :=
  (toPi m).symm.continuous.comp ((contDiff_chartMap c).continuous.comp
    ((continuous_reflect _ _).comp ((contDiff_chartMapInv c).continuous.comp (toPi m).continuous)))

/-- Reference: `Sobolev.C1Domain.toPi_chartReflect` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem toPi_chartReflect (c : CylinderChart Ω) (x : EN m) :
    toPi m (chartReflect c x)
      = chartMap c (reflect (d := dN m) (Fin.last m) 0 (chartMapInv c (toPi m x))) := by
  unfold chartReflect
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Boundary points are fixed by the chart reflection.
Reference: `Sobolev.C1Domain.chartReflect_eq_self_of_frontier` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem chartReflect_eq_self_of_frontier (hΩ : IsOpen Ω) (c : CylinderChart Ω) {x : EN m}
    (hx : x ∈ frontier Ω) (hxU : x ∈ c.U) : chartReflect c x = x := by
  unfold chartReflect
  rw [reflect_last_eq_self_of_last_eq_zero (chartMapInv_toPi_last_eq_zero_of_frontier c hΩ hx hxU),
    chartMap_chartMapInv, ContinuousLinearEquiv.symm_apply_apply]

/-- The part of the chart neighbourhood `c.U` lying in `V` whose reflection also lies in `V`.
Reference: `Sobolev.C1Domain.chartNhd` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
def chartNhd (c : CylinderChart Ω) (V : Set (EN m)) : Set (EN m) :=
  c.U ∩ V ∩ chartReflect c ⁻¹' V

/-- Reference: `Sobolev.C1Domain.isOpen_chartNhd` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem isOpen_chartNhd (c : CylinderChart Ω) {V : Set (EN m)} (hV : IsOpen V) :
    IsOpen (chartNhd c V) :=
  (c.isOpen_U.inter hV).inter (hV.preimage (continuous_chartReflect c))

/-- Reference: `Sobolev.C1Domain.chartNhd_subset` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem chartNhd_subset (c : CylinderChart Ω) (V : Set (EN m)) : chartNhd c V ⊆ c.U :=
  fun _ hx => hx.1.1

/-- Reference: `Sobolev.C1Domain.isBounded_chartU` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem isBounded_chartU (c : CylinderChart Ω) : IsBounded c.U := by
  have h := isBounded_image_toPi_chartU c
  have h2 : c.U = (toPi m).symm '' (toPi m '' c.U) :=
    ((toPi m).symm_image_image c.U).symm
  rw [h2]
  exact ((toPi m).symm : RN m →L[ℝ] EN m).lipschitz.isBounded_image h

/-- Reference: `Sobolev.C1Domain.isBounded_chartNhd` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem isBounded_chartNhd (c : CylinderChart Ω) (V : Set (EN m)) : IsBounded (chartNhd c V) :=
  (isBounded_chartU c).subset (chartNhd_subset c V)

/-- Reference: `Sobolev.C1Domain.mem_chartNhd_of_frontier` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem mem_chartNhd_of_frontier (hΩ : IsOpen Ω) (c : CylinderChart Ω) {V : Set (EN m)}
    (hΩV : closure Ω ⊆ V) {x : EN m} (hx : x ∈ frontier Ω) (hxU : x ∈ c.U) : x ∈ chartNhd c V := by
  have hxV : x ∈ V := hΩV (frontier_subset_closure hx)
  refine ⟨⟨hxU, hxV⟩, ?_⟩
  show chartReflect c x ∈ V
  rw [chartReflect_eq_self_of_frontier hΩ c hx hxU]
  exact hxV

/-- [tbnode: ref:b94c6f755881f434442280ba] If the cut-off is supported in `chartNhd c V`, the whole reflected support lies in `V`.
Reference: `Sobolev.C1Domain.pieceSupport_subset_image_of_tsupport_subset` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem pieceSupport_subset_image_of_tsupport_subset (c : CylinderChart Ω) {V : Set (EN m)}
    {ζ : RN m → ℝ} (hζV : tsupport ζ ⊆ toPi m '' chartNhd c V) :
    pieceSupport c ζ ⊆ toPi m '' V := by
  rw [pieceSupport_eq]
  refine union_subset (hζV.trans (image_mono fun x hx => hx.1.2)) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀, rfl⟩ := hζV hx
  refine ⟨chartReflect c x₀, hx₀.2, ?_⟩
  exact toPi_chartReflect c x₀

/-! ### The extension operator -/

set_option maxHeartbeats 800000 in
/-- **Bounded linear extension operator on a bounded `C¹` domain** (Evans §5.4, Theorem 1; the
statement of Problem 1425 for `W^{1,∞}` and, in fact, every `1 ≤ p ≤ ∞`): for a bounded open
`Ω ⊆ ℝⁿ` with `C¹` boundary and an open `V ⊇ closure Ω`, there are
`E : W^{1,p}(Ω) →L W^{1,p}(ℝⁿ)`, a constant `C` and a compact `K ⊆ V` with `E u = u` a.e. on `Ω`,
`E u = 0` a.e. outside `K`, and `‖E u‖ ≤ C ‖u‖` for every `u`.
Reference: `Sobolev.C1Domain.exists_extension_operator` (`PDE/FunctionSpaces/SobolevSpace/SobolevExtensionC1Domain.lean`). -/
theorem exists_extension_operator (hΩ : IsOpen Ω) (hb : IsBounded Ω) (hC1 : HasC1Boundary Ω)
    {V : Set (EN m)} (hV : IsOpen V) (hΩV : closure Ω ⊆ V) :
    ∃ (E : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ) →L[ℝ]
          WkpU (dN m) 1 p univ isOpen_univ) (C : ℝ) (K : Set (RN m)),
      IsCompact K ∧ K ⊆ toPi m '' V ∧
      ∀ u : WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ),
        (⇑(E u) : RN m → ℝ) =ᵐ[μU (dN m) (toPi m '' Ω)] (⇑u : RN m → ℝ) ∧
        (∀ᵐ x ∂volume, x ∉ K → (E u : RN m → ℝ) x = 0) ∧
        ‖E u‖ ≤ C * ‖u‖ := by
  classical
  -- charts at the boundary points and the good chart neighbourhoods
  choose ch hch using fun x : frontier Ω => hC1 x x.2
  have hcover : frontier Ω ⊆ ⋃ x : frontier Ω, chartNhd (ch x) V := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, mem_chartNhd_of_frontier hΩ (ch ⟨y, hy⟩) hΩV hy (hch ⟨y, hy⟩)⟩
  obtain ⟨t, ht⟩ := (isCompact_frontier hb).elim_finite_subcover
    (fun x : frontier Ω => chartNhd (ch x) V) (fun x => isOpen_chartNhd (ch x) hV) hcover
  set N := t.card with hN
  let c : Fin N → CylinderChart Ω := fun i => ch (t.equivFin.symm i).1
  let S : Fin N → Set (EN m) := fun i => chartNhd (c i) V
  have hScover : frontier Ω ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨y, hyt, hyU⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
    simpa [S, c, Equiv.symm_apply_apply] using hyU
  -- the smooth partition of unity on `closure Ω`
  obtain ⟨ψ, hψs, hψc, -, hψ0, hψi, hψsum⟩ := exists_smooth_partition_of_unity_cover hΩ hb S
    (fun i => isOpen_chartNhd (c i) hV) (fun i => isBounded_chartNhd (c i) V) hScover
  -- the cut-offs in coordinates
  let ζ : Fin (N + 1) → RN m → ℝ := fun k => ψ k ∘ (toPi m).symm
  have hζs : ∀ k, ContDiff ℝ ∞ (ζ k) := fun k => contDiff_comp_toPi_symm (hψs k)
  have hζc : ∀ k, HasCompactSupport (ζ k) := fun k => hasCompactSupport_comp_toPi_symm (hψc k)
  have hζt : ∀ k, tsupport (ζ k) = toPi m '' tsupport (ψ k) := fun k => by
    show tsupport (ψ k ∘ (toPi m).symm) = _
    rw [tsupport_comp_toPi_symm, image_toPi_eq_preimage]
  -- the interior piece
  have hζ0 : ζ 0 ∈ Cc_inftyU (dN m) (toPi m '' Ω) :=
    comp_toPi_symm_mem_Cc_inftyU (hψs 0) (hψc 0) hψ0
  obtain ⟨E₀, C₀, hC₀0, hC₀, hE₀⟩ := exists_interior_piece (p := p) hζ0
  -- the boundary pieces
  have hζiU : ∀ i : Fin N, tsupport (ζ i.succ) ⊆ toPi m '' (c i).U := fun i => by
    rw [hζt]
    exact image_mono ((hψi i).trans (chartNhd_subset (c i) V))
  choose Eb Cb hCb0 hCb hEb using fun i : Fin N =>
    exists_boundary_piece (p := p) hΩ (c i) (hζs i.succ) (hζc i.succ) (hζiU i)
  -- the glued family and the compact set `K`
  let E : Fin (N + 1) → (WkpU (dN m) 1 p (toPi m '' Ω) (isOpen_image_toPi hΩ) →L[ℝ]
      WkpU (dN m) 1 p univ isOpen_univ) := Fin.cons E₀ Eb
  let C : Fin (N + 1) → ℝ := Fin.cons C₀ Cb
  let K : Set (RN m) := toPi m '' tsupport (ψ 0) ∪ ⋃ i, pieceSupport (c i) (ζ i.succ)
  have hKc : IsCompact K :=
    ((hψc 0).image (toPi m).continuous).union
      (isCompact_iUnion fun i => pieceSupport_isCompact (c i) (hζc i.succ))
  have hKV : K ⊆ toPi m '' V := by
    refine union_subset (image_mono (hψ0.trans (subset_closure.trans hΩV))) (iUnion_subset fun i => ?_)
    refine pieceSupport_subset_image_of_tsupport_subset (c i) ?_
    rw [hζt]
    exact image_mono (hψi i)
  have hE0 : E 0 = E₀ := Fin.cons_zero _ _
  have hEs : ∀ i : Fin N, E i.succ = Eb i := fun i => Fin.cons_succ _ _ _
  have hC0 : C 0 = C₀ := Fin.cons_zero _ _
  have hCs : ∀ i : Fin N, C i.succ = Cb i := fun i => Fin.cons_succ _ _ _
  have hpiece : ∀ k, IsLocalExtensionPiece (E k) (ζ k) K := by
    intro k
    induction k using Fin.cases with
    | zero =>
      rw [hE0]
      intro u
      refine ⟨(hE₀ u).1, ?_⟩
      filter_upwards [(hE₀ u).2] with x hx hxK
      exact hx fun h => hxK (Or.inl (by rw [← hζt]; exact h))
    | succ i =>
      rw [hEs]
      intro u
      refine ⟨(hEb i u).1, ?_⟩
      filter_upwards [(hEb i u).2] with x hx hxK
      exact hx fun h => hxK (Or.inr (mem_iUnion.mpr ⟨i, h⟩))
  have hsum : ∀ x ∈ toPi m '' Ω, ∑ k, ζ k x = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hψsum (subset_closure hy)
    have h' : ∀ k, ζ k (toPi m y) = ψ k y := fun k => by
      show ψ k ((toPi m).symm (toPi m y)) = ψ k y
      rw [ContinuousLinearEquiv.symm_apply_apply]
    simp only [h']
    exact h
  have hbound : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), ∀ u, ‖E k u‖ ≤ C k * ‖u‖ := by
    intro k _
    induction k using Fin.cases with
    | zero => rw [hE0, hC0]; exact hC₀
    | succ i => rw [hEs, hCs]; exact hCb i
  refine ⟨∑ k, E k, ∑ k, C k, K, hKc, hKV, fun u => ⟨(glue_isExtension E ζ hpiece hsum u).1,
    (glue_isExtension E ζ hpiece hsum u).2, norm_finset_sum_apply_le Finset.univ E C hbound u⟩⟩

end C1Domain

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Bornology
open scoped ENNReal ContDiff

namespace Sobolev

namespace C1MeasDiffeo

variable {d : ℕ+} (D : C1MeasDiffeo d)


end C1MeasDiffeo

namespace ChartFlattening

open GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} (c : CylinderChart Ω)


end ChartFlattening

end Sobolev

namespace Elliptic

end Elliptic

end

end Library

/-!
### `C¹` measure-preserving diffeomorphisms: Jacobian bounds, change of variables, the inverse chain rule; the folding identity; the inverse flattening map

* `Sobolev.C1MeasDiffeo.exists_jac_bound`, `setIntegral_comp`, `weakDeriv_comp_eq_sum`
  (`(∂ⱼu) ∘ Ψ = Σᵢ ∂ⱼΦᵢ(Ψ z) ∂ᵢ(u ∘ Ψ)`), `exists_restrictTo_pullback_ae`;
* the folding identity `Sobolev.integral_reflectExtFunS_mul` of the reflection `reflectExtFunS`;
* the inverse flattening map `Flattening.flattenInvC1` as a `C1MeasDiffeo` (with
  `contDiff_flattenInv`, `measurePreserving_flattenInv`), and the ellipticity transfer
  `Flattening.dotProduct_conj_mulVec_ge`, `dotProduct_vecMul_shearMatrix_ge`.

Reference: `PDE/FunctionSpaces/SobolevSpace/{C1DiffeoPullbackH2, C1DiffeoPullbackForms,
OddReflectionH2H10}.lean`, `PDE/Regularity/Elliptic/{BoundaryFlatteningMap,
BoundaryFlatteningChart}.lean`.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff

namespace Library

open GeneralizedDivergenceStandalone

namespace Sobolev

namespace C1MeasDiffeo

variable {d : ℕ+} (D : C1MeasDiffeo d)

end C1MeasDiffeo

section FoldingIdentity

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end FoldingIdentity

end Sobolev

/-! ### The boundary-flattening map (Evans §6.3.2) -/

namespace Flattening

variable {n : ℕ}

end Flattening

end Library
