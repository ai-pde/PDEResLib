import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.MeasureTheory.DyadicCubes.Library.DyadicCubes
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyProjections
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundHomogeneous

namespace GraduateBatchB273
open _root_.Library

/-! Reference dependency of batch B273: Fourier scaling, Young convolution, radial Fourier inversion, annular cutoffs, quartic spherical means and the whole-space singular-integral Hölder estimate.

Ported from the reference snapshot `PDE/Background/HarmonicAnalysis` (and its dependencies) with
namespaces moved under `Library`; names clashing with the batch contract carry a `Ref` namespace
suffix or a `_ref` suffix.
Reuse rationale: reference infrastructure behind the batch contract theorems; kept in Contrib. -/

noncomputable section

/-! ### From `PDE/Background/CalculusMeasureTheory/DyadicGeometricSums.lean` -/
namespace Library
open _root_.Library
open scoped ENNReal
namespace DyadicSums
end DyadicSums
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/AnnularCutoffMultiplier.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform SchwartzMap ENNReal
namespace AnnularCutoff
open _root_.Library.AnnularCutoff
variable {V : Type*} [NormedAddCommGroup V]
variable {η : ℝ → ℝ}
variable [InnerProductSpace ℝ V]
end AnnularCutoff
namespace QuarticSymbolRef
variable {n : ℕ}
end QuarticSymbolRef
namespace FourierMultiplierL2ND
open _root_.Library.FourierMultiplierL2ND
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierMultiplierL2ND
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean` -/
namespace Library
open _root_.Library
open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate
namespace FourierSchwartz
open _root_.Library.FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- The unnormalized Fourier transform `f̂(ξ) = ∫ e^{-i⟪x,ξ⟫} f(x) dx`. -/
def unnormalizedFT (f : V → E) (ξ : V) : E :=
  ∫ x, Complex.exp (-(⟪x, ξ⟫ : ℝ) * Complex.I) • f x
section EuclideanSpace
variable {d : ℕ}
end EuclideanSpace
section Unitary
variable {d : ℕ}
end Unitary
section Gaussian
variable {d : ℕ}
end Gaussian
section Plancherel
end Plancherel
section Symmetries
end Symmetries
section Heisenberg
variable {d : ℕ}
end Heisenberg
section Laplacian
open scoped Laplacian
variable [CompleteSpace E]
end Laplacian
section IntervalIndicator
end IntervalIndicator
end FourierSchwartz
end Library

/-! ### From `PDE/Background/MeasureTheory/YoungConvolutionInequality.lean` -/
namespace Library
open _root_.Library
open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution
namespace YoungConvolution
open _root_.Library.YoungConvolution
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]
section Finite
variable {K F : G → ℝ≥0∞}
end Finite
section Endpoints
end Endpoints
section Unified
end Unified
section Scaling
/-- The dilation `g_ρ(x) = g(ρ x)`. -/
def dilate (ρ : ℝ) (g : G → ℝ) : G → ℝ := fun x => g (ρ • x)
/-- **`L^s` scaling**: `‖g(ρ ·)‖_{L^s} = (ρ^d)^{−1/s} ‖g‖_{L^s}` (`d = dim G`). -/
theorem eLpNorm_dilate {ρ : ℝ} (hρ : 0 < ρ) {g : G → ℝ} (hg : AEStronglyMeasurable g μ)
    (s : ℝ≥0∞) :
    eLpNorm (dilate ρ g) s μ =
      ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) ^ (1 / s).toReal * eLpNorm g s μ := by
  have hmap : Measure.map (ρ • ·) μ = ENNReal.ofReal (|(ρ ^ Module.finrank ℝ G)⁻¹|) • μ :=
    Measure.map_addHaar_smul μ hρ.ne'
  have hg' : AEStronglyMeasurable g (Measure.map (ρ • ·) μ) := by
    rw [hmap]
    exact hg.smul_measure _
  have h := eLpNorm_map_measure (p := s) hg' (measurable_const_smul ρ).aemeasurable
  have hc : ENNReal.ofReal (|(ρ ^ Module.finrank ℝ G)⁻¹|) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, abs_of_pos (by positivity)]
    positivity
  rw [hmap, eLpNorm_smul_measure_of_ne_zero hc g s μ, smul_eq_mul,
    abs_of_pos (by positivity)] at h
  exact h.symm
end Scaling
section Necessity
variable [Nontrivial G]
end Necessity
end YoungConvolution
end Library


/-! ### From `PDE/Background/HarmonicAnalysis/ScaledSchwartzKernel.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution
namespace FourierSchwartz
open _root_.Library.FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierSchwartz
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierInvMultiplierConvolution.lean` -/
namespace Library
open _root_.Library
open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution InnerProductSpace
namespace FourierSchwartz
open _root_.Library.FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierSchwartz
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/BernsteinL2.lean` -/
namespace Library
open _root_.Library
open MeasureTheory
open scoped FourierTransform ENNReal
namespace FourierL2
open _root_.Library.FourierL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierL2
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/ConvolutionL2Fourier.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace Convolution
namespace ConvolutionL2
open _root_.Library.ConvolutionL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end ConvolutionL2
end Library


/-! ### From `PDE/Background/HarmonicAnalysis/FourierMultiplierL2.lean` -/
namespace Library
open _root_.Library
open MeasureTheory
open scoped FourierTransform ENNReal
namespace FourierMultiplierL2
/-- A bounded measurable symbol on `V`. -/
structure BoundedSymbol (V : Type*) [MeasurableSpace V] where
  /-- The symbol. -/
  m : V → ℂ
  /-- `m` is measurable. -/
  measurable : Measurable m
  /-- A uniform bound. -/
  bound : ℝ
  /-- For every `x`, the norm of `m x` is bounded above by `bound`. -/
  norm_le : ∀ x, ‖m x‖ ≤ bound
namespace BoundedSymbol
section basic
variable {V : Type*} [MeasurableSpace V] (s : BoundedSymbol V)
end basic
end BoundedSymbol
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierMultiplierL2
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/FourierPositiveBounded.lean` -/
namespace Library
open _root_.Library
open MeasureTheory FourierTransform Complex Filter Topology
open scoped ENNReal
namespace FourierPositiveBounded
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The inverse Fourier integral only depends on the a.e.-class of the function. -/
theorem fourierInv_congr_ae {F G : V → ℂ} (h : F =ᵐ[volume] G) (x : V) : 𝓕⁻ F x = 𝓕⁻ G x := by
  rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_comp_neg]
  refine Real.fourier_congr_ae ?_ x
  exact (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae_eq_comp h
end FourierPositiveBounded
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/MultiplierComparisonL2.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Real
open scoped FourierTransform ENNReal
namespace FourierMultiplierL2
section constructors
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]
/-- A bounded measurable real-valued symbol, as a `BoundedSymbol`. -/
def BoundedSymbol.ofReal (m : V → ℝ) (hm : Measurable m) (B : ℝ) (hB : ∀ x, |m x| ≤ B) :
    BoundedSymbol V where
  m := fun x => (m x : ℂ)
  measurable := Complex.measurable_ofReal.comp hm
  bound := B
  norm_le := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB x
end constructors
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierMultiplierL2
end Library



/-! ### From `PDE/Background/HarmonicAnalysis/RadialSymmetryFourierInverse.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Metric
open scoped FourierTransform RealInnerProductSpace Pointwise
set_option linter.unusedSectionVars false
namespace RadialFourierRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- `A θ` belongs to `sphere (0 : V) 1`. -/
theorem apply_mem_sphere (A : V ≃ₗᵢ[ℝ] V) (θ : sphere (0 : V) 1) : A θ ∈ sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, A.norm_map]; exact mem_sphere_zero_iff_norm.1 θ.2
/-- The restriction of a linear isometry to the unit sphere, as a map of the sphere. -/
def sphereMap (A : V ≃ₗᵢ[ℝ] V) (θ : sphere (0 : V) 1) : sphere (0 : V) 1 :=
  ⟨A θ, apply_mem_sphere A θ⟩
/-- `sphereMap A` is continuous. -/
theorem continuous_sphereMap (A : V ≃ₗᵢ[ℝ] V) : Continuous (sphereMap A) :=
  (A.continuous.comp continuous_subtype_val).subtype_mk _
/-- The restriction of a linear isometry to the unit sphere, as a measurable equivalence. -/
def sphereEquiv (A : V ≃ₗᵢ[ℝ] V) : sphere (0 : V) 1 ≃ᵐ sphere (0 : V) 1 where
  toFun := sphereMap A
  invFun := sphereMap A.symm
  left_inv θ := Subtype.ext (A.symm_apply_apply θ)
  right_inv θ := Subtype.ext (A.apply_symm_apply θ)
  measurable_toFun := (continuous_sphereMap A).measurable
  measurable_invFun := (continuous_sphereMap A.symm).measurable
/-- `((sphereEquiv A θ : sphere (0 : V) 1) : V)` equals `A θ`. -/
@[simp] theorem sphereEquiv_apply_coe (A : V ≃ₗᵢ[ℝ] V) (θ : sphere (0 : V) 1) :
    ((sphereEquiv A θ : sphere (0 : V) 1) : V) = A θ := rfl
/-- The surface measure `σ = volume.toSphere` is invariant under linear isometries. -/
theorem measurePreserving_sphereEquiv (A : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (sphereEquiv A) (volume : Measure V).toSphere
      (volume : Measure V).toSphere := by
  refine ⟨(sphereEquiv A).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv A).measurable hs,
    Measure.toSphere_apply' _ ((sphereEquiv A).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  rw [← A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, y, ⟨θ, hθ, rfl⟩, rfl⟩
    refine ⟨t, ht, A θ, ⟨sphereEquiv A θ, hθ, rfl⟩, ?_⟩
    show t • A θ = A (t • (θ : V))
    rw [map_smul]
  · rintro ⟨t, ht, y, ⟨θ', hθ', rfl⟩, hx⟩
    refine ⟨t, ht, A.symm θ', ⟨(sphereEquiv A).symm θ', ?_, rfl⟩, ?_⟩
    · show sphereEquiv A ((sphereEquiv A).symm θ') ∈ s
      rw [MeasurableEquiv.apply_symm_apply]; exact hθ'
    · show t • A.symm (θ' : V) = x
      have hx' : t • (θ' : V) = A x := hx
      rw [← A.symm_apply_apply x, ← hx', map_smul]
/-- `∫ θ, g (sphereEquiv A θ) ∂(volume : Measure V).toSphere` is the integral `∫ θ, g θ ∂(volume :
Measure V).toSphere`. -/
theorem integral_sphereEquiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : V ≃ₗᵢ[ℝ] V) (g : sphere (0 : V) 1 → G) :
    ∫ θ, g (sphereEquiv A θ) ∂(volume : Measure V).toSphere =
      ∫ θ, g θ ∂(volume : Measure V).toSphere :=
  (measurePreserving_sphereEquiv A).integral_comp' g
/-- A function invariant under all linear isometries is radial. -/
theorem apply_eq_of_norm_eq {G : Type*} (f : V → G) (hf : ∀ (A : V ≃ₗᵢ[ℝ] V) (x : V), f (A x) = f x)
    {x y : V} (h : ‖x‖ = ‖y‖) : f x = f y := by
  rw [← hf ((ℝ ∙ (x - y))ᗮ.reflection) x, Submodule.reflection_sub h]
/-- `sphereChar ω = ∫_S 𝐞(⟪θ, ω⟫) dσ(θ)`. -/
def sphereChar (ω : V) : ℂ :=
  ∫ θ : sphere (0 : V) 1, ((𝐞 ⟪(θ : V), ω⟫ : Circle) : ℂ) ∂(volume : Measure V).toSphere
/-- `sphereChar (A ω)` equals `sphereChar ω`. -/
theorem sphereChar_linearIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) (ω : V) :
    sphereChar (A ω) = sphereChar ω := by
  unfold sphereChar
  conv_lhs => rw [← integral_sphereEquiv A]
  congr 1
  funext θ
  rw [sphereEquiv_apply_coe, A.inner_map_map]
/-- The norm of `ρ • (u : V)` equals the absolute value of `ρ`. -/
theorem norm_smul_sphere (u : sphere (0 : V) 1) (ρ : ℝ) : ‖ρ • (u : V)‖ = |ρ| := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs]
/-- `sphereChar (ρ • (u : V))` equals `sphereChar (ρ • (u₀ : V))`. -/
theorem sphereChar_smul_eq (u u₀ : sphere (0 : V) 1) (ρ : ℝ) :
    sphereChar (ρ • (u : V)) = sphereChar (ρ • (u₀ : V)) :=
  apply_eq_of_norm_eq _ sphereChar_linearIsometryEquiv
    (by rw [norm_smul_sphere, norm_smul_sphere])
/-- **Fubini**: `∫_S 𝓕⁻g(rθ) dσ(θ) = ∫_V sphereChar(rω) g(ω) dω` for integrable `g`. -/
theorem integral_sphere_fourierInv (g : V → ℂ) (hg : Integrable g) (r : ℝ) :
    ∫ θ : sphere (0 : V) 1, 𝓕⁻ g (r • (θ : V)) ∂(volume : Measure V).toSphere =
      ∫ ω, sphereChar (r • ω) * g ω := by
  have h1 : ∀ θ : sphere (0 : V) 1, 𝓕⁻ g (r • (θ : V)) =
      ∫ ω, ((𝐞 ⟪(θ : V), r • ω⟫ : Circle) : ℂ) * g ω := by
    intro θ
    rw [Real.fourierInv_eq]
    congr 1
    funext ω
    rw [Circle.smul_def, smul_eq_mul, inner_smul_right, inner_smul_right, real_inner_comm]
  simp_rw [h1]
  have hcont : Continuous fun p : sphere (0 : V) 1 × V =>
      ((𝐞 ⟪(p.1 : V), r • p.2⟫ : Circle) : ℂ) := by
    refine continuous_subtype_val.comp (Real.continuous_fourierChar.comp ?_)
    exact (continuous_subtype_val.comp continuous_fst).inner (continuous_const.smul continuous_snd)
  have hint : Integrable (Function.uncurry fun (θ : sphere (0 : V) 1) (ω : V) =>
      ((𝐞 ⟪(θ : V), r • ω⟫ : Circle) : ℂ) * g ω)
      ((volume : Measure V).toSphere.prod volume) := by
    refine Integrable.mono' (hg.norm.comp_snd (volume : Measure V).toSphere)
      (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    obtain ⟨θ, ω⟩ := p
    rw [Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, one_mul]
  rw [integral_integral_swap hint]
  unfold sphereChar
  congr 1
  funext ω
  rw [← integral_mul_const]
variable [Nontrivial V]
end RadialFourierRef
end Library

/-! ### From `PDE/Basics/Laplace/HarmonicReflectionSymmetry.lean` -/
namespace Library
open _root_.Library
open Set InnerProductSpace Laplacian Filter Topology
open scoped RealInnerProductSpace
namespace Laplace
open _root_.Library.Laplace
section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end Isometry
section Euclidean
open Heat
/-- The reflection `x_i ↦ -x_i` of `ℝⁿ` across the coordinate hyperplane `{x_i = 0}`, as a linear
isometry (Mathlib's `Submodule.reflection` in the orthogonal complement of `e_i`). -/
noncomputable def coordReflection {n : ℕ} (i : Fin n) : E n ≃ₗᵢ[ℝ] E n :=
  (ℝ ∙ (EuclideanSpace.single i (1 : ℝ)))ᗮ.reflection
/-- `coordReflection i p` equals `p - (2 * p i) • EuclideanSpace.single i (1 : ℝ)`. -/
theorem coordReflection_apply {n : ℕ} (i : Fin n) (p : E n) :
    coordReflection i p = p - (2 * p i) • EuclideanSpace.single i (1 : ℝ) := by
  have he : ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ = 1 := by simp [PiLp.norm_single]
  simp only [coordReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, he, RCLike.ofReal_one, one_pow, div_one]
  rw [EuclideanSpace.inner_single_left]
  simp only [RCLike.conj_to_real, one_mul]
  rw [two_nsmul, two_mul, add_smul, sub_eq_add_neg, neg_add, ← add_smul]
  abel
/-- `coordReflection i p i` equals `-(p i)`. -/
@[simp] theorem coordReflection_apply_same {n : ℕ} (i : Fin n) (p : E n) :
    coordReflection i p i = -(p i) := by
  rw [coordReflection_apply]
  simp
  ring
/-- If `j ≠ i`, then `coordReflection i p j` equals `p j`. -/
@[simp] theorem coordReflection_apply_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (p : E n) :
    coordReflection i p j = p j := by
  rw [coordReflection_apply]
  simp [h]
end Euclidean
end Laplace
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/QuarticKernelSphericalMeans.lean` -/
namespace Library
open _root_.Library
open MeasureTheory Set Metric
open scoped FourierTransform ContDiff RealInnerProductSpace
set_option linter.unusedSectionVars false
namespace QuarticSymbolRef
variable {n : ℕ}
end QuarticSymbolRef
namespace AnnularCutoff
open _root_.Library.AnnularCutoff
variable {n : ℕ} {η : ℝ → ℝ}
/-- The radial profile of the cutoff: `Ψ_ε(w) = cutoffProfile η ε ‖w‖`. -/
def cutoffProfile (η : ℝ → ℝ) (ε t : ℝ) : ℂ := ((η (t / ε) * η (1 / (ε * t)) : ℝ) : ℂ)
/-- `(fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) : ℂ))` is given pointwise by `fun w
=> cutoffProfile η ε ‖w‖`. -/
theorem ofReal_cutoff_eq (ε : ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) : ℂ)) =
      fun w => cutoffProfile η ε ‖w‖ := rfl
/-- `(fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ))` is given pointwise by
`fun w => cutoffProfile η ε ‖w‖ * ((g w : ℝ) : ℂ)`. -/
theorem ofReal_cutoff_mul_eq (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ)) =
      fun w => cutoffProfile η ε ‖w‖ * ((g w : ℝ) : ℂ) := by
  funext w; rw [Complex.ofReal_mul]; rfl
end AnnularCutoff
end Library



end

end GraduateBatchB273
