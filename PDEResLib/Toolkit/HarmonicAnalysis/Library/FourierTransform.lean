import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Data.Int.Log
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PDEResLib.Toolkit.MeasureTheory.Library.LpInequalities

/-! ## L115: The Fourier transform on ℝⁿ: L¹/L² bounds, Plancherel for convolutions, Schwartz derivatives, decay and derivative bounds -/

/-! ### The Fourier transform of integrable functions: bounds and duality

Ported from `PDE/HarmonicAnalysis/FourierL2Integrable.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace FourierL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(innerₗ V).flip` equals `innerₗ V`. -/
lemma innerₗ_flip : (innerₗ V).flip = innerₗ V := by
  ext v w
  simp

/-- `𝓕 f w` is the vector Fourier integral with the bilinear form `⟪·,·⟫`. -/
lemma fourier_eq_vectorFourier (f : V → ℂ) (w : V) :
    𝓕 f w = VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) f w := rfl

/-- Fubini for the Fourier integral: `∫ (𝓕φ) F = ∫ φ (𝓕F)` for integrable `φ, F`. -/
theorem integral_fourier_mul_eq {φ F : V → ℂ} (hφ : Integrable φ) (hF : Integrable F) :
    ∫ x, 𝓕 φ x * F x = ∫ ξ, φ ξ * 𝓕 F ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume)
    (ν := volume) (L := innerₗ V) Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) hφ hF
  rw [innerₗ_flip] at h
  simpa only [smul_eq_mul, fourier_eq_vectorFourier] using h

/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {F : V → ℂ} (hF : Integrable F) : Continuous (𝓕 F) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp only [innerₗ_apply_apply]; fun_prop) hF

/-- `‖𝓕 F x‖ ≤ ∫ ‖F‖`. -/
theorem norm_fourier_le (F : V → ℂ) (x : V) : ‖𝓕 F x‖ ≤ ∫ ξ, ‖F ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- `‖𝓕⁻ F x‖ ≤ ∫ ‖F‖`. -/
theorem norm_fourierInv_le (F : V → ℂ) (x : V) : ‖𝓕⁻ F x‖ ≤ ∫ ξ, ‖F ξ‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

end FourierL2
end

end Library

/-! ### Convolution and the L² Fourier transform

Ported from `PDE/HarmonicAnalysis/ConvolutionL2Fourier.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace Convolution
noncomputable section
namespace ConvolutionL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The pointwise convolution `(f ⋆ g)(x) = ∫ f(x − y) g(y) dy`. -/
def conv (f g : V → ℂ) (x : V) : ℂ := ∫ y, f (x - y) * g y

/-- The `L²` Fourier transform of `f ∈ L²(V)`, as a function. -/
abbrev ftL2 (f : Lp ℂ 2 (volume : Measure V)) : V → ℂ :=
  ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ)

/-- `(fun y : V => x - y)` pushes `volume` forward to `volume`. -/
theorem measurePreserving_sub_left (x : V) :
    MeasurePreserving (fun y : V => x - y) volume volume :=
  Measure.measurePreserving_sub_left volume x

/-- The $L^2$ seminorm of `f` for `volume` equals `(∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)`. -/
theorem eLpNorm_two_eq {f : V → ℂ} :
    PDEResLib.eLpNormWithoutMeasurability f 2 volume = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- The (L^2) lower-integral formula for an a.e. strongly measurable function. -/
theorem eLpNorm_two_eq_of_aestronglyMeasurable {f : V → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  (PDEResLib.eLpNormWithoutMeasurability_eq hf).symm.trans eLpNorm_two_eq

/-- [tbnode: ref:166d5f20214d46ecb7062c38] **Plancherel**: the `L²` Fourier transform is an
isometry of `L²(V)`, `‖𝓕a‖_{L²} = ‖a‖_{L²}` (extended norms).
Reference: `ConvolutionL2.enorm_fourier_Lp`
(`PDE/Background/HarmonicAnalysis/ConvolutionL2Fourier.lean`, lines 209–211). -/
theorem enorm_fourier_Lp (a : Lp ℂ 2 (volume : Measure V)) :
    ‖(𝓕 a : Lp ℂ 2 (volume : Measure V))‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

/-- The extended norm of `(𝓕⁻ a : Lp ℂ 2 (volume : Measure V))` equals the extended norm of `a`.
-/
theorem enorm_fourierInv_Lp (a : Lp ℂ 2 (volume : Measure V)) :
    ‖(𝓕⁻ a : Lp ℂ 2 (volume : Measure V))‖ₑ = ‖a‖ₑ := by
  have h : (𝓕 (𝓕⁻ a : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V)) = a :=
    FourierTransform.fourier_fourierInv_eq a
  conv_rhs => rw [← h]
  rw [enorm_fourier_Lp]

/-- If `H ∈ L¹` and `𝓕⁻H ∈ L²`, then the `L²` Fourier transform of `𝓕⁻H` is `H` a.e. -/
theorem fourier_toLp_fourierInv_ae_eq {H : V → ℂ} (hH : Integrable H) (hu : MemLp (𝓕⁻ H) 2) :
    ftL2 (hu.toLp (𝓕⁻ H)) =ᵐ[volume] H := by
  set ul : Lp ℂ 2 (volume : Measure V) := hu.toLp (𝓕⁻ H) with hul
  refine FourierL2.ae_eq_of_integral_schwartz_mul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hH.locallyIntegrable fun ψ => ?_
  have h1 : ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) ψ =
      ∫ x, ψ x • ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ ψ
  have h2 : ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) = 𝓕 (ul : 𝓢'(V, ℂ)) :=
    (Lp.fourier_toTemperedDistribution_eq ul).symm
  have h3 : (𝓕 (ul : 𝓢'(V, ℂ))) ψ = (ul : 𝓢'(V, ℂ)) (𝓕 ψ) := rfl
  have h4 : (ul : 𝓢'(V, ℂ)) (𝓕 ψ) = ∫ x, (𝓕 ψ : 𝓢(V, ℂ)) x • (ul : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  simp only [smul_eq_mul] at h1 h4
  have h5 : ∫ x, (𝓕 ψ : 𝓢(V, ℂ)) x * (ul : V → ℂ) x =
      ∫ x, 𝓕 (ψ : V → ℂ) x * 𝓕⁻ H x := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have h6 : ∫ x, 𝓕 (ψ : V → ℂ) x * 𝓕⁻ H x = ∫ x, ψ x * H x := by
    have hint : Integrable (𝓕 (ψ : V → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ : 𝓢(V, ℂ)).integrable
    rw [← FourierL2.integral_fourierInv_mul_eq hint hH]
    congr 1
    funext x
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  change ∫ x, ψ x * ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x = ∫ x, ψ x * H x
  rw [← h1, h2, h3, h4, h5, h6]

/-- **Plancherel in the extended sense**: for `H ∈ L¹(V)`, `‖𝓕⁻ H‖_{L²} = ‖H‖_{L²}` in `ℝ≥0∞`
(both sides may be `∞`). -/
theorem eLpNorm_fourierInv_eq_of_integrable {H : V → ℂ} (hH : Integrable H) :
    eLpNorm (𝓕⁻ H) 2 volume = eLpNorm H 2 volume := by
  by_cases hH2 : MemLp H 2
  · set Hl : Lp ℂ 2 (volume : Measure V) := hH2.toLp H with hHl
    have hHli : Integrable (Hl : V → ℂ) := hH.congr hH2.coeFn_toLp.symm
    have h1 := FourierL2.coeFn_fourierInv_ae_eq Hl hHli
    have h2 : 𝓕⁻ (Hl : V → ℂ) = 𝓕⁻ H := by
      funext w
      simp only [Real.fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hH2.coeFn_toLp] with v hv
      rw [hv]
    rw [h2] at h1
    rw [← eLpNorm_congr_ae h1, ← Lp.enorm_def, enorm_fourierInv_Lp, Lp.enorm_def,
      eLpNorm_congr_ae hH2.coeFn_toLp]
  · have hHT : eLpNorm H 2 volume = ⊤ := by
      by_contra h
      exact hH2 (lt_top_iff_ne_top.mpr h)
    rw [hHT]
    by_contra h
    have hu : MemLp (𝓕⁻ H) 2 :=
      lt_top_iff_ne_top.mpr h
    exact hH2 ((Lp.memLp _).ae_eq (fourier_toLp_fourierInv_ae_eq hH hu))

end ConvolutionL2
end

end Library

/-! ### Derivatives of Schwartz functions under the Fourier transform

Ported from `PDE/HarmonicAnalysis/FourierTransformSchwartz.lean` (reference snapshot). -/

namespace Library
open RefRoot

open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate
noncomputable section
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Iterated directional derivative along a list of directions:
`listDeriv [v₁, …, vₙ] f = ∂_{v₁} ⋯ ∂_{vₙ} f`. -/
def listDeriv : List V → 𝓢(V, E) → 𝓢(V, E)
  | [], f => f
  | v :: L, f => ∂_{v} (listDeriv L f)

/-- `listDeriv ([] : List V) f` equals `f`. -/
@[simp] lemma listDeriv_nil (f : 𝓢(V, E)) : listDeriv ([] : List V) f = f := rfl

/-- `listDeriv (v :: L) f` equals `∂_{v} (listDeriv L f)`. -/
@[simp] lemma listDeriv_cons (v : V) (L : List V) (f : 𝓢(V, E)) :
    listDeriv (v :: L) f = ∂_{v} (listDeriv L f) := rfl

/-- Bridge to the elementary definition of partial derivatives: as a plain function,
`listDeriv [v₁, …, vₙ] f` is `g ↦ (x ↦ fderiv ℝ g x v)` folded over the list, i.e.
`x ↦ fderiv ℝ (fderiv ℝ (⋯) · v₂) x v₁`. -/
theorem listDeriv_coe (L : List V) (f : 𝓢(V, E)) :
    ⇑(listDeriv L f) = L.foldr (fun v (h : V → E) x => fderiv ℝ h x v) ⇑f := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [listDeriv_cons, List.foldr_cons, ← ih]
    funext x
    exact lineDerivOp_apply_eq_fderiv v (listDeriv L f) x

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- `𝓕(∂_m f)(ξ) = 2πi ⟪ξ, m⟫ 𝓕f(ξ)`. -/
theorem fourier_lineDerivOp_apply (f : 𝓢(V, E)) (m ξ : V) :
    𝓕 (∂_{m} f) ξ = (2 * π * Complex.I * (⟪ξ, m⟫ : ℝ)) • 𝓕 f ξ := by
  have h := congrFun (congrArg (fun g : 𝓢(V, E) => (g : V → E)) (fourier_lineDerivOp_eq f m)) ξ
  simp only [smul_apply] at h
  rw [h, smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left m), ← Complex.coe_smul,
    smul_smul]

/-- `𝓕(∂_{v₁}⋯∂_{vₙ} f)(ξ) = ∏ⱼ (2πi⟪ξ, vⱼ⟫) · 𝓕f(ξ)`. -/
theorem fourier_listDeriv_apply (L : List V) (f : 𝓢(V, E)) (ξ : V) :
    𝓕 (listDeriv L f) ξ = (L.map fun v => 2 * π * Complex.I * (⟪ξ, v⟫ : ℝ)).prod • 𝓕 f ξ := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [listDeriv_cons, fourier_lineDerivOp_apply, ih, List.map_cons, List.prod_cons, smul_smul]

section EuclideanSpace
variable {d : ℕ}
/-- The `j`-th standard basis vector of `ℝᵈ`. -/
abbrev stdBasis (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)

/-- `⟪ξ, stdBasis j⟫` equals `ξ j`. -/
lemma inner_stdBasis (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ⟪ξ, stdBasis j⟫ = ξ j := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

end EuclideanSpace
end FourierSchwartz
end

end Library

/-! ### Decay of the Fourier transform from top-order derivatives

Ported from `PDE/HarmonicAnalysis/FourierDecayTopOrder.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Real
open scoped FourierTransform ContDiff
noncomputable section
namespace FourierDecayTopOrder
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The diagonal value `fourierPowSMulRight (−innerSL ℝ) g w N (w, …, w) = (−2πi)^N (−‖w‖²)^N g w`. -/
theorem fourierPowSMulRight_neg_innerSL_apply_diag (g : V → E) (w : V) (N : ℕ) :
    VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N (fun _ => w) =
      (-(2 * π * Complex.I)) ^ N • ((-(‖w‖ ^ 2 : ℝ)) ^ N • g w) := by
  rw [VectorFourier.fourierPowSMulRight_apply]
  congr 2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  show -(innerSL ℝ w w) = _
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(2π)^N ‖w‖^N ‖g w‖ ≤ ‖fourierPowSMulRight (−innerSL ℝ) g w N‖`. -/
theorem pow_mul_norm_le_norm_fourierPowSMulRight (g : V → E) (w : V) (N : ℕ) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖g w‖ ≤
      ‖VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N‖ := by
  have h := ContinuousMultilinearMap.le_opNorm
    (VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N) (fun _ => w)
  rw [fourierPowSMulRight_neg_innerSL_apply_diag, norm_smul, norm_smul, norm_pow, norm_pow,
    norm_neg, norm_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h2pi : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2pi, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2)] at h
  rcases eq_or_ne w 0 with rfl | hw
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using h
    · rw [norm_zero, zero_pow hN.ne', mul_zero, zero_mul]
      exact norm_nonneg _
  · have hpos : 0 < ‖w‖ ^ N := pow_pos (norm_pos_iff.mpr hw) N
    have h' : (2 * π) ^ N * ‖w‖ ^ N * ‖g w‖ * ‖w‖ ^ N ≤
        ‖VectorFourier.fourierPowSMulRight (-innerSL ℝ) g w N‖ * ‖w‖ ^ N := by
      calc (2 * π) ^ N * ‖w‖ ^ N * ‖g w‖ * ‖w‖ ^ N
          = (2 * π) ^ N * ((‖w‖ ^ 2) ^ N * ‖g w‖) := by ring
        _ ≤ _ := h
    exact le_of_mul_le_mul_right h' hpos

/-- **Top-order Fourier decay**: `(2π)^N ‖w‖^N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖` for `f ∈ C^N` with integrable
derivatives of order `≤ N`. -/
theorem pow_mul_norm_fourier_le {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖𝓕 f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  have h1 := Real.fourier_iteratedFDeriv (N := (N : ℕ∞)) (by exact_mod_cast hf)
    (fun n hn => h'f n (by exact_mod_cast hn)) (n := N) le_rfl
  have h2 : ‖𝓕 (iteratedFDeriv ℝ N f) w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h1] at h2
  exact (pow_mul_norm_le_norm_fourierPowSMulRight (𝓕 f) w N).trans h2

/-- Top-order decay for the inverse transform. -/
theorem pow_mul_norm_fourierInv_le {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π) ^ N * ‖w‖ ^ N * ‖𝓕⁻ f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  have := pow_mul_norm_fourier_le hf h'f (-w)
  rwa [norm_neg] at this

/-- `‖w‖^N ‖𝓕⁻ f w‖ ≤ ∫ ‖D^N f‖` (the factor `(2π)^N ≥ 1` dropped). -/
theorem pow_mul_norm_fourierInv_le' {f : V → E} {N : ℕ} (hf : ContDiff ℝ N f)
    (h'f : ∀ n : ℕ, n ≤ N → Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    ‖w‖ ^ N * ‖𝓕⁻ f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  refine le_trans ?_ (pow_mul_norm_fourierInv_le hf h'f w)
  have h1 : (1 : ℝ) ≤ (2 * π) ^ N := one_le_pow₀ (by linarith [Real.two_le_pi])
  have h0 : 0 ≤ ‖w‖ ^ N * ‖𝓕⁻ f w‖ := by positivity
  rw [mul_assoc]
  exact le_mul_of_one_le_left h0 h1

end FourierDecayTopOrder
end

end Library

/-! ### Bounds on iterated derivatives of Fourier transforms

Ported from `PDE/HarmonicAnalysis/FourierIteratedDerivBound.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory FourierTransform Real
open scoped ContDiff
noncomputable section
namespace FourierIteratedDerivBound
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖(−2πi⟪v,·⟫)ⁿ • F v‖ ≤ (2π)ⁿ ‖v‖ⁿ ‖F v‖` (the operator norm of `innerSL ℝ` is `≤ 1`). -/
theorem norm_fourierPowSMulRight_innerSL_le (F : V → E) (v : V) (n : ℕ) :
    ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) F v n‖ ≤ (2 * π) ^ n * (‖v‖ ^ n * ‖F v‖) := by
  refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) F v n).trans ?_
  have h1 : 2 * π * ‖innerSL ℝ (E := V)‖ ≤ 2 * π := by
    have := norm_innerSL_le (𝕜 := ℝ) (E := V)
    nlinarith [Real.pi_pos]
  have h2 : (2 * π * ‖innerSL ℝ (E := V)‖) ^ n ≤ (2 * π) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- **Bounded derivatives of a Fourier transform.** If `‖v‖ᵏ ‖F v‖ ∈ L¹` for all `k ≤ n`, then
`‖Dⁿ(𝓕F)(x)‖ ≤ (2π)ⁿ ∫ ‖v‖ⁿ ‖F v‖ dv` for every `x`. -/
theorem norm_iteratedFDeriv_fourier_le {F : V → E} (hF : AEStronglyMeasurable F)
    {n : ℕ} (hmom : ∀ k : ℕ, k ≤ n → Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) (x : V) :
    ‖iteratedFDeriv ℝ n (𝓕 F) x‖ ≤ (2 * π) ^ n * ∫ v, ‖v‖ ^ n * ‖F v‖ := by
  have hmom' : ∀ k : ℕ, (k : ℕ∞) ≤ (n : ℕ∞) → Integrable (fun v => ‖v‖ ^ k * ‖F v‖) :=
    fun k hk => hmom k (by exact_mod_cast hk)
  rw [Real.iteratedFDeriv_fourier (N := (n : ℕ∞)) hmom' hF le_rfl]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
    ((hmom n le_rfl).const_mul _) (Filter.Eventually.of_forall fun v => ?_)
  exact norm_fourierPowSMulRight_innerSL_le F v n

omit [NormedSpace ℂ E] in
/-- Moments of `F ∘ neg` are moments of `F`. -/
theorem integrable_pow_mul_norm_comp_neg {F : V → E} {k : ℕ}
    (h : Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) :
    Integrable (fun v => ‖v‖ ^ k * ‖F (-v)‖) := by
  have := h.comp_neg
  simpa only [norm_neg] using this

/-- **Bounded derivatives of an inverse Fourier transform.** If `‖v‖ᵏ ‖F v‖ ∈ L¹` for all
`k ≤ n`, then `‖Dⁿ(𝓕⁻F)(x)‖ ≤ (2π)ⁿ ∫ ‖v‖ⁿ ‖F v‖ dv` for every `x`. -/
theorem norm_iteratedFDeriv_fourierInv_le {F : V → E} (hF : AEStronglyMeasurable F)
    {n : ℕ} (hmom : ∀ k : ℕ, k ≤ n → Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) (x : V) :
    ‖iteratedFDeriv ℝ n (𝓕⁻ F) x‖ ≤ (2 * π) ^ n * ∫ v, ‖v‖ ^ n * ‖F v‖ := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have hF' : AEStronglyMeasurable (fun v => F (-v)) :=
    hF.comp_measurePreserving (Measure.measurePreserving_neg _)
  have h := norm_iteratedFDeriv_fourier_le hF'
    (fun k hk => integrable_pow_mul_norm_comp_neg (hmom k hk)) x
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ∫ v, ‖v‖ ^ n * ‖F (-v)‖ = ∫ v, ‖-v‖ ^ n * ‖F (-v)‖ := by
    simp only [norm_neg]
  rw [this, integral_neg_eq_self (fun v => ‖v‖ ^ n * ‖F v‖)]

end FourierIteratedDerivBound
end

end Library

/-! ### Integrability of iterated derivatives

Ported from `PDE/HarmonicAnalysis/FourierL1KernelBound.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory SchwartzMap Real
open scoped FourierTransform ENNReal
noncomputable section
namespace FourierL1Kernel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- `‖D^j m‖` is integrable for a Schwartz function `m`. -/
theorem integrable_norm_iteratedFDeriv (m : 𝓢(V, ℂ)) (j : ℕ) :
    Integrable (fun v => ‖iteratedFDeriv ℝ j (m : V → ℂ) v‖) volume := by
  have h := integrable_pow_mul_iteratedFDeriv volume m 0 j
  simpa only [pow_zero, one_mul] using h

end FourierL1Kernel
end

end Library

/-! ### Plancherel identities

Ported from `PDE/HarmonicAnalysis/LittlewoodPaleySquareL2.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution
noncomputable section
namespace LittlewoodPaleySquare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- **Plancherel on `L¹`**: `‖𝓕 H‖₂ = ‖H‖₂` (in `ℝ≥0∞`) for integrable `H`. -/
theorem eLpNorm_fourier_eq_of_integrable {H : V → ℂ} (hH : Integrable H) :
    eLpNorm (𝓕 H) 2 volume = eLpNorm H 2 volume := by
  have hneg : MeasurePreserving (fun x : V => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hG : Integrable (fun x : V => H (-x)) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hH).comp_measurePreserving hneg)
  have e : 𝓕 H = 𝓕⁻ (fun x : V => H (-x)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext x
    rw [neg_neg]
  rw [e, ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable hG]
  exact eLpNorm_comp_measurePreserving hH.aestronglyMeasurable hneg

/-- `∫ ‖g‖² = ∫ ‖𝓕 g‖²` for integrable `g`, as an identity of lower Lebesgue integrals. -/
theorem lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq {H : V → ℂ} (hH : Integrable H) :
    ∫⁻ x, ‖H x‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2 := by
  have h := eLpNorm_fourier_eq_of_integrable hH
  rw [ConvolutionL2.eLpNorm_two_eq_of_aestronglyMeasurable
      (FourierL2.continuous_fourier_of_integrable hH).aestronglyMeasurable,
    ConvolutionL2.eLpNorm_two_eq_of_aestronglyMeasurable hH.aestronglyMeasurable] at h
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  have := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) h
  simp only [h2] at this
  simp only [ENNReal.rpow_two] at this
  exact this.symm

end LittlewoodPaleySquare
end

end Library

/-! ### The unnormalized Fourier transform `f̂(ξ) = ∫ e^{−i⟪x,ξ⟫} f(x) dx`

The PDE-text convention, with its exit to Mathlib's `𝓕`. Adapted from the reference snapshot
`PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`. -/

namespace Library

section
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **unnormalized Fourier transform** `f̂(ξ) = ∫ e^{−i⟪x,ξ⟫} f(x) dx` (the convention of
Evans/John-type PDE texts without the `(2π)^{−n/2}` factor). Encoding: a plain function of
`ξ` given by the Bochner integral, so that it applies to any `f` (meaningful for `f ∈ L¹`); the
exit to Mathlib's `𝓕` is `unnormalizedFT_eq_fourier`.
Reference: `FourierSchwartz.unnormalizedFT`
(`PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`). -/
noncomputable def unnormalizedFT (f : V → E) (ξ : V) : E :=
  ∫ x, Complex.exp (-(((⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I)) • f x

end FourierL2
end

end Library

namespace Library

section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **unitary Fourier transform** `f̂(ξ) = (2π)^{−d/2} ∫ e^{−i⟪x,ξ⟫} f(x) dx`, `d = dim V`
(the convention of Folland/Stein-type texts: unitary on `L²`, `(Dᵅf)^ = (iξ)ᵅ f̂`).
Encoding: a plain function of `ξ`, the Library's `FourierL2.unnormalizedFT` scaled by
`(2π)^{−d/2}`, so it applies to any `f` (meaningful for `f ∈ L¹`); explicit formula on `ℝᵈ`:
`unitaryFT_apply_euclidean`; for Schwartz `f` it is the value of `unitaryS f`.
Reference: `FourierSchwartz.unitaryFT` (`PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`). -/
def unitaryFT (f : V → E) (ξ : V) : E :=
  ((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) • FourierL2.unnormalizedFT f ξ

/-- The unitary Fourier transform of a Schwartz function as a Schwartz function:
`(2π)^{−d/2} (𝓕f)((2π)⁻¹ ·)` with Mathlib's `𝓕` on `𝓢(V, E)`; its values are `unitaryFT f`
(`unitaryS_apply`). Needed to differentiate `f̂` as a Schwartz function (`monomialDeriv_unitaryS_apply`).
Reference: `FourierSchwartz.unitaryS` (`PDE/Background/HarmonicAnalysis/FourierTransformSchwartz.lean`). -/
def unitaryS [CompleteSpace E] (f : 𝓢(V, E)) : 𝓢(V, E) :=
  ((((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ)) •
    compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.smulOfNeZero ℝ V (2 * π)⁻¹ (by positivity)).toContinuousLinearEquiv (𝓕 f)

section EuclideanSpace

variable {d : ℕ}

end EuclideanSpace

end FourierSchwartz

end

end

end Library

namespace Library

section
open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The `L²` Fourier transform of an integrable `L²` function is the Fourier integral**, almost
everywhere: for `F ∈ L¹ ∩ L²(V)`, `𝓕F = ∫ e^{−2πi⟨x,·⟩} F(x) dx` a.e.
The `𝓕` twin of the Library's `Library.FourierL2.coeFn_fourierInv_ae_eq`
(`Library/Domains/SmoothDomains.lean`), which covers only `𝓕⁻`.
Reuse rationale: fills an ambient Mathlib/Library gap — the exit from the `L²` transform
`fourierFn F` to the Fourier integral of an integrable representative, needed whenever an
`Hˢ`/`L²` statement is evaluated on Schwartz or `L¹ ∩ L²` functions (e.g.
`FourierSobolevL2.unitaryFourierL2_ae_eq_unitaryFT`).
[uses: Library.FourierL2.coeFn_fourierInv_ae_eq, Library.FourierL2.ae_eq_of_integral_schwartz_mul_eq,
Library.FourierL2.integral_fourier_mul_eq] -/
theorem coeFn_fourier_ae_eq (F : Lp ℂ 2 (volume : Measure V)) (hF : Integrable (F : V → ℂ)) :
    ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 (F : V → ℂ) := by
  refine ae_eq_of_integral_schwartz_mul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourier_of_integrable hF).locallyIntegrable fun φ => ?_
  have h1 : ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) φ =
      ∫ x, φ x • ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ φ
  have h2 : ((𝓕 F : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) = 𝓕 (F : 𝓢'(V, ℂ)) :=
    (Lp.fourier_toTemperedDistribution_eq F).symm
  have h3 : (𝓕 (F : 𝓢'(V, ℂ))) φ = (F : 𝓢'(V, ℂ)) (𝓕 φ) := rfl
  have h4 : (F : 𝓢'(V, ℂ)) (𝓕 φ) = ∫ x, (𝓕 φ : 𝓢(V, ℂ)) x • (F : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  simp only [smul_eq_mul] at h1 h4
  rw [← h1, h2, h3, h4, fourier_coe]
  exact integral_fourier_mul_eq φ.integrable hF

/-- [tbnode: ref:ad8201162e882d5010d85772] **Fourier inversion for Schwartz functions**, pointwise
and at the level of plain functions: `φ = 𝓕⁻(𝓕φ)` (Mathlib's `e^{−2πi⟨x,ξ⟩}` integrals).
Reference: `HsMultiplication.schwartz_eq_fourierInv_fourier`
(`PDE/FunctionSpaces/SobolevSpace/HsMultiplicationBounded.lean`, lines 408–410). -/
theorem schwartz_eq_fourierInv_fourier (φ : 𝓢(V, ℂ)) :
    (φ : V → ℂ) = 𝓕⁻ (𝓕 (φ : V → ℂ)) := by
  rw [← fourier_coe, ← fourierInv_coe, FourierPair.fourierInv_fourier_eq]

end FourierL2

namespace FourierSchwartz

open Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end FourierSchwartz

namespace TemperedFourier

open Real FourierSchwartz
open scoped LineDeriv

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open MeasureTheory

end TemperedFourier

end

end

end Library

namespace Library

section
open MeasureTheory
open scoped FourierTransform ENNReal SchwartzMap

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierL2
end

end Library

/-! ### The Fourier transform of the Laplacian of a compactly supported `C²` function

Ported from `PDE/Background/HarmonicAnalysis/FourierLaplacianCompactSupport.lean` (reference
snapshot); the Schwartz-class form is `Library.FourierSchwartz.fourier_laplacian_apply`. -/

namespace Library

section
open MeasureTheory FourierTransform Real InnerProductSpace
open scoped RealInnerProductSpace Laplacian

namespace FourierCompactSupport

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierCompactSupport

end

end Library

/-! ### Riemann–Lebesgue lemma for the inverse Fourier transform -/

namespace Library

section
open MeasureTheory Filter Topology FourierTransform

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierL2

end

end Library

namespace Library


section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform

namespace FourierSchwartz

end FourierSchwartz

end

end Library

namespace Library

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

end Library

namespace Library

open MeasureTheory Set Real
open scoped FourierTransform ENNReal SchwartzMap

namespace TemperedFourier

end TemperedFourier

end Library

/-!
### Fourier rules for constant-coefficient evolution equations

The one-dimensional oscillatory Gaussian integral and the transform of a diagonal Gaussian;
differentiation of `t ↦ 𝓕(U t)(ξ)` under a local domination and Fourier uniqueness; the
directional-derivative, Laplacian and second-derivative rules; inversion in the unnormalized
convention and the convolution theorem in the unitary convention.
-/

namespace Library

section
open MeasureTheory Filter Topology Set
open scoped FourierTransform RealInnerProductSpace Laplacian Convolution

namespace FourierSchwartz

end FourierSchwartz

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end FourierL2

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz

end

end Library

/-! ### The `L²` convolution inequality `‖f ⋆ g‖₂² ≤ ‖f ⋆ f‖₂ ‖g ⋆ g‖₂`

Adapted from the reference snapshot `PDE/Background/HarmonicAnalysis/ConvolutionL2MemLp.lean`. -/

namespace Library

open MeasureTheory FourierTransform
open scoped ENNReal RealInnerProductSpace SchwartzMap Convolution

noncomputable section

namespace ConvolutionL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end ConvolutionL2

end

end Library

namespace Library

section
open MeasureTheory SchwartzMap
open scoped FourierTransform

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace FourierSchwartz

end FourierSchwartz

end

end

end Library

namespace Library

section
open MeasureTheory FourierTransform Real
open scoped ContDiff

namespace FourierIteratedDerivBound

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end FourierIteratedDerivBound

end

end Library

/-! ### Fourier inversion and `Lˢ` bounds on Schwartz functions, continuity of `𝓕⁻` on `L¹`,
the Fourier transform of a multi-index derivative (Mathlib's convention) -/

namespace Library

section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution RealInnerProductSpace ContDiff

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section EuclideanSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end EuclideanSpace

end FourierSchwartz

end

end

end Library

namespace Library
open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform ENNReal Convolution InnerProductSpace
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end FourierSchwartz
end Library

namespace Library

section
open MeasureTheory Real
open scoped FourierTransform ContDiff

namespace FourierDecayTopOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierDecayTopOrder

end

end Library

namespace Library

open MeasureTheory Set
open scoped FourierTransform SchwartzMap

end Library

namespace Library

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace FourierL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierL2

namespace FourierSchwartz

open Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSchwartz

end Library

/-!
### Function-level derivative rules and Plancherel for Schwartz functions; the transform on the line

Function-level spellings (`𝓕 (fun x => fderiv ℝ f x m)`, Mathlib's function Laplacian `Δ ⇑f`) of
the Schwartz-level derivative rules `Library.FourierSchwartz.fourier_lineDerivOp_apply` and
`Library.FourierSchwartz.fourier_laplacian_apply` (`Library/Domains/SmoothDomains.lean`), Fourier
inversion as functions, the gradient form of Plancherel, and one-dimensional facts in the
unnormalized and unitary conventions (`Library.FourierL2.unnormalizedFT`,
`Library.FourierSchwartz.unitaryFT`).
-/

namespace Library

section FunctionLevelFourier

open MeasureTheory SchwartzMap Set
open scoped FourierTransform RealInnerProductSpace Laplacian ContDiff ENNReal Convolution

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- [tbnode: ref:91613d19019381944b815ca8] **Fourier inversion for Schwartz functions**, as
functions: `𝓕⁻(𝓕ψ) = ψ` for `ψ ∈ 𝓢(V, ℂ)`.
Tag carrier: the symmetric form of `Library.FourierL2.schwartz_eq_fourierInv_fourier`.
Reference: `TemperedFourierInversion.fourierInv_fourier_schwartz`
(`PDE/Background/HarmonicAnalysis/FourierInversionTempered.lean`, lines 63–64).
[uses: Library.FourierL2.schwartz_eq_fourierInv_fourier] -/
theorem fourierInv_fourier_coe (ψ : 𝓢(V, ℂ)) : 𝓕⁻ (𝓕 (ψ : V → ℂ)) = ψ :=
  (Library.FourierL2.schwartz_eq_fourierInv_fourier ψ).symm

end FourierSchwartz

namespace FourierL2

end FourierL2

end

end FunctionLevelFourier

end Library

/-!
### Joint smoothness of half-wave Fourier integrals `(x, t) ↦ ∫ e^{2πi(⟪ξ,x⟫ + c t|ξ|)} h(ξ) dξ`

The phase `⟪ξ, x⟫ + c‖ξ‖t` is not bilinear in `(ξ, (x, t))`, but it is the bilinear pairing
`⟪ξ, x⟫ + r t` on `V × ℝ` evaluated on the cone `r = c‖ξ‖`; pushing `h dξ` forward under the cone
map `ξ ↦ (ξ, c‖ξ‖)` turns the half-wave integral into a Fourier integral on `V × ℝ`, smooth by
Mathlib's `VectorFourier.contDiff_fourierIntegral` once all moments `∫ ‖ξ‖ⁿ ‖h ξ‖` are finite.
Consequence: `(x, t) ↦ 𝓕⁻(cos(2πct‖ξ‖) h)(x)` is `C^∞` on `V × ℝ`.
Reference: `HalfWaveFourier` (`PDE/Background/HarmonicAnalysis/ConeFourierIntegralSmooth.lean`).
-/

namespace Library

namespace ConeFourier

open Real MeasureTheory FourierTransform Filter
open scoped RealInnerProductSpace ContDiff

noncomputable section

/-- The bilinear **space-time pairing** `((ξ, r), (x, t)) ↦ ⟪ξ, x⟫ + r t` on `V × ℝ`.
Reference: `HalfWaveFourier.pairing` (`ConeFourierIntegralSmooth.lean`, line 62). -/
def pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (V × ℝ) →L[ℝ] (V × ℝ) →L[ℝ] ℝ :=
  (show V →L[ℝ] V →L[ℝ] ℝ from innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ V ℝ)
      (ContinuousLinearMap.fst ℝ V ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ V ℝ)
      (ContinuousLinearMap.snd ℝ V ℝ)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end

end ConeFourier

end Library

namespace Library

open MeasureTheory SchwartzMap
open scoped FourierTransform SchwartzMap

noncomputable section

namespace TemperedFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end TemperedFourier

end

end Library
