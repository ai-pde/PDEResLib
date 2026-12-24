import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolev
import PDEResLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies

/-! ## L488: Apparatus for the Fourier-side `Hˢ` and `Ḣˢ` spaces: the point-support theorem for tempered distributions (jet representation), integrability against polynomial and homogeneous weights, Riesz-potential integrability, the `Hˢ` measure/norm API, `Cⁿ` regularity and point evaluations of `𝓕⁻F`, the reference space `Ḣˢ = L²(|ξ|^{2s} dξ)` with its duality pairing and reflection–conjugation, `𝓢₀` density, Schwartz `Hˢ` inner products and translates -/

/-!
Internal apparatus behind the public `Hˢ` results of `Library/FunctionSpaces/FourierSobolevDensity.lean`
(L489) and the `Ḣˢ` Hilbert-space API in `Library/FunctionSpaces/HomogeneousSobolev.lean` (L81).
Ported from the reference snapshot
(`PDE/FunctionSpaces/SobolevSpace/{HsSpace,HsSpaceCkEmbedding,HsPuncturedDensity,DiracNegativeSobolev,
HomogeneousSobolevDualityPairing,HomogeneousHsSchwartzZeroDense,HsTemperateBounds}.lean`,
`PDE/Background/FunctionalAnalysis/TemperedPointSupportND.lean`); the namespace `HsSpaceRef` re-exports the
Library's `FourierSobolevL2.hsMeasure`/`Hs`/`ofSchwartz`, and `HomogeneousHsSpaceRef.HomHs` is definitionally the
public `HomogeneousSobolev.HomHs`.
-/

noncomputable section

/-! ### From `PDE/Background/FunctionalAnalysis/TemperedPointSupportND.lean` -/
namespace Library
open Filter Topology SchwartzMap MeasureTheory
open scoped ContDiff FourierTransform
namespace TemperedPointSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- A fixed smooth bump: `= 1` on `closedBall 0 1`, supported in `closedBall 0 2`. -/
def bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
/-- The bump as a complex-valued function. -/
def bumpC (x : E) : ℂ := ((bump : ContDiffBump (0 : E)) x : ℝ)
/-- `(bumpC : E → ℂ)` is smooth. -/
theorem contDiff_bumpC : ContDiff ℝ ∞ (bumpC : E → ℂ) :=
  Complex.ofRealCLM.contDiff.comp (bump : ContDiffBump (0 : E)).contDiff
/-- `(bumpC : E → ℂ)` has compact support. -/
theorem hasCompactSupport_bumpC : HasCompactSupport (bumpC : E → ℂ) :=
  (bump : ContDiffBump (0 : E)).hasCompactSupport.comp_left Complex.ofReal_zero
/-- There exists `C : ℝ` such that `C` is nonnegative and for every `x : E`, the norm of
`iteratedFDeriv ℝ i (bumpC : E → ℂ) x` is bounded above by `C`. -/
theorem exists_bound_iteratedFDeriv_bumpC (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ i (bumpC : E → ℂ) x‖ ≤ C := by
  have hci : ContDiff ℝ i (bumpC : E → ℂ) := contDiff_bumpC.of_le (mod_cast le_top)
  have hc : Continuous fun x : E => ‖iteratedFDeriv ℝ i (bumpC : E → ℂ) x‖ :=
    hci.continuous_iteratedFDeriv'.norm
  have hcs : HasCompactSupport (iteratedFDeriv ℝ i (bumpC : E → ℂ)) :=
    hasCompactSupport_bumpC.iteratedFDeriv i
  obtain ⟨x₀, hx₀⟩ := hc.exists_forall_ge_of_hasCompactSupport hcs.norm
  exact ⟨_, norm_nonneg _, hx₀⟩
/-- A bound for the `i`-th derivative of the bump. -/
def bumpBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (i : ℕ) : ℝ :=
  Classical.choose (exists_bound_iteratedFDeriv_bumpC (E := E) i)
/-- `χ_r(x) = χ(x / r)`. -/
def cutoff (r : ℝ) (x : E) : ℂ := bumpC (r⁻¹ • x)
/-- `(cutoff r : E → ℂ)` equals `bumpC ∘ (r⁻¹ • ContinuousLinearMap.id ℝ E)`. -/
theorem cutoff_eq_comp (r : ℝ) :
    (cutoff r : E → ℂ) = bumpC ∘ (r⁻¹ • ContinuousLinearMap.id ℝ E) := by
  funext x; simp [cutoff]
/-- `(cutoff r : E → ℂ)` is smooth. -/
theorem contDiff_cutoff (r : ℝ) : ContDiff ℝ ∞ (cutoff r : E → ℂ) := by
  rw [cutoff_eq_comp]
  exact contDiff_bumpC.comp (r⁻¹ • ContinuousLinearMap.id ℝ E).contDiff
/-- If `0 < r` and `2 * r ≤ ‖x‖`, then `cutoff r x` vanishes. -/
theorem cutoff_eq_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : 2 * r ≤ ‖x‖) : cutoff r x = 0 := by
  have : (bump : ContDiffBump (0 : E)).rOut ≤ dist (r⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    change (2 : ℝ) ≤ r⁻¹ * ‖x‖
    rw [le_inv_mul_iff₀ hr]; linarith
  simp [cutoff, bumpC, (bump : ContDiffBump (0 : E)).zero_of_le_dist this]
/-- If `0 < r`, then `(cutoff r : E → ℂ)` has compact support. -/
theorem hasCompactSupport_cutoff {r : ℝ} (hr : 0 < r) : HasCompactSupport (cutoff r : E → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * r))
    fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (cutoff_eq_zero hr (le_of_lt (not_le.mp h)))
/-- If `0 < r`, then `(cutoff r : E → ℂ)` has temperate growth. -/
theorem hasTemperateGrowth_cutoff {r : ℝ} (hr : 0 < r) :
    Function.HasTemperateGrowth (cutoff r : E → ℂ) :=
  (hasCompactSupport_cutoff hr).hasTemperateGrowth (contDiff_cutoff r)
/-- The Schwartz function `χ_r ψ`. -/
def cutoffMul (r : ℝ) (ψ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (cutoff r) ψ
/-- The constant controlling `‖ψ − χ_R ψ‖_{k,n} ≤ C / R`. -/
def truncConst (ψ : 𝓢(E, ℂ)) (k n : ℕ) : ℝ :=
  SchwartzMap.seminorm ℂ (k + 1) n ψ +
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * bumpBound E i *
      SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ
/-- `ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ` is finite dimensional over `ℂ`. -/
instance finiteDimensional_continuousMultilinearMap (j : ℕ) :
    FiniteDimensional ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ) := by
  haveI : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℂ) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
end TemperedPointSupport
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/PolynomialFourierSupport.lean` -/
namespace Library
open MeasureTheory SchwartzMap FourierTransform Distribution
open scoped SchwartzMap ContDiff
namespace PolynomialFourierSupport
section General
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end General
section Euclidean
variable {d : ℕ}
end Euclidean
end PolynomialFourierSupport
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HomogeneousSobolevL2.lean` -/
namespace Library
open MeasureTheory ENNReal FourierTransform SchwartzMap FourierSobolevL2
namespace HomogeneousSobolevL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The homogeneous weight `|ξ|^{2s}`, as an extended nonnegative real. -/
def homWeight (s : ℝ) (ξ : V) : ℝ≥0∞ := ‖ξ‖ₑ ^ (2 * s)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `(fun ξ : V => homWeight s ξ)` is measurable. -/
theorem measurable_homWeight [OpensMeasurableSpace V] (s : ℝ) :
    Measurable (fun ξ : V => homWeight s ξ) := by
  unfold homWeight
  exact measurable_enorm.pow_const _
/-- In a nontrivial space, almost every `ξ` is nonzero (`{0}` is Lebesgue-null). -/
theorem ae_ne_zero [Nontrivial V] : ∀ᵐ ξ ∂(volume : Measure V), ξ ≠ 0 := by
  rw [ae_iff]
  have h : {a : V | ¬ a ≠ 0} = {0} := by ext a; simp
  rw [h]
  exact measure_singleton 0
end HomogeneousSobolevL2
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/PolynomialWeightedIntegrability.lean` -/
namespace Library
open MeasureTheory ENNReal
open scoped RealInnerProductSpace
namespace PolynomialWeightedIntegrability
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
end PolynomialWeightedIntegrability
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/RieszPotentialFourierTransform.lean` -/
namespace Library
open Real MeasureTheory Set SchwartzMap Metric
open scoped FourierTransform ENNReal
namespace RieszPotentialFT
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- `|x|^{−a}` is integrable on every ball `B(0,R)` when `a < d`. -/
theorem integrableOn_norm_rpow_neg_ball [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : V => ‖x‖ ^ (-a)) (ball (0 : V) R) := by
  rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun y : ℝ => y ^ (-a))]
  have hd : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  have hcongr : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ V - 1) • y ^ (-a)) (Ioo 0 R) ↔
      IntegrableOn (fun y : ℝ => y ^ ((Module.finrank ℝ V : ℝ) - 1 + -a)) (Ioo 0 R) := by
    refine integrableOn_congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast y (Module.finrank ℝ V - 1), ← Real.rpow_add hy.1, Nat.cast_sub hd,
      Nat.cast_one]
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  linarith
section main
variable [Nontrivial V] {α : ℝ}
end main
end RieszPotentialFT
end Library

/-! ### From `PDE/Background/HarmonicAnalysis/SchwartzTranslationModulation.lean` -/
namespace Library
open MeasureTheory SchwartzMap Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
namespace FourierSchwartz
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
section Translation
end Translation
section Modulation
variable [CompleteSpace E]
end Modulation
end FourierSchwartz
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/DiracNegativeSobolev.lean` -/
namespace Library
open MeasureTheory Set Filter FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap ContDiff
namespace DiracSobolev
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {V}
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `SchwartzHs.weight r ξ` equals the nonnegative extended-real value of `(1 + ‖ξ‖ ^ 2) ^ r`. -/
theorem weight_eq_ofReal (r : ℝ) (ξ : V) :
    SchwartzHs.weight r ξ = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) := by
  unfold SchwartzHs.weight
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
variable (V)
variable {V}
end DiracSobolev
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HomogeneousHsSpace.lean` -/
namespace Library
open MeasureTheory ENNReal
open scoped FourierTransform
namespace HomogeneousHsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- The measure `|ξ|^{2s} dξ` on `V`. -/
def homMeasure (s : ℝ) : Measure V := volume.withDensity (HomogeneousSobolevL2.homWeight s)
variable (V) in
/-- The homogeneous Sobolev space `Ḣˢ(V)`, realised on the Fourier side as `L²(V, |ξ|^{2s} dξ)`:
an element `G` represents the tempered distribution `u = 𝓕⁻G`, and
`‖G‖ = (∫ |ξ|^{2s} |G|²)^{1/2}` is the `Ḣˢ` norm of `u`. -/
abbrev HomHs (s : ℝ) := Lp ℂ 2 (homMeasure V s)
/-- The homogeneous Sobolev measure is absolutely continuous with respect to Lebesgue measure. -/
theorem homMeasure_absolutelyContinuous (s : ℝ) : homMeasure V s ≪ volume :=
  withDensity_absolutelyContinuous _ _
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|ξ|^{2s} < ∞` for `ξ ≠ 0`. -/
theorem homWeight_lt_top_of_ne_zero (s : ℝ) {ξ : V} (hξ : ξ ≠ 0) :
    HomogeneousSobolevL2.homWeight s ξ < ⊤ := by
  unfold HomogeneousSobolevL2.homWeight
  rw [lt_top_iff_ne_top, Ne, ENNReal.rpow_eq_top_iff]
  simp [hξ, enorm_ne_top]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|ξ|^{2s} ≠ 0` for `ξ ≠ 0`. -/
theorem homWeight_ne_zero_of_ne_zero (s : ℝ) {ξ : V} (hξ : ξ ≠ 0) :
    HomogeneousSobolevL2.homWeight s ξ ≠ 0 := by
  unfold HomogeneousSobolevL2.homWeight
  rw [Ne, ENNReal.rpow_eq_zero_iff]
  simp [hξ, enorm_ne_top]
section Nontrivial
variable [Nontrivial V]
/-- For almost every `ξ` with respect to `(volume : Measure V)`, `HomogeneousSobolevL2.homWeight s
ξ` is finite. -/
theorem ae_homWeight_lt_top (s : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure V), HomogeneousSobolevL2.homWeight s ξ < ⊤ :=
  (HomogeneousSobolevL2.ae_ne_zero (V := V)).mono fun _ hξ => homWeight_lt_top_of_ne_zero s hξ
/-- `∫⁻ ξ, g ξ ∂homMeasure V s` is the integral `∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * g ξ`.
-/
theorem lintegral_homMeasure (s : ℝ) (g : V → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂homMeasure V s = ∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * g ξ := by
  rw [homMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (HomogeneousSobolevL2.measurable_homWeight s) (ae_homWeight_lt_top s)]
  rfl
/-- `(∀ᵐ ξ ∂homMeasure V s, p ξ)` if and only if for almost every `ξ`, `p ξ`. -/
theorem ae_homMeasure_iff (s : ℝ) {p : V → Prop} :
    (∀ᵐ ξ ∂homMeasure V s, p ξ) ↔ ∀ᵐ ξ, p ξ := by
  rw [homMeasure, ae_withDensity_iff (HomogeneousSobolevL2.measurable_homWeight s)]
  refine ⟨fun h => ?_, fun h => h.mono fun ξ hξ _ => hξ⟩
  filter_upwards [h, HomogeneousSobolevL2.ae_ne_zero (V := V)] with ξ hξ hξ0
  exact hξ (homWeight_ne_zero_of_ne_zero s hξ0)
/-- Lebesgue measure is absolutely continuous with respect to the homogeneous Sobolev measure. -/
theorem absolutelyContinuous_homMeasure (s : ℝ) : (volume : Measure V) ≪ homMeasure V s := by
  intro S hS
  rw [← compl_mem_ae_iff] at hS ⊢
  exact (ae_homMeasure_iff s).mp hS
/-- The `L²(|ξ|^{2s} dξ)` seminorm of a function is `(∫ |ξ|^{2s} |G(ξ)|² dξ)^{1/2}`. -/
theorem eLpNorm_two_homMeasure (s : ℝ) (G : V → ℂ) :
    PDEResLib.eLpNormWithoutMeasurability G 2 (homMeasure V s) =
      (∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * ‖G ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_homMeasure]
/-- `‖G‖_{Ḣˢ} = (∫ |ξ|^{2s} |G(ξ)|² dξ)^{1/2}`. -/
theorem enorm_eq {s : ℝ} (G : HomHs V s) :
    ‖G‖ₑ = (∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * ‖G ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Lp.enorm_def, ← PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable G),
    eLpNorm_two_homMeasure]
/-- `‖G‖ₑ ^ (2 : ℝ)` is the integral `∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * ‖G ξ‖ₑ ^ (2 :
ℝ)`. -/
theorem enorm_sq_eq {s : ℝ} (G : HomHs V s) :
    ‖G‖ₑ ^ (2 : ℝ) = ∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * ‖G ξ‖ₑ ^ (2 : ℝ) := by
  rw [enorm_eq, ← ENNReal.rpow_mul]
  norm_num
end Nontrivial
end HomogeneousHsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsMultiplicationBounded.lean` -/
namespace Library
open MeasureTheory ENNReal SchwartzMap Filter Topology
open scoped RealInnerProductSpace FourierTransform
namespace HsMultiplication
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `SchwartzHs.weight s ξ` is finite. -/
theorem weight_ne_top (s : ℝ) (ξ : V) : SchwartzHs.weight s ξ ≠ ⊤ := by
  unfold SchwartzHs.weight
  exact ENNReal.rpow_ne_top_of_nonneg' (by simp; positivity) ENNReal.ofReal_ne_top
end HsMultiplication
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SchwartzHsNorm.lean` -/
namespace Library
open MeasureTheory ENNReal SchwartzMap
namespace SchwartzHs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end SchwartzHs
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsSpace.lean` -/
namespace Library
open MeasureTheory ENNReal FourierTransform SchwartzMap Filter Topology
open scoped RealInnerProductSpace
namespace HsSpaceRef
export FourierSobolevL2 (hsMeasure Hs ofSchwartz)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Japanese-bracket weight as an `ofReal`: `weight s ξ = ofReal ((1 + |ξ|²)^s)`. -/
theorem weight_eq_ofReal (s : ℝ) (ξ : V) :
    SchwartzHs.weight s ξ = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
  unfold SchwartzHs.weight
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `SchwartzHs.weight s ξ` is nonzero. -/
theorem weight_ne_zero (s : ℝ) (ξ : V) : SchwartzHs.weight s ξ ≠ 0 := by
  rw [weight_eq_ofReal, Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `SchwartzHs.weight s ξ` is finite. -/
theorem weight_lt_top (s : ℝ) (ξ : V) : SchwartzHs.weight s ξ < ⊤ :=
  (HsMultiplication.weight_ne_top s ξ).lt_top
/-- `∫⁻ ξ, g ξ ∂hsMeasure V s` is the integral `∫⁻ ξ, SchwartzHs.weight s ξ * g ξ`. -/
theorem lintegral_hsMeasure (s : ℝ) (g : V → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂hsMeasure V s = ∫⁻ ξ, SchwartzHs.weight s ξ * g ξ := by
  rw [hsMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (FourierSobolevL2.measurable_weight s) (ae_of_all _ fun ξ => weight_lt_top s ξ)]
  rfl
/-- `(∀ᵐ ξ ∂hsMeasure V s, p ξ)` if and only if for almost every `ξ`, `p ξ`. -/
theorem ae_hsMeasure_iff (s : ℝ) {p : V → Prop} :
    (∀ᵐ ξ ∂hsMeasure V s, p ξ) ↔ ∀ᵐ ξ, p ξ := by
  rw [hsMeasure, ae_withDensity_iff (FourierSobolevL2.measurable_weight s)]
  exact ⟨fun h => h.mono fun ξ hξ => hξ (weight_ne_zero s ξ), fun h => h.mono fun ξ hξ _ => hξ⟩
/-- Volume is absolutely continuous with respect to the Bessel-weighted Fourier measure. -/
theorem absolutelyContinuous_hsMeasure (s : ℝ) : (volume : Measure V) ≪ hsMeasure V s := by
  intro S hS
  rw [← compl_mem_ae_iff] at hS ⊢
  exact (ae_hsMeasure_iff s).mp hS
/-- The `L²(⟨ξ⟩^{2s} dξ)` seminorm of a function is `(∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}`. -/
theorem eLpNorm_two_hsMeasure (s : ℝ) (F : V → ℂ) :
    PDEResLib.eLpNormWithoutMeasurability F 2 (hsMeasure V s) =
      (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_hsMeasure]
/-- `‖F‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}`. -/
theorem enorm_eq {s : ℝ} (F : Hs V s) :
    ‖F‖ₑ = (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Lp.enorm_def, ← PDEResLib.eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable F),
    eLpNorm_two_hsMeasure]
/-- `‖F‖ₑ ^ (2 : ℝ)` is the integral `∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)`. -/
theorem enorm_sq_eq {s : ℝ} (F : Hs V s) :
    ‖F‖ₑ ^ (2 : ℝ) = ∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) := by
  rw [enorm_eq, ← ENNReal.rpow_mul]
  norm_num
section Nonneg
variable {s : ℝ}
end Nonneg
section Integrable
variable {s : ℝ}
end Integrable
section Extension
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {s : ℝ}
end Extension
end HsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsSpaceCkEmbedding.lean` -/
namespace Library
open MeasureTheory ENNReal FourierTransform
open scoped RealInnerProductSpace
namespace FourierSobolevL2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- **Cauchy–Schwarz on the Fourier side, with a moment**: if `∫ ⟨ξ⟩^{2s} |F|² < ∞` and
`dim V < 2(s − k)`, then `|ξ|^k |F(ξ)|` is integrable. -/
theorem integrable_pow_mul_of_lintegral_weight_lt_top {s : ℝ} {F : V → ℂ} (hF : AEMeasurable F)
    (hfin : ∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) < ⊤) {k : ℕ}
    (hs : (Module.finrank ℝ V : ℝ) < 2 * (s - k)) :
    Integrable (fun ξ => ‖ξ‖ ^ k * ‖F ξ‖) := by
  set a : V → ℝ≥0∞ := fun ξ => ‖ξ‖ₑ ^ (k : ℝ) * SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) with ha
  set b : V → ℝ≥0∞ := fun ξ => SchwartzHs.weight s ξ ^ (1 / 2 : ℝ) * ‖F ξ‖ₑ with hb
  have hab : ∀ ξ, ‖ξ‖ₑ ^ (k : ℝ) * ‖F ξ‖ₑ = (a * b) ξ := by
    intro ξ
    have hb0 : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hbT : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [Pi.mul_apply, ha, hb]
    have : SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) * SchwartzHs.weight s ξ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      unfold SchwartzHs.weight
      rw [← ENNReal.rpow_add _ _ hb0 hbT, neg_add_cancel, ENNReal.rpow_zero, ENNReal.one_rpow]
    calc ‖ξ‖ₑ ^ (k : ℝ) * ‖F ξ‖ₑ
        = ‖ξ‖ₑ ^ (k : ℝ) * (SchwartzHs.weight (-s) ξ ^ (1 / 2 : ℝ) *
            SchwartzHs.weight s ξ ^ (1 / 2 : ℝ)) * ‖F ξ‖ₑ := by rw [this, mul_one]
      _ = _ := by ring
  have haM : AEMeasurable a :=
    ((measurable_enorm.comp measurable_id).pow_const _).aemeasurable.mul
      ((measurable_weight (-s)).pow_const _).aemeasurable
  have hbM : AEMeasurable b :=
    ((measurable_weight s).pow_const _).aemeasurable.mul hF.enorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume two_holderConjugate_two haM hbM
  have ha2 : ∀ ξ, a ξ ^ (2 : ℝ) ≤ SchwartzHs.weight ((k : ℝ) - s) ξ := by
    intro ξ
    have hb0 : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hbT : ENNReal.ofReal (1 + ‖ξ‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [ha]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc (‖ξ‖ₑ ^ ((k : ℝ) * 2)) * SchwartzHs.weight (-s) ξ
        ≤ SchwartzHs.weight (k : ℝ) ξ * SchwartzHs.weight (-s) ξ := by
          gcongr
          have := enorm_pow_le_weight (2 * k) ξ
          rw [show ((2 * k : ℕ) : ℝ) = (k : ℝ) * 2 by push_cast; ring,
            show (k : ℝ) * 2 / 2 = k by ring] at this
          exact this
      _ = SchwartzHs.weight ((k : ℝ) - s) ξ := by
          unfold SchwartzHs.weight
          rw [← ENNReal.rpow_add _ _ hb0 hbT, sub_eq_add_neg]
  have hb2 : ∀ ξ, b ξ ^ (2 : ℝ) = SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    simp only [hb]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hfin' : ∫⁻ ξ, ‖ξ‖ₑ ^ (k : ℝ) * ‖F ξ‖ₑ < ⊤ := by
    rw [lintegral_congr hab]
    refine h.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      refine ((lintegral_mono ha2).trans_lt ?_).ne
      have := lintegral_weight_neg_lt_top (V := V) (s := s - k) hs
      rw [show -(s - (k : ℝ)) = (k : ℝ) - s by ring] at this
      exact this
    · simp_rw [hb2]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
  refine ⟨?_, ?_⟩
  · exact ((continuous_norm.pow k).aestronglyMeasurable).mul hF.norm.aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_eq_of_lt ?_ hfin'
    refine lintegral_congr fun ξ => ?_
    rw [enorm_mul, enorm_pow, enorm_norm, enorm_norm, ← ENNReal.rpow_natCast]
end FourierSobolevL2
namespace HsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {s : ℝ}
/-- The representative of `F ∈ Hˢ(V)` is Lebesgue-a.e. measurable. -/
theorem aemeasurable_coe (F : Hs V s) : AEMeasurable (F : V → ℂ) volume :=
  ((Lp.aestronglyMeasurable F).mono_ac (absolutelyContinuous_hsMeasure s)).aemeasurable
/-- `∫ ⟨ξ⟩^{2s} |F|² = ‖F‖² < ∞` for `F ∈ Hˢ(V)`. -/
theorem lintegral_weight_mul_enorm_sq_lt_top (F : Hs V s) :
    ∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) < ⊤ := by
  rw [← enorm_sq_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top
/-- **Moments of `F ∈ Hˢ` are integrable**: `|ξ|^k |F(ξ)| ∈ L¹` when `dim V < 2(s − k)`
(Cauchy–Schwarz with the weight `⟨ξ⟩^{±s}`). -/
theorem integrable_pow_mul (F : Hs V s) {k : ℕ} (hs : (Module.finrank ℝ V : ℝ) < 2 * (s - k)) :
    Integrable (fun ξ => ‖ξ‖ ^ k * ‖(F : V → ℂ) ξ‖) :=
  FourierSobolevL2.integrable_pow_mul_of_lintegral_weight_lt_top (aemeasurable_coe F)
    (lintegral_weight_mul_enorm_sq_lt_top F) hs
/-- **Sobolev embedding, Fourier side**: `𝓕F ∈ Cⁿ(V)` for `F ∈ Hˢ(V)` with `dim V < 2(s − n)`. -/
theorem contDiff_fourier (F : Hs V s) {n : ℕ} (hs : (Module.finrank ℝ V : ℝ) < 2 * (s - n)) :
    ContDiff ℝ n (𝓕 (F : V → ℂ)) := by
  have h : ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (𝓕 (F : V → ℂ)) := by
    refine Real.contDiff_fourier (N := (n : ℕ∞)) fun k hk => ?_
    have hk' : k ≤ n := by exact_mod_cast hk
    refine integrable_pow_mul F ?_
    have : (k : ℝ) ≤ n := by exact_mod_cast hk'
    linarith
  exact h
end HsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsPointEvaluation.lean` -/
namespace Library
open MeasureTheory ENNReal FourierTransform Filter Topology
open scoped RealInnerProductSpace InnerProductSpace SchwartzMap
namespace HsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {s : ℝ}
end HsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsTemperateBounds.lean` -/
namespace Library
open MeasureTheory ENNReal FourierTransform
open scoped RealInnerProductSpace InnerProductSpace SchwartzMap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {s : ℝ}
namespace FourierSobolevL2
end FourierSobolevL2
namespace HsSpaceRef
end HsSpaceRef
namespace HomogeneousHsSpaceRef
variable [Nontrivial V]
/-- The representative of `G ∈ Ḣˢ(V)` is Lebesgue-a.e. measurable. -/
theorem aemeasurable_coe (G : HomHs V s) : AEMeasurable (G : V → ℂ) volume :=
  ((Lp.aestronglyMeasurable G).mono_ac (absolutelyContinuous_homMeasure s)).aemeasurable
end HomogeneousHsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsPuncturedDensity.lean` -/
namespace Library
open MeasureTheory ENNReal FourierTransform Filter Topology SchwartzMap
open scoped RealInnerProductSpace InnerProductSpace ContDiff
namespace TemperedPointSupport
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
section integralCLM
variable {G : V → ℂ} {k : ℕ}
/-- If `fun ξ => ‖G ξ‖ / (1 + ‖ξ‖) ^ k` is integrable, then the norm of `χ ξ * G ξ` is bounded
above by `(2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) χ) * (‖G ξ‖ / (1 + ‖ξ‖)
^ k)`. -/
theorem norm_mul_le_of_temperate (_hG : Integrable (fun ξ => ‖G ξ‖ / (1 + ‖ξ‖) ^ k))
    (χ : 𝓢(V, ℂ)) (ξ : V) :
    ‖χ ξ * G ξ‖ ≤ (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) χ) *
      (‖G ξ‖ / (1 + ‖ξ‖) ^ k) := by
  have hpos : 0 < (1 + ‖ξ‖) ^ k := pow_pos (by positivity) k
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl χ ξ
  rw [norm_iteratedFDeriv_zero] at h1
  rw [norm_mul]
  calc ‖χ ξ‖ * ‖G ξ‖ = ((1 + ‖ξ‖) ^ k * ‖χ ξ‖) * (‖G ξ‖ / (1 + ‖ξ‖) ^ k) := by
        field_simp
    _ ≤ (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) χ) *
          (‖G ξ‖ / (1 + ‖ξ‖) ^ k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg (norm_nonneg _) hpos.le)
/-- Assume `G` is almost everywhere strongly measurable with respect to `volume` and `fun ξ => ‖G
ξ‖ / (1 + ‖ξ‖) ^ k` is integrable. Then `fun ξ => χ ξ * G ξ` is integrable. -/
theorem integrable_schwartz_mul (hG : AEStronglyMeasurable G volume)
    (hGk : Integrable (fun ξ => ‖G ξ‖ / (1 + ‖ξ‖) ^ k)) (χ : 𝓢(V, ℂ)) :
    Integrable (fun ξ => χ ξ * G ξ) := by
  refine (hGk.const_mul (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) χ)).mono'
    (χ.continuous.aestronglyMeasurable.mul hG) ?_
  exact Eventually.of_forall fun ξ => norm_mul_le_of_temperate hGk χ ξ
/-- The tempered distribution `χ ↦ ∫ χ G` defined by a function `G` with
`∫ |G| (1 + |ξ|)^{-k} < ∞`. -/
def integralCLM (hG : AEStronglyMeasurable G volume)
    (hGk : Integrable (fun ξ => ‖G ξ‖ / (1 + ‖ξ‖) ^ k)) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun χ => ∫ ξ, χ ξ * G ξ)
    (fun χ ψ => by
      simp only [add_apply, add_mul]
      exact integral_add (integrable_schwartz_mul hG hGk χ) (integrable_schwartz_mul hG hGk ψ))
    (fun c χ => by
      simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
      exact integral_const_mul c _)
    ⟨Finset.Iic (k, 0), 2 ^ k * ∫ ξ, ‖G ξ‖ / (1 + ‖ξ‖) ^ k, by positivity, fun χ => by
      calc ‖∫ ξ, χ ξ * G ξ‖
          ≤ ∫ ξ, (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) χ) *
              (‖G ξ‖ / (1 + ‖ξ‖) ^ k) :=
            norm_integral_le_of_norm_le (hGk.const_mul _)
              (Eventually.of_forall fun ξ => norm_mul_le_of_temperate hGk χ ξ)
        _ = _ := by rw [integral_const_mul]; ring⟩
end integralCLM
end TemperedPointSupport
namespace HsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {s : ℝ}
end HsSpaceRef
namespace HomogeneousHsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {s : ℝ} [Nontrivial V]
end HomogeneousHsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HomogeneousHsSchwartzZeroDense.lean` -/
namespace Library
open MeasureTheory ENNReal SchwartzMap Metric
open scoped FourierTransform InnerProductSpace ComplexConjugate
namespace HomogeneousHsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable (V) in
/-- `𝓢₀(V)`: Schwartz functions whose Fourier transform vanishes on a neighbourhood of `0`. -/
def SchwartzZero : Set 𝓢(V, ℂ) :=
  {φ | ∃ ε > 0, ∀ ξ ∈ ball (0 : V) ε, 𝓕 (⇑φ) ξ = 0}
variable (V) in
/-- The image of `𝓢₀(V)` in `Ḣ^t(V)`: the elements whose representative is `𝓕φ`, `φ ∈ 𝓢₀`. -/
def schwartzZeroImage (t : ℝ) : Set (HomHs V t) :=
  {G | ∃ φ ∈ SchwartzZero V, (G : V → ℂ) =ᵐ[volume] 𝓕 (⇑φ)}
variable [Nontrivial V]
end HomogeneousHsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HomogeneousSobolevDualityPairing.lean` -/
namespace Library
open MeasureTheory ENNReal SchwartzMap
open scoped FourierTransform InnerProductSpace ComplexConjugate
namespace HomogeneousHsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {s : ℝ}
/-- `|ξ|^{−s} |ξ|^{s} = 1` for `ξ ≠ 0` (in `ℝ≥0∞`). -/
theorem enorm_rpow_neg_mul_enorm_rpow {ξ : V} (hξ : ξ ≠ 0) (s : ℝ) :
    ‖ξ‖ₑ ^ (-s) * ‖ξ‖ₑ ^ s = 1 := by
  have h0 : ‖ξ‖ₑ ≠ 0 := enorm_ne_zero.mpr hξ
  have hT : ‖ξ‖ₑ ≠ ⊤ := enorm_ne_top
  rw [ENNReal.rpow_neg, ENNReal.inv_mul_cancel]
  · simp [ENNReal.rpow_eq_zero_iff, h0, hT]
  · simp [ENNReal.rpow_eq_top_iff, h0, hT]
/-- `(|ξ|^{t} a)² = |ξ|^{2t} a²` in `ℝ≥0∞`. -/
theorem enorm_rpow_mul_sq (ξ : V) (t : ℝ) (a : ℝ≥0∞) :
    (‖ξ‖ₑ ^ t * a) ^ (2 : ℝ) = HomogeneousSobolevL2.homWeight t ξ * a ^ (2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  unfold HomogeneousSobolevL2.homWeight
  congr 2; ring
/-- The representative of `H ∈ Ḣˢ(V)` composed with the reflection `ξ ↦ −ξ` is a.e. measurable. -/
theorem aemeasurable_coe_neg (H : HomHs V s) : AEMeasurable (fun ξ => (H : V → ℂ) (-ξ)) volume :=
  (aemeasurable_coe H).comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
/-- `∫ |ξ|^{2s} |H(−ξ)|² dξ = ‖H‖²` (reflection invariance of Lebesgue measure). -/
theorem lintegral_homWeight_mul_enorm_neg_sq (H : HomHs V s) :
    ∫⁻ ξ, HomogeneousSobolevL2.homWeight s ξ * ‖(H : V → ℂ) (-ξ)‖ₑ ^ (2 : ℝ) = ‖H‖ₑ ^ (2 : ℝ) := by
  rw [enorm_sq_eq]
  have h : ∀ ξ, HomogeneousSobolevL2.homWeight s ξ * ‖(H : V → ℂ) (-ξ)‖ₑ ^ (2 : ℝ) =
      (fun η => HomogeneousSobolevL2.homWeight s η * ‖(H : V → ℂ) η‖ₑ ^ (2 : ℝ)) (-ξ) := by
    intro ξ
    simp only [HomogeneousSobolevL2.homWeight, enorm_neg]
  rw [lintegral_congr h]
  exact lintegral_neg_eq_self (μ := (volume : Measure V))
    (fun η => HomogeneousSobolevL2.homWeight s η * ‖(H : V → ℂ) η‖ₑ ^ (2 : ℝ))
/-- **Hölder bound**: `∫ |G(ξ)| |H(−ξ)| dξ ≤ ‖G‖_{Ḣ^{−s}} ‖H‖_{Ḣ^s}`. -/
theorem lintegral_enorm_mul_enorm_neg_le (G : HomHs V (-s)) (H : HomHs V s) :
    ∫⁻ ξ, ‖(G : V → ℂ) ξ‖ₑ * ‖(H : V → ℂ) (-ξ)‖ₑ ≤ ‖G‖ₑ * ‖H‖ₑ := by
  set f : V → ℝ≥0∞ := fun ξ => ‖ξ‖ₑ ^ (-s) * ‖(G : V → ℂ) ξ‖ₑ with hf_def
  set g : V → ℝ≥0∞ := fun ξ => ‖ξ‖ₑ ^ s * ‖(H : V → ℂ) (-ξ)‖ₑ with hg_def
  have hf : AEMeasurable f volume :=
    (measurable_enorm.pow_const _).aemeasurable.mul (aemeasurable_coe G).enorm
  have hg : AEMeasurable g volume :=
    (measurable_enorm.pow_const _).aemeasurable.mul (aemeasurable_coe_neg H).enorm
  have h1 : ∫⁻ ξ, ‖(G : V → ℂ) ξ‖ₑ * ‖(H : V → ℂ) (-ξ)‖ₑ = ∫⁻ ξ, (f * g) ξ := by
    refine lintegral_congr_ae ?_
    filter_upwards [HomogeneousSobolevL2.ae_ne_zero (V := V)] with ξ hξ
    simp only [hf_def, hg_def, Pi.mul_apply]
    rw [mul_mul_mul_comm, enorm_rpow_neg_mul_enorm_rpow hξ, one_mul]
  have h2 : ∫⁻ ξ, f ξ ^ (2 : ℝ) = ‖G‖ₑ ^ (2 : ℝ) := by
    rw [enorm_sq_eq]
    refine lintegral_congr fun ξ => ?_
    simp only [hf_def]
    exact enorm_rpow_mul_sq ξ (-s) _
  have h3 : ∫⁻ ξ, g ξ ^ (2 : ℝ) = ‖H‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_homWeight_mul_enorm_neg_sq H]
    refine lintegral_congr fun ξ => ?_
    simp only [hg_def]
    exact enorm_rpow_mul_sq ξ s _
  calc ∫⁻ ξ, ‖(G : V → ℂ) ξ‖ₑ * ‖(H : V → ℂ) (-ξ)‖ₑ = ∫⁻ ξ, (f * g) ξ := h1
    _ ≤ (∫⁻ ξ, f ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫⁻ ξ, g ξ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hf hg
    _ = ‖G‖ₑ * ‖H‖ₑ := by
        rw [h2, h3, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
/-- `fun ξ => (G : V → ℂ) ξ * (H : V → ℂ) (-ξ)` is almost everywhere strongly measurable with
respect to `volume`. -/
theorem aestronglyMeasurable_mul_neg (G : HomHs V (-s)) (H : HomHs V s) :
    AEStronglyMeasurable (fun ξ => (G : V → ℂ) ξ * (H : V → ℂ) (-ξ)) volume :=
  (aemeasurable_coe G).aestronglyMeasurable.mul (aemeasurable_coe_neg H).aestronglyMeasurable
/-- `G(ξ) H(−ξ)` is integrable for `G ∈ Ḣ^{−s}`, `H ∈ Ḣ^s`. -/
theorem integrable_mul_neg (G : HomHs V (-s)) (H : HomHs V s) :
    Integrable (fun ξ => (G : V → ℂ) ξ * (H : V → ℂ) (-ξ)) := by
  refine ⟨aestronglyMeasurable_mul_neg G H, ?_⟩
  unfold HasFiniteIntegral
  have hG : ‖G‖ₑ < ⊤ := enorm_lt_top
  have hH : ‖H‖ₑ < ⊤ := enorm_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hG hH)
  simp only [enorm_mul]
  exact lintegral_enorm_mul_enorm_neg_le G H
/-- `|∫ G(ξ) H(−ξ) dξ| ≤ ‖G‖_{Ḣ^{−s}} ‖H‖_{Ḣ^s}`. -/
theorem norm_integral_mul_neg_le (G : HomHs V (-s)) (H : HomHs V s) :
    ‖∫ ξ, (G : V → ℂ) ξ * (H : V → ℂ) (-ξ)‖ ≤ ‖G‖ * ‖H‖ := by
  have h : ‖∫ ξ, (G : V → ℂ) ξ * (H : V → ℂ) (-ξ)‖ₑ ≤ ‖G‖ₑ * ‖H‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm (μ := (volume : Measure V))
      (fun ξ => (G : V → ℂ) ξ * (H : V → ℂ) (-ξ))).trans ?_
    simp only [enorm_mul]
    exact lintegral_enorm_mul_enorm_neg_le G H
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h
  rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at this
/-- `H(−ξ)` is a.e. additive in `H`. -/
theorem coeFn_add_neg (H₁ H₂ : HomHs V s) :
    (fun ξ => ((H₁ + H₂ : HomHs V s) : V → ℂ) (-ξ)) =ᵐ[volume]
      fun ξ => (H₁ : V → ℂ) (-ξ) + (H₂ : V → ℂ) (-ξ) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    ((absolutelyContinuous_homMeasure s).ae_eq (Lp.coeFn_add H₁ H₂))
/-- `H(−ξ)` is a.e. homogeneous in `H`. -/
theorem coeFn_smul_neg (c : ℂ) (H : HomHs V s) :
    (fun ξ => ((c • H : HomHs V s) : V → ℂ) (-ξ)) =ᵐ[volume]
      fun ξ => c * (H : V → ℂ) (-ξ) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    ((absolutelyContinuous_homMeasure s).ae_eq (Lp.coeFn_smul c H))
variable (s) in
/-- The bilinear pairing `(G, H) ↦ ∫ G(ξ) H(−ξ) dξ` on `Ḣ^{−s}(V) × Ḣ^s(V)`. -/
def pairingₗ : HomHs V (-s) →ₗ[ℂ] HomHs V s →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun G H => ∫ ξ, (G : V → ℂ) ξ * (H : V → ℂ) (-ξ))
    (fun G₁ G₂ H => by
      have h : (fun ξ => ((G₁ + G₂ : HomHs V (-s)) : V → ℂ) ξ * (H : V → ℂ) (-ξ)) =ᵐ[volume]
          fun ξ => (G₁ : V → ℂ) ξ * (H : V → ℂ) (-ξ) + (G₂ : V → ℂ) ξ * (H : V → ℂ) (-ξ) := by
        filter_upwards [(absolutelyContinuous_homMeasure (-s)).ae_eq (Lp.coeFn_add G₁ G₂)]
          with ξ hξ
        rw [hξ, Pi.add_apply, add_mul]
      rw [integral_congr_ae h, integral_add (integrable_mul_neg G₁ H) (integrable_mul_neg G₂ H)])
    (fun c G H => by
      have h : (fun ξ => ((c • G : HomHs V (-s)) : V → ℂ) ξ * (H : V → ℂ) (-ξ)) =ᵐ[volume]
          fun ξ => c * ((G : V → ℂ) ξ * (H : V → ℂ) (-ξ)) := by
        filter_upwards [(absolutelyContinuous_homMeasure (-s)).ae_eq (Lp.coeFn_smul c G)]
          with ξ hξ
        rw [hξ, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_congr_ae h, integral_const_mul, smul_eq_mul])
    (fun G H₁ H₂ => by
      have h : (fun ξ => (G : V → ℂ) ξ * ((H₁ + H₂ : HomHs V s) : V → ℂ) (-ξ)) =ᵐ[volume]
          fun ξ => (G : V → ℂ) ξ * (H₁ : V → ℂ) (-ξ) + (G : V → ℂ) ξ * (H₂ : V → ℂ) (-ξ) := by
        filter_upwards [coeFn_add_neg H₁ H₂] with ξ hξ
        rw [hξ, mul_add]
      rw [integral_congr_ae h, integral_add (integrable_mul_neg G H₁) (integrable_mul_neg G H₂)])
    (fun c G H => by
      have h : (fun ξ => (G : V → ℂ) ξ * ((c • H : HomHs V s) : V → ℂ) (-ξ)) =ᵐ[volume]
          fun ξ => c * ((G : V → ℂ) ξ * (H : V → ℂ) (-ξ)) := by
        filter_upwards [coeFn_smul_neg c H] with ξ hξ
        rw [hξ, mul_left_comm]
      rw [integral_congr_ae h, integral_const_mul, smul_eq_mul])
variable (s) in
/-- The **duality pairing** `Ḣ^{−s}(V) × Ḣ^s(V) → ℂ`, `pairing s G H = ∫ G(ξ) H(−ξ) dξ`, as a
continuous bilinear form (of norm `≤ 1`). -/
def pairing : HomHs V (-s) →L[ℂ] HomHs V s →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (pairingₗ s) 1 fun G H => by
    rw [one_mul]; exact norm_integral_mul_neg_le G H
/-- `(R_t h)(ξ) = |ξ|^{2t} conj(h(−ξ))`. -/
def reflectConjFn (t : ℝ) (h : V → ℂ) (ξ : V) : ℂ :=
  ((‖ξ‖ ^ (2 * t) : ℝ) : ℂ) * conj (h (-ξ))
/-- If `ξ ≠ 0`, then the extended norm of `reflectConjFn t h ξ` equals `‖ξ‖ₑ ^ (2 * t) * ‖h
(-ξ)‖ₑ`. -/
theorem enorm_reflectConjFn_of_ne_zero (t : ℝ) (h : V → ℂ) {ξ : V} (hξ : ξ ≠ 0) :
    ‖reflectConjFn t h ξ‖ₑ = ‖ξ‖ₑ ^ (2 * t) * ‖h (-ξ)‖ₑ := by
  unfold reflectConjFn
  rw [enorm_mul, RCLike.enorm_conj]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hξ), ofReal_norm]
/-- `reflectConjFn t h` is almost everywhere strongly measurable with respect to `volume`. -/
theorem aestronglyMeasurable_reflectConjFn (t : ℝ) (h : HomHs V t) :
    AEStronglyMeasurable (reflectConjFn t h) volume := by
  refine AEStronglyMeasurable.mul ?_ ?_
  · exact (Complex.measurable_ofReal.comp (measurable_norm.pow_const (2 * t))).aestronglyMeasurable
  · exact Complex.continuous_conj.comp_aestronglyMeasurable
      (aemeasurable_coe_neg h).aestronglyMeasurable
/-- `∫ |ξ|^{2t'} |R_t h(ξ)|² dξ = ∫ |ξ|^{2t} |h(ξ)|² dξ` when `t + t' = 0`. -/
theorem lintegral_homWeight_mul_reflectConjFn_sq {t t' : ℝ} (ht : t + t' = 0) (h : HomHs V t) :
    ∫⁻ ξ, HomogeneousSobolevL2.homWeight t' ξ * ‖reflectConjFn t h ξ‖ₑ ^ (2 : ℝ) =
      ‖h‖ₑ ^ (2 : ℝ) := by
  rw [← lintegral_homWeight_mul_enorm_neg_sq h]
  refine lintegral_congr_ae ?_
  filter_upwards [HomogeneousSobolevL2.ae_ne_zero (V := V)] with ξ hξ
  rw [enorm_reflectConjFn_of_ne_zero t h hξ, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← mul_assoc]
  unfold HomogeneousSobolevL2.homWeight
  rw [← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr hξ) enorm_ne_top]
  have : 2 * t' + 2 * t * 2 = 2 * t := by linarith
  rw [this]
/-- If `t + t' = 0`, then `reflectConjFn t h` belongs to $L^2$ with respect to `homMeasure V t'`.
-/
theorem memLp_reflectConjFn {t t' : ℝ} (ht : t + t' = 0) (h : HomHs V t) :
    MemLp (reflectConjFn t h) 2 (homMeasure V t') := by
  have hm : AEStronglyMeasurable (reflectConjFn t h) (homMeasure V t') :=
    (aestronglyMeasurable_reflectConjFn t h).mono_ac (homMeasure_absolutelyContinuous t')
  change eLpNorm (reflectConjFn t h) 2 (homMeasure V t') < ∞
  rw [← PDEResLib.eLpNormWithoutMeasurability_eq hm, eLpNorm_two_homMeasure,
    lintegral_homWeight_mul_reflectConjFn_sq ht h]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    enorm_ne_top)
/-- The reflection–conjugation map `R_t : Ḣ^t(V) → Ḣ^{t'}(V)`, `t' = −t`,
`(R_t h)(ξ) = |ξ|^{2t} conj(h(−ξ))`. -/
def reflectConj {t t' : ℝ} (ht : t + t' = 0) (h : HomHs V t) : HomHs V t' :=
  (memLp_reflectConjFn ht h).toLp _
end HomogeneousHsSpaceRef
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/SchwartzHsInner.lean` -/
namespace Library
open MeasureTheory SchwartzMap Filter Topology
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ENNReal
namespace SchwartzHs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The real weight `(1 + |ξ|²)ˢ`. -/
def rweight (s : ℝ) (ξ : V) : ℝ := (1 + ‖ξ‖ ^ 2) ^ s
/-- `‖u‖²_{Hˢ} = ∫ (1 + |ξ|²)ˢ |𝓕u(ξ)|² dξ` as a real number. -/
def hsNormSq (s : ℝ) (u : 𝓢(V, ℂ)) : ℝ := ∫ ξ, rweight s ξ * ‖𝓕 u ξ‖ ^ 2
/-- `(u, v)_{Hˢ} = ∫ (1 + |ξ|²)ˢ 𝓕u(ξ) conj(𝓕v(ξ)) dξ`. -/
def hsInner (s : ℝ) (u v : 𝓢(V, ℂ)) : ℂ :=
  ∫ ξ, ((rweight s ξ : ℝ) : ℂ) * (𝓕 u ξ * conj (𝓕 v ξ))
open FourierSchwartz
end SchwartzHs
end Library

/-! ### From `PDE/FunctionSpaces/SobolevSpace/HsTranslatesNoncompact.lean` -/
namespace Library
open MeasureTheory SchwartzMap Filter Topology FourierSchwartz
open scoped FourierTransform ENNReal ContDiff
namespace SchwartzHs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end SchwartzHs
namespace HsSpaceRef
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end HsSpaceRef
namespace HsUnitary
open Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
end HsUnitary
end Library

end
