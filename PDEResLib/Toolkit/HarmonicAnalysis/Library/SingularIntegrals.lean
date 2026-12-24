import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import Mathlib.MeasureTheory.Group.LIntegral
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Int.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResLib.Toolkit.MeasureTheory.DyadicCubes.Library.DyadicCubes
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import PDEResLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.FundamentalSolution.Library.FundamentalSolution
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-! ## L117: Calderón–Zygmund singular integrals: Hörmander condition, weak type (1,1), Lᵖ boundedness of convolution kernels -/

/-! ### The Hörmander condition from gradient bounds

Ported from `PDE/HarmonicAnalysis/CalderonZygmundHormanderCondition.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace CZKernel
variable {n : ℕ}
/-- Every point of the segment from `x − y` to `x` has norm `> ‖x‖/2` when `2‖y‖ < ‖x‖`. -/
theorem half_norm_lt_of_mem_segment {x y z : EuclideanSpace ℝ (Fin n)} (hxy : 2 * ‖y‖ < ‖x‖)
    (hz : z ∈ segment ℝ (x - y) x) : ‖x‖ / 2 < ‖z‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
  have h1 : ‖x - (x - y + θ • (x - (x - y)))‖ ≤ ‖y‖ := by
    have : x - (x - y + θ • (x - (x - y))) = (1 - θ) • y := by
      rw [sub_sub_cancel, sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have := norm_sub_norm_le x (x - y + θ • (x - (x - y)))
  linarith

/-- Mean value estimate: if `‖∇K(z)‖ ≤ A/‖z‖^(n+1)` for `z ≠ 0`, then for `‖x‖ > 2‖y‖`,
`‖K(x−y) − K(x)‖ ≤ 2^(n+1) A ‖y‖ / ‖x‖^(n+1)`. -/
theorem norm_sub_le_of_fderiv_bound {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Differentiable ℝ K)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : 2 * ‖y‖ < ‖x‖) :
    ‖K (x - y) - K x‖ ≤ 2 ^ (n + 1) * A * ‖y‖ / ‖x‖ ^ (n + 1) := by
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hxy
  have hbound : ∀ z ∈ segment ℝ (x - y) x,
      ‖fderiv ℝ K z‖ ≤ 2 ^ (n + 1) * A / ‖x‖ ^ (n + 1) := by
    intro z hz
    have hz' : ‖x‖ / 2 < ‖z‖ := half_norm_lt_of_mem_segment hxy hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz'; linarith
    refine (hA z hz0).trans ?_
    have hpos : 0 < (‖x‖ / 2) ^ (n + 1) := by positivity
    calc A / ‖z‖ ^ (n + 1) ≤ A / (‖x‖ / 2) ^ (n + 1) := by
          apply div_le_div_of_nonneg_left hA0 hpos
          exact pow_le_pow_left₀ (by positivity) hz'.le _
      _ = 2 ^ (n + 1) * A / ‖x‖ ^ (n + 1) := by
          rw [div_pow]; field_simp
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hK z) hbound
    (convex_segment _ _) (right_mem_segment ℝ (x - y) x) (left_mem_segment ℝ (x - y) x)
  rwa [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div] at h

/-- Pointwise bound on the exterior region, in the form used for the integral: for `2‖w‖ < ‖z‖`,
`‖K(z − w) − K(z)‖ₑ ≤ ofReal (2^(n+1) A ‖w‖ · ‖z‖^(0 − n − 1))`. -/
theorem enorm_sub_le_ofReal_mul_rpow {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Differentiable ℝ K)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    {z w : EuclideanSpace ℝ (Fin n)} (hzw : 2 * ‖w‖ < ‖z‖) :
    ‖K (z - w) - K z‖ₑ ≤
      ENNReal.ofReal (2 ^ (n + 1) * A * ‖w‖ * ‖z‖ ^ ((0 : ℝ) - n - 1)) := by
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hzw
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sub_le_of_fderiv_bound hK hA0 hA hzw).trans_eq ?_)
  rw [show ((0 : ℝ) - n - 1) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hz0.le,
    Real.rpow_natCast, div_eq_mul_inv]

/-- **Hörmander condition** (centered form): for `n ≥ 1`, `r > 0`, `‖y − c‖ ≤ r`,
`∫_{‖x − c‖ > 2r} ‖K(x − y) − K(x − c)‖ dx ≤ 2^n σ_n A`, where `σ_n = unitSphereArea n`. -/
theorem lintegral_enorm_sub_le (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Differentiable ℝ K) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (c y : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (hy : ‖y - c‖ ≤ r) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤
      ENNReal.ofReal (2 ^ n * HomogeneousKernelAnnulus.unitSphereArea n * A) := by
  have h2r : 0 < 2 * r := by linarith
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hmeas' : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  set C : ℝ := 2 ^ (n + 1) * A * ‖y - c‖ with hC
  have hC0 : 0 ≤ C := by positivity
  set F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z =>
    {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖}.indicator
      (fun z => ‖K (z - (y - c)) - K z‖ₑ) z with hF
  have heq : ∀ x : EuclideanSpace ℝ (Fin n),
      {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}.indicator
        (fun x => ‖K (x - y) - K (x - c)‖ₑ) x = F (x - c) := by
    intro x
    simp only [hF, Set.indicator, Set.mem_setOf_eq]
    have : x - c - (y - c) = x - y := by abel
    rw [this]
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) => C * ‖z‖ ^ ((0 : ℝ) - n - 1))
      {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖} :=
    (HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm_E hn (by norm_num) h2r).const_mul C
  calc ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ
      = ∫⁻ x, F (x - c) := by
        rw [← lintegral_indicator hmeas]
        exact lintegral_congr heq
    _ = ∫⁻ z, F z := lintegral_sub_right_eq_self F c
    _ = ∫⁻ z in {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖}, ‖K (z - (y - c)) - K z‖ₑ :=
        lintegral_indicator hmeas' _
    _ ≤ ∫⁻ z in {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖},
          ENNReal.ofReal (C * ‖z‖ ^ ((0 : ℝ) - n - 1)) := by
        refine setLIntegral_mono' hmeas' fun z hz => ?_
        have hz : 2 * r < ‖z‖ := hz
        exact enorm_sub_le_ofReal_mul_rpow hK hA0 hA (by linarith)
    _ = ENNReal.ofReal (∫ z in {z : EuclideanSpace ℝ (Fin n) | 2 * r < ‖z‖},
          C * ‖z‖ ^ ((0 : ℝ) - n - 1)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z => by positivity)]
    _ = ENNReal.ofReal (C * (HomogeneousKernelAnnulus.unitSphereArea n *
          ((2 * r) ^ ((0 : ℝ) - 1) / (1 - 0)))) := by
        rw [integral_const_mul,
          HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm_eq_E hn (by norm_num) h2r]
    _ ≤ ENNReal.ofReal (2 ^ n * HomogeneousKernelAnnulus.unitSphereArea n * A) := by
        apply ENNReal.ofReal_le_ofReal
        have hσ := HomogeneousKernelAnnulus.unitSphereArea_nonneg n
        rw [show ((0 : ℝ) - 1) = -1 by ring, Real.rpow_neg_one, hC]
        calc 2 ^ (n + 1) * A * ‖y - c‖ *
              (HomogeneousKernelAnnulus.unitSphereArea n * ((2 * r)⁻¹ / (1 - 0)))
            = 2 ^ n * HomogeneousKernelAnnulus.unitSphereArea n * A * (‖y - c‖ / r) := by
              field_simp
              ring
          _ ≤ 2 ^ n * HomogeneousKernelAnnulus.unitSphereArea n * A * 1 := by
              gcongr
              exact (div_le_one hr).mpr hy
          _ = 2 ^ n * HomogeneousKernelAnnulus.unitSphereArea n * A := mul_one _

end CZKernel
end

end Library

/-! ### Convolution with a kernel as a Fourier multiplier

Ported from `PDE/HarmonicAnalysis/CalderonZygmundConvolutionBridge.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory ConvolutionL2
open scoped FourierTransform ENNReal RealInnerProductSpace
noncomputable section
namespace CZKernel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The convolution integrand `y ↦ K(x − y) h(y)` is integrable for bounded measurable `K`, integrable `h`. -/
theorem integrable_conv_integrand {K h : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : V) :
    Integrable (fun y => K (x - y) * h y) :=
  hh.bdd_mul (hKm.comp_measurePreserving (measurePreserving_sub_left x))
    (Filter.Eventually.of_forall fun y => hK (x - y))

/-- If `∀ x, ‖K x‖ ≤ M` and `h` is integrable, then the norm of `conv K h x` is bounded above by
`M * ∫ y, ‖h y‖`. -/
theorem norm_conv_le {K h : V → ℂ} {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : V) :
    ‖conv K h x‖ ≤ M * ∫ y, ‖h y‖ := by
  unfold conv
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hh.norm.const_mul M) (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

/-- Assume `K` is almost everywhere strongly measurable with respect to `volume`, `∀ x, ‖K x‖ ≤
M`, `h₁` is integrable, and `h₂` is integrable. Then `conv K` preserves addition. -/
theorem conv_add {K h₁ h₂ : V → ℂ} {M : ℝ} (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ x, ‖K x‖ ≤ M) (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) :
    conv K (h₁ + h₂) = conv K h₁ + conv K h₂ := by
  funext x
  simp only [conv, Pi.add_apply, mul_add]
  exact integral_add (integrable_conv_integrand hKm hK hh₁ x) (integrable_conv_integrand hKm hK hh₂ x)

/-- `m · 𝓕h` is integrable for `m` integrable and `h` integrable (`𝓕 h` is bounded). -/
theorem integrable_mul_fourier {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) :
    Integrable (fun w => m w * 𝓕 h w) := by
  have := hm.bdd_mul (c := ∫ ξ, ‖h ξ‖)
    (FourierL2.continuous_fourier_of_integrable hh).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => FourierL2.norm_fourier_le h w)
  simpa only [mul_comm] using this

/-- The modulated multiplier `w ↦ 𝐞⟪w, x⟫ m(w)` is integrable. -/
theorem integrable_modulate {m : V → ℂ} (hm : Integrable m) (x : V) :
    Integrable (fun w => (𝐞 ⟪w, x⟫ : ℂ) * m w) := by
  refine hm.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · exact (Circle.norm_coe _).le

/-- The Fourier transform of the modulated multiplier is the translated inverse transform:
`𝓕 (𝐞⟪·, x⟫ m) (y) = 𝓕⁻ m (x − y)`. -/
theorem fourier_modulate (m : V → ℂ) (x y : V) :
    𝓕 (fun w => (𝐞 ⟪w, x⟫ : ℂ) * m w) y = 𝓕⁻ m (x - y) := by
  rw [Real.fourier_eq, Real.fourierInv_eq]
  congr 1
  funext w
  rw [Circle.smul_def, Circle.smul_def, inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul,
    Circle.coe_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- [tbnode: ref:03abecf94ee9e8588f55e878] **The convolution theorem**: `(𝓕⁻m) ∗ h = 𝓕⁻(m · 𝓕h)` pointwise for integrable `m`, `h`. -/
theorem conv_fourierInv_eq {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) (x : V) :
    conv (𝓕⁻ m) h x = 𝓕⁻ (fun w => m w * 𝓕 h w) x := by
  unfold conv
  simp_rw [← fourier_modulate m x]
  rw [FourierL2.integral_fourier_mul_eq (integrable_modulate hm x) hh, Real.fourierInv_eq]
  congr 1
  funext w
  rw [Circle.smul_def, smul_eq_mul]
  ring

/-- If `m` is integrable and `h` is integrable, then `conv (𝓕⁻ m) h` is continuous. -/
theorem continuous_conv_fourierInv {m h : V → ℂ} (hm : Integrable m) (hh : Integrable h) :
    Continuous (conv (𝓕⁻ m) h) := by
  have : conv (𝓕⁻ m) h = 𝓕⁻ (fun w => m w * 𝓕 h w) := funext (conv_fourierInv_eq hm hh)
  rw [this]
  exact FourierL2.continuous_fourierInv_of_integrable (integrable_mul_fourier hm hh)

/-- Plancherel for the inverse transform of an integrable function (extended sense). -/
theorem lintegral_enorm_fourierInv_sq {G : V → ℂ} (hG : Integrable G) :
    ∫⁻ x, ‖𝓕⁻ G x‖ₑ ^ 2 = ∫⁻ w, ‖G w‖ₑ ^ 2 := by
  rw [Real.fourierInv_eq_fourier_comp_neg,
    ← LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq
      (hG.comp_neg)]
  exact lintegral_neg_eq_self (fun w => ‖G w‖ₑ ^ 2)

/-- Plancherel bound: `∫ |𝓕⁻m ∗ h|² ≤ C₀² ∫ |h|²` when `|m| ≤ C₀` (both sides may be `∞`). -/
theorem lintegral_enorm_conv_fourierInv_sq_le {m : V → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) {h : V → ℂ} (hh : Integrable h) :
    ∫⁻ x, ‖conv (𝓕⁻ m) h x‖ₑ ^ 2 ≤ ENNReal.ofReal (C₀ ^ 2) * ∫⁻ x, ‖h x‖ₑ ^ 2 := by
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hconv : (fun x => conv (𝓕⁻ m) h x) = 𝓕⁻ (fun w => m w * 𝓕 h w) :=
    funext (conv_fourierInv_eq hm hh)
  simp_rw [hconv]
  rw [lintegral_enorm_fourierInv_sq (integrable_mul_fourier hm hh),
    LittlewoodPaleySquare.lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [enorm_mul, mul_pow, ENNReal.ofReal_pow hC₀0]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC₀ w)

end CZKernel
end

end Library

/-! ### The adjoint kernel and the duality pairing

Ported from `PDE/HarmonicAnalysis/CalderonZygmundAdjointKernel.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory ConvolutionL2
open scoped FourierTransform ENNReal RealInnerProductSpace
noncomputable section
namespace CZKernel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- The adjoint kernel `K̃(z) = conj (K (−z))`. -/
def adjKernel (K : V → ℂ) : V → ℂ := fun z => (starRingEnd ℂ) (K (-z))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The norm of `adjKernel K z` equals the norm of `K (-z)`. -/
theorem norm_adjKernel (K : V → ℂ) (z : V) : ‖adjKernel K z‖ = ‖K (-z)‖ := by
  simp [adjKernel]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `K` is continuous, then `adjKernel K` is continuous. -/
theorem continuous_adjKernel {K : V → ℂ} (hK : Continuous K) : Continuous (adjKernel K) :=
  Complex.continuous_conj.comp (hK.comp continuous_neg)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `K` is differentiable, then `adjKernel K` is differentiable. -/
theorem differentiable_adjKernel {K : V → ℂ} (hK : Differentiable ℝ K) :
    Differentiable ℝ (adjKernel K) :=
  Complex.conjCLE.differentiable.comp (hK.comp differentiable_id.neg)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `D K̃ (z) = conj ∘ D K (−z) ∘ (−id)`. -/
theorem hasFDerivAt_adjKernel {K : V → ℂ} (hK : Differentiable ℝ K) (z : V) :
    HasFDerivAt (adjKernel K)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ K (-z) ∘L (-ContinuousLinearMap.id ℝ V))) z := by
  have h1 : HasFDerivAt (fun z : V => -z) (-ContinuousLinearMap.id ℝ V) z := (hasFDerivAt_id z).neg
  have h2 := (hK (-z)).hasFDerivAt.comp z h1
  exact Complex.conjCLE.hasFDerivAt.comp z h2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `K` is differentiable, then the norm of `fderiv ℝ (adjKernel K) z` equals the norm of
`fderiv ℝ K (-z)`. -/
theorem norm_fderiv_adjKernel {K : V → ℂ} (hK : Differentiable ℝ K) (z : V) :
    ‖fderiv ℝ (adjKernel K) z‖ = ‖fderiv ℝ K (-z)‖ := by
  rw [(hasFDerivAt_adjKernel hK z).fderiv]
  have h : ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ K (-z) ∘L (-ContinuousLinearMap.id ℝ V))) =
      ((Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ) : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ K (-z) ∘L (-ContinuousLinearMap.id ℝ V)) :=
    rfl
  rw [h, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp, ContinuousLinearMap.comp_neg,
    norm_neg, ContinuousLinearMap.comp_id]

/-- `conj (𝐞 (−a)) = 𝐞 a`. -/
theorem conj_fourierChar_neg (a : ℝ) :
    (starRingEnd ℂ) ((Real.fourierChar (-a) : Circle) : ℂ) = (Real.fourierChar a : Circle) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- `K̃ = 𝓕⁻(conj m)` when `K = 𝓕⁻ m` (any `m`; the junk values agree too). -/
theorem adjKernel_fourierInv (m : V → ℂ) :
    adjKernel (𝓕⁻ m) = 𝓕⁻ (fun w => (starRingEnd ℂ) (m w)) := by
  funext z
  simp only [adjKernel]
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
  congr 1
  funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, inner_neg_right,
    conj_fourierChar_neg]

/-- The integrand of the pairing identity. -/
theorem integrable_pairing_integrand {K f g : V → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hg : Integrable g) :
    Integrable (Function.uncurry fun x y => K (x - y) * f y * (starRingEnd ℂ) (g x))
      (volume.prod volume) := by
  have hgc : Integrable (fun x => (starRingEnd ℂ) (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have h1 : Integrable (fun z : V × V => (starRingEnd ℂ) (g z.1) * f z.2) (volume.prod volume) :=
    hgc.mul_prod hf
  have hKm : AEStronglyMeasurable (fun z : V × V => K (z.1 - z.2)) (volume.prod volume) :=
    (hKc.measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have h2 := h1.bdd_mul hKm (Filter.Eventually.of_forall fun z => hK (z.1 - z.2))
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry]
  ring

/-- `conj (K̃ ⋆ g)(y) = ∫ K(x − y) conj g(x) dx`. -/
theorem conj_conv_adjKernel (K g : V → ℂ) (y : V) :
    (starRingEnd ℂ) (conv (adjKernel K) g y) = ∫ x, K (x - y) * (starRingEnd ℂ) (g x) := by
  unfold conv adjKernel
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_conj, neg_sub]

/-- **Pairing identity**: `∫ (K ∗ f) conj g = ∫ f conj (K̃ ∗ g)` for bounded continuous `K`,
integrable `f, g`. -/
theorem integral_conv_mul_conj {K f g : V → ℂ} {M : ℝ} (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M)
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x, conv K f x * (starRingEnd ℂ) (g x) =
      ∫ y, f y * (starRingEnd ℂ) (conv (adjKernel K) g y) := by
  have hL : ∀ x, conv K f x * (starRingEnd ℂ) (g x) =
      ∫ y, K (x - y) * f y * (starRingEnd ℂ) (g x) := fun x => by
    unfold conv; rw [integral_mul_const]
  have hR : ∀ y, f y * (starRingEnd ℂ) (conv (adjKernel K) g y) =
      ∫ x, K (x - y) * f y * (starRingEnd ℂ) (g x) := fun y => by
    rw [conj_conv_adjKernel, ← integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [hL, hR]
  exact integral_integral_swap (integrable_pairing_integrand hKc hK hf hg)

/-- `(volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ` equals one. -/
theorem volume_univ_zero_dim : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
  have h := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet (μ := volume))
  rw [Set.preimage_univ, volume_pi, Measure.pi_univ] at h
  simp at h
  exact h.symm

/-- `(volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ` equals one. -/
theorem measureReal_univ_zero_dim :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
  rw [measureReal_def, volume_univ_zero_dim, ENNReal.toReal_one]

/-- `⟪v, w⟫` vanishes. -/
theorem inner_zero_dim (v w : EuclideanSpace ℝ (Fin 0)) : ⟪v, w⟫ = 0 := by
  rw [Subsingleton.elim v 0, inner_zero_left]

/-- On the one-point space every integral is the value at the point. -/
theorem integral_zero_dim (F : EuclideanSpace ℝ (Fin 0) → ℂ) (x : EuclideanSpace ℝ (Fin 0)) :
    ∫ v, F v = F x := by
  rw [integral_unique, measureReal_univ_zero_dim, one_smul]
  exact congrArg F (Subsingleton.elim _ _)

/-- `𝓕 f w` equals `f x`. -/
theorem fourier_zero_dim (f : EuclideanSpace ℝ (Fin 0) → ℂ) (w x : EuclideanSpace ℝ (Fin 0)) :
    𝓕 f w = f x := by
  rw [Real.fourier_eq, integral_zero_dim _ x, inner_zero_dim, neg_zero, AddChar.map_zero_eq_one,
    one_smul]

/-- `𝓕⁻ f w` equals `f x`. -/
theorem fourierInv_zero_dim (f : EuclideanSpace ℝ (Fin 0) → ℂ) (w x : EuclideanSpace ℝ (Fin 0)) :
    𝓕⁻ f w = f x := by
  rw [Real.fourierInv_eq, integral_zero_dim _ x, inner_zero_dim, AddChar.map_zero_eq_one, one_smul]

/-- The zero-dimensional case: on `EuclideanSpace ℝ (Fin 0)` (one point, `volume univ = 1`) the
multiplier `𝓕⁻(m · 𝓕 f)` is `m 0 * f`, so `‖𝓕⁻(m 𝓕 f)‖_p ≤ C₀ ‖f‖_p` when `|m| ≤ C₀`. -/
theorem eLpNorm_fourierInv_mul_fourier_le_zero_dim {m : EuclideanSpace ℝ (Fin 0) → ℂ} {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (f : EuclideanSpace ℝ (Fin 0) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ (fun w => m w * 𝓕 f w)) p volume ≤ ENNReal.ofReal C₀ * eLpNorm f p volume := by
  have h : 𝓕⁻ (fun w => m w * 𝓕 f w) = (m 0) • f := by
    funext x
    rw [fourierInv_zero_dim _ x 0, fourier_zero_dim f 0 x, Pi.smul_apply, smul_eq_mul]
  rw [h, eLpNorm_const_smul, ← ofReal_norm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hC₀ 0)) le_rfl

end CZKernel
end

end Library

/-! ### Enlarged cubes

Ported from `PDE/HarmonicAnalysis/LittlewoodPaleyWeakType.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory SchwartzMap Metric Set CalderonZygmund
open scoped ENNReal
noncomputable section
namespace LittlewoodPaleySquare
variable {n : ℕ}
/-- The enlarged cube `Q* = closedBall c_Q (2 n 2^j)` (every point of `Q` is within `n 2^j` of the
corner `c_Q`). -/
def enlargedCube (Q : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBall Q.corner (2 * (n * 2 ^ Q.j))

/-- `(enlargedCube Q)ᶜ` equals `{x | 2 * (n * 2 ^ Q.j) < ‖x - Q.corner‖}`. -/
theorem compl_enlargedCube (Q : DyadicCube n) :
    (enlargedCube Q)ᶜ = {x | 2 * (n * 2 ^ Q.j) < ‖x - Q.corner‖} := by
  ext x
  simp [enlargedCube, mem_closedBall, dist_eq_norm, not_le]

/-- `|Q*| = (2n)^n |B(0,1)| |Q|`. -/
theorem volume_enlargedCube (Q : DyadicCube n) :
    volume (enlargedCube Q) =
      ENNReal.ofReal ((2 * n : ℝ) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        volume Q.set := by
  have hj := DyadicCube.two_zpow_pos Q.j
  rw [enlargedCube, Measure.addHaar_closedBall volume _ (by positivity), finrank_euclideanSpace_fin,
    DyadicCube.volume_set, ← ENNReal.ofReal_pow hj.le, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 3
  ring

/-- `∫_Q ‖b_Q‖ = ∫ ‖b_Q‖`. -/
theorem setLIntegral_enorm_badPart {f : EuclideanSpace ℝ (Fin n) → ℂ} (l : ℝ) (Q : DyadicCube n) :
    ∫⁻ y in Q.set, ‖badPart f l Q y‖ₑ = ∫⁻ y, ‖badPart f l Q y‖ₑ := by
  rw [← lintegral_indicator Q.measurableSet_set]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Q.set
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, badPart_of_notMem hy, enorm_zero]

/-- The union `Ω* = ⋃_Q Q*` of the enlarged Calderón–Zygmund cubes. -/
def enlargedSet (f : EuclideanSpace ℝ (Fin n) → ℂ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ Q ∈ czCubes f l, enlargedCube Q

/-- If `Q ∈ czCubes f l`, then `(enlargedSet f l)ᶜ` is contained in `(enlargedCube Q)ᶜ`. -/
theorem compl_enlargedSet_subset {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ} {Q : DyadicCube n}
    (hQ : Q ∈ czCubes f l) : (enlargedSet f l)ᶜ ⊆ (enlargedCube Q)ᶜ :=
  Set.compl_subset_compl.mpr (Set.subset_biUnion_of_mem (u := fun Q : DyadicCube n => enlargedCube Q) hQ)

/-- `|Ω*| ≤ (2n)^n |B(0,1)| ‖f‖₁ / λ`. -/
theorem volume_enlargedSet_le {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ} (hl : 0 < l) :
    volume (enlargedSet f l) ≤
      ENNReal.ofReal ((2 * n : ℝ) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ((∫⁻ x, ‖f x‖ₑ) / ENNReal.ofReal l) := by
  refine (measure_biUnion_le volume countable_czCubes fun Q : DyadicCube n => enlargedCube Q).trans ?_
  simp_rw [volume_enlargedCube]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact tsum_volume_czCubes_le hl

/-- Splitting `{Sf > λ}`: if `Sf ≤ Sg + Sb` and `Sf > λ` then `Sg > λ/2` or `Sb > λ/2`. -/
theorem lt_half_or_lt_half {a b c : ℝ≥0∞} {l : ℝ} (hl : 0 < l) (hab : a ≤ b + c)
    (h : ENNReal.ofReal l < a) : ENNReal.ofReal (l / 2) < b ∨ ENNReal.ofReal (l / 2) < c := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have : b + c ≤ ENNReal.ofReal l := by
    calc b + c ≤ ENNReal.ofReal (l / 2) + ENNReal.ofReal (l / 2) := add_le_add hcon.1 hcon.2
      _ = ENNReal.ofReal l := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact absurd (h.trans_le hab) (not_lt.mpr this)

/-- The Chebyshev bound on the restricted measure:
`|{Sb > λ/2} ∖ Ω*| ≤ (∫_{(Ω*)ᶜ} Sb) / (λ/2)`. -/
theorem volume_inter_compl_le {s : Set (EuclideanSpace ℝ (Fin n))}
    {S : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hS : Measurable S) {l : ℝ} (hl : 0 < l) :
    volume ({x | ENNReal.ofReal (l / 2) < S x} ∩ sᶜ) ≤
      (∫⁻ x in sᶜ, S x) / ENNReal.ofReal (l / 2) := by
  have h1 : volume ({x | ENNReal.ofReal (l / 2) < S x} ∩ sᶜ) ≤
      (volume.restrict sᶜ) {x | ENNReal.ofReal (l / 2) ≤ S x} := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const hS)]
    refine measure_mono (Set.inter_subset_inter_left _ fun x hx => ?_)
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact hx.le
  refine h1.trans (meas_ge_le_lintegral_div hS.aemeasurable ?_ ENNReal.ofReal_ne_top)
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end LittlewoodPaleySquare
end

end Library

/-! ### Weak type (1,1) of Calderón–Zygmund convolution operators

Ported from `PDE/HarmonicAnalysis/CalderonZygmundWeakType11.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Metric Set CalderonZygmund ConvolutionL2 LittlewoodPaleySquare
open scoped ENNReal
noncomputable section
namespace CZKernel
variable {n : ℕ}
/-- The integrand `y ↦ K(x − y) h(y)` is integrable. -/
theorem integrable_conv_integrand_of_continuous {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => K (x - y) * h y) :=
  hh.bdd_mul ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => hK (x - y))

/-- `K ∗ h` is continuous (dominated convergence). -/
theorem continuous_conv_of_continuous {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) : Continuous (conv K h) := by
  refine continuous_of_dominated (bound := fun y => M * ‖h y‖) (fun x =>
    ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hh.aestronglyMeasurable) (fun x => Filter.Eventually.of_forall fun y => ?_)
    (hh.norm.const_mul M) (Filter.Eventually.of_forall fun y =>
      (hKc.comp (continuous_id.sub continuous_const)).mul continuous_const)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

/-- Assume `K` is continuous, `∀ x, ‖K x‖ ≤ M`, and `h` is integrable. Then the map `fun x =>
‖conv K h x‖ₑ` is measurable. -/
theorem measurable_enorm_conv {K h : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hh : Integrable h) :
    Measurable fun x => ‖conv K h x‖ₑ :=
  (continuous_conv_of_continuous hKc hK hh).measurable.enorm

/-- `K ∗ f = K ∗ g + K ∗ (f − g)`. -/
theorem conv_eq_conv_add_conv_sub {K f g : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f) (hg : Integrable g)
    (x : EuclideanSpace ℝ (Fin n)) :
    conv K f x = conv K g x + conv K (f - g) x := by
  unfold conv
  rw [← integral_add (integrable_conv_integrand_of_continuous hKc hK hg x)
    (integrable_conv_integrand_of_continuous hKc hK (hf.sub hg) x)]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  ring

/-- **Mean-zero representation**: `K ∗ b_Q (x) = ∫_Q (K(x − y) − K(x − c_Q)) b_Q(y) dy`. -/
theorem conv_badPart_eq {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ)
    (Q : DyadicCube n) (x : EuclideanSpace ℝ (Fin n)) :
    conv K (badPart f l Q) x =
      ∫ y in Q.set, (K (x - y) - K (x - Q.corner)) * badPart f l Q y := by
  have hb : Integrable (badPart f l Q) := integrable_badPart hf Q
  have h1 : Integrable (fun y => K (x - y) * badPart f l Q y) :=
    integrable_conv_integrand_of_continuous hKc hK hb x
  have h2 : Integrable (fun y => K (x - Q.corner) * badPart f l Q y) := hb.const_mul _
  have h3 : ∫ y in Q.set, K (x - Q.corner) * badPart f l Q y = 0 := by
    rw [integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => badPart_of_notMem hy,
      integral_badPart, mul_zero]
  simp_rw [sub_mul]
  rw [integral_sub h1.integrableOn h2.integrableOn, h3, sub_zero, conv,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [badPart_of_notMem hy, mul_zero]]

/-- `‖K ∗ b_Q (x)‖ ≤ ∫_Q ‖K(x − y) − K(x − c_Q)‖ ‖b_Q(y)‖ dy`. -/
theorem enorm_conv_badPart_le {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ)
    (Q : DyadicCube n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖conv K (badPart f l Q) x‖ₑ ≤
      ∫⁻ y in Q.set, ‖K (x - y) - K (x - Q.corner)‖ₑ * ‖badPart f l Q y‖ₑ := by
  rw [conv_badPart_eq hKc hK hf l Q x]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  simp_rw [enorm_mul]

/-- **The bad part away from its cube**: `∫_{(Q*)ᶜ} ‖K ∗ b_Q‖ ≤ C_H ‖b_Q‖₁`. -/
theorem lintegral_compl_enlargedCube_conv_le (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) {CH : ℝ≥0∞} (hCH : CH ≠ ∞)
    (hH : ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ CH)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) (Q : DyadicCube n) :
    ∫⁻ x in (enlargedCube Q)ᶜ, ‖conv K (badPart f l Q) x‖ₑ ≤
      CH * ∫⁻ x, ‖badPart f l Q x‖ₑ := by
  have hb : Integrable (badPart f l Q) := integrable_badPart hf Q
  have hr : (0 : ℝ) < n * 2 ^ Q.j := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y =>
    ‖K (x - y) - K (x - Q.corner)‖ₑ with hF
  have hFmeas : Measurable (Function.uncurry F) := by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        K (p.1 - p.2) - K (p.1 - Q.corner) :=
      (hKc.comp (continuous_fst.sub continuous_snd)).sub
        (hKc.comp (continuous_fst.sub continuous_const))
    exact hc.measurable.enorm
  have hprod : AEMeasurable (Function.uncurry fun x y => F x y * ‖badPart f l Q y‖ₑ)
      ((volume.restrict (enlargedCube Q)ᶜ).prod (volume.restrict Q.set)) :=
    hFmeas.aemeasurable.mul hb.aestronglyMeasurable.enorm.restrict.comp_snd
  calc ∫⁻ x in (enlargedCube Q)ᶜ, ‖conv K (badPart f l Q) x‖ₑ
      ≤ ∫⁻ x in (enlargedCube Q)ᶜ, ∫⁻ y in Q.set, F x y * ‖badPart f l Q y‖ₑ :=
        lintegral_mono fun x => enorm_conv_badPart_le hKc hK hf l Q x
    _ = ∫⁻ y in Q.set, ∫⁻ x in (enlargedCube Q)ᶜ, F x y * ‖badPart f l Q y‖ₑ :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ y in Q.set, (∫⁻ x in (enlargedCube Q)ᶜ, F x y) * ‖badPart f l Q y‖ₑ := by
        refine lintegral_congr fun y => ?_
        exact lintegral_mul_const' _ _ enorm_ne_top
    _ ≤ ∫⁻ y in Q.set, CH * ‖badPart f l Q y‖ₑ := by
        refine setLIntegral_mono' Q.measurableSet_set fun y hy => ?_
        gcongr
        rw [compl_enlargedCube]
        exact hH Q.corner y _ hr (DyadicCube.norm_sub_le_of_mem hy Q.corner_mem_set)
    _ = CH * ∫⁻ y in Q.set, ‖badPart f l Q y‖ₑ := lintegral_const_mul' _ _ hCH
    _ = CH * ∫⁻ y, ‖badPart f l Q y‖ₑ := by rw [setLIntegral_enorm_badPart]

/-- `K ∗ (f − g) = ∑_Q K ∗ b_Q` pointwise. -/
theorem conv_sub_goodPart_eq_tsum {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    conv K (f - goodPart f l) x =
      ∑' Q : czCubes f l, conv K (badPart f l (Q : DyadicCube n)) x := by
  have hb : Integrable (f - goodPart f l) := integrable_sub_goodPart hf
  have hint := integrable_conv_integrand_of_continuous hKc hK hb x
  rw [conv, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := czSet f l)
      (fun y hy => by rw [sub_goodPart_eq_zero_of_notMem hy, mul_zero]),
    ← iUnion_czCubes_subtype,
    integral_iUnion (fun Q => Q.1.measurableSet_set) pairwise_disjoint_czCubes_subtype
      hint.integrableOn]
  refine tsum_congr fun Q => ?_
  rw [← integral_indicator Q.1.measurableSet_set, conv]
  congr 1
  funext y
  rw [Set.indicator_mul_right, indicator_sub_goodPart Q.2]

/-- `∫_{(Ω*)ᶜ} ‖K ∗ (f − g)‖ ≤ 2 C_H ‖f‖₁`. -/
theorem lintegral_compl_enlargedSet_conv_le (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    {M : ℝ} (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) {CH : ℝ≥0∞} (hCH : CH ≠ ∞)
    (hH : ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ CH)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) (l : ℝ) :
    ∫⁻ x in (enlargedSet f l)ᶜ, ‖conv K (f - goodPart f l) x‖ₑ ≤ 2 * CH * ∫⁻ x, ‖f x‖ₑ := by
  have hmeas : ∀ Q : czCubes f l, AEMeasurable
      (fun x => ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ)
      (volume.restrict (enlargedSet f l)ᶜ) := fun Q =>
    (measurable_enorm_conv hKc hK (integrable_badPart hf _)).aemeasurable
  calc ∫⁻ x in (enlargedSet f l)ᶜ, ‖conv K (f - goodPart f l) x‖ₑ
      ≤ ∫⁻ x in (enlargedSet f l)ᶜ,
          ∑' Q : czCubes f l, ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [conv_sub_goodPart_eq_tsum hKc hK hf l x]
        exact enorm_tsum_le_tsum_enorm
    _ = ∑' Q : czCubes f l, ∫⁻ x in (enlargedSet f l)ᶜ,
          ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ := lintegral_tsum hmeas
    _ ≤ ∑' Q : czCubes f l, ∫⁻ x in (enlargedCube (Q : DyadicCube n))ᶜ,
          ‖conv K (badPart f l (Q : DyadicCube n)) x‖ₑ :=
        ENNReal.tsum_le_tsum fun Q => lintegral_mono_set (compl_enlargedSet_subset Q.2)
    _ ≤ ∑' Q : czCubes f l, CH * ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ :=
        ENNReal.tsum_le_tsum fun Q =>
          lintegral_compl_enlargedCube_conv_le hn hKc hK hCH hH hf l Q
    _ = CH * ∑' Q : czCubes f l, ∫⁻ x, ‖badPart f l (Q : DyadicCube n) x‖ₑ := ENNReal.tsum_mul_left
    _ ≤ CH * (2 * ∫⁻ x, ‖f x‖ₑ) := by gcongr; exact tsum_lintegral_enorm_badPart_le
    _ = 2 * CH * ∫⁻ x, ‖f x‖ₑ := by ring

/-- The weak type `(1,1)` constant: `4 C₂ 2^n + (2n)^n |B(0,1)| + 4 C_H + 1`. -/
def weakConst (n : ℕ) (CH : ℝ≥0∞) (C₂ : ℝ) : ℝ :=
  4 * C₂ * 2 ^ n + (2 * n : ℝ) ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal +
    4 * CH.toReal + 1

/-- Chebyshev for the square: `|{ε < S}| ≤ (∫ S²)/ε²`. -/
theorem volume_lt_le_lintegral_sq_div {S : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hS : Measurable S)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε : ε ≠ ∞) :
    volume {x | ε < S x} ≤ (∫⁻ x, S x ^ 2) / ε ^ 2 := by
  have h1 : {x | ε < S x} ⊆ {x | ε ^ 2 ≤ S x ^ 2} := fun x hx => by
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact pow_le_pow_left' hx.le 2
  refine (measure_mono h1).trans ?_
  exact meas_ge_le_lintegral_div (hS.pow_const 2).aemeasurable (pow_ne_zero 2 hε0)
    (ENNReal.pow_ne_top hε)

/-- **Weak type `(1,1)` for a Calderón–Zygmund convolution operator**: for `n ≥ 1`, a bounded
continuous kernel `K` with Hörmander constant `C_H` and `L²` constant `C₂`,
`|{‖K ∗ f‖ > λ}| ≤ (weakConst n C_H C₂ / λ) ‖f‖₁` for all integrable `f` and `λ > 0`. -/
theorem weakType11 (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hKc : Continuous K)
    (hK : ∀ x, ‖K x‖ ≤ M) {CH : ℝ≥0∞} (hCH : CH ≠ ∞)
    (hH : ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤ CH)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hL2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ, Integrable h →
      ∫⁻ x, ‖conv K h x‖ₑ ^ 2 ≤ ENNReal.ofReal C₂ * ∫⁻ x, ‖h x‖ₑ ^ 2)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) {l : ℝ} (hl : 0 < l) :
    volume {x | ENNReal.ofReal l < ‖conv K f x‖ₑ} ≤
      ENNReal.ofReal (weakConst n CH C₂ / l) * ∫⁻ x, ‖f x‖ₑ := by
  set B : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hB
  have hBt : B ≠ ∞ := measure_ball_lt_top.ne
  set c₁ : ℝ := 4 * C₂ * 2 ^ n with hc₁
  set c₂ : ℝ := (2 * n : ℝ) ^ n * B.toReal with hc₂
  set c₃ : ℝ := 4 * CH.toReal with hc₃
  have hconst : weakConst n CH C₂ = c₁ + c₂ + c₃ + 1 := rfl
  set g := goodPart f l with hg
  set b := f - goodPart f l with hb
  have hgi : Integrable g := integrable_goodPart hf
  have hbi : Integrable b := integrable_sub_goodPart hf
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ with hI
  have hl2 : 0 < l / 2 := by positivity
  have hl2' : ENNReal.ofReal (l / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hl2).ne'
  -- the splitting
  have hsplit : {x | ENNReal.ofReal l < ‖conv K f x‖ₑ} ⊆
      {x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} ∪
        (enlargedSet f l ∪ ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩
          (enlargedSet f l)ᶜ)) := by
    intro x hx
    have hle : ‖conv K f x‖ₑ ≤ ‖conv K g x‖ₑ + ‖conv K b x‖ₑ := by
      rw [conv_eq_conv_add_conv_sub hKc hK hf hgi x]
      exact enorm_add_le _ _
    rcases lt_half_or_lt_half hl hle hx with h1 | h2
    · exact Or.inl h1
    · by_cases hΩ : x ∈ enlargedSet f l
      · exact Or.inr (Or.inl hΩ)
      · exact Or.inr (Or.inr ⟨h2, hΩ⟩)
  -- the good part
  have hgood : volume {x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} ≤
      ENNReal.ofReal (c₁ / l) * I := by
    refine (volume_lt_le_lintegral_sq_div (measurable_enorm_conv hKc hK hgi) hl2'
      ENNReal.ofReal_ne_top).trans ?_
    have h2 := lintegral_enorm_goodPart_sq_le hn hf hl (l := l)
    calc (∫⁻ x, ‖conv K g x‖ₑ ^ 2) / ENNReal.ofReal (l / 2) ^ 2
        ≤ ENNReal.ofReal C₂ * (2 ^ n * ENNReal.ofReal l * I) / ENNReal.ofReal (l / 2) ^ 2 := by
          gcongr
          exact (hL2 g hgi).trans (by gcongr)
      _ = ENNReal.ofReal (C₂ * (2 ^ n * l) / (l / 2) ^ 2) * I := by
          have e : ENNReal.ofReal (C₂ * (2 ^ n * l) / (l / 2) ^ 2) =
              ENNReal.ofReal C₂ * (2 ^ n * ENNReal.ofReal l) / ENNReal.ofReal (l / 2) ^ 2 := by
            conv_lhs => rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hC₂,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hl2.le]
          rw [e]
          simp only [div_eq_mul_inv]
          ring
      _ = ENNReal.ofReal (c₁ / l) * I := by
          congr 2
          rw [hc₁]
          field_simp
          ring
  -- the enlarged cubes
  have hΩ : volume (enlargedSet f l) ≤ ENNReal.ofReal (c₂ / l) * I := by
    refine (volume_enlargedSet_le hl).trans (le_of_eq ?_)
    rw [← hB, hc₂, ENNReal.ofReal_div_of_pos hl, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hBt, div_eq_mul_inv, div_eq_mul_inv]
    ring
  -- the bad part outside `Ω*`
  have hbadpart : volume ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩
      (enlargedSet f l)ᶜ) ≤ ENNReal.ofReal (c₃ / l) * I := by
    refine (volume_inter_compl_le (measurable_enorm_conv hKc hK hbi) hl).trans ?_
    calc (∫⁻ x in (enlargedSet f l)ᶜ, ‖conv K b x‖ₑ) / ENNReal.ofReal (l / 2)
        ≤ (2 * CH * I) / ENNReal.ofReal (l / 2) :=
          ENNReal.div_le_div_right (lintegral_compl_enlargedSet_conv_le hn hKc hK hCH hH hf l) _
      _ = ENNReal.ofReal (c₃ / l) * I := by
          have e : c₃ / l = (2 * CH.toReal) / (l / 2) := by rw [hc₃]; field_simp; ring
          rw [e, ENNReal.ofReal_div_of_pos hl2, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hCH, ENNReal.ofReal_ofNat]
          simp only [div_eq_mul_inv]
          ring
  -- sum
  calc volume {x | ENNReal.ofReal l < ‖conv K f x‖ₑ}
      ≤ volume ({x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} ∪
          (enlargedSet f l ∪ ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩
            (enlargedSet f l)ᶜ))) := measure_mono hsplit
    _ ≤ volume {x | ENNReal.ofReal (l / 2) < ‖conv K g x‖ₑ} +
          (volume (enlargedSet f l) +
            volume ({x | ENNReal.ofReal (l / 2) < ‖conv K b x‖ₑ} ∩ (enlargedSet f l)ᶜ)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (c₁ / l) * I + (ENNReal.ofReal (c₂ / l) * I + ENNReal.ofReal (c₃ / l) * I) :=
        add_le_add hgood (add_le_add hΩ hbadpart)
    _ = ENNReal.ofReal ((c₁ + c₂ + c₃) / l) * I := by
        rw [add_div, add_div, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (weakConst n CH C₂ / l) * I := by
        rw [hconst]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith) hl.le)) _

end CZKernel
end

end Library

/-! ### Lᵖ boundedness of Calderón–Zygmund convolution operators

Ported from `PDE/HarmonicAnalysis/CalderonZygmundLpBound.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Metric Set ConvolutionL2
open scoped FourierTransform ENNReal SchwartzMap
noncomputable section
namespace CZKernel
variable {n : ℕ}
/-- The sup bound `|m| ≤ C₀` forces `0 ≤ C₀`. -/
theorem nonneg_of_norm_le {m : EuclideanSpace ℝ (Fin n) → ℂ} {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) :
    0 ≤ C₀ :=
  (norm_nonneg _).trans (hC₀ 0)

/-- For `n ≥ 1` the kernel bound `|K(x)| ≤ A/|x|^n` at one point `x ≠ 0` forces `0 ≤ A`. -/
theorem nonneg_of_kernel_bound (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ} {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n) : 0 ≤ A := by
  set x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) with hx
  have hx0 : x ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
    simp [hx] at this
  have h1 := (norm_nonneg _).trans (hA x hx0)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (norm_pos_iff.mpr hx0) n
  exact (div_nonneg_iff.mp h1).elim (fun h => h.1) fun h => by linarith [h.2]

/-- The Hörmander constant `C_H = 2^n σ_n A`. -/
def hormanderConst (n : ℕ) (A : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ n * HomogeneousKernelAnnulus.unitSphereArea n * A)

/-- `hormanderConst n A` is finite. -/
theorem hormanderConst_ne_top (n : ℕ) (A : ℝ) : hormanderConst n A ≠ ∞ := ENNReal.ofReal_ne_top

/-- The Hörmander condition for `K = 𝓕⁻m`, from the gradient bound. -/
theorem hormander_of_bounds (hn : 0 < n) {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Differentiable ℝ K) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖K x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1)) :
    ∀ (c y : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → ‖y - c‖ ≤ r →
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | 2 * r < ‖x - c‖}, ‖K (x - y) - K (x - c)‖ₑ ≤
        hormanderConst n A := fun c y _ hr hy =>
  lintegral_enorm_sub_le hn hK (nonneg_of_kernel_bound hn fun x hx => (hA x hx).1)
    (fun x hx => (hA x hx).2) c y hr hy

/-- The weak type `(1,1)` bound for `K ∗ ·`, `K = 𝓕⁻ m`, with the explicit constant
`weakConst n (hormanderConst n A) (C₀²)`. -/
theorem weakType11_of_bounds (hn : 0 < n) {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m)
    {C₀ : ℝ} (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (hK : Differentiable ℝ (𝓕⁻ m)) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) {l : ℝ} (hl : 0 < l) :
    volume {x | ENNReal.ofReal l < ‖conv (𝓕⁻ m) f x‖ₑ} ≤
      ENNReal.ofReal (weakConst n (hormanderConst n A) (C₀ ^ 2) / l) * ∫⁻ x, ‖f x‖ₑ :=
  weakType11 hn (FourierL2.continuous_fourierInv_of_integrable hm)
    (fun x => FourierL2.norm_fourierInv_le m x) (hormanderConst_ne_top n A)
    (hormander_of_bounds hn hK hA) (sq_nonneg C₀)
    (fun _ hh => lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hh) hf hl

/-- `‖K ∗ f‖₂ ≤ C₀ ‖f‖₂` for integrable `f`. -/
theorem eLpNorm_conv_two_le {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    eLpNorm (conv (𝓕⁻ m) f) 2 volume ≤ ENNReal.ofReal C₀ * eLpNorm f 2 volume := by
  have hC₀0 : 0 ≤ C₀ := nonneg_of_norm_le hC₀
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (continuous_conv_fourierInv hm hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h := lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hf
  calc (∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ 2) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (C₀ ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal C₀ * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hC₀0,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- From `S ≤ X^{1/p} (c S)^{1/q}` with `S < ∞` and `1/p + 1/q = 1` deduce `S ≤ c^{p/q} X`. -/
theorem le_of_le_rpow_mul_rpow {S X c : ℝ≥0∞} (hS : S ≠ ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    (h : S ≤ X ^ (1 / p) * (c * S) ^ (1 / q)) : S ≤ c ^ (p / q) * X := by
  obtain ⟨hp1, hinv⟩ := Real.holderConjugate_iff.mp hpq
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hS0 : S = 0
  · rw [hS0]; exact zero_le
  have hsplit : S = S ^ (1 / p) * S ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ hS0 hS, one_div, one_div, hinv, ENNReal.rpow_one]
  have hSq0 : S ^ (1 / q) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h0, _⟩ | ⟨ht, _⟩)
    · exact hS0 h0
    · exact hS ht
  have hSqt : S ^ (1 / q) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS).ne
  have h1 : S ^ (1 / q) * S ^ (1 / p) ≤ S ^ (1 / q) * (X ^ (1 / p) * c ^ (1 / q)) := by
    rw [mul_comm, ← hsplit, mul_comm (S ^ (1 / q)), mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact h
  have h2 : S ^ (1 / p) ≤ X ^ (1 / p) * c ^ (1 / q) := by
    rw [mul_comm (S ^ (1 / q)) (S ^ (1 / p)), mul_comm (S ^ (1 / q))] at h1
    exact (ENNReal.mul_le_mul_iff_left hSq0 hSqt).mp h1
  calc S = (S ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    _ ≤ (X ^ (1 / p) * c ^ (1 / q)) ^ p := ENNReal.rpow_le_rpow h2 hp0.le
    _ = c ^ (p / q) * X := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, mul_comm, one_div, inv_mul_eq_div]

/-- Exhaustion by balls: `∫ F = ⨆_R ∫_{B(0,R)} F` for measurable `F`. -/
theorem lintegral_eq_iSup_ball {F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ⨆ R : ℕ, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, F x := by
  have hmono : Monotone fun R : ℕ => (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F := by
    intro R R' hRR' x
    exact indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hRR'))
      (fun _ => zero_le) x
  have heq : ∀ x, F x = ⨆ R : ℕ, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F x := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R : ℕ, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      have := Metric.iUnion_ball_nat (0 : EuclideanSpace ℝ (Fin n))
      have hx : x ∈ ⋃ R : ℕ, ball (0 : EuclideanSpace ℝ (Fin n)) R := by rw [this]; trivial
      exact mem_iUnion.mp hx
    apply le_antisymm
    · exact le_iSup_of_le R (by rw [indicator_of_mem hR])
    · exact iSup_le fun R => indicator_le_self' (fun _ _ => zero_le) x
  calc ∫⁻ x, F x = ∫⁻ x, ⨆ R : ℕ, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F x :=
        lintegral_congr heq
    _ = ⨆ R : ℕ, ∫⁻ x, (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator F x :=
        lintegral_iSup (fun R => hF.indicator measurableSet_ball) hmono
    _ = _ := by simp_rw [lintegral_indicator measurableSet_ball]

/-- The test function `g_R = 𝟙_{B(0,R)} |h|^{p−2} h` for a bounded continuous `h`. -/
def dualTest (h : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ) (R : ℝ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun x => ((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x

/-- If `h` is continuous and `2 ≤ p`, then `fun x : EuclideanSpace ℝ (Fin n) => ((‖h x‖ ^ (p - 2)
: ℝ) : ℂ) * h x` is continuous. -/
theorem continuous_dualTest_fun {h : EuclideanSpace ℝ (Fin n) → ℂ} (hc : Continuous h) {p : ℝ}
    (hp : 2 ≤ p) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) => ((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x :=
  (Complex.continuous_ofReal.comp (hc.norm.rpow_const fun _ => Or.inr (by linarith))).mul hc

/-- If `2 ≤ p`, then `‖((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x‖` equals `‖h x‖ ^ (p - 1)`. -/
theorem norm_dualTest_fun (h : EuclideanSpace ℝ (Fin n) → ℂ) {p : ℝ} (hp : 2 ≤ p)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖((‖h x‖ ^ (p - 2) : ℝ) : ℂ) * h x‖ = ‖h x‖ ^ (p - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith)
      zero_le_one, Real.rpow_one]

/-- Assume `h` is continuous, `∀ x, ‖h x‖ ≤ M`, and `2 ≤ p`. Then `dualTest h p R` is integrable.
-/
theorem integrable_dualTest {h : EuclideanSpace ℝ (Fin n) → ℂ} (hc : Continuous h) {M : ℝ}
    (hM : ∀ x, ‖h x‖ ≤ M) {p : ℝ} (hp : 2 ≤ p) (R : ℝ) : Integrable (dualTest h p R) := by
  rw [dualTest, integrable_indicator_iff measurableSet_ball]
  refine Measure.integrableOn_of_bounded (M := M ^ (p - 1)) measure_ball_ne_top
    (continuous_dualTest_fun hc hp).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_dualTest_fun h hp]
  exact Real.rpow_le_rpow (norm_nonneg _) (hM x) (by linarith)

/-- `h · conj g_R = 𝟙_{B_R} |h|^p` pointwise. -/
theorem mul_conj_dualTest (h : EuclideanSpace ℝ (Fin n) → ℂ) {p : ℝ} (hp : 2 ≤ p) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    h x * (starRingEnd ℂ) (dualTest h p R x) =
      (((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x => ‖h x‖ ^ p) x : ℝ) : ℂ) := by
  unfold dualTest
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem hx, indicator_of_mem hx, map_mul, Complex.conj_ofReal, mul_left_comm,
      Complex.mul_conj']
    have e : ‖h x‖ ^ p = ‖h x‖ ^ (p - 2) * ‖h x‖ ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
      ring_nf
    rw [e, Complex.ofReal_mul, Complex.ofReal_pow]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero, mul_zero, Complex.ofReal_zero]

/-- `|∫ h conj g_R| = ∫_{B_R} |h|^p` (in `ℝ≥0∞`). -/
theorem enorm_integral_mul_conj_dualTest {h : EuclideanSpace ℝ (Fin n) → ℂ} (hc : Continuous h)
    {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) {p : ℝ} (hp : 2 ≤ p) (R : ℝ) :
    ‖∫ x, h x * (starRingEnd ℂ) (dualTest h p R x)‖ₑ =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖h x‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hint : Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun x => ‖h x‖ ^ p) := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine Measure.integrableOn_of_bounded (M := M ^ p) measure_ball_ne_top
      (hc.norm.rpow_const fun _ => Or.inr hp0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM x) hp0
  simp_rw [mul_conj_dualTest h hp R]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun x => indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) x),
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => indicator_nonneg
        (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) x),
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- `∫ |g_R|^q = ∫_{B_R} |h|^p` when `(p − 1) q = p`. -/
theorem lintegral_enorm_dualTest_rpow (h : EuclideanSpace ℝ (Fin n) → ℂ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hp : 2 ≤ p) (R : ℝ) :
    ∫⁻ x, ‖dualTest h p R x‖ₑ ^ q = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖h x‖ₑ ^ p := by
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hq0 : 0 ≤ q := by linarith
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x => ?_
  unfold dualTest
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ofReal_norm, norm_dualTest_fun h hp,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, enorm_zero,
      ENNReal.zero_rpow_of_pos (by linarith)]

/-- **Duality**: if `K̃ ∗ ·` is strong type `(q,q)` on integrable functions with constant `C'`,
`q = p/(p−1)`, `2 < p`, then `∫ |K ∗ f|^p ≤ C'^{p/q} ∫ |f|^p` for integrable `f`. -/
theorem lintegral_rpow_conv_le_of_dual {K : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hKc : Continuous K) (hK : ∀ x, ‖K x‖ ≤ M) {p q : ℝ} (hpq : p.HolderConjugate q) (hp2 : 2 ≤ p)
    {C' : ℝ}
    (hT : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Integrable g →
      ∫⁻ x, ‖conv (adjKernel K) g x‖ₑ ^ q ≤ ENNReal.ofReal C' * ∫⁻ x, ‖g x‖ₑ ^ q)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    ∫⁻ x, ‖conv K f x‖ₑ ^ p ≤ ENNReal.ofReal C' ^ (p / q) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  set h := conv K f with hh
  have hc : Continuous h := continuous_conv_of_continuous hKc hK hf
  have hM : ∀ x, ‖h x‖ ≤ M * ∫ y, ‖f y‖ := fun x => norm_conv_le hK hf x
  have hp0 : 0 ≤ p := by linarith
  rw [lintegral_eq_iSup_ball (hc.measurable.enorm.pow_const p)]
  refine iSup_le fun R => ?_
  set S := ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖h x‖ₑ ^ p with hS
  have hSfin : S ≠ ∞ := by
    refine (lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun x _ =>
      (ENNReal.rpow_le_rpow ((ofReal_norm (h x)).symm ▸ ENNReal.ofReal_le_ofReal (hM x)) hp0))
      ?_).ne
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
      measure_ball_lt_top
  have hg : Integrable (dualTest h p R) := integrable_dualTest hc hM hp2 R
  -- `S = |∫ h conj g_R| = |∫ f conj (K̃ ∗ g_R)| ≤ ∫ |f| |K̃ ∗ g_R|`
  have h1 : S ≤ ∫⁻ x, ‖f x‖ₑ * ‖conv (adjKernel K) (dualTest h p R) x‖ₑ := by
    rw [hS, ← enorm_integral_mul_conj_dualTest hc hM hp2 R]
    have e : ∫ x, h x * (starRingEnd ℂ) (dualTest h p R x) =
        ∫ y, f y * (starRingEnd ℂ) (conv (adjKernel K) (dualTest h p R) y) :=
      integral_conv_mul_conj hKc hK hf hg
    rw [e]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    simp_rw [enorm_mul, RCLike.enorm_conj]
  -- Hölder
  have h2 : ∫⁻ x, ‖f x‖ₑ * ‖conv (adjKernel K) (dualTest h p R) x‖ₑ ≤
      (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) *
        (∫⁻ x, ‖conv (adjKernel K) (dualTest h p R) x‖ₑ ^ q) ^ (1 / q) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.aestronglyMeasurable.enorm
      (continuous_conv_of_continuous (continuous_adjKernel hKc)
        (fun z => by rw [norm_adjKernel]; exact hK _) hg).measurable.enorm.aemeasurable
  -- the strong `(q,q)` bound for `K̃` and `∫ |g_R|^q = S`
  have h3 : (∫⁻ x, ‖conv (adjKernel K) (dualTest h p R) x‖ₑ ^ q) ≤ ENNReal.ofReal C' * S := by
    rw [hS, ← lintegral_enorm_dualTest_rpow h hpq hp2 R]
    exact hT _ hg
  have h4 : S ≤ (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) * (ENNReal.ofReal C' * S) ^ (1 / q) :=
    h1.trans (h2.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h3
      (one_div_nonneg.mpr (by linarith [(Real.holderConjugate_iff.mp hpq.symm).1])))))
  exact le_of_le_rpow_mul_rpow hSfin hpq h4

/-- The Marcinkiewicz hypotheses (weak `(1,1)` and strong `(2,2)`) for `K ∗ ·`, `K = 𝓕⁻ m`. -/
theorem hyp_conv (hn : 0 < n) {m : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Integrable m) {C₀ : ℝ}
    (hC₀ : ∀ w, ‖m w‖ ≤ C₀) (hK : Differentiable ℝ (𝓕⁻ m)) {A : ℝ}
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) :
    MarcinkiewiczWeak11.Hyp (conv (𝓕⁻ m)) volume (weakConst n (hormanderConst n A) (C₀ ^ 2))
      (C₀ ^ 2) where
  aestronglyMeasurable f hf := (continuous_conv_fourierInv hm hf).aestronglyMeasurable
  add f g hf hg := by
    rw [conv_add (FourierL2.continuous_fourierInv_of_integrable hm).aestronglyMeasurable
      (fun x => FourierL2.norm_fourierInv_le m x) hf hg]
  weak f hf l hl := weakType11_of_bounds hn hm hC₀ hK hA hf hl
  strong f hf := lintegral_enorm_conv_fourierInv_sq_le hm hC₀ hf

/-- **Strong type `(p,p)`, `1 < p < 2`**, on integrable functions, with a constant depending only
on `n, p, A, C₀`. -/
theorem exists_lintegral_rpow_conv_le (hn : 0 < n) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (A C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
        ∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ p ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  obtain ⟨C, hC0, hC⟩ := MarcinkiewiczWeak11.exists_lintegral_rpow_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (weakConst n (hormanderConst n A) (C₀ ^ 2)) (C₀ ^ 2) hp1 hp2
  exact ⟨C, hC0, fun m hm hC₀ hK hA f hf => hC _ (hyp_conv hn hm hC₀ hK hA) f hf⟩

/-- **Strong type `(p,p)`, `2 < p < ∞`**, on integrable functions, by duality with the adjoint
symbol `conj m` (whose kernel `K̃(z) = conj K(−z)` has the same bounds). -/
theorem exists_lintegral_rpow_conv_le_of_two_lt (hn : 0 < n) {p : ℝ} (hp : 2 < p) (A C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
        ∫⁻ x, ‖conv (𝓕⁻ m) f x‖ₑ ^ p ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  set q : ℝ := p / (p - 1) with hq
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    rw [hq, inv_div]
    field_simp
    ring
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hq2 : q < 2 := by
    rw [hq, div_lt_iff₀ hp1]
    linarith
  obtain ⟨C', hC'0, hC'⟩ := exists_lintegral_rpow_conv_le hn hq1 hq2 A C₀
  refine ⟨C' ^ (p / q), Real.rpow_nonneg hC'0 _, fun m hm hC₀ hK hA f hf => ?_⟩
  -- the adjoint symbol `conj m`
  set m' : EuclideanSpace ℝ (Fin n) → ℂ := fun w => (starRingEnd ℂ) (m w) with hm'def
  have hm' : Integrable m' :=
    hm.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by simp [m'])
  have hC₀' : ∀ w, ‖m' w‖ ≤ C₀ := fun w => by simpa [m', Complex.norm_conj] using hC₀ w
  have hadj : adjKernel (𝓕⁻ m) = 𝓕⁻ m' := adjKernel_fourierInv m
  have hK' : Differentiable ℝ (𝓕⁻ m') := hadj ▸ differentiable_adjKernel hK
  have hA' : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ‖𝓕⁻ m' x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m') x‖ ≤ A / ‖x‖ ^ (n + 1) := by
    intro x hx
    have h := hA (-x) (neg_ne_zero.mpr hx)
    rw [norm_neg] at h
    rw [← hadj, norm_adjKernel, norm_fderiv_adjKernel hK]
    exact h
  have hT : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Integrable g →
      ∫⁻ x, ‖conv (adjKernel (𝓕⁻ m)) g x‖ₑ ^ q ≤ ENNReal.ofReal C' * ∫⁻ x, ‖g x‖ₑ ^ q := by
    intro g hg
    rw [hadj]
    exact hC' m' hm' hC₀' hK' hA' g hg
  have := lintegral_rpow_conv_le_of_dual (FourierL2.continuous_fourierInv_of_integrable hm)
    (fun x => FourierL2.norm_fourierInv_le m x) hpq hp.le hT hf
  rwa [ENNReal.ofReal_rpow_of_nonneg hC'0 (by positivity)] at this

/-- From `∫ |g|^p ≤ C ∫ |f|^p` to `‖g‖_p ≤ C^{1/p} ‖f‖_p`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp2 : p ≠ ⊤)
    {g f : EuclideanSpace ℝ (Fin n) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) :
    PDEResLib.eLpNormWithoutMeasurability g p volume ≤ ENNReal.ofReal (C ^ (1 / p.toReal)) * PDEResLib.eLpNormWithoutMeasurability f p volume := by
  rw [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral hp0 hp2,
    PDEResLib.eLpNormWithoutMeasurability_eq_lintegral hp0 hp2,
    ← ENNReal.ofReal_rpow_of_nonneg hC (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow h (by positivity)

/-- **The Calderón–Zygmund theorem** for convolution multipliers: for `1 < p < ∞` and constants
`A`, `C₀` there is `C = C(n, p, A, C₀)` such that for every integrable symbol `m` with `|m| ≤ C₀`
whose kernel `K = 𝓕⁻m` is differentiable with `|K(x)| ≤ A/|x|^n`, `|∇K(x)| ≤ A/|x|^{n+1}` (`x ≠ 0`),
`‖𝓕⁻(m · 𝓕f)‖_p ≤ C ‖f‖_p` for all Schwartz `f`. -/
theorem exists_eLpNorm_fourierInv_mul_fourier_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≠ ⊤)
    (A C₀ : ℝ) :
    ∃ C : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
      Differentiable ℝ (𝓕⁻ m) →
      (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        eLpNorm (𝓕⁻ (fun w => m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
          ENNReal.ofReal C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨C₀, fun m _ hC₀ _ _ f => eLpNorm_fourierInv_mul_fourier_le_zero_dim hC₀ _ p⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp2).mpr hp1
    rwa [ENNReal.toReal_one] at this
  -- `T f = K ∗ f`
  have hconv : ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        𝓕⁻ (fun w => m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w) =
          conv (𝓕⁻ m) (f : EuclideanSpace ℝ (Fin n) → ℂ) := fun m hm f =>
    funext fun x => (conv_fourierInv_eq hm f.integrable x).symm
  -- from a strong `(p,p)` lintegral bound on integrable functions to the claim
  have key : ∀ C : ℝ, 0 ≤ C →
      (∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
        Differentiable ℝ (𝓕⁻ m) →
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
        ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, Integrable g →
          ∫⁻ x, ‖conv (𝓕⁻ m) g x‖ₑ ^ p.toReal ≤ ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ p.toReal) →
      ∃ C : ℝ, ∀ m : EuclideanSpace ℝ (Fin n) → ℂ, Integrable m → (∀ w, ‖m w‖ ≤ C₀) →
        Differentiable ℝ (𝓕⁻ m) →
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          ‖𝓕⁻ m x‖ ≤ A / ‖x‖ ^ n ∧ ‖fderiv ℝ (𝓕⁻ m) x‖ ≤ A / ‖x‖ ^ (n + 1)) →
        ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          eLpNorm (𝓕⁻ (fun w => m w * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w)) p volume ≤
            ENNReal.ofReal C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
    intro C hC0 hC
    refine ⟨C ^ (1 / p.toReal), fun m hm hC₀ hK hA f => ?_⟩
    rw [hconv m hm f]
    have hf : AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
      f.continuous.aestronglyMeasurable
    have hg := (continuous_conv_fourierInv hm f.integrable).aestronglyMeasurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [← PDEResLib.eLpNormWithoutMeasurability_eq hf, ← PDEResLib.eLpNormWithoutMeasurability_eq hg]
    exact eLpNorm_le_of_lintegral_rpow_le hp0 hp2 hC0 (hC m hm hC₀ hK hA f f.integrable)
  rcases lt_trichotomy p.toReal 2 with h | h | h
  · obtain ⟨C, hC0, hC⟩ := exists_lintegral_rpow_conv_le hn hr1 h A C₀
    exact key C hC0 hC
  · have hp2' : p = 2 := by
      rw [← ENNReal.ofReal_toReal hp2, h]
      norm_num
    subst hp2'
    exact ⟨C₀, fun m hm hC₀ _ _ f => by
      rw [hconv m hm f]; exact eLpNorm_conv_two_le hm hC₀ f.integrable⟩
  · obtain ⟨C, hC0, hC⟩ := exists_lintegral_rpow_conv_le_of_two_lt hn h A C₀
    exact key C hC0 hC

end CZKernel
end

end Library

/-! ### Truncated Hessian-kernel integrals of piecewise Hölder data on half-spaces

For a kernel `K` on `ℝᴺ` and `ε > 0`, `T_ε f(x) = ∫_{|y|>ε} f(x − y) K(y) dy`; for a coordinate
half-space `D` its `D`-part is `S_{ε,D} g(a) = ∫_{z ∈ D, |a − z| > ε} g(z) K(a − z) dz`.
Reference: `PDE/Background/HarmonicAnalysis/TruncatedKernelPiecewiseHolderHalfSpace.lean`,
`PDE/Background/HarmonicAnalysis/TruncatedCZHolderHalfSpace.lean`. -/

namespace Library

open MeasureTheory Set Filter Topology

namespace TruncatedKernel

end TruncatedKernel

end Library

/-! ### The kernel convolution `ConvolutionL2.conv` is Mathlib's convolution -/

namespace Library

section
open Real MeasureTheory SchwartzMap
open scoped FourierTransform ENNReal Convolution RealInnerProductSpace ContDiff

noncomputable section

namespace ConvolutionL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end ConvolutionL2

end

end

end Library
