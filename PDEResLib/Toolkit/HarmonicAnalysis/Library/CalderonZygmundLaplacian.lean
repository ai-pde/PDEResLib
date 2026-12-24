import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import PDEResLib.Toolkit.MeasureTheory.Library.LpInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-! ## L111: The Calderón–Zygmund inequality for the Laplacian -/

/-! ### Second derivatives against the Laplacian on Schwartz functions

Ported from `PDE/HarmonicAnalysis/CalderonZygmundLaplacianSchwartz.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory SchwartzMap AnnularCutoff FourierMultiplierL2ND Filter Topology
open scoped FourierTransform ContDiff SchwartzMap ENNReal
noncomputable section
namespace CZLaplacianSchwartz
variable {n : ℕ}
/-- The symbol `m_{ij}(ξ) = ξᵢξⱼ / Σₖ ξₖ² = ξᵢξⱼ/|ξ|²` (equal to `0` at `ξ = 0`). -/
def symbol (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : ℝ := w i * w j / ∑ k, w k ^ 2

/-- `∑ k, w k ^ 2` is nonnegative. -/
theorem sum_sq_nonneg (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ ∑ k, w k ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If `w ≠ 0`, then `∑ k, w k ^ 2` is positive. -/
theorem sum_sq_pos {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : 0 < ∑ k, w k ^ 2 := by
  rcases lt_or_eq_of_le (sum_sq_nonneg w) with h | h
  · exact h
  · exfalso
    apply hw
    have h0 : ∀ k ∈ Finset.univ, (w k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h.symm
    ext k
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h0 k (Finset.mem_univ k))

/-- `|m_{ij}| ≤ 1` (also at the origin). -/
theorem abs_symbol_le_one (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) : |symbol i j w| ≤ 1 := by
  unfold symbol
  by_cases hw : w = 0
  · subst hw
    simp
  · have hS := sum_sq_pos hw
    rw [abs_div, abs_of_pos hS, div_le_one hS, abs_mul]
    have hi : w i ^ 2 ≤ ∑ k, w k ^ 2 :=
      Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hj : w j ^ 2 ≤ ∑ k, w k ^ 2 :=
      Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 := two_mul_le_add_sq |w i| |w j|
    rw [sq_abs, sq_abs] at h2
    nlinarith [abs_nonneg (w i), abs_nonneg (w j)]

/-- Homogeneity of degree `0`. -/
theorem symbol_smul (i j : Fin n) {t : ℝ} (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin n)) :
    symbol i j (t • w) = symbol i j w := by
  unfold symbol
  have h1 : (t • w) i * (t • w) j = t ^ 2 * (w i * w j) := by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : ∑ k, (t • w) k ^ 2 = t ^ 2 * ∑ k, w k ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- The symbol is smooth away from the origin. -/
theorem contDiffAt_symbol (i j : Fin n) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (symbol i j) w := by
  have hcoord : ∀ k : Fin n, ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => v k) :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).contDiff
  have hnum : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => v i * v j) :=
    (hcoord i).mul (hcoord j)
  have hden : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => ∑ k, v k ^ 2) :=
    ContDiff.sum fun k _ => (hcoord k).pow _
  exact hnum.contDiffAt.div hden.contDiffAt (sum_sq_pos hw).ne'

/-- `m_{ij}(ξ) · Σₖ(2πiξₖ)² = (2πiξᵢ)(2πiξⱼ)` for all `ξ` (both sides vanish at `ξ = 0`). -/
theorem symbol_mul_sum_eq (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    ((symbol i j w : ℝ) : ℂ) * ∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2 =
      (2 * Real.pi * Complex.I * (w i : ℝ)) * (2 * Real.pi * Complex.I * (w j : ℝ)) := by
  by_cases hw : w = 0
  · subst hw
    simp [symbol]
  · have hS : (∑ k, (w k) ^ 2 : ℝ) ≠ 0 := (sum_sq_pos hw).ne'
    have h1 : ∑ k, (2 * Real.pi * Complex.I * (w k : ℝ)) ^ 2 =
        (2 * Real.pi * Complex.I) ^ 2 * ((∑ k, (w k) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1]
    unfold symbol
    have hS' : ((∑ k, (w k) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp

/-- `∂ᵢ∂ⱼ u` as a Schwartz function. -/
def hess (i j : Fin n) (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  FourierSchwartz.listDeriv [FourierSchwartz.stdBasis i, FourierSchwartz.stdBasis j] u

/-- `Δu = Σₖ ∂ₖ∂ₖ u` as a Schwartz function. -/
def lap (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ k, hess k k u

end CZLaplacianSchwartz
end

end Library

/-! ### Coordinate Hessian and the statement of the inequality

Ported from `PDE/HarmonicAnalysis/CalderonZygmundLaplacianSecondDerivative.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory
open scoped ENNReal
namespace CZLaplacian
variable {n : ℕ}
/-- The coordinate Hessian entry `∂ᵢ∂ⱼ v (x) = fderiv ℝ (fun y => fderiv ℝ v y eⱼ) x eᵢ`
(`eᵢ = EuclideanSpace.single i 1`). -/
noncomputable def coordHessian (v : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- The Laplacian as the trace of the coordinate Hessian: `Δv x = Σₖ ∂ₖ∂ₖ v (x)`. -/
noncomputable def laplacianCoord (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k, coordHessian v k k x

/-- **The Calderón–Zygmund inequality for the Laplacian** in dimension `n` and exponent `p`:
there is `C_CZ = C_CZ(n, p) ≥ 0` such that every `v ∈ C²_c(ℝⁿ)` satisfies
`‖∂ᵢ∂ⱼ v‖_{L^p} ≤ C_CZ ‖Δv‖_{L^p}` for all `i, j`. -/
def SecondDerivativeLp (n : ℕ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 v → HasCompactSupport v →
    ∀ i j : Fin n,
      eLpNorm (coordHessian v i j) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (laplacianCoord v) (ENNReal.ofReal p) volume

end CZLaplacian

end Library

/-! ### From Schwartz functions to C²_c by mollification

Ported from `PDE/HarmonicAnalysis/CalderonZygmundLaplacianMollification.lean` (reference snapshot). -/

namespace Library
open RefRoot

open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution SchwartzMap ENNReal
noncomputable section
namespace CZLaplacian
variable {n : ℕ}
/-- The normalized bump of radius `1/(m+1)` on `ℝⁿ`. -/
def bump (n m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1 / ((m : ℝ) + 1) / 2, 1 / ((m : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩

/-- `(bump n m).rOut` equals `1 / ((m : ℝ) + 1)`. -/
theorem bump_rOut (m : ℕ) : (bump n m).rOut = 1 / ((m : ℝ) + 1) := rfl

/-- `∂ⱼ v` of a `C²_c` function is `C¹_c`. -/
theorem contDiff_coordDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) (j : Fin n) :
    ContDiff ℝ 1 (fun a => fderiv ℝ v a (EuclideanSpace.single j 1)) :=
  (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- If `v` has compact support, then the map `fun a => fderiv ℝ v a (EuclideanSpace.single j 1)`
has compact support. -/
theorem hasCompactSupport_coordDeriv {v : EuclideanSpace ℝ (Fin n) → ℝ} (hvc : HasCompactSupport v)
    (j : Fin n) : HasCompactSupport (fun a => fderiv ℝ v a (EuclideanSpace.single j 1)) :=
  (hvc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L (EuclideanSpace.single j 1)) rfl

/-- If `v` is twice continuously differentiable, then `coordHessian v i j` is continuous. -/
theorem continuous_coordHessian {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin n) : Continuous (coordHessian v i j) :=
  ((contDiff_coordDeriv hv j).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `v` has compact support, then `coordHessian v i j` has compact support. -/
theorem hasCompactSupport_coordHessian {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvc : HasCompactSupport v) (i j : Fin n) : HasCompactSupport (coordHessian v i j) :=
  hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hvc j) i

/-- If `v` is twice continuously differentiable, then `laplacianCoord v` is continuous. -/
theorem continuous_laplacianCoord {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (laplacianCoord v) :=
  continuous_finsetSum _ fun k _ => continuous_coordHessian hv k k

/-- `∂_e (ℝ ↪ ℂ ∘ g) = ℝ ↪ ℂ ∘ ∂_e g` for differentiable `g`. -/
theorem fderiv_ofReal_comp_apply {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Differentiable ℝ g)
    (x e : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => ((g y : ℝ) : ℂ)) x e = ((fderiv ℝ g x e : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ g) x e = _
  rw [h]
  rfl

/-- `‖ℝ ↪ ℂ ∘ g‖_{L^p} = ‖g‖_{L^p}`. -/
theorem eLpNorm_ofReal_comp (g : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ≥0∞) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => ((g x : ℝ) : ℂ)) p volume =
      PDEResLib.eLpNormWithoutMeasurability g p volume :=
  PDEResLib.eLpNormWithoutMeasurability_congr_eNorm_ae
    (Eventually.of_forall fun x => by rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real])

/-- The coordinate Hessian commutes with `ℝ ↪ ℂ` for `C²` functions. -/
theorem coordHessian_ofReal_comp {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => ((v z : ℝ) : ℂ)) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) = ((coordHessian v i j x : ℝ) : ℂ) := by
  have h1 : (fun y => fderiv ℝ (fun z => ((v z : ℝ) : ℂ)) y (EuclideanSpace.single j 1)) =
      fun y => ((fderiv ℝ v y (EuclideanSpace.single j 1) : ℝ) : ℂ) :=
    funext fun y => fderiv_ofReal_comp_apply (hv.differentiable (by norm_num)) y _
  rw [h1, fderiv_ofReal_comp_apply ((contDiff_coordDeriv hv j).differentiable one_ne_zero)]
  rfl

end CZLaplacian
end

end Library

/-! ### The Calderón–Zygmund inequality in the Library's coordinate partials -/

namespace Library

section
open MeasureTheory Set Metric HolderSpace
open scoped ENNReal

variable {n : ℕ}

namespace CalderonZygmund

end CalderonZygmund

end

end Library
