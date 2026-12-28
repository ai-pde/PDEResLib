import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The free Schrödinger equation: fundamental solution and dispersive `L^∞`–`L^1` bound

For `t ≠ 0`, the solution of `i u_t + Δu = 0`, `u(·,0) = g` on `ℝⁿ` is
`u(x,t) = (4πit)^{−n/2} ∫ e^{i|x−y|²/(4t)} g(y) dy`. Since the oscillatory factor has modulus one and
`|(4πit)^{−n/2}| = (4π|t|)^{−n/2}`, one gets `‖u(·,t)‖_∞ ≤ (4π|t|)^{−n/2} ‖g‖_{L¹}`.
-/

open MeasureTheory Complex
open scoped ENNReal

namespace Schrodinger

variable {n : ℕ}

/-- The Schrödinger evolution of `g ∈ L¹(ℝⁿ)` at time `t ≠ 0` (Evans §4.3, formula (20)). -/
noncomputable def schrodingerSolution (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℂ :=
  (4 * Real.pi * I * t) ^ (-(n : ℂ) / 2) *
    ∫ y, Complex.exp (I * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * t)) * g y

/-- Modulus of the prefactor: `|(4πit)^{−n/2}| = (4π|t|)^{−n/2}`. -/
theorem norm_prefactor {t : ℝ} (ht : t ≠ 0) :
    ‖(4 * Real.pi * I * t : ℂ) ^ (-(n : ℂ) / 2)‖ = (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) := by
  have hexp : (-(n : ℂ) / 2) = ((-(n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, norm_cpow_real]
  congr 1
  simp [norm_I, Complex.norm_real, abs_of_pos Real.pi_pos]

/-- The oscillatory kernel has modulus one. -/
theorem norm_exp_kernel (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖Complex.exp (I * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * t))‖ = 1 := by
  rw [Complex.norm_exp]
  suffices h : (I * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ))).re = 0 by
    rw [h, Real.exp_zero]
  simp [div_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, normSq]
  left
  rw [← ofReal_pow]
  exact ofReal_im _

/-- **Dispersive estimate**: `|u(x,t)| ≤ (4π|t|)^{−n/2} ‖g‖_{L¹}` for `t ≠ 0`. -/
theorem norm_schrodingerSolution_le {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≠ 0) :
    ‖schrodingerSolution g x t‖ ≤ (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y, ‖g y‖ := by
  unfold schrodingerSolution
  rw [norm_mul, norm_prefactor ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∫ y, Complex.exp (I * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * t)) * g y‖
      ≤ ∫ y, ‖Complex.exp (I * ((‖x - y‖ ^ 2 : ℝ) : ℂ) / (4 * t)) * g y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y, ‖g y‖ := by
        congr 1; ext y
        rw [norm_mul, norm_exp_kernel x y t, one_mul]

/-- **Dispersive estimate in `L^∞`–`L¹` form**: for `t ≠ 0` and `g ∈ L¹(ℝⁿ)`,
`‖u(·,t)‖_{L^∞(ℝⁿ)} ≤ (4π|t|)^{−n/2} ‖g‖_{L¹(ℝⁿ)}` (Evans, Chapter 4, Problem 8), obtained from the
pointwise bound `norm_schrodingerSolution_le` by taking the (essential) supremum over `x`. -/
theorem eLpNorm_top_schrodingerSolution_le {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g)
    {t : ℝ} (ht : t ≠ 0) :
    eLpNorm (fun x ↦ schrodingerSolution g x t) ∞ volume ≤
      ENNReal.ofReal ((4 * Real.pi * |t|) ^ (-(n : ℝ) / 2)) * eLpNorm g 1 volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ schrodingerSolution g x t) volume := by
    have hk : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (I * ((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ) / (4 * t)) := by fun_prop
    have hg' : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        g p.2) (volume.prod volume) :=
      AEStronglyMeasurable.comp_snd (f := g) hg.aestronglyMeasurable
    exact (AEStronglyMeasurable.integral_prod_right'
      (hk.aestronglyMeasurable.mul hg')).const_mul _
  rw [eLpNorm_exponent_top hmeas]
  have hbound : ∀ x, ‖schrodingerSolution g x t‖ ≤
      (4 * Real.pi * |t|) ^ (-(n : ℝ) / 2) * ∫ y, ‖g y‖ :=
    fun x ↦ norm_schrodingerSolution_le hg x ht
  refine (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hbound)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_eq_lintegral_enorm hg,
    eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]

end Schrodinger
