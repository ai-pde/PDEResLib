import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.InviscidCompactness
import PDEResearchLib.Toolkit.FunctionalAnalysis.FixedPoint.Iteration
import Mathlib.MeasureTheory.Function.Holder

/-! # Contraction constants and collision profiles of the iteration in §7

The generic iteration lemmas (Cauchy property, convergence of the iteration, the limit with the
strong bound, uniqueness) are `Toolkit/FunctionalAnalysis/FixedPoint/Iteration.lean`.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The source and mixed terms in (7.21) are absorbed by (7.22).
The angular coefficient is the same one used in the frozen energy estimate. -/
theorem iteration_energy_contracts {δ A ε e d : ℝ}
    (_hδ : 0 ≤ δ) (hδsmall : δ < 1 / 8) (_hA : 0 ≤ A) (_hε : 0 ≤ ε)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hsmall : A * ε ≤ 1 / 4)
    (h : e ≤ 2 * δ * d + A * ε * √d * √e) : e ≤ d / 2 := by
  have hs : √d * √e ≤ (d + e) / 2 := by
    nlinarith only [sq_nonneg (√d - √e), Real.sq_sqrt hd, Real.sq_sqrt he]
  have hmul := mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg e))
  have hterm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  have hdiag := mul_le_mul_of_nonneg_right (show 2 * δ ≤ 1 / 4 by linarith) hd
  linarith only [h, hmul, hterm, hdiag, hd]

/-- A single choice of smallness for the contraction of successive
differences works for every frozen solution with the uniform bound (7.19). -/
theorem exists_iteration_smallness {A : ℝ} (hA : 0 ≤ A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Icc 0 ε₀, A * ε ≤ 1 / 4 := by
  let ε₀ := 1 / (4 * (1 + A))
  refine ⟨ε₀, by unfold ε₀; positivity, fun ε hε => ?_⟩
  have h := mul_le_mul (show A ≤ 1 + A by linarith) hε.2 hε.1 (by positivity)
  refine h.trans_eq ?_
  dsimp [ε₀]
  field_simp


/-- Assume `u` belongs to $L^2$ with respect to `ν`, `v` belongs to $L^2$ with respect to `ν`, `∀ᵐ
t ∂ν, 0 ≤ u t`, and `∀ᵐ t ∂ν, 0 ≤ v t`. Then `(∫ t, u t * v t ∂ν)` is bounded above by `(eLpNorm u
2 ν).toReal * (eLpNorm v 2 ν).toReal`. -/
private theorem integral_mul_nonnegative_le_l2 {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u v : X → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν)
    (hu₀ : ∀ᵐ t ∂ν, 0 ≤ u t) (hv₀ : ∀ᵐ t ∂ν, 0 ≤ v t) :
    (∫ t, u t * v t ∂ν) ≤ (eLpNorm u 2 ν).toReal * (eLpNorm v 2 ν).toReal := by
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    hu₀ hv₀ (by simpa using hu : MemLp u (ENNReal.ofReal 2) ν)
    (by simpa using hv : MemLp v (ENNReal.ofReal 2) ν)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at he
  rw [L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hu,
    L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hv]
  simpa only [Real.norm_eq_abs, sq_abs] using he

/-- The two trilinear velocity profiles in (7.23)–(7.24) use an
essential supremum on opposite inputs. Time integration retains a
square-integrated dissipation norm on the test. -/
theorem integral_iteration_collision_profiles_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {P U V W : X → ℝ} {A M N : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : Integrable P ν) (hU : MemLp U 2 ν) (hV : MemLp V 2 ν) (hW : MemLp W 2 ν)
    (hu : ∀ᵐ t ∂ν, 0 ≤ U t) (hv : ∀ᵐ t ∂ν, 0 ≤ V t) (hw : ∀ᵐ t ∂ν, 0 ≤ W t)
    (h : ∀ᵐ t ∂ν, |P t| ≤ A * (M * V t + N * U t) * W t) :
    |∫ t, P t ∂ν| ≤ A * (M * (eLpNorm V 2 ν).toReal + N * (eLpNorm U 2 ν).toReal) *
      (eLpNorm W 2 ν).toReal := by
  have hvw : Integrable (fun t => V t * W t) ν := hV.integrable_mul hW
  have huw : Integrable (fun t => U t * W t) ν := hU.integrable_mul hW
  have hQ : Integrable (fun t => A * (M * (V t * W t) + N * (U t * W t))) ν :=
    ((hvw.const_mul M).add (huw.const_mul N)).const_mul A
  have hb : ∀ᵐ t ∂ν, |P t| ≤ A * (M * (V t * W t) + N * (U t * W t)) :=
    h.mono fun t ht => ht.trans_eq (by ring)
  calc
    _ ≤ ∫ t, |P t| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ t, A * (M * (V t * W t) + N * (U t * W t)) ∂ν :=
      integral_mono_ae hP.abs hQ hb
    _ = A * (M * (∫ t, V t * W t ∂ν) + N * (∫ t, U t * W t ∂ν)) := by
      rw [integral_const_mul, integral_add (hvw.const_mul M) (huw.const_mul N)]
      simp only [integral_const_mul]
    _ ≤ A * (M * ((eLpNorm V 2 ν).toReal * (eLpNorm W 2 ν).toReal) +
        N * ((eLpNorm U 2 ν).toReal * (eLpNorm W 2 ν).toReal)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (integral_mul_nonnegative_le_l2 hV hW hv hw) hM)
        (mul_le_mul_of_nonneg_left (integral_mul_nonnegative_le_l2 hU hW hu hw) hN)) hA
    _ = _ := by ring

end KineticTheory.Boltzmann.AMSY
