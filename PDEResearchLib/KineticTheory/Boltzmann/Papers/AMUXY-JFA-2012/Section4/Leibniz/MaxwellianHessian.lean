import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Gaussian bounds for the second derivative in the mixed linear estimate

The even second-difference argument in Proposition 4.5 of [AMUXY12] uses Taylor's formula to second
order for products of Maxwellian derivatives. This file supplies the needed envelope: the value,
gradient and Hessian of every `∂^β μ^{1/2}` are bounded by a fixed multiple of
`G_{3/16}(v) = exp(-3|v|²/16)`.

## Main results

* `exists_maxwellianDerivative_hessian_bounds`: `‖D^i ∂^β μ^{1/2}(v)‖ ≤ C G_{3/16}(v)` for `i ≤ 2`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open PDEResLib
open scoped SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "G" => backgroundGaussian

/-- The derivative of a Gaussian times a Schwartz function has a
Schwartz profile valued in continuous linear maps. -/
private theorem gaussianProfile_fderiv (a : ℝ) {m r : S}
    (hm : ∀ v : V, m v = G a v * r v) :
    ∃ R : 𝓢(V, V →L[ℝ] ℝ), fderiv ℝ m = fun v => G a v • R v := by
  let B : ℝ →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let R := SchwartzMap.fderivCLM ℝ V ℝ r -
    (2 * a) • SchwartzMap.bilinLeftCLM B (innerSL ℝ (E := V)).hasTemperateGrowth r
  refine ⟨R, funext fun v => ?_⟩
  have he : (m : V → ℝ) = fun w => G a w * r w := funext hm
  have hd := hasFDerivAt_backgroundGaussian a v
  rw [he, fderiv_fun_mul hd.differentiableAt r.differentiable.differentiableAt, hd.fderiv]
  apply ContinuousLinearMap.ext
  intro e
  simp only [R, sub_apply, smul_apply, SchwartzMap.fderivCLM_apply,
    SchwartzMap.bilinLeftCLM_apply, B, ContinuousLinearMap.lsmul_apply, smul_eq_mul, add_apply]
  ring

/-- A fixed Gaussian envelope controls the first two derivatives of every
square-root Maxwellian derivative: `‖D^i m(v)‖ ≤ C G_{3/16}(v)` for `i = 0, 1, 2` and
`m = maxwellianDerivative E`. -/
theorem exists_maxwellianDerivative_hessian_bounds (E : List V) :
    let m := maxwellianDerivative E
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ), i ≤ 2 → ∀ v : V,
      ‖iteratedFDeriv ℝ i m v‖ ≤ C * G (3 / 16) v := by
  intro m
  obtain ⟨r, hr⟩ := maxwellianDerivative_gaussianProfile E
  obtain ⟨R, hR⟩ := gaussianProfile_fderiv (3 / 16) hr
  obtain ⟨A, hA, hm, hm'⟩ := exists_maxwellianDerivative_bounds E
  let c₁ := SchwartzMap.seminorm ℝ 0 1 R
  let c₂ := SchwartzMap.seminorm ℝ 1 0 R
  let C := A + c₁ + (3 / 8 : ℝ) * c₂
  have hc₁ : 0 ≤ c₁ := apply_nonneg _ _
  have hc₂ : 0 ≤ c₂ := apply_nonneg _ _
  have hAC : A ≤ C := by unfold C; linarith
  refine ⟨C, hA.trans hAC, fun i hi v => ?_⟩
  have hG₀ : 0 ≤ G (3 / 16) v := Real.exp_nonneg _
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    exact (hm v).trans (mul_le_mul_of_nonneg_right hAC hG₀)
  · rw [norm_iteratedFDeriv_one]
    exact (hm' v).trans (mul_le_mul_of_nonneg_right hAC hG₀)
  · have he : ‖iteratedFDeriv ℝ 1 (fderiv ℝ m) v‖ = ‖iteratedFDeriv ℝ 2 m v‖ :=
      norm_iteratedFDeriv_fderiv
    have hR' : fderiv ℝ m = fun v => G (3 / 16) v • R v := hR
    rw [← he, norm_iteratedFDeriv_one, hR']
    have hGd : ContDiff ℝ 1 (G (3 / 16)) := by
      unfold backgroundGaussian
      have hsq : ContDiff ℝ 1 (fun v : V => ‖v‖ ^ 2) := contDiff_norm_sq ℝ
      exact (contDiff_const.mul hsq).neg.exp
    have h := norm_iteratedFDeriv_smul_le hGd (R.smooth 1) v (n := 1) (by norm_num)
    simp only [norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, zero_add,
      one_mul, Nat.sub_zero, Nat.reduceSub, Real.norm_of_nonneg hG₀] at h
    have h₁ : ‖fderiv ℝ R v‖ ≤ c₁ := by
      simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ R 1 v
    have h₂ : ‖v‖ * ‖R v‖ ≤ c₂ := by
      simpa only [pow_one, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 1 0 R v
    have hG₁ : ‖fderiv ℝ (G (3 / 16)) v‖ = G (3 / 16) v * ((3 / 8 : ℝ) * ‖v‖) := by
      rw [(hasFDerivAt_backgroundGaussian _ v).fderiv, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg hG₀, innerSL_apply_norm]
      norm_num [Real.norm_eq_abs]
      exact Or.inl (by ring)
    refine h.trans ?_
    rw [hG₁]
    calc
      _ = G (3 / 16) v * (‖fderiv ℝ R v‖ + (3 / 8 : ℝ) * (‖v‖ * ‖R v‖)) := by ring
      _ ≤ _ := by
        rw [mul_comm C]
        apply mul_le_mul_of_nonneg_left _ hG₀
        unfold C
        linarith

end KineticTheory.Boltzmann.AMUXY.JFA
