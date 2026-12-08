import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.DerivativeProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A common family of expanding cutoffs for the weighted phase graph

The truncation step of the density argument for the spaces of [AMUXY12] uses the cutoffs
`χ_n(z) = χ(z/(n+1))` on `ℝ⁶`, with `χ` a smooth bump equal to `1` on the unit ball and supported in
the ball of radius `2`. This file records their derivatives
`∂^a χ_n = (n+1)^{-|a|} (∂^a χ)(z/(n+1))`
and the properties used later: smoothness, compact support, pointwise convergence of `∂^a χ_n` to
the derivatives of the constant `1`, and uniform sup and Lipschitz bounds.

## Main definitions

* `phaseCutoffDerivatives n a`: the derivative `∂^a χ_n`.
* `phaseCutoffCorrection n a`: `∂^a χ_n - ∂^a 1`, i.e. `χ_n - 1` for `a = 0` and `∂^a χ_n`
  otherwise.

## Main results

* `fderiv_phaseCutoffDerivatives`: `∂_i ∂^a χ_n = ∂^{a + e_i} χ_n`.
* `tendsto_phaseCutoffCorrection`: the corrections tend to zero pointwise.
* `exists_phaseCutoffCorrection_bounds`: uniform sup and Lipschitz bounds.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Multi-indices with three position coordinates and three velocity coordinates. -/
local notation "A" => PhaseMultiIndex 3 3

/-- The smooth bump equal to `1` on the unit ball and supported in the ball of radius `2`. -/
private def phaseBump : ContDiffBump (0 : Phase) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The scale `1/(n+1)` of the `n`-th cutoff. -/
private def cutoffScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The scale is positive. -/
private theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n := by
  unfold cutoffScale
  positivity

/-- The scale is at most one. -/
private theorem cutoffScale_le_one (n : ℕ) : cutoffScale n ≤ 1 := by
  rw [cutoffScale, div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The coordinate derivatives of the cutoff with radius proportional to n + 1:
`∂^a χ_n(z) = (n+1)^{-|a|} (∂^a χ)(z/(n+1))`. -/
def phaseCutoffDerivatives (n : ℕ) (a : A) (z : Phase) : ℝ :=
  cutoffScale n ^ (∑ i, a i) *
    smoothPhaseDerivatives phaseBump a (cutoffScale n • z)

/-- The derivatives of each expanding cutoff are smooth. -/
theorem contDiff_phaseCutoffDerivatives (n : ℕ) (a : A) :
    ContDiff ℝ ∞ (phaseCutoffDerivatives n a) :=
  contDiff_const.mul ((contDiff_smoothPhaseDerivatives phaseBump.contDiff a).comp
    (contDiff_const_smul (cutoffScale n)))

/-- The derivatives of each expanding cutoff have compact support. -/
theorem hasCompactSupport_phaseCutoffDerivatives (n : ℕ) (a : A) :
    HasCompactSupport (phaseCutoffDerivatives n a) :=
  ((hasCompactSupport_smoothPhaseDerivatives phaseBump.hasCompactSupport a).comp_smul
    (cutoffScale_pos n).ne').mul_left

/-- Differentiation of a rescaled cutoff increments its phase index. -/
theorem fderiv_phaseCutoffDerivatives (n : ℕ) (a : A)
    (i : Fin 3 ⊕ Fin 3) (z : Phase) :
    fderiv ℝ (phaseCutoffDerivatives n a) z (phaseDirection i) =
      phaseCutoffDerivatives n (a + Pi.single i 1) z := by
  have hd : Differentiable ℝ
      (fun z : Phase => smoothPhaseDerivatives phaseBump a (cutoffScale n • z)) :=
    ((contDiff_smoothPhaseDerivatives phaseBump.contDiff a).comp
      (contDiff_const_smul (cutoffScale n))).differentiable (by simp)
  unfold phaseCutoffDerivatives
  rw [fderiv_const_mul hd.differentiableAt _, fderiv_comp_smul,
    smul_apply, smul_apply,
    fderiv_smoothPhaseDerivatives phaseBump.contDiff]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true,
    pow_succ, smul_eq_mul]
  ring

/-- The cutoff derivative minus the corresponding derivative of the constant one. -/
def phaseCutoffCorrection (n : ℕ) (a : A) (z : Phase) : ℝ :=
  phaseCutoffDerivatives n a z - if a = 0 then 1 else 0

/-- Each cutoff derivative converges pointwise to that of the constant one. -/
theorem tendsto_phaseCutoffCorrection (a : A) (z : Phase) :
    Tendsto (fun n => phaseCutoffCorrection n a z) atTop (𝓝 0) := by
  have hr : Tendsto cutoffScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun n => cutoffScale n • z) atTop (𝓝 (0 : Phase)) := by
    simpa only [zero_smul] using hr.smul_const z
  have hK := ((contDiff_smoothPhaseDerivatives phaseBump.contDiff a).continuous.tendsto 0).comp hs
  by_cases ha : a = 0
  · subst a
    have h₀ : phaseBump (0 : Phase) = 1 := phaseBump.one_of_mem_closedBall (by simp [phaseBump])
    simpa only [phaseCutoffCorrection, if_true, eq_self, phaseCutoffDerivatives, Pi.zero_apply,
      Finset.sum_const_zero, pow_zero, one_mul, smoothPhaseDerivatives_zero, Function.comp_def,
      h₀, sub_self] using hK.sub_const (1 : ℝ)
  · have hpos : (∑ i, a i) ≠ 0 := by
      intro h
      exact ha (funext fun i => (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i))
    simpa only [phaseCutoffCorrection, if_neg ha, sub_zero, phaseCutoffDerivatives,
      Function.comp_def, zero_pow hpos, zero_mul] using (hr.pow (∑ i, a i)).mul hK

/-- The corrections have uniform supremum and Lipschitz bounds at each fixed order. -/
theorem exists_phaseCutoffCorrection_bounds (a : A) :
    ∃ C L : ℝ≥0, (∀ n z, |phaseCutoffCorrection n a z| ≤ C) ∧
      ∀ n, LipschitzWith L (phaseCutoffCorrection n a) := by
  let g := smoothPhaseDerivatives phaseBump a
  have hg : ContDiff ℝ ∞ g := contDiff_smoothPhaseDerivatives phaseBump.contDiff a
  have hgc : HasCompactSupport g :=
    hasCompactSupport_smoothPhaseDerivatives phaseBump.hasCompactSupport a
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨L, hL⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hgc.fderiv (𝕜 := ℝ))
  have hLip : LipschitzWith L.toNNReal g := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hL z).trans (le_max_left _ _)
  have hp (n : ℕ) : |cutoffScale n ^ (∑ i, a i)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (cutoffScale_pos n).le _)]
    exact pow_le_one₀ (cutoffScale_pos n).le (cutoffScale_le_one n)
  refine ⟨C.toNNReal + 1, L.toNNReal, ?_, ?_⟩
  · intro n z
    have hb : |(if a = 0 then 1 else 0 : ℝ)| ≤ 1 := by split <;> norm_num
    simp only [phaseCutoffCorrection, phaseCutoffDerivatives, NNReal.coe_add, NNReal.coe_one]
    change |cutoffScale n ^ (∑ i, a i) * g (cutoffScale n • z) -
      (if a = 0 then 1 else 0 : ℝ)| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have h := (hC (cutoffScale n • z)).trans (le_max_left _ 0)
    rw [Real.coe_toNNReal', ← Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hp n)).trans h) hb
  · intro n
    refine LipschitzWith.of_dist_le_mul fun z y => ?_
    have h := hLip.dist_le_mul (cutoffScale n • z) (cutoffScale n • y)
    rw [dist_eq_norm (cutoffScale n • z) (cutoffScale n • y), ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (cutoffScale_pos n)] at h
    have he : (phaseCutoffCorrection n a z - phaseCutoffCorrection n a y) =
        cutoffScale n ^ (∑ i, a i) * (g (cutoffScale n • z) - g (cutoffScale n • y)) := by
      unfold phaseCutoffCorrection phaseCutoffDerivatives g
      ring
    rw [Real.dist_eq, he, abs_mul, dist_eq_norm]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hp n)).trans ?_
    rw [Real.dist_eq] at h
    exact h.trans (by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (cutoffScale_le_one n))

end KineticTheory.Boltzmann.AMUXY.JFA
