import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.GaussianRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.PowerCancellation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Defs

/-! # The scalar weighted estimate for the mixed cancellation pairing -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- Pairing the cutoff cancellation kernel against the two Maxwellian
weighted inputs costs a squared velocity moment. The constant is
independent of the angular cutoff. -/
theorem HasAngularTailBound.exists_enorm_mixedCancellation_le
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -(d : ℝ) < γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ {g : Vel d → ℝ}, Measurable g →
      ‖(∫ w : Vel d, (q w * g w) *
        ∫ v : Vel d, (q v * g v) *
          cancellationKernel d (fun u t => u ^ γ * K.ang t) ε ‖v - w‖)‖ₑ
        ≤ D * weightedVelocityEnergy (γ + 2 * s) g := by
  obtain ⟨A, hA, hker⟩ := h.exists_enorm_cancellationKernel_power_le hs γ
  obtain ⟨B, hB, hconv⟩ := exists_lintegral_norm_sub_rpow_mul_stdMaxwellian_le (d := d) γ hγ
  refine ⟨A * (2 * B), by finiteness, fun ε hε {g} hg => ?_⟩
  let P (v : Vel d) := q v * g v
  let S (v w : Vel d) := cancellationKernel d (fun u t => u ^ γ * K.ang t) ε ‖v - w‖
  let T (v w : Vel d) := ENNReal.ofReal (‖v - w‖ ^ γ * stdMaxwellian d v * g w ^ 2)
  have hT : Measurable (Function.uncurry T) := by
    have hsub : Measurable (fun x : Vel d × Vel d => x.1 - x.2) :=
      measurable_fst.sub measurable_snd
    have hn : Measurable (fun x : Vel d × Vel d => ‖x.1 - x.2‖ ^ γ) :=
      hsub.norm.pow_const γ
    have hm : Measurable (fun x : Vel d × Vel d => stdMaxwellian d x.1) :=
      (continuous_maxwellian (ρ := 1) (u := (0 : Vel d)) (θ := 1)).measurable.comp measurable_fst
    have hg' : Measurable (fun x : Vel d × Vel d => g x.2 ^ 2) :=
      (hg.comp measurable_snd).pow_const _
    have hm' : Measurable (fun x : Vel d × Vel d =>
        ENNReal.ofReal (‖x.1 - x.2‖ ^ γ * stdMaxwellian d x.1 * g x.2 ^ 2)) := by
      exact ((hn.mul hm).mul hg').ennreal_ofReal
    exact hm'
  have hTflip : Measurable (Function.uncurry fun w v => T v w) := by
    change Measurable (Function.uncurry T ∘ (Prod.swap : Vel d × Vel d → Vel d × Vel d))
    exact hT.comp continuous_swap.measurable
  have hPT (v w : Vel d) : ‖P w * (P v * S v w)‖ₑ ≤ A * (T v w + T w v) := by
    have hq (u : Vel d) : 0 ≤ q u := Real.sqrt_nonneg _
    have hq2 (u : Vel d) : (q u) ^ 2 = stdMaxwellian d u :=
      Real.sq_sqrt (maxwellian_nonneg zero_le_one zero_le_one u)
    have hsq : (q w * |g v|) * (q v * |g w|) ≤
        stdMaxwellian d v * g w ^ 2 + stdMaxwellian d w * g v ^ 2 := by
      nlinarith [sq_nonneg (q w * |g v| - q v * |g w|), mul_pow (q w) |g v| 2,
        mul_pow (q v) |g w| 2, sq_abs (g v), sq_abs (g w), hq2 w, hq2 v,
        mul_nonneg (hq v) (abs_nonneg (g w)), mul_nonneg (hq w) (abs_nonneg (g v))]
    have hprod : ‖P w‖ₑ * ‖P v‖ₑ ≤
        ENNReal.ofReal (stdMaxwellian d v * g w ^ 2 + stdMaxwellian d w * g v ^ 2) := by
      simp only [P, ← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq w),
        abs_of_nonneg (hq v)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring) |>.trans hsq)
    rw [enorm_mul (P w) (P v * S v w), enorm_mul (P v) (S v w), ← mul_assoc]
    refine (mul_le_mul' hprod (hker ε hε ‖v - w‖ (norm_nonneg _))).trans_eq ?_
    have hM (u : Vel d) : 0 ≤ stdMaxwellian d u :=
      maxwellian_nonneg zero_le_one zero_le_one u
    rw [show T v w + T w v = ENNReal.ofReal
      (‖v - w‖ ^ γ * (stdMaxwellian d v * g w ^ 2 + stdMaxwellian d w * g v ^ 2)) by
        dsimp only [T]
        rw [norm_sub_rev w v, ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hM v)) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hM w)) (sq_nonneg _))]
        congr 1
        ring]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    ac_rfl
  have hsym : (∫⁻ w, ∫⁻ v, T w v) = ∫⁻ w, ∫⁻ v, T v w :=
    lintegral_lintegral_swap (μ := volume) (ν := volume) hT.aemeasurable
  have hslice (w : Vel d) : (∫⁻ v, T v w) ≤
      B * ENNReal.ofReal (bracket w ^ (γ + 2 * s) * g w ^ 2) := by
    have he (v : Vel d) : T v w =
        ENNReal.ofReal (‖v - w‖ ^ γ * stdMaxwellian d v) * ENNReal.ofReal (g w ^ 2) := by
      have hm : 0 ≤ stdMaxwellian d v := maxwellian_nonneg zero_le_one zero_le_one v
      exact ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hm)
    simp_rw [he]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_left (hconv w) _).trans ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    apply mul_le_mul_right
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith)) (sq_nonneg _))
  calc
    _ = ‖(∫ w, ∫ v, P w * (P v * S v w))‖ₑ := by simp_rw [integral_const_mul]; rfl
    _ ≤ ∫⁻ w, ∫⁻ v, ‖P w * (P v * S v w)‖ₑ := by
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _)
    _ ≤ ∫⁻ w, ∫⁻ v, A * (T v w + T w v) :=
      lintegral_mono fun w => lintegral_mono fun v => hPT v w
    _ ≤ _ := by
      have h₁ (w : Vel d) : Measurable (fun v => T v w) := hT.of_uncurry_right
      have hI : Measurable (fun w : Vel d => ∫⁻ v : Vel d, T v w ∂volume) :=
        hTflip.lintegral_prod_right'
      simp_rw [lintegral_const_mul' _ _ hA, lintegral_add_left (h₁ _)]
      rw [lintegral_add_left hI, ← hsym, ← two_mul]
      rw [hsym, mul_assoc]
      apply mul_le_mul_right
      rw [mul_assoc 2]
      apply mul_le_mul_right
      unfold weightedVelocityEnergy
      rw [← lintegral_const_mul' _ _ hB]
      exact lintegral_mono hslice

end KineticTheory.Boltzmann.NonCutoff
