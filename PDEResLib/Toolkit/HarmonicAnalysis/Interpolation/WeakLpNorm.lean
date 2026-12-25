import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# The weak `L^p` quasinorm in sup form

For a function `F` on a measure space `(α, μ)` and `0 < p < ∞`, the **distribution function** is
`V_F(λ) = μ{x : ‖F(x)‖ > λ}` and the **weak `L^p` quasinorm** is

  `‖F‖_{WL^p} = sup_{λ > 0} λ · V_F(λ)^{1/p}`

(`WeakLp.wnorm`, valued in `ℝ≥0∞`). This is the classical sup-form definition used in the
Marcinkiewicz interpolation theorem; `WeakLp.le_wnorm` and `WeakLp.wnorm_le_iff` unfold it into the
distribution-function bounds `λ μ{‖F‖ > λ}^{1/p} ≤ ‖F‖_{WL^p}`, and `WeakLp.wnorm_le_eLpNorm`
(Chebyshev) shows `‖F‖_{WL^p} ≤ ‖F‖_{L^p}`.
-/

open MeasureTheory
open scoped ENNReal

namespace WeakLp

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- The weak `L^p` quasinorm `‖F‖_{WL^p} = sup_{λ>0} λ · μ{‖F‖ > λ}^{1/p}` (in `ℝ≥0∞`). -/
noncomputable def wnorm (F : α → E) (p : ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ (l : ℝ) (_ : 0 < l), ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p)

/-- `λ · μ{‖F‖ > λ}^{1/p} ≤ ‖F‖_{WL^p}` for every `λ > 0`. -/
theorem le_wnorm (F : α → E) (p : ℝ) (μ : Measure α) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p) ≤ wnorm F p μ :=
  le_iSup₂ (f := fun (l : ℝ) (_ : 0 < l) => ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p)) l hl

/-- `‖F‖_{WL^p} ≤ B` iff `λ · μ{‖F‖ > λ}^{1/p} ≤ B` for every `λ > 0`. -/
theorem wnorm_le_iff {F : α → E} {p : ℝ} {μ : Measure α} {B : ℝ≥0∞} :
    wnorm F p μ ≤ B ↔ ∀ l : ℝ, 0 < l → ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p) ≤ B :=
  iSup₂_le_iff

/-- The weak norm only depends on the a.e.-class of `F`. -/
theorem wnorm_congr_ae {F G : α → E} {p : ℝ} {μ : Measure α} (h : F =ᵐ[μ] G) :
    wnorm F p μ = wnorm G p μ := by
  unfold wnorm
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  congr 2
  refine measure_congr ?_
  filter_upwards [h] with x hx
  show (l < ‖F x‖) = (l < ‖G x‖)
  rw [hx]

/-- **Chebyshev**: `‖F‖_{WL^p} ≤ ‖F‖_{L^p}` for `0 < p < ∞` and a.e.-strongly measurable `F`. -/
theorem wnorm_le_eLpNorm {F : α → E} {p : ℝ} {μ : Measure α} (hp : 0 < p)
    (hF : AEStronglyMeasurable F μ) :
    wnorm F p μ ≤ eLpNorm F (ENNReal.ofReal p) μ := by
  refine wnorm_le_iff.mpr fun l hl => ?_
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ hp0 ENNReal.ofReal_ne_top hF (ENNReal.ofReal l)
  rw [hpt] at hcheb
  have hsub : μ {x | l < ‖F x‖} ≤ μ {x | ENNReal.ofReal l ≤ ‖F x‖ₑ} := by
    refine measure_mono fun x hx => ?_
    have hx' : l < ‖F x‖ := hx
    show ENNReal.ofReal l ≤ ‖F x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx'.le
  calc ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p)
      = (ENNReal.ofReal l ^ p * μ {x | l < ‖F x‖}) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal l ^ p * μ {x | ENNReal.ofReal l ≤ ‖F x‖ₑ}) ^ (1 / p) := by gcongr
    _ ≤ (eLpNorm F (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by gcongr
    _ = eLpNorm F (ENNReal.ofReal p) μ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end WeakLp
