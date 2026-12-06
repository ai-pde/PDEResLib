import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings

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
  toolkit_unfold% (_root_.Library.WeakLp.wnorm F p μ)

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

end WeakLp
