import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.TranslationForm
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Bounded differences of the variational adjoint solution

This file proves the first step of Nirenberg's argument, in abstract form. Let `u` solve the
coercive variational equation `B(u, v) = F(v)` for all `v`. If both `B` and `F` have translation
defects of order `|d|`, then testing the equation for `τ_d u - u` with that same function gives
`c ‖τ_d u - u‖² ≤ (C ‖u‖ + D) |d| ‖τ_d u - u‖`.

## Main result

* `norm_phaseTranslate_sub_le_of_variational`: `‖τ_d u - u‖ ≤ ((C ‖u‖ + D) / c) |d|`.
-/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

local notation "X" => PhaseSobolevSpace I (w ∘ p)

/-- Coercivity converts the translation defects of the form and source into a first-order difference
estimate for the variational solution: `‖τ_d u - u‖ ≤ ((C ‖u‖ + D) / c) |d|`. Apply coercivity to
`w = τ_d u - u`. Then `B(w, w) = B(τ_d u, w) - F(w)`. Here `B(τ_d u, w)` differs from
`B(u, τ_{-d} w) = F(τ_{-d} w)` by the form defect, and `F(τ_{-d} w) - F(w)` is the source defect. -/
theorem norm_phaseTranslate_sub_le_of_variational {B : X →L[ℝ] X →L[ℝ] ℝ}
    {F : StrongDual ℝ X} {u : X} (hEq : ∀ v, B u v = F v) {c C D : ℝ}
    (hc : 0 < c) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D) (hcoercive : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2) (hneg : ‖(-d).2‖ ≤ 1 / 2)
    (hB : ∀ v, |B (phaseEnergyTranslate d hd u) v - B u (phaseEnergyTranslate (-d) hneg v)| ≤
      C * ‖d‖ * ‖u‖ * ‖v‖)
    (hF : ∀ v, |F (phaseEnergyTranslate (-d) hneg v) - F v| ≤ D * ‖d‖ * ‖v‖) :
    ‖phaseEnergyTranslate d hd u - u‖ ≤ ((C * ‖u‖ + D) / c) * ‖d‖ := by
  let v := phaseEnergyTranslate d hd u - u
  have h : c * ‖v‖ ^ 2 ≤ ((C * ‖u‖ + D) * ‖d‖) * ‖v‖ := by
    calc
      _ ≤ B v v := hcoercive v
      _ = (B (phaseEnergyTranslate d hd u) v - B u (phaseEnergyTranslate (-d) hneg v)) +
          (F (phaseEnergyTranslate (-d) hneg v) - F v) := by
        rw [← hEq (phaseEnergyTranslate (-d) hneg v), ← hEq v]
        simp only [v, map_sub, sub_apply]
        ring
      _ ≤ (C * ‖d‖ * ‖u‖ * ‖v‖) + D * ‖d‖ * ‖v‖ :=
        add_le_add ((le_abs_self _).trans (hB v)) ((le_abs_self _).trans (hF v))
      _ = _ := by ring
  have hC : 0 ≤ C * ‖u‖ + D := by positivity
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    exact mul_nonneg (div_nonneg hC hc.le) (norm_nonneg _)
  · have hv' : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    have h' : c * ‖v‖ ≤ (C * ‖u‖ + D) * ‖d‖ := by
      apply (le_of_mul_le_mul_right _ hv')
      simpa only [pow_two, mul_assoc] using h
    change ‖v‖ ≤ _
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hc).2 h'

end KineticTheory.Boltzmann.AMUXY.JFA
