import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier

/-!
# Radial Littlewood–Paley cutoffs
-/

open Metric
open scoped ContDiff

namespace Besov.Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A radial Littlewood–Paley cutoff with prescribed values from a smooth step profile. -/
theorem exists_eq_radial_profile {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ χ : Cutoff V, ∀ v, χ v = ρ (2 - ‖v‖) := by
  let f (v : V) := ρ (2 - ‖v‖)
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v = 0
    · subst v
      apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0 : V) zero_lt_one] with w hw
      rw [mem_ball, dist_zero_right] at hw
      exact hρ.eq_one _ (by linarith)
    · exact hρ.smooth.contDiffAt.comp v (contDiffAt_const.sub (contDiffAt_norm ℝ hv))
  refine ⟨⟨f, hf, fun v hv => hρ.eq_one _ (by linarith),
    fun v hv => hρ.eq_zero _ (by linarith)⟩, fun _ => rfl⟩

/-- A radial Littlewood–Paley cutoff exists for any admissible smooth step profile. -/
theorem exists_radial {ρ : ℝ → ℝ}
    (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ χ : Cutoff V, ∀ (A : V ≃ₗᵢ[ℝ] V) v, χ (A v) = χ v := by
  obtain ⟨χ, hχ⟩ := exists_eq_radial_profile (V := V) hρ
  exact ⟨χ, fun A v => by rw [hχ, hχ, A.norm_map]⟩

end Besov.Cutoff
