import PDEResearchLib.KineticTheory.Landau.CoercivityDensity
import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments

/-!
# The smooth velocity cutoffs

The cutoffs `χₙ(v) = χ(v / (n + 1))` of `Landau.cutoff` (`KineticTheory/Landau/CoercivityDensity`)
in dimension three: `|χₙ| ≤ 1`, a Lipschitz bound uniform in `n`, `χₙ = 1` on the ball of radius
`n + 1`, and temperate growth of the complexified cutoff. Every velocity cutoff of AMSY
(on `L²`, on the weighted spaces, on Schwartz tests) multiplies by these functions.
-/

open Filter Metric

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The cutoffs take values in `[-1, 1]`. -/
theorem abs_cutoff_le_one (n : ℕ) (v : Vel 3) : |Landau.cutoff n v| ≤ 1 := by
  rw [abs_of_nonneg (Landau.cutoff_nonneg n v)]
  exact Landau.cutoff_le_one n v

/-- The cutoffs are Lipschitz, uniformly in `n`. -/
theorem exists_abs_cutoff_sub_le :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (v w : Vel 3),
      |Landau.cutoff n v - Landau.cutoff n w| ≤ L * ‖v - w‖ := by
  obtain ⟨B, hB, hbd⟩ := Landau.exists_norm_fderiv_cutoff_le (d := 3)
  refine ⟨B + 1, by positivity, fun n v w => ?_⟩
  have hlip : LipschitzWith ⟨B + 1, by positivity⟩ (Landau.cutoff (d := 3) n) :=
    lipschitzWith_of_nnnorm_fderiv_le ((Landau.contDiff_cutoff n).differentiable (by simp))
      fun x => by
        change ‖fderiv ℝ (Landau.cutoff n) x‖ ≤ B + 1
        linarith [hbd n x]
  have := hlip.dist_le_mul v w
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- For large `n`, `χₙ(v) = 1`. -/
theorem eventually_cutoff_eq_one (v : Vel 3) : ∀ᶠ n : ℕ in atTop, Landau.cutoff n v = 1 :=
  (Landau.cutoff_eventually_one v).mono fun _ hn => hn.self_of_nhds

/-- The complexified cutoff is smooth with compact support, so it multiplies Schwartz
functions. -/
theorem hasTemperateGrowth_cutoff (n : ℕ) :
    Function.HasTemperateGrowth fun v : Vel 3 => (Landau.cutoff n v : ℂ) :=
  HasCompactSupport.hasTemperateGrowth
    ((Landau.hasCompactSupport_cutoff n).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (Landau.contDiff_cutoff n))

/-- `χ_R = 1` on `|v| ≤ R + 1`. -/
theorem cutoff_eq_one_of_le {R : ℕ} {v : Vel 3} (hv : ‖v‖ ≤ (R : ℝ) + 1) :
    Landau.cutoff R v = 1 := by
  have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  refine (Landau.cutoffBump 3).one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
    inv_mul_le_iff₀ hpos]
  change ‖v‖ ≤ ((R : ℝ) + 1) * 1
  linarith

end KineticTheory.Boltzmann.AMSY
