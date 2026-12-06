import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CalderonZygmundHomogeneous
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SingularIntegrals

/-!
# Pointwise limit of truncated multipliers as the cutoff is removed

For the smooth radial cutoff `Ψ_ε = AnnularCutoff.cutoff η ε` (equal to `1` on `ε < |ω| < ε⁻¹`),
a bounded measurable real symbol `g` and an integrable `h`,

  `𝓕⁻ (Ψ_ε g h)(x) → 𝓕⁻ (g h)(x)` as `ε → 0⁺`

(`AnnularCutoff.tendsto_fourierInv_cutoff_mul`), by dominated convergence: the integrand is
dominated by `B |h|` and converges pointwise off the origin since `Ψ_ε(ω) = 1` as soon as
`ε < min(|ω|, |ω|⁻¹)`.
-/

open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {η : ℝ → ℝ}

/-- `Ψ_ε(w) = 1` for all sufficiently small `ε > 0`, when `w ≠ 0`. -/
theorem eventually_cutoff_eq_one (hη : IsProfile η) {w : V} (hw : w ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cutoff η ε w = 1 := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.eventually_cutoff_eq_one hη hw

/-- **Removing the cutoff**: `𝓕⁻ (Ψ_ε g h)(x) → 𝓕⁻ (g h)(x)` as `ε → 0⁺`, for a bounded
measurable real symbol `g` and an integrable `h`. -/
theorem tendsto_fourierInv_cutoff_mul [Nontrivial V] (hη : IsProfile η) {g : V → ℝ}
    (hgm : Measurable g)
    {B : ℝ} (hgB : ∀ w, |g w| ≤ B) {h : V → ℂ} (hh : Integrable h) (x : V) :
    Tendsto (fun ε : ℝ => 𝓕⁻ (fun w => ((cutoff η ε w * g w : ℝ) : ℂ) * h w) x) (𝓝[>] 0)
      (𝓝 (𝓕⁻ (fun w => ((g w : ℝ) : ℂ) * h w) x)) := by
  simp only [AnnularCutoff.IsProfile.iffMigrated] at *
  exact _root_.Library.AnnularCutoff.tendsto_fourierInv_cutoff_mul_ref hη hgm hgB hh x

end AnnularCutoff

end
