import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Assembly
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Equation
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.Estimates
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.EstimatesDefect

/-!
# Proposition 4.1 of Modena–Székelyhidi (2019)

`NonRenormalized.mainProposition_holds`: in dimension `d = n + 1 ≥ 3` there is a universal
constant `M` (`Mconst P n`, for a fixed profile `P`) such that for every `p ∈ [1, d − 1)` every
smooth solution of the continuity-defect equation can be improved with the estimates
(39a)–(39d) and the exact-preservation clause (`NonRenormalized.MainProposition`).

The proof combines the construction (`Setup.lean`), the continuity-defect equation
(`Equation.lean`), the estimates (`Estimates.lean`, `EstimatesDefect.lean`) and the choice of the
step data and of the parameters (`Assembly.lean`).
-/

namespace ConvexIntegration.NonRenormalized

/-- **Proposition 4.1.** -/
theorem mainProposition_holds (n : ℕ) (hn : 2 ≤ n) : MainProposition n := by
  obtain ⟨P⟩ := Profile.exists_profile
  refine ⟨Mconst P n, Mconst_pos P n, fun p hp1 hpn η δ hη hδ s₀ => ?_⟩
  obtain ⟨D, hP, hs, hη', hδ'⟩ := exists_stepData hn P s₀ hη hδ
  subst hP hs hη' hδ'
  exact D.exists_stepEstimates hp1 hpn (fun l m hm hl => D.isClassicalDefectSolution hm hl)
    D.exists_ϑ_bound (fun l m hm t => D.abs_ϑc_le l m hm t) D.exists_w1p_bound D.exists_R₁_bound

end ConvexIntegration.NonRenormalized
