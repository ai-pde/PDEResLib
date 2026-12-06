import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixC.Unfinished.AppCLimit

/-!
# Appendix C: `IsWeakSolution` from the energy inequalities

The bounds required by `IsWeakSolution` all follow from the level-set inequalities at `λ = 0`
from `t₁ = 0` for `θ` and `−θ`. That gives `∫ θ(t)² ≤ ∫ θ₀²` and `c ∫ [θ₊]², c ∫ [θ₋]² ≤ ‖θ₀‖²`,
with `[θ]² ≤ 2[θ₊]² + 2[θ₋]²`. The divergence-free condition on `(0, T)` follows from the one on
`(0, ∞)` with the time cutoffs `smoothTransition (k (T − t))`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `∫ θ(t₂)² ≤ ∫ θ(t₁)²` from the level-`0` inequalities for `θ` and `−θ`. -/
theorem AppC.lintegral_sq_le_of_energy {c : ℝ} {θ : ℝ → E → ℝ} {t₁ t₂ : ℝ}
    (hm : Measurable (θ t₂)) (h : LevelSetEnergyAt c θ 0 t₁ t₂)
    (h' : LevelSetEnergyAt c (fun t x => -θ t x) 0 t₁ t₂) :
    ∫⁻ x, ENNReal.ofReal (θ t₂ x ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (θ t₁ x ^ 2) := by
  sorry

/-- The divergence-free condition on `(0, ∞)` implies it on `(0, T)`. -/
theorem AppC.divFree_Ioo {v : ℝ → E → E} (hv : Measurable (Function.uncurry v))
    (hL2 : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ))
    (hdiv : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ q in Set.Ioi 0 ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0) {T : ℝ} :
    ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0 := by
  sorry

/-- `IsWeakSolution` from measurability, the level-set inequalities and the weak identity. -/
theorem AppC.isWeakSolution_of {c : ℝ} (hc : 0 < c) {θ : ℝ → E → ℝ} {v : ℝ → E → E}
    {θ₀ : E → ℝ} (hθ : Measurable (Function.uncurry θ)) (h0 : θ 0 = θ₀) (hθ₀ : MemLp θ₀ 2)
    (hv : Measurable (Function.uncurry v))
    (hL2 : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun q : ℝ × E => ‖v q.1 q.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ))
    (hdiv : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ q in Set.Ioi 0 ×ˢ Set.univ, fderiv ℝ φ q (0, v q.1 q.2) = 0)
    (hE : LevelSetEnergy c θ) (hE' : LevelSetEnergy c (fun t x => -θ t x)) {T : ℝ} (hT : 0 < T)
    (hid : AppC.WeakIdentity θ v θ₀ T) : IsWeakSolution θ v θ₀ T := by
  sorry

end CaffarelliVasseur2010
