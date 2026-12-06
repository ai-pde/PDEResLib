import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.EstimatesTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits

/-!
# Choosing the parameters, and the trivial step

Two small ingredients of the proof of Proposition 3.1:

* limits used to choose `λ` and then `μ`: all error terms are of the form `C / λ`, `(C / λ)^s`
  or `C μ^e` with `e < 0`, and tend to `0`;
* the trivial step `(ρ₀, u₀, R₀) ↦ (ρ₀, u₀, R₀)`, which satisfies `StepEstimatesLp` whenever
  `σ ≥ 1/2` (then `I_σ = ∅`).
-/

open MeasureTheory Set Torus Filter Topology
open scoped ENNReal

namespace ConvexIntegration

/-! ### Limits -/

/-- The error term of the improved Hölder inequality, `(2 p K^{p−1} K / λ)^{1/p}`. -/
noncomputable def errP (p K : ℝ) (l : ℕ) : ℝ := (2 * (p * K ^ (p - 1) * K) / (l : ℝ)) ^ (1 / p)

theorem errP_nonneg {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) (l : ℕ) : 0 ≤ errP p K l :=
  Real.rpow_nonneg (by positivity) _

theorem tendsto_errP {p : ℝ} (hp : 0 < p) (K : ℝ) : Tendsto (errP p K) atTop (𝓝 0) :=
  tendsto_const_div_nat_rpow _ (by positivity)

/-! ### The trivial step -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trivial step `(ρ₀, u₀, R₀) ↦ (ρ₀, u₀, R₀)` satisfies the estimates when `σ ≥ 1/2`. -/
theorem stepEstimatesLp_self (p p' pt : ℝ≥0∞) {M η δ σ : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hδ : 0 ≤ δ) (hσ : 1 / 2 ≤ σ) (ρ₀ : ℝ → (ι → ℝ) → ℝ) (u₀ R₀ : ℝ → (ι → ℝ) → ι → ℝ) :
    StepEstimatesLp p p' pt M η δ σ ρ₀ ρ₀ u₀ u₀ R₀ R₀ where
  ρ_le t _ := by
    simp only [sub_self, eLpNorm_zero', ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg hM hη) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  ρ_eq _ _ := rfl
  u_le t _ := by
    simp only [sub_self, eLpNorm_zero', ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg hM (inv_nonneg.2 hη)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  u_eq _ _ := rfl
  w_le t := by
    simp only [sub_self]
    rw [w1pNorm_zero_fun]
    exact hδ
  defect_le t ht := by
    rw [Iσ_eq_empty hσ] at ht
    exact absurd ht (Set.notMem_empty t)
  defect_le_add _ _ := le_add_of_nonneg_right hδ
  defect_le_self _ _ := le_rfl

end ConvexIntegration
