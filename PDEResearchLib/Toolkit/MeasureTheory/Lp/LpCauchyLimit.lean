import Mathlib.MeasureTheory.Function.LpSpace.Complete
import PDEResearchLib.Toolkit.Calculus.Contrib.B46.Ref.Background.CalculusMeasureTheory.LpCauchyLimit

/-!
# `L^p`-Cauchy sequences of functions converge in `L^p`

A completeness fact about `L^p`, stated for functions rather than for elements of `Lp`:
`LpCauchyLimit.exists_memLp_tendsto_eLpNorm_sub`, a sequence `f n ∈ L^p` which is Cauchy for
`eLpNorm (f m - f m') p μ` converges in `L^p` to some `h ∈ L^p` (the step "a Cauchy sequence
converges in `L²`" of completion arguments). That the `L^p` limit agrees a.e. with an a.e.
pointwise limit is `L2Convergence.ae_eq_of_tendsto_eLpNorm_of_tendsto_ae`
(`Toolkit/MeasureTheory/Lp/L2ProductConvergence.lean`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LpCauchyLimit

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- An `L^p`-Cauchy sequence of functions converges in `L^p` to an `L^p` function. -/
theorem exists_memLp_tendsto_eLpNorm_sub [Fact (1 ≤ p)] [CompleteSpace E] {f : ℕ → α → E}
    (hf : ∀ n, MemLp (f n) p μ)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' →
      eLpNorm (f m - f m') p μ < ε) :
    ∃ h : α → E, MemLp h p μ ∧ Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0) :=
  _root_.GraduateBatchB46.Library.LpCauchyLimit.exists_memLp_tendsto_eLpNorm_sub hf hcauchy

end LpCauchyLimit
