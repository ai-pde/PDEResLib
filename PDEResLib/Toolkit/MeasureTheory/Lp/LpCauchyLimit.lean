import Mathlib.MeasureTheory.Function.LpSpace.Complete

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
    ∃ h : α → E, MemLp h p μ ∧ Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0) := by
  set F : ℕ → Lp E p μ := fun n => (hf n).toLp (f n) with hFdef
  have hdist : ∀ m m', edist (F m) (F m') = eLpNorm (f m - f m') p μ := fun m m' => by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hf m).coeFn_toLp.sub (hf m').coeFn_toLp)
  have hC : CauchySeq F := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm m' hm' => by rw [hdist]; exact hN m m' hm hm'⟩
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨H, Lp.memLp H, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F H).mp hH
  refine this.congr fun n => eLpNorm_congr_ae ?_
  exact (hf n).coeFn_toLp.sub (EventuallyEq.refl _ _)

end LpCauchyLimit
