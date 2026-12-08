import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.TestExpansion
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.ToMode
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PaperWeakForm.Equivalence

/-!
# The mode-wise and the paper weak formulations agree

* **Mode ⇒ paper** (`isPaperWeakSolution_of_isWeakSolution`): every paper test is a series of
  product tests (`exists_productSeries`), and the paper identity holds for such series
  (`ProductSeries.paperClauses_of_productSeries`).
* **Paper ⇒ mode** is `isWeakSolution_of_isPaperWeakSolution`.

Together they prove `PaperWeakEquivalence K s γ m₀` for AMSY kernels (`paperWeakEquivalence`),
with the threshold `k₀ = 5`.
-/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0} {k T : ℝ}
  {f₀ : PhaseSobolev 0 m₀ k} {f : ℝ → PhaseSobolev 0 m₀ k}

/-- **Mode ⇒ paper.** A mode-wise weak solution with real initial datum in `Y_l`, `l > 9/2`, is
a solution of the paper weak formulation. -/
theorem isPaperWeakSolution_of_isWeakSolution (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf₀ : f₀.IsReal) (hw : IsWeakSolution K T f₀ f) : IsPaperWeakSolution K T f₀ f := by
  refine ⟨hw.1, hw.2.1, fun ψ => ?_⟩
  obtain ⟨ι, _, ⟨P⟩⟩ := exists_productSeries ψ
  exact P.paperClauses_of_productSeries hK hkw hf₀ hw ψ

/-- For a real initial datum in `Y_l`, `l > 9/2`, the two weak formulations agree. -/
theorem isWeakSolution_iff_isPaperWeakSolution (hK : AMSYKernel K s γ) (hkw : 9 / 2 < k)
    (hf₀ : f₀.IsReal) : IsWeakSolution K T f₀ f ↔ IsPaperWeakSolution K T f₀ f :=
  ⟨isPaperWeakSolution_of_isWeakSolution hK hkw hf₀,
    isWeakSolution_of_isPaperWeakSolution hK hkw hf₀⟩

/-- **The two weak formulations agree on the solution class** of the main theorems. -/
theorem paperWeakEquivalence (hK : AMSYKernel K s γ) (_hm₀ : max (4 * s) 1 < m₀) :
    PaperWeakEquivalence K s γ m₀ :=
  ⟨5, fun _ hk _ _ _ _ hf₀ _ _ _ =>
    isWeakSolution_iff_isPaperWeakSolution hK (by linarith) hf₀⟩

end KineticTheory.Boltzmann.AMSY
