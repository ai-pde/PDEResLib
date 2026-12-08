import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace GraduateBatchB46

/-! Ported from `PDE.Background.CalculusMeasureTheory.LpCauchyLimit` (reference snapshot `PDE/Background/CalculusMeasureTheory/LpCauchyLimit.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library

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

end Library

end GraduateBatchB46
