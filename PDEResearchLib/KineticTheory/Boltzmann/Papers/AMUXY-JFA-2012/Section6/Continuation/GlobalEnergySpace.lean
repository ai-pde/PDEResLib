import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.GlobalContinuation

/-!
# Essential boundedness on the whole positive time axis

Theorem 1.4 asserts `g ∈ L^∞([0, ∞); H^N_x L²_v)`. The continuation argument gives a uniform
essential bound on every finite interval `(0, S)`. This file passes to the whole half-line by a
countable union of intervals.

## Main results

* `memLp_top_of_finiteHorizon_bound`: uniform bounds on all `(0, S)` give `L^∞(0, ∞)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- A function that is almost everywhere strongly measurable and bounded by `M` almost everywhere on
every finite interval `(0, S)` is essentially bounded on `(0, ∞)`. -/
theorem memLp_top_of_finiteHorizon_bound {H : Type*} [NormedAddCommGroup H]
    {u : ℝ → H} {M : ℝ}
    (hMeas : ∀ S > 0, AEStronglyMeasurable u (volume.restrict (Ioo 0 S)))
    (hBound : ∀ S > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 S), ‖u t‖ ≤ M) :
    MemLp u ⊤ (volume.restrict (Ioi 0)) := by
  have hCover : (⋃ n : ℕ, Ioo (0 : ℝ) (n + 1)) = Ioi 0 := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨n, ht, _⟩ => ht, fun ht => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, by linarith⟩
  rw [← hCover]
  refine ⟨AEStronglyMeasurable.iUnion (fun n => hMeas _ (by positivity)), ?_⟩
  rw [eLpNorm_exponent_top]
  refine (eLpNormEssSup_le_of_ae_bound (C := M) ?_).trans_lt ENNReal.coe_lt_top
  rw [ae_restrict_iUnion_iff]
  exact fun n => hBound _ (by positivity)

end KineticTheory.Boltzmann.AMUXY.JFA
