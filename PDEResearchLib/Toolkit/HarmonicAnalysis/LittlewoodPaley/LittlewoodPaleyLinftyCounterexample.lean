import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareFunction
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.LittlewoodPaleyRef

/-!
# Failure of the `L^∞` bound for the Littlewood–Paley square function

Let `ψ ∈ 𝓢(V, ℂ)`, `ψ ≠ 0`, on a nontrivial finite-dimensional real inner product space `V`
(`d = dim V ≥ 1`), with pieces `P_k f = ψ_k ⋆ f`, `ψ_k(x) = 2^{kd} ψ(2^k x)`, and square function
`Sf = (Σ_k |P_k f|²)^{1/2}` (`LittlewoodPaleySquare.squareFunction`). We construct a measurable
`f` with `‖f‖_∞ = 1` and `‖Sf‖_∞ = ∞` (`exists_eLpNorm_top_eq_one_essSup_squareFunction_eq_top`),
following the source's lacunary construction:

* **the chunk** (`exists_chunk`): a ball `Q = B(w, δ)`, `0 < δ < ‖w‖` (so `Q` stays away from the
  origin), with `A = ∫_Q ψ(−z) dz ≠ 0` (continuity of `ψ` at a point where it does not vanish);
* **the dyadic chunk integrals** `a(m) = ∫_{2^m Q} ψ(−z) dz` (`chunkIntegral`) satisfy
  `‖a(m)‖ ≤ K 2^{−|m|}` (`norm_chunkIntegral_le`): for `m ≤ 0` by the size of `2^m Q`, for
  `m ≥ 0` by the Schwartz decay `‖ψ(z)‖ ≤ S ‖z‖^{−(d+1)}` on `2^m Q ⊆ {‖z‖ ≥ 2^m (‖w‖ − δ)}`;
* **the counterexample** `f = 𝟙_{⋃_{j ≥ 0} Q_j}`, `Q_j = 2^{−Lj} Q`, with `L` so large that the
  `Q_j` are pairwise disjoint and `6K 2^{−L} ≤ ‖A‖/2`: then
  `P_{Lj} f(0) = Σ_i a(L(j − i)) = A + (error of norm ≤ ‖A‖/2)`, so `‖P_{Lj} f(0)‖ ≥ ‖A‖/2`
  for every `j` (`norm_proj_counterexample_zero_ge`);
* **continuity** of `P_k f` (`f ∈ L¹`, `ψ_k` bounded continuous; `continuous_proj_of_integrable`)
  gives `‖P_{Lj} f‖ > ‖A‖/4` on a ball about `0` simultaneously for `j < N`, where therefore
  `Sf ≥ √N ‖A‖/4`; as `N` is arbitrary, `essSup Sf = ∞` (`essSup_eq_top_of_forall_measure_pos`).
-/

open MeasureTheory SchwartzMap FourierTransform Filter Topology Metric
open scoped ENNReal Convolution Pointwise

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The chunk `Q = B(w, δ)` with `∫_Q ψ(−z) dz ≠ 0` -/

/-! ### The dyadic chunk integrals `a(m) = ∫_{2^m Q} ψ(−z) dz` -/

/-- `a(m) = ∫_{2^m Q} ψ(−z) dz`. -/
def chunkIntegral (ψ : 𝓢(V, ℂ)) (Q : Set V) (m : ℤ) : ℂ :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.chunkIntegral ψ Q m)

/-! ### The counterexample `f = 𝟙_{⋃_j 2^{−Lj} Q}` -/

/-- The dyadic copies `Q_j = 2^{−Lj} Q`, `j ∈ ℕ`. -/
def dyadicCopy (Q : Set V) (L : ℕ) (j : ℕ) : Set V :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.dyadicCopy Q L j)

/-- The counterexample `f = 𝟙_{⋃_j Q_j}`. -/
def counterexample (Q : Set V) (L : ℕ) : V → ℂ :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.LittlewoodPaleySquare.counterexample Q L)

/-! ### `P_{Lj} f(0) = Σ_i a(L(j − i))` and the lower bound `‖P_{Lj} f(0)‖ ≥ ‖A‖/2` -/

/-! ### Continuity of the pieces and the conclusion -/

end LittlewoodPaleySquare

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  LittlewoodPaleySquare.chunkIntegral.congr_simp
  LittlewoodPaleySquare.chunkIntegral.eq_1
  LittlewoodPaleySquare.counterexample.eq_1
  LittlewoodPaleySquare.dyadicCopy.eq_1
