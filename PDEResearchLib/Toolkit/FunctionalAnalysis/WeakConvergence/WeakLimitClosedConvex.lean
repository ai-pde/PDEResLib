import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Contrib.B1.ParabolicRegularity

/-!
# Weak limits stay in closed convex sets; a.e.-bounded sets in Bochner `L^p`

* `WeakConv.mem_of_weakTendsto_of_isClosed_convex` (Mazur-type lemma in a real Hilbert space):
  if `K` is closed and convex, `uⱼ ∈ K` and `uⱼ ⇀ u`, then `u ∈ K`.  Proof: the metric
  projection `p` of `u` onto `K` satisfies `⟪u − p, w − p⟫ ≤ 0` for all `w ∈ K`; testing with
  `w = uⱼ` and passing to the weak limit gives `‖u − p‖² ≤ 0`.
* `WeakConv.aeBoundedSet`: the set `{w ∈ L^p(μ; H) : ‖w(t)‖ ≤ C a.e.}` is convex and closed
  (`convex_aeBoundedSet`, `isClosed_aeBoundedSet`; closedness via a.e.-convergent
  subsequences).
* Consequence (`WeakConv.ae_norm_le_of_weakTendsto`, Evans Ch. 7 Problem 6): if `uₖ ⇀ u` in
  `L²(μ; H)` and `‖uₖ(t)‖ ≤ C` a.e. for all `k`, then `‖u(t)‖ ≤ C` a.e.
-/

open Filter Topology MeasureTheory ENNReal
open scoped InnerProductSpace

namespace WeakConv

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Closed convex sets are weakly sequentially closed** (real Hilbert space). -/
theorem mem_of_weakTendsto_of_isClosed_convex {K : Set H} (hK : IsClosed K) (hKc : Convex ℝ K)
    {u : ℕ → H} {u₀ : H} (hu : ∀ n, u n ∈ K) (h : WeakTendsto u u₀) : u₀ ∈ K :=
  _root_.GraduateBatchB1.Library.WeakConv.mem_of_weakTendsto_of_isClosed_convex hK hKc hu h

end Hilbert

section Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- The set of `L^p` functions with `‖w(t)‖ ≤ C` for a.e. `t`. -/
def aeBoundedSet (μ : Measure α) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] (C : ℝ) :
    Set (Lp E p μ) :=
  toolkit_unfold% (_root_.GraduateBatchB1.Library.WeakConv.aeBoundedSet μ p E C)

/-- `aeBoundedSet μ p E C` is convex over `ℝ`. -/
theorem convex_aeBoundedSet [Fact (1 ≤ p)] (C : ℝ) : Convex ℝ (aeBoundedSet μ p E C) :=
  _root_.GraduateBatchB1.Library.WeakConv.convex_aeBoundedSet C

omit [NormedSpace ℝ E] in
/-- `aeBoundedSet μ p E C` is closed. -/
theorem isClosed_aeBoundedSet [Fact (1 ≤ p)] (C : ℝ) :
    IsClosed (aeBoundedSet μ p E C) :=
  _root_.Library.isClosed_setOf_ae_norm_le C

end Lp

section L2

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak limits preserve a.e. bounds in `L²(μ; H)`**: if `uₖ ⇀ u` weakly and
`‖uₖ(t)‖ ≤ C` a.e. for every `k`, then `‖u(t)‖ ≤ C` a.e. -/
theorem ae_norm_le_of_weakTendsto {u : ℕ → Lp H 2 μ} {ulim : Lp H 2 μ} (h : WeakTendsto u ulim)
    {C : ℝ} (hC : ∀ k, ∀ᵐ t ∂μ, ‖u k t‖ ≤ C) : ∀ᵐ t ∂μ, ‖ulim t‖ ≤ C :=
  _root_.GraduateBatchB1.Library.WeakConv.ae_norm_le_of_weakTendsto h hC

end L2

end WeakConv
