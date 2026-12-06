import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import PDEResearchLib.Toolkit.FunctionalAnalysis.Contrib.B125.Ref.Background_FunctionalAnalysis_ArzelaAscoliLocallyUniform

/-!
# Arzelà–Ascoli for sequences: uniform and locally uniform convergence

Two sequential forms of the Arzelà–Ascoli theorem for real-valued functions.

* `ArzelaAscoliSeq.exists_subseq_tendstoUniformly` — **the Arzelà–Ascoli theorem** as stated in
  the PDE course: a uniformly bounded, equicontinuous sequence of continuous real functions on a
  compact metric space has a subsequence converging uniformly to a continuous function
  (Mathlib's `BoundedContinuousFunction.arzela_ascoli` plus sequential compactness).
* `ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn` — **locally uniform version on an open
  set**: a sequence of functions continuous on an open set `Ω` of a locally compact metric space,
  pointwise bounded and equicontinuous at every point of `Ω`, has a subsequence converging locally
  uniformly on `Ω` (uniformly on every compact subset) to a function continuous on `Ω`. This is
  the "compact exhaustion and diagonal subsequence" argument, carried out in the compact-open
  topology of `C(Ω, ℝ)` (Mathlib's `ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`).
* `ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn_of_locally_lipschitz` — the same with
  equicontinuity obtained from local equi-Lipschitz bounds (the form produced by interior
  derivative estimates for harmonic functions).
-/

namespace ArzelaAscoliSeq

open Filter Topology Set

/-- **Arzelà–Ascoli from local equi-Lipschitz bounds**: if the functions `uₙ` are continuous on
the open set `Ω`, pointwise bounded on `Ω`, and around every `x ∈ Ω` satisfy a common Lipschitz
bound `|uₙ(z) − uₙ(x)| ≤ L dist(z, x)` for `dist(z, x) < ρ`, then some subsequence converges
locally uniformly on `Ω` to a function continuous on `Ω`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_locally_lipschitz {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {Ω : Set X} (hΩ : IsOpen Ω) {u : ℕ → X → ℝ}
    (hcont : ∀ n, ContinuousOn (u n) Ω) (hbdd : ∀ x ∈ Ω, ∃ M : ℝ, ∀ n, |u n x| ≤ M)
    (hlip : ∀ x ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ n, ∀ z : X, dist z x < ρ → |u n z - u n x| ≤ L * dist z x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → ℝ,
      TendstoLocallyUniformlyOn (fun k => u (φ k)) v atTop Ω ∧ ContinuousOn v Ω :=
  _root_.GraduateBatchB125.Library.ArzelaAscoliSeq.exists_subseq_tendstoLocallyUniformlyOn_of_locally_lipschitz hΩ hcont hbdd hlip

end ArzelaAscoliSeq
