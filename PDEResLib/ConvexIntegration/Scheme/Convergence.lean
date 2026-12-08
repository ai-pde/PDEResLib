import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Limits of iterative schemes with locally summable increments

A convex-integration scheme produces a sequence of approximate solutions `F q : α → X`
(typically `α = ℝ` is time and `X` a Banach space such as `L^p(𝕋^d)`), together with an
increasing family of sets `I 0 ⊆ I 1 ⊆ …` exhausting an open set `S = ⋃ q, I q` (typically
`I q = (2⁻ᵠ, 1 - 2⁻ᵠ)` and `S = (0, 1)`), such that on `I q` the `q`-th increment is bounded by a
summable sequence `ε q`:

  `dist (F (q+1) t) (F q t) ≤ ε q` for `t ∈ I q`.

Because the sets grow and the bounds are summable, the sequence `F q t` is Cauchy for every
`t ∈ S`. This file packages these hypotheses as `ConvexIntegration.LocallySummableIncrements` and
proves:

* `LocallySummableIncrements.tendsto_limit`: `F q t → limit F t` for `t ∈ S`;
* `LocallySummableIncrements.dist_limit_le`: the tail bound
  `dist (limit F t) (F q t) ≤ ∑' j, ε (j + q)` for `t ∈ I q`;
* `LocallySummableIncrements.tendstoUniformlyOn`: uniform convergence on each `I q`;
* `LocallySummableIncrements.tendstoLocallyUniformlyOn` and `continuousOn_limit`: locally uniform
  convergence on `S` and continuity of the limit on `S`, when the `I q` are open and the `F q`
  are continuous on `S`;
* `LocallySummableIncrements.dist_limit_le_of_forall_sum_le`: a pointwise bound on
  `dist (F 0 t) (limit F t)` from bounds on the partial sums of the increments (this is how the
  endpoint estimates (30)–(31) of Modena–Székelyhidi are obtained).

The limit `limit F t` is defined for every `t` as `limUnder atTop (F · t)`; it is only meaningful
on `S`.
-/

open Filter Topology

namespace ConvexIntegration

/-- The hypotheses of the convergence lemma: `I` is an increasing family of sets, `ε` is summable
and on `I q` the `q`-th increment of `F` is bounded by `ε q`. -/
structure LocallySummableIncrements {α X : Type*} [PseudoMetricSpace X] (F : ℕ → α → X)
    (I : ℕ → Set α) (ε : ℕ → ℝ) : Prop where
  /-- `I` is monotone. -/
  mono : Monotone I
  /-- `ε` is summable. -/
  summable : Summable ε
  /-- For every `q`, for every `t ∈ I q`, `dist (F (q + 1) t) (F q t)` is bounded above by `ε q`.
  -/
  dist_le : ∀ q, ∀ t ∈ I q, dist (F (q + 1) t) (F q t) ≤ ε q

/-- The limit of the scheme, `limit F t = lim_q F q t` (defined as `limUnder`, hence meaningful
only where the sequence converges). -/
noncomputable def limit {α X : Type*} [TopologicalSpace X] (F : ℕ → α → X) (t : α) : X :=
  haveI : Nonempty X := ⟨F 0 t⟩
  limUnder atTop fun n => F n t

namespace LocallySummableIncrements

variable {α X : Type*} [PseudoMetricSpace X] {F : ℕ → α → X} {I : ℕ → Set α} {ε : ℕ → ℝ}

/-- Assume `q ≤ n`, `t ∈ I q`, and `LocallySummableIncrements F I ε`. Then `dist (F (n + 1) t) (F
n t)` is bounded above by `ε n`. -/
lemma dist_le_of_le (h : LocallySummableIncrements F I ε) {q n : ℕ} (hqn : q ≤ n) {t : α}
    (ht : t ∈ I q) : dist (F (n + 1) t) (F n t) ≤ ε n :=
  h.dist_le n t (h.mono hqn ht)

/-- Assume `t ∈ I q`, `q ≤ n`, and `LocallySummableIncrements F I ε`. Then `ε n` is nonnegative.
-/
lemma ε_nonneg (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α} (ht : t ∈ I q) (n : ℕ)
    (hqn : q ≤ n) : 0 ≤ ε n :=
  dist_nonneg.trans (h.dist_le_of_le hqn ht)

/-- The shifted increments `n ↦ dist (F (n + q) t) (F (n + q + 1) t)` are bounded by the shifted
summable sequence `n ↦ ε (n + q)`, for `t ∈ I q`. -/
lemma dist_shift_le (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α} (ht : t ∈ I q) (n : ℕ) :
    dist (F (n + q) t) (F ((n + 1) + q) t) ≤ ε (n + q) := by
  rw [dist_comm, show (n + 1) + q = (n + q) + 1 by ring]
  exact h.dist_le_of_le (by omega) ht

/-- If `LocallySummableIncrements F I ε`, then the map `fun n => ε (n + q)` is summable. -/
lemma summable_shift (h : LocallySummableIncrements F I ε) (q : ℕ) :
    Summable fun n => ε (n + q) :=
  (summable_nat_add_iff q).2 h.summable

/-- For `t ∈ I q` the sequence `F n t` is Cauchy. -/
lemma cauchySeq (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α} (ht : t ∈ I q) :
    CauchySeq fun n => F n t := by
  rw [← cauchySeq_shift q]
  exact cauchySeq_of_dist_le_of_summable (fun n => ε (n + q)) (h.dist_shift_le ht)
    (h.summable_shift q)

variable [CompleteSpace X]

/-- For `t ∈ I q`, `F n t → limit F t`. -/
lemma tendsto_limit (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α} (ht : t ∈ I q) :
    Tendsto (fun n => F n t) atTop (𝓝 (limit F t)) := by
  haveI : Nonempty X := ⟨F 0 t⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq ht))

/-- The tail bound `dist (limit F t) (F q t) ≤ ∑' j, ε (j + q)` for `t ∈ I q`. -/
lemma dist_limit_le (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α} (ht : t ∈ I q) :
    dist (limit F t) (F q t) ≤ ∑' j, ε (j + q) := by
  rw [dist_comm]
  have := dist_le_tsum_of_dist_le_of_tendsto₀ (f := fun n => F (n + q) t) (fun n => ε (n + q))
    (h.dist_shift_le ht) (h.summable_shift q)
    ((tendsto_add_atTop_iff_nat q).2 (h.tendsto_limit ht))
  simpa using this

/-- Uniform convergence of `F n` to `limit F` on each `I q`. -/
lemma tendstoUniformlyOn (h : LocallySummableIncrements F I ε) (q : ℕ) :
    TendstoUniformlyOn F (limit F) atTop (I q) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have htail : Tendsto (fun n => ∑' j, ε (j + n)) atTop (𝓝 0) := tendsto_sum_nat_add ε
  filter_upwards [htail.eventually (gt_mem_nhds hδ), eventually_ge_atTop q] with n hn hqn x hx
  exact (h.dist_limit_le (h.mono hqn hx)).trans_lt hn

/-- Locally uniform convergence on `⋃ q, I q` when the `I q` are open. -/
lemma tendstoLocallyUniformlyOn [TopologicalSpace α] (h : LocallySummableIncrements F I ε)
    (hI : ∀ q, IsOpen (I q)) : TendstoLocallyUniformlyOn F (limit F) atTop (⋃ q, I q) :=
  tendstoLocallyUniformlyOn_iUnion hI fun q => (h.tendstoUniformlyOn q).tendstoLocallyUniformlyOn

/-- The limit is continuous on `⋃ q, I q` when the `I q` are open and the `F q` are continuous
there. -/
lemma continuousOn_limit [TopologicalSpace α] (h : LocallySummableIncrements F I ε)
    (hI : ∀ q, IsOpen (I q)) (hF : ∀ q, ContinuousOn (F q) (⋃ q, I q)) :
    ContinuousOn (limit F) (⋃ q, I q) :=
  (h.tendstoLocallyUniformlyOn hI).continuousOn (Eventually.of_forall hF).frequently

/-- A pointwise bound on `dist (F 0 t) (limit F t)` from a uniform bound on the partial sums of the
increments at `t`. -/
lemma dist_limit_le_of_forall_sum_le (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α}
    (ht : t ∈ I q) {B : ℝ}
    (hB : ∀ N, ∑ n ∈ Finset.range N, dist (F n t) (F (n + 1) t) ≤ B) :
    dist (F 0 t) (limit F t) ≤ B :=
  le_of_tendsto (tendsto_const_nhds.dist (h.tendsto_limit ht))
    (Eventually.of_forall fun N => (dist_le_range_sum_dist (fun n => F n t) N).trans (hB N))

/-- A pointwise bound on `dist (F 0 t) (limit F t)` from a summable pointwise bound on the
increments at `t`. -/
lemma dist_limit_le_tsum (h : LocallySummableIncrements F I ε) {q : ℕ} {t : α} (ht : t ∈ I q)
    (b : ℕ → ℝ) (hb : ∀ n, dist (F n t) (F (n + 1) t) ≤ b n) (hbs : Summable b) :
    dist (F 0 t) (limit F t) ≤ ∑' n, b n :=
  dist_le_tsum_of_dist_le_of_tendsto₀ b hb hbs (h.tendsto_limit ht)

end LocallySummableIncrements

end ConvexIntegration
