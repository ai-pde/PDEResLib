import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Sequential criteria for compact operators

Two reusable functional-analytic steps that occur whenever a compact embedding is proved "by
hand" from a subsequence-extraction argument (Rellich–Kondrachov type proofs):

* `cauchySeq_of_norm_sub_sq_le_mul_dist` — if `‖x p − x q‖² ≤ K · dist (y p) (y q)` for all
  `p q` and `y` converges, then `x` is Cauchy. This is the estimate
  `‖f_j − f_k‖²_{H⁻¹} ≤ 2M ‖u_j − u_k‖_{L²} → 0` turning `L²`-convergence of Riesz
  representatives into an `H⁻¹`-Cauchy sequence.
* `isCompactOperator_of_exists_subseq_tendsto` — a map `T : E → F` from a normed group to a
  pseudo-metric space such that **every bounded sequence `(xₙ)` in `E` has a subsequence whose
  image `T x_{m j}` converges in `F`** is a compact operator (the closure of the image of the
  closed unit ball is sequentially compact, hence compact, by a `1/(n+1)`-approximation
  argument). This is the passage from "every bounded sequence has a convergent-image
  subsequence" to Mathlib's `IsCompactOperator`. No linearity or continuity of `T` is needed, and
  the only structure used on `F` is its (pseudo-)metric — in particular the lemma applies verbatim
  to operators into operator/dual spaces `G →L[𝕜] 𝕜` without any instance-matching cost.

## The sequential definition of a compact operator

`IsSeqCompactOperator T` is the textbook *sequential* definition: **every bounded sequence `(xₙ)`
in `E` has a subsequence `(x_{m j})` whose image `T (x_{m j})` converges in `F`**. The section
`SeqDef` provides

* `isCompactOperator_of_isSeqCompactOperator` / `IsCompactOperator.isSeqCompactOperator` /
  `isSeqCompactOperator_iff_isCompactOperator` — the bridge to Mathlib's `IsCompactOperator`
  (for maps out of a normed group into a pseudo-metric space in one direction, for continuous
  linear maps between normed spaces in the other, hence an equivalence for such maps);
* `IsSeqCompactOperator.continuous_comp` — `g ∘ f` is sequentially compact when `f` is
  sequentially compact and `g` is continuous (continuous maps preserve convergent subsequences);
* `ContinuousLinearMap.exists_norm_le_of_norm_le` — a bounded linear map sends a bounded
  sequence to a bounded sequence (`‖f xₙ‖ ≤ ‖f‖ · M`);
* `IsSeqCompactOperator.comp_of_bddSeq` / `IsSeqCompactOperator.comp_clm` — `g ∘ f` is
  sequentially compact when `g` is sequentially compact and `f` maps bounded sequences to bounded
  sequences (in particular when `f` is a bounded linear operator);
* `IsSeqCompactOperator.comp_or` — the two cases combined: if either factor of `g ∘ f` is
  (sequentially) compact and the other is a bounded linear operator, so is the composition.
-/

open Filter Topology Metric

namespace CompactOperator

/-- **Cauchy transfer through a square estimate.** If `‖x p − x q‖ ^ 2 ≤ K * dist (y p) (y q)`
for all `p q`, and `y` converges, then `x` is a Cauchy sequence. -/
theorem cauchySeq_of_norm_sub_sq_le_mul_dist {X Y : Type*} [NormedAddCommGroup X]
    [PseudoMetricSpace Y] {x : ℕ → X} {y : ℕ → Y} {K : ℝ} (hK : 0 ≤ K)
    (hxy : ∀ p q, ‖x p - x q‖ ^ 2 ≤ K * dist (y p) (y q)) {a : Y}
    (hy : Tendsto y atTop (𝓝 a)) : CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hyc := hy.cauchySeq
  rw [Metric.cauchySeq_iff] at hyc
  obtain ⟨N, hN⟩ := hyc (ε ^ 2 / (K + 1)) (by positivity)
  refine ⟨N, fun p hp q hq => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖x p - x q‖ ^ 2 < ε ^ 2 := by
    refine lt_of_le_of_lt (hxy p q) ?_
    calc K * dist (y p) (y q) ≤ (K + 1) * dist (y p) (y q) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (K + 1) * (ε ^ 2 / (K + 1)) :=
          mul_lt_mul_of_pos_left (hN p hp q hq) (by positivity)
      _ = ε ^ 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  have habs := abs_lt_of_sq_lt_sq hsq hε.le
  rwa [abs_norm] at habs

/-- **Sequential criterion for compact operators.** Let `T : E → F` be a map from a normed group
to a pseudo-metric space. If every bounded sequence `(xₙ)` in `E` admits a strictly increasing
`m` and a limit `y ∈ F` with `T (x (m j)) → y`, then `T` is a compact operator. -/
theorem isCompactOperator_of_exists_subseq_tendsto {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] (T : E → F)
    (h : ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
      ∃ (m : ℕ → ℕ) (y : F), StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y)) :
    IsCompactOperator T := by
  refine ⟨closure (T '' Metric.closedBall 0 1), ?_, ?_⟩
  · refine IsSeqCompact.isCompact ?_
    intro z hz
    have happrox : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ dist (z n) (T x) < 1 / (n + 1 : ℝ) := by
      intro n
      have hzn := hz n
      rw [Metric.mem_closure_iff] at hzn
      obtain ⟨w, hw_mem, hw_dist⟩ := hzn (1 / (n + 1 : ℝ)) (by positivity)
      obtain ⟨x, hx_ball, hx_eq⟩ := hw_mem
      exact ⟨x, mem_closedBall_zero_iff.mp hx_ball, by rwa [hx_eq]⟩
    choose x hx_norm hx_dist using happrox
    obtain ⟨m, y, hm, hconv⟩ := h x 1 hx_norm
    refine ⟨y, ?_, m, hm, ?_⟩
    · refine mem_closure_of_tendsto hconv (Filter.Eventually.of_forall fun j => ?_)
      exact ⟨x (m j), mem_closedBall_zero_iff.mpr (hx_norm (m j)), rfl⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      have hg : Tendsto (fun j : ℕ => 1 / (j + 1 : ℝ) + dist (T (x (m j))) y) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ => 1 / (j + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun j => dist (T (x (m j))) y) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hconv
        have h3 := h1.add h2
        rwa [add_zero] at h3
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hg
      have htri : dist ((z ∘ m) j) y ≤ dist (z (m j)) (T (x (m j))) + dist (T (x (m j))) y :=
        dist_triangle _ _ _
      refine htri.trans (add_le_add ?_ le_rfl)
      refine (hx_dist (m j)).le.trans ?_
      have hmj : (j : ℝ) + 1 ≤ (m j : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hm.le_apply
      exact one_div_le_one_div_of_le (by positivity) hmj
  · refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_
    intro w hw
    exact subset_closure ⟨w, hw, rfl⟩


/-! ### The sequential definition of a compact operator -/

section SeqDef

variable {E F G : Type*}

/-- **Sequential definition of a compact operator.** A map `T : E → F` from a normed group to a
topological space is *sequentially compact* if every bounded sequence `(xₙ)` in `E` (i.e.
`‖xₙ‖ ≤ M` for all `n` and some `M`) admits a strictly increasing `m : ℕ → ℕ` and a point `y ∈ F`
with `T (x (m j)) → y`: the image sequence `(T xₙ)` has a convergent subsequence. -/
def IsSeqCompactOperator [NormedAddCommGroup E] [TopologicalSpace F] (T : E → F) : Prop :=
  ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
    ∃ (m : ℕ → ℕ) (y : F), StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y)

theorem isSeqCompactOperator_iff [NormedAddCommGroup E] [TopologicalSpace F] (T : E → F) :
    IsSeqCompactOperator T ↔ ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
      ∃ (m : ℕ → ℕ) (y : F), StrictMono m ∧ Tendsto (fun j => T (x (m j))) atTop (𝓝 y) :=
  Iff.rfl

/-- The sequential definition implies Mathlib's `IsCompactOperator` (no linearity needed). -/
theorem isCompactOperator_of_isSeqCompactOperator [NormedAddCommGroup E] [PseudoMetricSpace F]
    {T : E → F} (hT : IsSeqCompactOperator T) : IsCompactOperator T :=
  isCompactOperator_of_exists_subseq_tendsto T hT

/-- A compact continuous linear map between normed spaces satisfies the sequential definition: it
maps the closed ball of radius `M` into a compact, hence sequentially compact, set. -/
theorem _root_.IsCompactOperator.isSeqCompactOperator {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) : IsSeqCompactOperator T := by
  intro x M hx
  obtain ⟨K, hK, hKT⟩ := hT.image_closedBall_subset_compact (f := (T : E →ₗ[𝕜] F)) M
  have hmem : ∀ n, T (x n) ∈ K := fun n =>
    hKT ⟨x n, mem_closedBall_zero_iff.mpr (hx n), rfl⟩
  obtain ⟨y, -, m, hm, hconv⟩ := hK.isSeqCompact hmem
  exact ⟨m, y, hm, hconv⟩

/-- For continuous linear maps between normed spaces the sequential definition of compactness is
equivalent to Mathlib's `IsCompactOperator`. -/
theorem isSeqCompactOperator_iff_isCompactOperator {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : IsSeqCompactOperator T ↔ IsCompactOperator T :=
  ⟨isCompactOperator_of_isSeqCompactOperator, IsCompactOperator.isSeqCompactOperator⟩

/-- **Compact first, then continuous.** If `f : E → F` is sequentially compact and `g : F → G` is
continuous, then `g ∘ f` is sequentially compact: a convergent subsequence `f (x (m j)) → y` is
sent by `g` to the convergent subsequence `g (f (x (m j))) → g y`. -/
theorem IsSeqCompactOperator.continuous_comp [NormedAddCommGroup E] [TopologicalSpace F]
    [TopologicalSpace G] {f : E → F} (hf : IsSeqCompactOperator f) {g : F → G}
    (hg : Continuous g) : IsSeqCompactOperator (g ∘ f) := by
  intro x M hx
  obtain ⟨m, y, hm, hconv⟩ := hf x M hx
  exact ⟨m, g y, hm, (hg.tendsto y).comp hconv⟩

/-- **Bounded linear operators map bounded sequences to bounded sequences:** if `‖xₙ‖ ≤ M` for
all `n`, then `‖f xₙ‖ ≤ ‖f‖ · M` for all `n`. -/
theorem _root_.ContinuousLinearMap.exists_norm_le_of_norm_le {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →L[𝕜] F) {x : ℕ → E} {M : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ M) : ∃ M' : ℝ, ∀ n, ‖f (x n)‖ ≤ M' :=
  ⟨‖f‖ * M, fun n => f.le_opNorm_of_le (hx n)⟩

/-- **Bounded first, then compact.** If `f : E → F` maps bounded sequences to bounded sequences
and `g : F → G` is sequentially compact, then `g ∘ f` is sequentially compact. -/
theorem IsSeqCompactOperator.comp_of_bddSeq [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace G] {g : F → G} (hg : IsSeqCompactOperator g) {f : E → F}
    (hf : ∀ (x : ℕ → E) (M : ℝ), (∀ n, ‖x n‖ ≤ M) → ∃ M' : ℝ, ∀ n, ‖f (x n)‖ ≤ M') :
    IsSeqCompactOperator (g ∘ f) := by
  intro x M hx
  obtain ⟨M', hM'⟩ := hf x M hx
  obtain ⟨m, z, hm, hconv⟩ := hg (fun n => f (x n)) M' hM'
  exact ⟨m, z, hm, hconv⟩

/-- **Bounded linear first, then compact.** If `f : E →L[𝕜] F` is a bounded linear operator and
`g : F → G` is sequentially compact, then `g ∘ f` is sequentially compact. -/
theorem IsSeqCompactOperator.comp_clm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace G] {g : F → G} (hg : IsSeqCompactOperator g) (f : E →L[𝕜] F) :
    IsSeqCompactOperator (g ∘ f) :=
  hg.comp_of_bddSeq fun _ _ hx => f.exists_norm_le_of_norm_le hx

/-- **Either compact factor makes the composition compact** (sequential definition): for bounded
linear operators `f : E →L[𝕜] F`, `g : F →L[𝕜] G` between normed spaces, if `f` or `g` is
sequentially compact then so is `g ∘ f`. -/
theorem IsSeqCompactOperator.comp_or {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (f : E →L[𝕜] F) (g : F →L[𝕜] G)
    (h : IsSeqCompactOperator f ∨ IsSeqCompactOperator g) : IsSeqCompactOperator (g ∘ f) :=
  h.elim (fun hf => hf.continuous_comp g.continuous) (fun hg => hg.comp_clm f)

end SeqDef

end CompactOperator
