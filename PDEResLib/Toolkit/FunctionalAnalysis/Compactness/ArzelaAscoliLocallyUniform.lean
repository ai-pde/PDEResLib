import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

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

/-- **The Arzelà–Ascoli theorem**: a uniformly bounded, equicontinuous sequence of continuous
real functions on a compact metric space has a uniformly convergent subsequence, whose limit is
continuous. -/
theorem exists_subseq_tendstoUniformly {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → X → ℝ) (hcont : ∀ n, Continuous (f n)) {M : ℝ} (hbdd : ∀ n x, |f n x| ≤ M)
    (hequi : Equicontinuous f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → ℝ, Continuous g ∧
      TendstoUniformly (fun k => f (φ k)) g atTop := by
  let G : ℕ → BoundedContinuousFunction X ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨f n, hcont n⟩
  have hA : IsCompact (closure (range G)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) (range G) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hbdd n x
    · intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (hequi x) ε hε] with z hz
      rintro ⟨_, n, rfl⟩
      exact hz n
  obtain ⟨g, -, φ, hφ, hlim⟩ := hA.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨φ, hφ, g, g.continuous, ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim

/-- **Arzelà–Ascoli, locally uniform version**: if the functions `uₙ` are continuous on the open
set `Ω` of a locally compact metric space, pointwise bounded on `Ω` and equicontinuous at every
point of `Ω`, then some subsequence `u_{φ(k)}` converges locally uniformly on `Ω` (i.e. uniformly
on every compact subset of `Ω`) to a function `v` continuous on `Ω`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {Ω : Set X} (hΩ : IsOpen Ω) {u : ℕ → X → ℝ}
    (hcont : ∀ n, ContinuousOn (u n) Ω) (hbdd : ∀ x ∈ Ω, ∃ M : ℝ, ∀ n, |u n x| ≤ M)
    (hequi : ∀ x ∈ Ω, EquicontinuousAt (fun n => u n) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → ℝ,
      TendstoLocallyUniformlyOn (fun k => u (φ k)) v atTop Ω ∧ ContinuousOn v Ω := by
  classical
  haveI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  -- the sequence viewed in `C(Ω, ℝ)`
  let F : ℕ → C(Ω, ℝ) := fun n =>
    ⟨fun x => u n x, continuousOn_iff_continuous_restrict.mp (hcont n)⟩
  -- equicontinuity of the family (restricted to `Ω`)
  have hequi' : Equicontinuous fun i : range F => ((i : C(Ω, ℝ)) : Ω → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have h := Metric.equicontinuousAt_iff_right.mp (hequi x x.2) ε hε
    filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with z hz
    rintro ⟨f, n, rfl⟩
    exact hz n
  -- `C(Ω, ℝ)` is closedly embedded in the space of uniform convergence on compacts
  have hclemb : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set Ω | IsCompact K} ∘ fun f : C(Ω, ℝ) => (f : Ω → ℝ)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    show IsClosed (range (ContinuousMap.toUniformOnFunIsCompact : C(Ω, ℝ) → _))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  -- Arzelà–Ascoli: the closure of the range is compact
  have hcompact : IsCompact (closure (range F)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(Ω, ℝ) => (f : Ω → ℝ))
      (fun K hK => hK) hclemb (fun K _ => hequi'.equicontinuousOn K) ?_
    intro K _ x _
    obtain ⟨M, hM⟩ := hbdd x x.2
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall 0 M, ?_⟩
    rintro f ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hM n
  -- extract a convergent subsequence
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq fun n => subset_closure (mem_range_self (f := F) n)
  have hlimK := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
  -- the limit as a function on `X`
  let v : X → ℝ := fun x => if hx : x ∈ Ω then g ⟨x, hx⟩ else 0
  have hloc : TendstoLocallyUniformlyOn (fun k => u (φ k)) v atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro K hKΩ hK
    have hK' : IsCompact (((↑) : Ω → X) ⁻¹' K) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKΩ]
      exact hK
    have h := hlimK _ hK'
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with k hk
    intro x hx
    have := hk ⟨x, hKΩ hx⟩ hx
    simp only [v, dif_pos (hKΩ hx)]
    exact this
  refine ⟨φ, hφ, v, hloc, ?_⟩
  exact hloc.continuousOn (Eventually.of_forall fun k => hcont (φ k)).frequently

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
      TendstoLocallyUniformlyOn (fun k => u (φ k)) v atTop Ω ∧ ContinuousOn v Ω := by
  refine exists_subseq_tendstoLocallyUniformlyOn hΩ hcont hbdd fun x hx => ?_
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨ρ, hρ, L, hL, hLip⟩ := hlip x hx
  have hδ : 0 < min ρ (ε / (L + 1)) := lt_min hρ (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min ρ (ε / (L + 1)), hδ, fun z hz n => ?_⟩
  have h1 := hLip n z (hz.trans_le (min_le_left _ _))
  have h2 : dist z x < ε / (L + 1) := hz.trans_le (min_le_right _ _)
  have h4 : L / (L + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [Real.dist_eq, abs_sub_comm]
  calc |u n z - u n x| ≤ L * dist z x := h1
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left h2.le hL
    _ = ε * (L / (L + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left h4 hε
    _ = ε := mul_one ε

end ArzelaAscoliSeq
