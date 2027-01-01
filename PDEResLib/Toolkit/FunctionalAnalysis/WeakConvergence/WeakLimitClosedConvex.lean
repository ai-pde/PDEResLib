import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakConvergenceHilbert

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
    {u : ℕ → H} {u₀ : H} (hu : ∀ n, u n ∈ K) (h : WeakTendsto u u₀) : u₀ ∈ K := by
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨u 0, hu 0⟩ hK.isComplete hKc u₀
  have hproj : ∀ w ∈ K, ⟪u₀ - p, w - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKc hpK).mp hp
  -- `⟪u₀ - p, uₙ - p⟫ → ⟪u₀ - p, u₀ - p⟫`
  have ht : Tendsto (fun n ↦ ⟪u n - p, u₀ - p⟫_ℝ) atTop (𝓝 ⟪u₀ - p, u₀ - p⟫_ℝ) := by
    simpa only [inner_sub_left] using (h.tendsto_inner (u₀ - p)).sub tendsto_const_nhds
  have hle := le_of_tendsto' ht fun n ↦ (real_inner_comm _ _).trans_le (hproj _ (hu n))
  exact sub_eq_zero.1 (real_inner_self_nonpos.1 hle) ▸ hpK

/-- **Closed convex sets are weakly sequentially closed, tail version**: it suffices that `uₙ ∈ K`
for all sufficiently large `n`. -/
theorem mem_of_weakTendsto_of_isClosed_convex_of_eventually {K : Set H} (hK : IsClosed K)
    (hKc : Convex ℝ K) {u : ℕ → H} {u₀ : H} (hu : ∀ᶠ n in atTop, u n ∈ K)
    (h : WeakTendsto u u₀) : u₀ ∈ K := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  exact mem_of_weakTendsto_of_isClosed_convex hK hKc (u := fun n ↦ u (n + N))
    (fun n ↦ hN _ (Nat.le_add_left N n)) (fun ℓ ↦ (h ℓ).comp (tendsto_add_atTop_nat N))

/-- **Closed subspaces are weakly sequentially closed** (tail version). -/
theorem Submodule.mem_of_weakTendsto_of_eventually (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    {u : ℕ → H} {u₀ : H} (hu : ∀ᶠ n in atTop, u n ∈ V) (h : WeakTendsto u u₀) : u₀ ∈ V :=
  mem_of_weakTendsto_of_isClosed_convex_of_eventually hV V.convex hu h

end Hilbert

section Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- The set of `L^p` functions with `‖w(t)‖ ≤ C` for a.e. `t`. -/
def aeBoundedSet (μ : Measure α) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] (C : ℝ) :
    Set (Lp E p μ) :=
  {w | ∀ᵐ t ∂μ, ‖w t‖ ≤ C}

/-- `aeBoundedSet μ p E C` is convex over `ℝ`. -/
theorem convex_aeBoundedSet (C : ℝ) : Convex ℝ (aeBoundedSet μ p E C) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change ∀ᵐ t ∂μ, ‖(a • w₁ + b • w₂ : Lp E p μ) t‖ ≤ C
  filter_upwards [Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁, Lp.coeFn_smul b w₂, hw₁, hw₂]
    with t h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, ← mem_closedBall_zero_iff]
  exact convex_closedBall _ _ (mem_closedBall_zero_iff.2 h4) (mem_closedBall_zero_iff.2 h5)
    ha hb hab

omit [NormedSpace ℝ E] in
/-- `aeBoundedSet μ p E C` is closed. -/
theorem isClosed_aeBoundedSet [Fact (1 ≤ p)] (C : ℝ) :
    IsClosed (aeBoundedSet μ p E C) := by
  rw [← isSeqClosed_iff_isClosed]
  intro w wlim hw hlim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun i ↦ hw (ns i)] with t ht hbd
  exact le_of_tendsto' ht.norm hbd

end Lp

section L2

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak limits preserve a.e. bounds in `L²(μ; H)`**: if `uₖ ⇀ u` weakly and
`‖uₖ(t)‖ ≤ C` a.e. for every `k`, then `‖u(t)‖ ≤ C` a.e. -/
theorem ae_norm_le_of_weakTendsto {u : ℕ → Lp H 2 μ} {ulim : Lp H 2 μ} (h : WeakTendsto u ulim)
    {C : ℝ} (hC : ∀ k, ∀ᵐ t ∂μ, ‖u k t‖ ≤ C) : ∀ᵐ t ∂μ, ‖ulim t‖ ≤ C :=
  mem_of_weakTendsto_of_isClosed_convex (K := aeBoundedSet μ 2 H C)
    (isClosed_aeBoundedSet (μ := μ) (p := 2) (E := H) C)
    (convex_aeBoundedSet (μ := μ) (p := 2) (E := H) C) (fun k ↦ hC k) h

end L2

end WeakConv
