import PDEResLib.Toolkit.PDE.WeakLimits.YoungMeasures.StrongConvergence

/-!
# Lower semicontinuity of integrals `∫ G(x, u, v)`

Let `uₙ → u` in measure, and let `vₙ` be uniformly integrable and converge weakly to `v`. If
`G(x, u, v) ≥ 0` is measurable in `x`, continuous in `(u, v)` and convex in `v`, then
`∫ G(x, u, v) ≤ liminf ∫ G(x, uₙ, vₙ)` (Tonelli, Serrin, Ioffe). In applications `v` is the
gradient of `u`.

## Main results

* `PDEResLib.GeneratesYoungMeasure.map`: images under continuous maps.
* `PDEResLib.isTightSequence_of_tendstoInMeasure`: convergence in measure implies tightness.
* `PDEResLib.lintegral_le_liminf_of_convex`: the lower semicontinuity theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {α U V : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `fₙ` generates `ν` and `g` is continuous, then `g ∘ fₙ` generates the image of `ν`. -/
theorem GeneratesYoungMeasure.map [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] {f : ℕ → α → U} {ν : Kernel α U}
    (h : GeneratesYoungMeasure f ν μ) {g : U → V} (hg : Continuous g) :
    GeneratesYoungMeasure (fun n x ↦ g (f n x)) (ν.map g) μ := by
  intro φ ψ hφ
  have h1 := h φ (ψ.compContinuous ⟨g, hg⟩) hφ
  have e (x : α) : ∫ y, ψ y ∂(ν.map g x) = ∫ y, (ψ.compContinuous ⟨g, hg⟩) y ∂(ν x) := by
    rw [Kernel.map_apply _ hg.measurable,
      integral_map hg.measurable.aemeasurable ψ.continuous.measurable.aestronglyMeasurable]
    rfl
  simp only [e]
  exact h1

/-- Pairs of tight sequences are tight. -/
theorem IsTightSequence.prodMk [TopologicalSpace U] [TopologicalSpace V] {u : ℕ → α → U}
    {v : ℕ → α → V} (hu : IsTightSequence u μ) (hv : IsTightSequence v μ) :
    IsTightSequence (fun n x ↦ (u n x, v n x)) μ := by
  intro s hs hμs ε hε
  obtain ⟨K, hK, h1⟩ := hu s hs hμs (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L, hL, h2⟩ := hv s hs hμs (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L, hK.prod hL, fun n ↦ ?_⟩
  refine (measure_mono (t := s ∩ u n ⁻¹' Kᶜ ∪ s ∩ v n ⁻¹' Lᶜ) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (h1 n) (h2 n)).trans (ENNReal.add_halves ε).le))
  rintro x ⟨hxs, hx⟩
  by_cases hxK : u n x ∈ K
  · exact .inr ⟨hxs, fun hxL ↦ hx ⟨hxK, hxL⟩⟩
  · exact .inl ⟨hxs, hxK⟩

/-- A measurable function with values in a finite dimensional space lies in a compact set up to a
small portion of a given set of finite measure. -/
theorem exists_isCompact_measure_inter_preimage_compl_le [NormedAddCommGroup U] [ProperSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {w : α → U} (hw : Measurable w) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set U, IsCompact K ∧ μ (s ∩ w ⁻¹' Kᶜ) ≤ ε := by
  have h1 := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun R : ℕ ↦ s ∩ w ⁻¹' (Metric.closedBall 0 R)ᶜ)
    (fun R ↦ (hs.inter (hw Metric.isClosed_closedBall.measurableSet.compl)).nullMeasurableSet)
    (fun i j hij ↦ inter_subset_inter_right _ (preimage_mono (compl_subset_compl.2
      (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hij)))))
    ⟨0, ((measure_mono inter_subset_left).trans_lt hμs).ne⟩
  rw [← inter_iInter, ← preimage_iInter, ← compl_iUnion, Metric.iUnion_closedBall_nat,
    compl_univ, preimage_empty, inter_empty, measure_empty] at h1
  obtain ⟨R, hR⟩ := ((tendsto_order.1 h1).2 ε hε).exists
  exact ⟨_, isCompact_closedBall _ _, hR.le⟩

/-- A sequence with values in a finite dimensional space which converges in measure is tight. -/
theorem isTightSequence_of_tendstoInMeasure [NormedAddCommGroup U] [ProperSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {u : ℕ → α → U} {u₀ : α → U}
    (hu : ∀ n, Measurable (u n)) (hu₀ : Measurable u₀) (h : TendstoInMeasure μ u atTop u₀) :
    IsTightSequence u μ := by
  intro s hs hμs ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₀, hK₀, h₀⟩ := exists_isCompact_measure_inter_preimage_compl_le hu₀ hs hμs hε2
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendstoInMeasure_iff_dist.1 h 1 one_pos)).2 _ hε2)
  choose K hK h1 using fun n ↦ exists_isCompact_measure_inter_preimage_compl_le (hu n) hs hμs hε
  refine ⟨Metric.cthickening 1 K₀ ∪ ⋃ n ∈ Finset.range N, K n,
    hK₀.cthickening.union ((Finset.range N).isCompact_biUnion fun n _ ↦ hK n), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · refine (measure_mono ?_).trans (h1 n)
    exact inter_subset_inter_right _ (preimage_mono (compl_subset_compl.2
      ((subset_biUnion_of_mem (u := K) (Finset.mem_range.2 hn)).trans subset_union_right)))
  · refine (measure_mono (t := s ∩ u₀ ⁻¹' K₀ᶜ ∪ {x | 1 ≤ dist (u n x) (u₀ x)})
      fun x hx ↦ ?_).trans ((measure_union_le _ _).trans
        ((add_le_add h₀ (hN n hn).le).trans (ENNReal.add_halves ε).le))
    refine or_iff_not_imp_right.2 fun hd ↦ ⟨hx.1, fun hx₀ ↦ hx.2 (.inl ?_)⟩
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hx₀ (not_le.1 hd).le

/-- **Lower semicontinuity of `∫ G(x, u, v)`** (Tonelli, Serrin, Ioffe): let `uₙ → u` in measure
and let `vₙ` be uniformly integrable with weak limit `v`. If `G` is measurable in `x`, continuous
in `(u, v)` and convex in `v`, then `∫ G⁺(x, u, v) ≤ liminf ∫ G⁺(x, uₙ, vₙ)`. -/
theorem lintegral_le_liminf_of_convex [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [IsFiniteMeasure μ] {u : ℕ → α → U} {u₀ : α → U} {v : ℕ → α → V} {v₀ : α → V}
    (hu : ∀ n, Measurable (u n)) (hu₀ : Measurable u₀) (hv : ∀ n, Measurable (v n))
    (hlim : TendstoInMeasure μ u atTop u₀) (hvu : UniformIntegrable v 1 μ)
    (hw : TendstoSetIntegral v v₀ μ) {G : α → U → V → ℝ} (hm : ∀ a b, Measurable fun x ↦ G x a b)
    (hc : ∀ x, Continuous fun q : U × V ↦ G x q.1 q.2) (hG : ∀ x a, ConvexOn ℝ univ (G x a)) :
    ∫⁻ x, ENNReal.ofReal (G x (u₀ x) (v₀ x)) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (G x (u n x) (v n x)) ∂μ) atTop := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have : ProperSpace U := FiniteDimensional.proper ℝ U
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  -- a subsequence along which the integrals converge and the pairs generate a Young measure
  obtain ⟨ns, hL, hns⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun n ↦ ∫⁻ x, ENNReal.ofReal (G x (u n x) (v n x)) ∂μ)
  obtain ⟨k, κ, hk, hκ, hY⟩ := exists_subseq_generatesYoungMeasure
    (fun n ↦ (hu (ns n)).prodMk (hv (ns n)))
    (((isTightSequence_of_tendstoInMeasure hu hu₀ hlim).prodMk (isTightSequence_of_uniformIntegrable
      hv fun s _ _ ↦ uniformIntegrable_restrict hvu s)).comp ns)
  have hnk : Tendsto (fun n ↦ ns (k n)) atTop atTop := hns.comp hk.tendsto_atTop
  rw [← (hL.comp hk.tendsto_atTop).liminf_eq]
  refine le_trans (lintegral_mono_ae ?_) (hY.lintegral_le_liminf
    (fun n ↦ (hu _).prodMk (hv _)) (Ψ := fun x q ↦ ENNReal.ofReal (G x q.1 q.2))
    (isNormalIntegrand_of_continuous (fun q ↦ (hm _ _).ennreal_ofReal)
      fun x ↦ ENNReal.continuous_ofReal.comp (hc x)))
  -- its marginals
  have hmap1 : IsMarkovKernel (κ.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hmap2 : IsMarkovKernel (κ.map Prod.snd) := Kernel.IsMarkovKernel.map _ measurable_snd
  have h1 : κ.map Prod.fst =ᵐ[μ] Kernel.deterministic u₀ hu₀ :=
    GeneratesYoungMeasure.ae_eq (hY.map continuous_fst)
      (generatesYoungMeasure_dirac (fun n ↦ hu _) hu₀ fun ε hε ↦ (hlim ε hε).comp hnk)
  have h2 := GeneratesYoungMeasure.ae_integrable_and_integral_eq (hY.map continuous_snd)
    (fun n ↦ hv _) (uniformIntegrable_comp hvu fun n ↦ ns (k n)) (hw.comp_tendsto hnk)
  filter_upwards [h1, h2] with x hx1 hx2
  have hcx : Continuous (G x (u₀ x)) :=
    (hc x).comp (continuous_const.prodMk continuous_id : Continuous fun y : V ↦ (u₀ x, y))
  have hfst : ∀ᵐ q ∂(κ x), q.1 = u₀ x := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := (· = u₀ x)) ?_
    rw [← Kernel.map_apply _ measurable_fst, hx1, Kernel.deterministic_apply]
    exact (ae_dirac_iff (measurableSet_singleton (u₀ x))).2 rfl
  calc ENNReal.ofReal (G x (u₀ x) (v₀ x))
      ≤ ∫⁻ y, ENNReal.ofReal (G x (u₀ x) y) ∂(κ.map Prod.snd x) := by
        rw [← hx2.2]
        exact ofReal_map_integral_le_lintegral hx2.1 (hG x _) hcx
    _ = ∫⁻ q, ENNReal.ofReal (G x (u₀ x) q.2) ∂(κ x) := by
        rw [Kernel.map_apply _ measurable_snd,
          lintegral_map hcx.measurable.ennreal_ofReal measurable_snd]
    _ = ∫⁻ q, ENNReal.ofReal (G x q.1 q.2) ∂(κ x) :=
        lintegral_congr_ae (hfst.mono fun q hq ↦ by dsimp only; rw [hq])

end PDEResLib
