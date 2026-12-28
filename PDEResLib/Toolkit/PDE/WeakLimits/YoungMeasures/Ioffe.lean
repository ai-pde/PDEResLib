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

/-- A sequence with values in a finite dimensional space which converges in measure is tight. -/
theorem isTightSequence_of_tendstoInMeasure [NormedAddCommGroup U] [ProperSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] {u : ℕ → α → U} {u₀ : α → U}
    (hu : ∀ n, Measurable (u n)) (hu₀ : Measurable u₀) (h : TendstoInMeasure μ u atTop u₀) :
    IsTightSequence u μ := by
  intro s hs hμs ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- one function is bounded on most of `s`
  have hone (w : α → U) (hw : Measurable w) {δ : ℝ≥0∞} (hδ : 0 < δ) :
      ∃ R : ℕ, μ (s ∩ {x | (R : ℝ) < ‖w x‖}) < δ := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun R : ℕ ↦ s ∩ {x | (R : ℝ) < ‖w x‖})
      (fun R ↦ (hs.inter (measurableSet_lt measurable_const hw.norm)).nullMeasurableSet)
      (fun i j hij x hx ↦ ⟨hx.1, show (i : ℝ) < ‖w x‖ from
        lt_of_le_of_lt (Nat.cast_le.2 hij) (show (j : ℝ) < ‖w x‖ from hx.2)⟩)
      ⟨0, ((measure_mono inter_subset_left).trans_lt hμs).ne⟩
    have h2 : ⋂ R : ℕ, s ∩ {x | (R : ℝ) < ‖w x‖} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨R, hR⟩ := exists_nat_ge ‖w x‖
      exact (not_lt.2 hR) (mem_iInter.1 hx R).2
    rw [h2, measure_empty] at h1
    exact ((tendsto_order.1 h1).2 δ hδ).exists
  obtain ⟨R₀, hR₀⟩ := hone u₀ hu₀ hε2
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 ((tendstoInMeasure_iff_norm.1 h) 1 one_pos)).2 _ hε2)
  choose R hR using fun n ↦ hone (u n) (hu n) hε
  set Q : ℕ := (R₀ + 1) + ∑ n ∈ Finset.range N, R n
  refine ⟨Metric.closedBall 0 Q, isCompact_closedBall _ _, fun n ↦ ?_⟩
  have hmem {x : α} (hx : x ∈ s ∩ u n ⁻¹' (Metric.closedBall 0 Q)ᶜ) : (Q : ℝ) < ‖u n x‖ := by
    simpa using hx.2
  rcases lt_or_ge n N with hn | hn
  · refine (measure_mono (t := s ∩ {x | (R n : ℝ) < ‖u n x‖}) ?_).trans (hR n).le
    intro x hx
    refine ⟨hx.1, show (R n : ℝ) < ‖u n x‖ from lt_of_le_of_lt ?_ (hmem hx)⟩
    exact_mod_cast (Finset.single_le_sum (f := R) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)
  · refine (measure_mono (t := s ∩ {x | (R₀ : ℝ) < ‖u₀ x‖} ∪ {x | 1 ≤ ‖u n x - u₀ x‖}) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add hR₀.le (hN n hn).le).trans
        (ENNReal.add_halves ε).le))
    intro x hx
    by_cases h1 : (R₀ : ℝ) < ‖u₀ x‖
    · exact .inl ⟨hx.1, h1⟩
    · refine .inr ?_
      have h2 := hmem hx
      have h3 : ((R₀ : ℝ) + 1) ≤ Q := by
        exact_mod_cast Nat.le_add_right (R₀ + 1) (∑ n ∈ Finset.range N, R n)
      have h4 := norm_sub_norm_le (u n x) (u₀ x)
      change 1 ≤ ‖u n x - u₀ x‖
      linarith [not_lt.1 h1]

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
  by_contra hcon
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.1 hcon)
  obtain ⟨ns, hns, hnc⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by
    isBoundedDefault) hc1)
  -- a subsequence of the pairs generates a Young measure
  have htu : IsTightSequence u μ := isTightSequence_of_tendstoInMeasure hu hu₀ hlim
  have htv : IsTightSequence v μ := isTightSequence_of_lintegral_le hv fun s hs hμs ↦
    ⟨_, hvu.iSup_eLpNorm_lt.ne, fun n ↦ (setLIntegral_le_lintegral _ _).trans (by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hv n).aestronglyMeasurable]
      exact le_iSup (fun n ↦ eLpNorm (v n) 1 μ) n)⟩
  obtain ⟨k, κ, hk, hκ, hY⟩ := exists_subseq_generatesYoungMeasure
    (fun n ↦ (hu (ns n)).prodMk (hv (ns n))) ((htu.prodMk htv).comp ns)
  have hnk : Tendsto (fun n ↦ ns (k n)) atTop atTop := hns.tendsto_atTop.comp hk.tendsto_atTop
  -- its marginals
  have hmap1 : IsMarkovKernel (κ.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hmap2 : IsMarkovKernel (κ.map Prod.snd) := Kernel.IsMarkovKernel.map _ measurable_snd
  have h1 : κ.map Prod.fst =ᵐ[μ] Kernel.deterministic u₀ hu₀ :=
    GeneratesYoungMeasure.ae_eq (hY.map continuous_fst)
      (generatesYoungMeasure_dirac (fun n ↦ hu _) hu₀ fun ε hε ↦ (hlim ε hε).comp hnk)
  have hY2 : GeneratesYoungMeasure (fun n ↦ v (ns (k n))) (κ.map Prod.snd) μ :=
    hY.map continuous_snd
  have hvk : UniformIntegrable (fun n ↦ v (ns (k n))) 1 μ :=
    uniformIntegrable_comp hvu fun n ↦ ns (k n)
  have hI := hY2.integrable_id (fun n ↦ hv _) hvk
  have hbar : (fun x ↦ ∫ y, y ∂(κ.map Prod.snd x)) =ᵐ[μ] v₀ :=
    TendstoSetIntegral.ae_eq (hY2.tendstoSetIntegral (fun n ↦ hv _) fun s _ _ ↦
      uniformIntegrable_restrict hvk s) (hw.comp_tendsto hnk)
  have hy : ∀ᵐ x ∂μ, Integrable (fun y ↦ y) (κ.map Prod.snd x) :=
    ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI).1
  have h2 := hY.lintegral_le_liminf (fun n ↦ (hu _).prodMk (hv _))
    (Ψ := fun x q ↦ ENNReal.ofReal (G x q.1 q.2))
    (isNormalIntegrand_of_continuous (fun q ↦ (hm _ _).ennreal_ofReal)
      fun x ↦ ENNReal.continuous_ofReal.comp (hc x))
  have h3 : ∫⁻ x, ENNReal.ofReal (G x (u₀ x) (v₀ x)) ∂μ ≤
      ∫⁻ x, ∫⁻ q, ENNReal.ofReal (G x q.1 q.2) ∂(κ x) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [h1, hbar, hy] with x hx1 hx2 hx3
    have hcx : Continuous (G x (u₀ x)) :=
      (hc x).comp (continuous_const.prodMk continuous_id : Continuous fun y : V ↦ (u₀ x, y))
    have hfst : ∀ᵐ q ∂(κ x), q.1 = u₀ x := by
      have h4 : ∀ᵐ a ∂(κ.map Prod.fst x), a = u₀ x := by
        rw [hx1, Kernel.deterministic_apply]
        exact (ae_dirac_iff (measurableSet_singleton (u₀ x))).2 rfl
      rw [Kernel.map_apply _ measurable_fst] at h4
      exact ae_of_ae_map measurable_fst.aemeasurable h4
    calc ENNReal.ofReal (G x (u₀ x) (v₀ x))
        = ENNReal.ofReal (G x (u₀ x) (∫ y, y ∂(κ.map Prod.snd x))) := by rw [hx2]
      _ ≤ ∫⁻ y, ENNReal.ofReal (G x (u₀ x) y) ∂(κ.map Prod.snd x) :=
          ofReal_map_integral_le_lintegral hx3 (hG x _) hcx
      _ = ∫⁻ q, ENNReal.ofReal (G x (u₀ x) q.2) ∂(κ x) := by
          rw [Kernel.map_apply _ measurable_snd,
            lintegral_map hcx.measurable.ennreal_ofReal measurable_snd]
      _ = ∫⁻ q, ENNReal.ofReal (G x q.1 q.2) ∂(κ x) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfst] with q hq
          rw [hq]
  have h4 : liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (G x (u (ns (k n)) x) (v (ns (k n)) x)) ∂μ)
      atTop ≤ c := by
    refine (liminf_le_liminf (.of_forall fun n ↦ (hnc (k n)).le)).trans ?_
    simp
  exact absurd ((h3.trans h2).trans h4) (not_le.2 hc2)

end PDEResLib
