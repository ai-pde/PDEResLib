import PDEResLib.Toolkit.FunctionSpaces.BV.Traces.Estimate

/-!
# The trace of a function of bounded variation

On a bounded Lipschitz domain every `u ∈ BV(Ω; F)` has a trace in `L¹(∂Ω; F)`: the limit of the
traces of any sequence in `W^{1,1}(Ω; F)` which converges to `u` strictly, or more generally in
`L¹(Ω)` without concentration of the variations at `∂Ω`. The trace is linear and bounded from
`BV(Ω; F)` to `L¹(∂Ω; F)`, continuous under strict convergence, and equal to the trace of a Sobolev
function if `u ∈ W^{1,1}(Ω; F)`.

## Main definitions

* `PDEResLib.IsBVTrace μ Ω u T`: `T ∈ L¹(∂Ω; F)` is the trace of `u`.
* `PDEResLib.bvTrace μ Ω F`: the trace operator `BV(Ω; F) → L¹(∂Ω; F)`.

## Main results

* `PDEResLib.exists_isBVTrace`, `PDEResLib.IsBVTrace.unique`: existence and uniqueness.
* `PDEResLib.isBVTrace_bvTrace`: the values of the trace operator are traces.
* `PDEResLib.bvTrace_eq_trace`: agreement with the trace on `W^{1,1}(Ω; F)`.
* `PDEResLib.tendsto_bvTrace_of_boundaryTight`, `PDEResLib.tendsto_bvTrace_of_tendsto_variation`:
  continuity of the trace under strict convergence.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Bornology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {ι : Type*} {l : Filter ι}

/-- Every `u ∈ BV(Ω; F)` is the strict limit of a sequence in `W^{1,1}(Ω; F)`, and the variations of
the sequence do not concentrate at the boundary. -/
theorem MemBV.exists_wkpSpace_approx {u : E → F} (hu : MemBV μ Ω u) :
    ∃ g : ℕ → WkpSpace μ Ω 1 1 F,
      Tendsto (fun n ↦ eLpNorm (⇑(g n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variation μ Ω (g n)) atTop (𝓝 (variation μ Ω u)) ∧
      BoundaryTight μ Ω atTop fun n ↦ (g n : E → F) := by
  obtain ⟨g, -, h1, h2, h3, -⟩ := hu.exists_smooth_strict_approx
  have hae (n) : (WkpSpace.ofMemWkp (h1 n) : E → F) =ᵐ[μ.restrict Ω] g n :=
    WkpSpace.coeFn_ofMemWkp (h1 n)
  have h2' : Tendsto (fun n ↦ eLpNorm (⇑(WkpSpace.ofMemWkp (h1 n)) - u) 1 (μ.restrict Ω)) atTop
      (𝓝 0) := h2.congr fun n ↦ (eLpNorm_congr_ae ((hae n).sub (ae_eq_refl u))).symm
  have h3' : Tendsto (fun n ↦ variation μ Ω (WkpSpace.ofMemWkp (h1 n))) atTop
      (𝓝 (variation μ Ω u)) := h3.congr fun n ↦ (variation_congr_ae (hae n)).symm
  exact ⟨fun n ↦ WkpSpace.ofMemWkp (h1 n), h2', h3',
    boundaryTight_of_tendsto_variation (fun n ↦ (WkpSpace.memWkp _).memBV) hu h2' h3'⟩

/-- If two families in `W^{1,1}(Ω; F)` do not concentrate at `∂Ω` and their difference tends to `0`
in `L¹(Ω)`, the difference of the traces tends to `0` in `L¹(∂Ω)`. -/
theorem tendsto_trace_sub_zero (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {w z : ι → WkpSpace μ Ω 1 1 F}
    (h : Tendsto (fun i ↦ eLpNorm (⇑(w i) - ⇑(z i)) 1 (μ.restrict Ω)) l (𝓝 0))
    (hw : BoundaryTight μ Ω l fun i ↦ (w i : E → F))
    (hz : BoundaryTight μ Ω l fun i ↦ (z i : E → F)) :
    Tendsto (fun i ↦ trace μ Ω 1 F (w i) - trace μ Ω 1 F (z i)) l (𝓝 0) := by
  have hae (i) : ⇑(w i) - ⇑(z i) =ᵐ[μ.restrict Ω] ⇑(w i - z i) := by
    rw [WkpSpace.coeFn_def (w i - z i), WkpSpace.toLp_sub]
    exact (Lp.coeFn_sub _ _).symm
  simp only [← map_sub]
  refine tendsto_trace_zero_of_boundaryTight hΩ hb (h.congr fun i ↦ eLpNorm_congr_ae (hae i)) ?_
  refine ((hw.add (hz.const_smul (fun i ↦ (z i).memWkp.memBV) (-1))
    (fun i ↦ (w i).memWkp.memBV) fun i ↦ (z i).memWkp.memBV.const_smul (-1))).congr_ae fun i ↦ ?_
  rw [neg_one_smul, ← sub_eq_add_neg]
  exact hae i

variable (μ Ω) in
/-- `T ∈ L¹(∂Ω; F)` is **the trace of `u`**: the traces of every sequence in `W^{1,1}(Ω; F)` which
converges to `u` in `L¹(Ω)`, and whose variations do not concentrate at `∂Ω`, converge to `T`. -/
def IsBVTrace (u : E → F) (T : Lp F 1 (boundaryMeasure (Ω : Set E))) : Prop :=
  ∀ g : ℕ → WkpSpace μ Ω 1 1 F,
    Tendsto (fun n ↦ eLpNorm (⇑(g n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0) →
    BoundaryTight μ Ω atTop (fun n ↦ (g n : E → F)) →
    Tendsto (fun n ↦ trace μ Ω 1 F (g n)) atTop (𝓝 T)

/-- The trace of a function of bounded variation is unique. -/
theorem IsBVTrace.unique {u : E → F} (hu : MemBV μ Ω u)
    {T T' : Lp F 1 (boundaryMeasure (Ω : Set E))} (h : IsBVTrace μ Ω u T)
    (h' : IsBVTrace μ Ω u T') : T = T' := by
  obtain ⟨g, h1, -, h2⟩ := hu.exists_wkpSpace_approx
  exact tendsto_nhds_unique (h g h1 h2) (h' g h1 h2)

omit [μ.IsAddHaarMeasure] in
/-- The trace only depends on the class of `u`. -/
theorem IsBVTrace.congr_ae {u v : E → F} {T : Lp F 1 (boundaryMeasure (Ω : Set E))}
    (h : IsBVTrace μ Ω u T) (e : u =ᵐ[μ.restrict Ω] v) : IsBVTrace μ Ω v T := fun g h1 h2 ↦
  h g (h1.congr fun _ ↦ eLpNorm_congr_ae ((ae_eq_refl _).sub e.symm)) h2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- If `wᵢ → u` and `zᵢ → u` in `L¹(Ω)`, then `wᵢ - zᵢ → 0` in `L¹(Ω)`. -/
private theorem tendsto_eLpNorm_sub_zero {w z : ι → E → F} {u : E → F}
    (hw : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0))
    (hz : Tendsto (fun i ↦ eLpNorm (z i - u) 1 (μ.restrict Ω)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (w i - z i) 1 (μ.restrict Ω)) l (𝓝 0) := by
  have h := hw.add hz
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ ?_
  dsimp only
  rw [← eLpNorm_neg (z i - u), neg_sub]
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le le_rfl)
  rw [sub_add_sub_cancel]

/-- It suffices to know the limit of the traces along **one** approximating sequence. -/
theorem isBVTrace_of_tendsto (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} {T : Lp F 1 (boundaryMeasure (Ω : Set E))}
    {g : ℕ → WkpSpace μ Ω 1 1 F}
    (h1 : Tendsto (fun n ↦ eLpNorm (⇑(g n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0))
    (h2 : BoundaryTight μ Ω atTop (fun n ↦ (g n : E → F)))
    (hT : Tendsto (fun n ↦ trace μ Ω 1 F (g n)) atTop (𝓝 T)) : IsBVTrace μ Ω u T := by
  intro z h1' h2'
  have h := tendsto_trace_sub_zero hΩ hb (tendsto_eLpNorm_sub_zero h1' h1) h2' h2
  simpa using h.add hT

/-- **Existence of traces**: on a bounded Lipschitz domain every `u ∈ BV(Ω; F)` has a trace in
`L¹(∂Ω; F)`. -/
theorem exists_isBVTrace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {u : E → F} (hu : MemBV μ Ω u) : ∃ T, IsBVTrace μ Ω u T := by
  obtain ⟨g, h1, -, h2⟩ := hu.exists_wkpSpace_approx
  have hc : CauchySeq fun n ↦ trace μ Ω 1 F (g n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h := tendsto_trace_sub_zero hΩ hb
      (w := fun p : ℕ × ℕ ↦ g p.1) (z := fun p : ℕ × ℕ ↦ g p.2)
      (l := atTop ×ˢ atTop) (tendsto_eLpNorm_sub_zero (h1.comp tendsto_fst)
        (h1.comp tendsto_snd)) (h2.comp tendsto_fst) (h2.comp tendsto_snd)
    simpa only [dist_eq_norm] using tendsto_zero_iff_norm_tendsto_zero.1 h
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨T, isBVTrace_of_tendsto hΩ hb h1 h2 hT⟩

/-- The trace of a function in `W^{1,1}(Ω; F)` is its Sobolev trace. -/
theorem isBVTrace_wkpSpace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (w : WkpSpace μ Ω 1 1 F) : IsBVTrace μ Ω w (trace μ Ω 1 F w) := by
  refine isBVTrace_of_tendsto hΩ hb (g := fun _ ↦ w) (by simp) ?_ tendsto_const_nhds
  exact boundaryTight_of_tendsto_variation (fun _ ↦ w.memWkp.memBV) w.memWkp.memBV (by simp)
    tendsto_const_nhds

/-- Traces are additive. -/
theorem IsBVTrace.add (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {u v : E → F} (hu : MemBV μ Ω u) (hv : MemBV μ Ω v)
    {T T' : Lp F 1 (boundaryMeasure (Ω : Set E))} (h : IsBVTrace μ Ω u T)
    (h' : IsBVTrace μ Ω v T') : IsBVTrace μ Ω (u + v) (T + T') := by
  obtain ⟨g, h1, -, h2⟩ := hu.exists_wkpSpace_approx
  obtain ⟨g', h1', -, h2'⟩ := hv.exists_wkpSpace_approx
  refine isBVTrace_of_tendsto hΩ hb (g := fun n ↦ g n + g' n) ?_ ?_ ?_
  · have h3 := h1.add h1'
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
      fun n ↦ ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_add_le le_rfl)
    refine eLpNorm_congr_ae (((WkpSpace.coeFn_add (g n) (g' n)).sub (ae_eq_refl _)).trans ?_)
    exact .of_forall fun x ↦ by simp only [Pi.sub_apply, Pi.add_apply]; abel
  · exact (h2.add h2' (fun n ↦ (g n).memWkp.memBV) fun n ↦ (g' n).memWkp.memBV).congr_ae
      fun n ↦ (WkpSpace.coeFn_add (g n) (g' n)).symm
  · simpa only [map_add] using (h g h1 h2).add (h' g' h1' h2')

/-- Traces are homogeneous. -/
theorem IsBVTrace.const_smul (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {u : E → F} (hu : MemBV μ Ω u)
    {T : Lp F 1 (boundaryMeasure (Ω : Set E))} (h : IsBVTrace μ Ω u T) (c : ℝ) :
    IsBVTrace μ Ω (c • u) (c • T) := by
  obtain ⟨g, h1, -, h2⟩ := hu.exists_wkpSpace_approx
  refine isBVTrace_of_tendsto hΩ hb (g := fun n ↦ c • g n) ?_ ?_ ?_
  · have h3 : Tendsto (fun n ↦ ‖c‖ₑ * eLpNorm (⇑(g n) - u) 1 (μ.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h1 (.inr (eNorm_ne_top (x := c)))
    refine h3.congr fun n ↦ ?_
    rw [← eLpNorm_const_smul, smul_sub]
    exact (eLpNorm_congr_ae ((WkpSpace.coeFn_smul c (g n)).sub (ae_eq_refl _))).symm
  · exact (h2.const_smul (fun n ↦ (g n).memWkp.memBV) c).congr_ae
      fun n ↦ (WkpSpace.coeFn_smul c (g n)).symm
  · simpa only [map_smul] using (h g h1 h2).const_smul c

/-- **Boundedness of the trace**: there is `C` with `‖T‖_{L¹(∂Ω)} ≤ C (‖u‖_{L¹(Ω)} + |Du|(Ω))` for
the trace `T` of `u ∈ BV(Ω; F)`. -/
theorem exists_enorm_isBVTrace_le (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ (u : E → F) (T : Lp F 1 (boundaryMeasure (Ω : Set E))), MemBV μ Ω u →
      IsBVTrace μ Ω u T → ‖T‖ₑ ≤ C * (eLpNorm u 1 (μ.restrict Ω) + variation μ Ω u) := by
  obtain ⟨C, hC⟩ := exists_enorm_trace_le_of_isCompact (F := F) hΩ hb μ
  obtain ⟨M, hM⟩ := hC ∅ (empty_subset _) isCompact_empty
  refine ⟨max M C, fun u T hu hT ↦ ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := hu.exists_wkpSpace_approx
  have h4 : Tendsto (fun n ↦ (max M C : ℝ≥0) * (eLpNorm (⇑(g n) - u) 1 (μ.restrict Ω) +
      eLpNorm u 1 (μ.restrict Ω) + variation μ Ω (g n))) atTop
      (𝓝 ((max M C : ℝ≥0) * (0 + eLpNorm u 1 (μ.restrict Ω) + variation μ Ω u))) :=
    ENNReal.Tendsto.const_mul ((h1.add_const _).add h2) (.inr ENNReal.coe_ne_top)
  rw [zero_add] at h4
  refine le_of_tendsto_of_tendsto' ((continuous_eNorm.tendsto _).comp (hT g h1 h3)) h4 fun n ↦ ?_
  refine (hM (g n)).trans ?_
  rw [compl_empty, variationMeasure_univ (g n).memWkp.memBV.locallyIntegrableOn, mul_add]
  gcongr
  · exact le_max_left _ _
  · calc eLpNorm (g n) 1 (μ.restrict Ω) = eLpNorm ((⇑(g n) - u) + u) 1 (μ.restrict Ω) := by
          rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le le_rfl
  · exact le_max_right _ _

/-- The trace inequality near the boundary for `BV(Ω; F)`: there is `C` such that for every compact
`K ⊆ Ω` there is `M` with `‖T‖_{L¹(∂Ω)} ≤ M ‖z‖_{L¹(Ω)} + C a` if `T` is the trace of `z` and
`|Dz|(Ω \ interior K) < a`. -/
theorem exists_enorm_isBVTrace_le_of_isCompact (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ M : ℝ≥0, ∀ (z : E → F)
      (T : Lp F 1 (boundaryMeasure (Ω : Set E))), MemBV μ Ω z → IsBVTrace μ Ω z T → ∀ a : ℝ≥0∞,
        variationMeasure μ Ω z (interior K)ᶜ < a →
          ‖T‖ₑ ≤ M * eLpNorm z 1 (μ.restrict Ω) + C * a := by
  obtain ⟨C, hC⟩ := exists_enorm_trace_le_of_isCompact (F := F) hΩ hb μ
  refine ⟨C, fun K hKΩ hK ↦ ?_⟩
  obtain ⟨M, hM⟩ := hC K hKΩ hK
  refine ⟨M, fun z T hz hT a ha ↦ ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := hz.exists_wkpSpace_approx
  have hev := eventually_variationMeasure_compl_lt (V := ⟨interior K, isOpen_interior⟩)
    (fun n ↦ (g n).memWkp.memBV) hz h1 h2 (interior_subset.trans hKΩ) ha
  have h4 : Tendsto (fun n ↦ (M : ℝ≥0∞) * (eLpNorm (⇑(g n) - z) 1 (μ.restrict Ω) +
      eLpNorm z 1 (μ.restrict Ω)) + C * a) atTop
      (𝓝 (M * (0 + eLpNorm z 1 (μ.restrict Ω)) + C * a)) :=
    (ENNReal.Tendsto.const_mul (h1.add_const _) (.inr ENNReal.coe_ne_top)).add_const _
  rw [zero_add] at h4
  refine le_of_tendsto_of_tendsto ((continuous_eNorm.tendsto _).comp (hT g h1 h3)) h4 ?_
  filter_upwards [hev] with n hn
  refine (hM (g n)).trans ?_
  gcongr
  · calc eLpNorm (g n) 1 (μ.restrict Ω) = eLpNorm ((⇑(g n) - z) + z) 1 (μ.restrict Ω) := by
          rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le le_rfl
  · exact (measure_mono (compl_subset_compl.2 interior_subset)).trans hn.le

/-- On a bounded Lipschitz domain there is a continuous linear trace operator. -/
theorem exists_forall_isBVTrace (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) :
    ∃ T : BVSpace μ Ω F →L[ℝ] Lp F 1 (boundaryMeasure (Ω : Set E)),
      ∀ u : BVSpace μ Ω F, IsBVTrace μ Ω u (T u) := by
  choose T hT using fun u : BVSpace μ Ω F ↦ exists_isBVTrace hΩ hb u.memBV
  obtain ⟨C, hC⟩ := exists_enorm_isBVTrace_le (F := F) hΩ hb μ
  let T' : BVSpace μ Ω F →ₗ[ℝ] Lp F 1 (boundaryMeasure (Ω : Set E)) :=
    { toFun := T
      map_add' := fun u v ↦ by
        refine (hT (u + v)).unique (u + v).memBV ?_
        exact ((hT u).add hΩ hb u.memBV v.memBV (hT v)).congr_ae (Lp.coeFn_add _ _).symm
      map_smul' := fun c u ↦ by
        refine (hT (c • u)).unique (c • u).memBV ?_
        exact ((hT u).const_smul hΩ hb u.memBV c).congr_ae (Lp.coeFn_smul _ _).symm }
  refine ⟨T'.mkContinuous C fun u ↦ ?_, hT⟩
  have h := hC u (T u) u.memBV (hT u)
  have h1 : eLpNorm u 1 (μ.restrict Ω) = ENNReal.ofReal ‖BVSpace.toLpₗ μ Ω F u‖ := by
    rw [ofReal_norm]
    exact (Lp.eNorm_def _).symm
  rw [h1, ← ENNReal.ofReal_toReal u.memBV.2.ne, ← ENNReal.ofReal_add (norm_nonneg _)
    ENNReal.toReal_nonneg, ← BVSpace.norm_def, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

open Classical in
/-- **The trace operator** `BV(Ω; F) → L¹(∂Ω; F)`: a continuous linear map whose values are traces,
chosen when one exists (`0` otherwise). On a bounded Lipschitz domain it exists
(`isBVTrace_bvTrace`), and its values are determined by `IsBVTrace.unique`. -/
def bvTrace (μ : Measure E) (Ω : Opens E) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    BVSpace μ Ω F →L[ℝ] Lp F 1 (boundaryMeasure (Ω : Set E)) :=
  if h : ∃ T : BVSpace μ Ω F →L[ℝ] Lp F 1 (boundaryMeasure (Ω : Set E)),
    ∀ u : BVSpace μ Ω F, IsBVTrace μ Ω u (T u) then h.choose else 0

/-- On a bounded Lipschitz domain the values of `bvTrace` are traces. -/
theorem isBVTrace_bvTrace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (u : BVSpace μ Ω F) : IsBVTrace μ Ω u (bvTrace μ Ω F u) := by
  rw [bvTrace, dite_eq_left (exists_forall_isBVTrace hΩ hb)]
  exact (exists_forall_isBVTrace hΩ hb).choose_spec u

/-- The trace of a function `u` of bounded variation, as the value of the trace operator. -/
theorem MemBV.isBVTrace_bvTrace {u : E → F} (hu : MemBV μ Ω u)
    (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E)) :
    IsBVTrace μ Ω u (bvTrace μ Ω F hu.toBVSpace) :=
  (PDEResLib.isBVTrace_bvTrace hΩ hb hu.toBVSpace).congr_ae hu.coeFn_toBVSpace

/-- On `W^{1,1}(Ω; F)` the trace operator of `BV(Ω; F)` is the Sobolev trace. -/
theorem bvTrace_eq_trace (hΩ : HasLipschitzBoundary (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    (w : WkpSpace μ Ω 1 1 F) :
    bvTrace μ Ω F w.memWkp.memBV.toBVSpace = trace μ Ω 1 F w :=
  (w.memWkp.memBV.isBVTrace_bvTrace hΩ hb).unique w.memWkp.memBV (isBVTrace_wkpSpace hΩ hb w)

/-- **Continuity of the trace**: if `uᵢ → u` in `L¹(Ω)` with `uᵢ, u ∈ BV(Ω; F)` and the variations
`|Duᵢ|` do not concentrate at `∂Ω`, then the traces converge in `L¹(∂Ω; F)`. -/
theorem tendsto_bvTrace_of_boundaryTight (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {w : ι → E → F} {u : E → F} (hw : ∀ i, MemBV μ Ω (w i))
    (hu : MemBV μ Ω u) (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0))
    (ht : BoundaryTight μ Ω l w) {T : ι → Lp F 1 (boundaryMeasure (Ω : Set E))}
    {T₀ : Lp F 1 (boundaryMeasure (Ω : Set E))} (hT : ∀ i, IsBVTrace μ Ω (w i) (T i))
    (hT₀ : IsBVTrace μ Ω u T₀) : Tendsto T l (𝓝 T₀) := by
  have hsub (i) : IsBVTrace μ Ω (w i + (-1 : ℝ) • u) (T i + (-1 : ℝ) • T₀) :=
    (hT i).add hΩ hb (hw i) (hu.const_smul _) (hT₀.const_smul hΩ hb hu _)
  have hsub' (i) : MemBV μ Ω (w i + (-1 : ℝ) • u) := (hw i).add (hu.const_smul _)
  have htu : BoundaryTight μ Ω l fun _ ↦ u := boundaryTight_of_tendsto_variation
    (fun _ ↦ hu) hu (by simp [tendsto_const_nhds]) tendsto_const_nhds
  have ht' : BoundaryTight μ Ω l fun i ↦ w i + (-1 : ℝ) • u :=
    ht.add (htu.const_smul (fun _ ↦ hu) (-1)) hw fun _ ↦ hu.const_smul _
  obtain ⟨C, hC⟩ := exists_enorm_isBVTrace_le_of_isCompact (F := F) hΩ hb μ
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_eNorm_tendsto_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (ENNReal.div_pos hε2.ne' (ENNReal.coe_ne_top (r := C)))
  obtain ⟨K₀, hK₀, hK₀c, h1⟩ := ht' δ hδ0
  obtain ⟨K, hK, hK₀K, hKΩ⟩ := exists_compact_between hK₀c Ω.isOpen hK₀
  obtain ⟨M, hM⟩ := hC K hKΩ hK
  have h2 : Tendsto (fun i ↦ (M : ℝ≥0∞) * eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (.inr (ENNReal.coe_ne_top (r := M)))
  filter_upwards [h1, ENNReal.tendsto_nhds_zero.1 h2 _ hε2] with i hi1 hi2
  have h3 := hM _ _ (hsub' i) (hsub i) (ε / 2 / C)
    (((measure_mono (compl_subset_compl.2 hK₀K)).trans hi1).trans_lt hδ)
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
  exact h3.trans ((add_le_add hi2 ENNReal.mul_div_le).trans_eq (ENNReal.add_halves ε))

/-- **Continuity of the trace under strict convergence**: if `uᵢ → u` in `L¹(Ω)` and
`|Duᵢ|(Ω) → |Du|(Ω)`, then the traces converge in `L¹(∂Ω; F)`. -/
theorem tendsto_bvTrace_of_tendsto_variation (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {w : ι → E → F} {u : E → F} (hw : ∀ i, MemBV μ Ω (w i))
    (hu : MemBV μ Ω u) (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0))
    (hv : Tendsto (fun i ↦ variation μ Ω (w i)) l (𝓝 (variation μ Ω u))) :
    Tendsto (fun i ↦ bvTrace μ Ω F (hw i).toBVSpace) l (𝓝 (bvTrace μ Ω F hu.toBVSpace)) :=
  tendsto_bvTrace_of_boundaryTight hΩ hb hw hu h (boundaryTight_of_tendsto_variation hw hu h hv)
    (fun i ↦ (hw i).isBVTrace_bvTrace hΩ hb) (hu.isBVTrace_bvTrace hΩ hb)

end PDEResLib
