import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Interval
import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Slicing
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.Measurability
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Decomposition

/-!
# The jump part and the Cantor part of the gradient

For `u ∈ BV(Ω; F)` the singular part `Dˢu` of the gradient measure is split into its restriction
`Dʲu` to the jump set `J_u` and the rest `Dᶜu`, the **Cantor part** (Ambrosio–Fusco–Pallara,
Definition 3.91). Hence `|Du| = |∇u| dx + |Dʲu| + |Dᶜu|`, with three mutually singular measures.

On the real line these parts are described completely: the approximate discontinuity points of `u`
in `Ω` are jump points, they are exactly the atoms of `|Du|`, the size of the jump at `x` is
`|Du|({x})`, the jump part is the sum of the atoms, and the Cantor part has no atoms.

## Main definitions

* `PDEResLib.jumpVariation μ Ω u`, `PDEResLib.cantorVariation μ Ω u`: the measures `|Dʲu|`, `|Dᶜu|`.

## Main results

* `PDEResLib.MemBV.variationMeasure_eq_ac_add_jump_add_cantor`: the decomposition of `|Du|`.
* `PDEResLib.MemBV.exists_hasProfile_stepProfile`: one-sided approximate limits in dimension one.
* `PDEResLib.MemBV.mem_jumpSet_iff`: `x ∈ J_u` iff `|Du|({x}) ≠ 0` in dimension one.
* `PDEResLib.MemBV.jumpVariation_apply`, `PDEResLib.MemBV.cantorVariation_singleton`: the jump part
  is the sum of the atoms, and the Cantor part has none.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {u v : E → F} {x : E}

/-! ### Locality -/

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] in
/-- Whether `x` is a jump point only depends on the function near `x`. -/
theorem mem_jumpSet_congr (h : u =ᶠ[𝓝 x] v) : x ∈ jumpSet μ u ↔ x ∈ jumpSet μ v :=
  ⟨fun ⟨a, b, ν, h1, h2, h3⟩ ↦ ⟨a, b, ν, h1, h2, h3.congr_of_eventuallyEq h⟩,
    fun ⟨a, b, ν, h1, h2, h3⟩ ↦ ⟨a, b, ν, h1, h2, h3.congr_of_eventuallyEq h.symm⟩⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- Whether `u` has an approximate limit at `x` only depends on the function near `x`. -/
theorem mem_approxDiscontinuitySet_congr (h : u =ᶠ[𝓝 x] v) :
    x ∈ approxDiscontinuitySet μ u ↔ x ∈ approxDiscontinuitySet μ v :=
  not_congr ⟨fun ⟨a, ha⟩ ↦ ⟨a, HasProfile.congr_of_eventuallyEq ha h⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, HasProfile.congr_of_eventuallyEq ha h.symm⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ F] in
/-- Near a point of `Ω`, `u` is equal to its extension by zero. -/
theorem indicator_eventuallyEq (hx : x ∈ Ω) : (Ω : Set E).indicator u =ᶠ[𝓝 x] u := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy u

omit [InnerProductSpace ℝ F] in
/-- The part of the jump set in `Ω` is a Borel set. -/
theorem measurableSet_jumpSet_inter [NormedSpace ℝ F] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) : MeasurableSet (jumpSet μ u ∩ Ω) := by
  have h : jumpSet μ u ∩ Ω = jumpSet μ ((Ω : Set E).indicator u) ∩ Ω := by
    ext x
    exact and_congr_left fun hx ↦ (mem_jumpSet_congr (indicator_eventuallyEq hx)).symm
  rw [h]
  exact (measurableSet_jumpSet ((aestronglyMeasurable_indicator_iff
    Ω.isOpen.measurableSet).2 hu)).inter Ω.isOpen.measurableSet

omit [InnerProductSpace ℝ F] in
/-- The part of the approximate discontinuity set in `Ω` is a Borel set. -/
theorem measurableSet_approxDiscontinuitySet_inter [NormedSpace ℝ F]
    [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    MeasurableSet (approxDiscontinuitySet μ u ∩ Ω) := by
  have h : approxDiscontinuitySet μ u ∩ Ω =
      approxDiscontinuitySet μ ((Ω : Set E).indicator u) ∩ Ω := by
    ext x
    exact and_congr_left fun hx ↦
      (mem_approxDiscontinuitySet_congr (indicator_eventuallyEq hx)).symm
  rw [h]
  exact (measurableSet_approxDiscontinuitySet ((aestronglyMeasurable_indicator_iff
    Ω.isOpen.measurableSet).2 hu)).inter Ω.isOpen.measurableSet

omit [InnerProductSpace ℝ F] in
/-- At a jump point in `Ω` there is no approximate limit. -/
theorem jumpSet_inter_subset [μ.IsAddHaarMeasure] (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    jumpSet μ u ∩ Ω ⊆ approxDiscontinuitySet μ u ∩ Ω := fun x hx ↦ by
  refine ⟨(mem_approxDiscontinuitySet_congr (indicator_eventuallyEq hx.2)).1 ?_, hx.2⟩
  exact jumpSet_subset ((aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2 hu)
    ((mem_jumpSet_congr (indicator_eventuallyEq hx.2)).2 hx.1)

/-! ### The decomposition -/

/-- The variation `|Dʲu|` of the **jump part** of `Du`: the restriction of `|Dˢu|` to the jump set.
-/
def jumpVariation (μ : Measure E) (Ω : Opens E) (u : E → F) : Measure E :=
  (singularVariation μ Ω u).restrict (jumpSet μ u ∩ Ω)

/-- The variation `|Dᶜu|` of the **Cantor part** of `Du`: the restriction of `|Dˢu|` to the
complement of the jump set. -/
def cantorVariation (μ : Measure E) (Ω : Opens E) (u : E → F) : Measure E :=
  (singularVariation μ Ω u).restrict (jumpSet μ u ∩ Ω)ᶜ

/-- `|Dʲu| ≤ |Dˢu|`. -/
theorem jumpVariation_le : jumpVariation μ Ω u ≤ singularVariation μ Ω u :=
  Measure.restrict_le_self

/-- `|Dᶜu| ≤ |Dˢu|`. -/
theorem cantorVariation_le : cantorVariation μ Ω u ≤ singularVariation μ Ω u :=
  Measure.restrict_le_self

/-- `|Dʲu|` is singular to Lebesgue measure. -/
theorem mutuallySingular_jumpVariation : jumpVariation μ Ω u ⟂ₘ μ :=
  mutuallySingular_singularVariation.mono_ac jumpVariation_le.absolutelyContinuous .rfl

/-- `|Dᶜu|` is singular to Lebesgue measure. -/
theorem mutuallySingular_cantorVariation : cantorVariation μ Ω u ⟂ₘ μ :=
  mutuallySingular_singularVariation.mono_ac cantorVariation_le.absolutelyContinuous .rfl

section Decomposition

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]

/-- `|Dˢu| = |Dʲu| + |Dᶜu|`. -/
theorem jumpVariation_add_cantorVariation (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    jumpVariation μ Ω u + cantorVariation μ Ω u = singularVariation μ Ω u :=
  Measure.restrict_add_restrict_compl (measurableSet_jumpSet_inter hu)

/-- The jump part and the Cantor part are mutually singular. -/
theorem mutuallySingular_jumpVariation_cantorVariation
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    jumpVariation μ Ω u ⟂ₘ cantorVariation μ Ω u := by
  have hm := measurableSet_jumpSet_inter hu
  refine ⟨(jumpSet μ u ∩ Ω)ᶜ, hm.compl, ?_, ?_⟩
  · rw [jumpVariation, Measure.restrict_apply hm.compl, compl_inter_self, measure_empty]
  · rw [cantorVariation, compl_compl, Measure.restrict_apply hm, inter_compl_self, measure_empty]

/-- **Decomposition of the gradient of a `BV` function**: `|Du| = |∇u| dx + |Dʲu| + |Dᶜu|`. -/
theorem MemBV.variationMeasure_eq_ac_add_jump_add_cantor (hu : MemBV μ Ω u) :
    variationMeasure μ Ω u =
      (μ.restrict Ω).withDensity (fun x ↦ ‖HSHom.ofCLM E F (acGradient μ Ω u x)‖ₑ) +
        jumpVariation μ Ω u + cantorVariation μ Ω u := by
  rw [add_assoc, jumpVariation_add_cantorVariation hu.1.aestronglyMeasurable, add_comm]
  exact hu.variationMeasure_eq_add

end Decomposition

/-! ### Dimension one -/

section Real

variable [FiniteDimensional ℝ F] {Ω : Opens ℝ} {u v : ℝ → F} {x : ℝ}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- One-sided limits give a step profile. -/
theorem hasProfile_of_tendsto_nhdsNE {w : ℝ → F}
    (h : Tendsto (fun y ↦ ‖u y - w (y - x)‖) (𝓝[≠] x) (𝓝 0)) : HasProfile volume u x w := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h1 : Tendsto (fun y ↦ ‖u y - w (y - x)‖ₑ) (𝓝[≠] x) (𝓝 0) := by
    simpa only [ofReal_norm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  have h2 := eventually_nhdsWithin_iff.1 (ENNReal.tendsto_nhds_zero.1 h1 ε hε)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  calc ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ≤ ⨍⁻ _ in closedBall x r, ε := by
        rw [setLAverage_eq, setLAverage_eq]
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall,
          ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
        exact h3 y (closedBall_subset_ball hr.2 hy) hne
    _ = ε := setLAverage_const (measure_closedBall_pos volume x hr.1).ne'
        measure_closedBall_lt_top.ne ε

omit [FiniteDimensional ℝ F] in
/-- The norm of a linear map on `ℝ` is the norm of its value at `1`. -/
theorem HSHom.norm_eval_one (A : HSHom ℝ F) : ‖HSHom.eval 1 A‖ = ‖A‖ := by
  obtain ⟨L, rfl⟩ := (HSHom.ofCLM ℝ F).surjective A
  rw [HSHom.eval_ofCLM, HSHom.norm_ofCLM_of_real]

/-- **One-sided approximate limits**: at every point `x ∈ Ω ⊆ ℝ`, a function `u ∈ BV(Ω)` has a step
profile, and the size of the step is `|Du|({x})`. -/
theorem MemBV.exists_hasProfile_stepProfile (hu : MemBV volume Ω u) (hx : x ∈ Ω) :
    ∃ a b : F, ‖a - b‖ₑ = variationMeasure volume Ω u {x} ∧
      HasProfile volume u x (stepProfile 1 a b) := by
  -- restriction to a ball around `x`
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let B : Opens ℝ := ⟨ball x δ, isOpen_ball⟩
  have hxB : x ∈ (B : Set ℝ) := mem_ball_self hδ
  have hB : MemBV volume B u := hu.mono hb
  have hfin := hB.isFiniteMeasure_variationMeasure
  have hat : variationMeasure volume B u {x} = variationMeasure volume Ω u {x} := by
    rw [← variationMeasure_restrict hu (show B ≤ Ω from hb),
      Measure.restrict_apply (measurableSet_singleton x),
      inter_eq_left.2 (singleton_subset_iff.2 hxB)]
  have hBc : IsPreconnected (B : Set ℝ) := by
    change IsPreconnected (ball x δ)
    rw [Real.ball_eq_Ioo]
    exact isPreconnected_Ioo
  obtain ⟨v, huv, -, hv, -, -⟩ := hB.exists_goodRepresentative hBc
  set m := variationMeasure volume B u
  set g : ℝ → F := fun z ↦ HSHom.eval 1 (gradDensity volume B u z)
  have hg : Integrable g m := hB.integrable_eval_gradDensity
  have hg1 : ∀ᵐ z ∂m, ‖g z‖ = 1 := hB.norm_gradDensity.mono fun z hz ↦ by
    rw [HSHom.norm_eval_one, hz]
  set D : F := ∫ z in {x}, g z ∂m
  have hD : ‖D‖ₑ = m {x} := by
    simp only [D, integral_singleton, eNorm_smul]
    by_cases h0 : m {x} = 0
    · simp [measureReal_def, h0]
    · have h1 : ‖g x‖ = 1 := by
        by_contra hcon
        exact h0 (measure_mono_null (singleton_subset_iff.2 hcon) (ae_iff.1 hg1))
      rw [← ofReal_norm (g x), h1, ENNReal.ofReal_one, mul_one, measureReal_def,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨v x, v x - D, by rw [sub_sub_cancel, hD, hat], ?_⟩
  -- the measure without its atom
  set m' := m.restrict {x}ᶜ
  have hbd {s : Set ℝ} (hs : MeasurableSet s) (hxs : x ∉ s) {t : Set ℝ} (hst : s ⊆ t) :
      ‖∫ z in s, g z ∂m‖ ≤ m'.real t := by
    have e : m.real s = m'.real s := by
      rw [measureReal_restrict_apply hs, inter_eq_left.2 fun z hz ↦ ne_of_mem_of_not_mem hz hxs]
    refine le_trans ?_ (e.trans_le (measureReal_mono hst))
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [integral_congr_ae (ae_restrict_of_ae hg1)]
    simp
  have h0 : Tendsto (fun y ↦ m'.real (Icc (x - |y - x|) (x + |y - x|))) (𝓝 x) (𝓝 0) := by
    have h1 := tendsto_measure_Icc_nhdsWithin_right m' x
    rw [show m' {x} = 0 by simp [m']] at h1
    have h3 : Tendsto (fun y ↦ |y - x|) (𝓝 x) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun y ↦ mem_Ici.2 (abs_nonneg _)⟩
      have h : Continuous fun y : ℝ ↦ |y - x| := by fun_prop
      simpa using h.tendsto x
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp h3)
  have hprof : HasProfile volume v x (stepProfile 1 (v x) (v x - D)) := by
    refine hasProfile_of_tendsto_nhdsNE (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (h0.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rcases lt_or_gt_of_ne (show y ≠ x from hy) with hyx | hyx
    · have e1 : stepProfile (1 : ℝ) (v x) (v x - D) (y - x) = v x - D :=
        ite_eq_right (by simpa using hyx.le)
      have e2 : ∫ z in Ioc y x, g z ∂m = ∫ z in Ioo y x, g z ∂m + D := by
        rw [← Ioo_union_right hyx, setIntegral_union (by simp) (measurableSet_singleton x)
          hg.integrableOn hg.integrableOn]
      have e3 : v y - (v x - D) = -∫ z in Ioo y x, g z ∂m := by
        have := hv y x hyx.le
        rw [e2] at this
        rw [eq_sub_of_add_eq this.symm]
        abel
      rw [e1, e3, norm_neg]
      refine hbd measurableSet_Ioo (by simp) fun z hz ↦ ?_
      rw [abs_of_nonpos (by linarith)]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · have e1 : stepProfile (1 : ℝ) (v x) (v x - D) (y - x) = v x :=
        ite_eq_left (by simpa using hyx)
      rw [e1, hv x y hyx.le]
      refine hbd measurableSet_Ioc (by simp) fun z hz ↦ ?_
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- back to `u`
  have h1 : (B : Set ℝ).indicator v =ᵐ[volume] (B : Set ℝ).indicator u :=
    (ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).1 huv.symm
  exact ((hprof.congr_of_eventuallyEq (indicator_eventuallyEq (Ω := B) hxB).symm).congr_ae
    h1).congr_of_eventuallyEq (indicator_eventuallyEq (Ω := B) hxB)

/-- The jump points of `u ∈ BV(Ω)`, `Ω ⊆ ℝ`, are the atoms of `|Du|`. -/
theorem MemBV.mem_jumpSet_iff (hu : MemBV volume Ω u) (hx : x ∈ Ω) :
    x ∈ jumpSet volume u ↔ variationMeasure volume Ω u {x} ≠ 0 := by
  obtain ⟨a, b, hab, h⟩ := hu.exists_hasProfile_stepProfile hx
  rw [← hab, ne_eq, eNorm_eq_zero, sub_eq_zero]
  refine ⟨fun hJ e ↦ ?_, fun hne ↦ ⟨a, b, 1, by simp, hne, h⟩⟩
  refine (jumpSet_inter_subset hu.1.aestronglyMeasurable ⟨hJ, hx⟩).1 ⟨a, ?_⟩
  have he : stepProfile (1 : ℝ) a b = fun _ ↦ a := funext fun z ↦ by simp [stepProfile, ← e]
  rwa [he] at h

/-- In dimension one, every approximate discontinuity point is a jump point. -/
theorem MemBV.approxDiscontinuitySet_inter_eq (hu : MemBV volume Ω u) :
    approxDiscontinuitySet volume u ∩ Ω = jumpSet volume u ∩ Ω := by
  refine Subset.antisymm (fun x hx ↦ ⟨?_, hx.2⟩) (jumpSet_inter_subset hu.1.aestronglyMeasurable)
  obtain ⟨a, b, -, h⟩ := hu.exists_hasProfile_stepProfile hx.2
  refine ⟨a, b, 1, by simp, fun e ↦ hx.1 ⟨a, ?_⟩, h⟩
  have he : stepProfile (1 : ℝ) a b = fun _ ↦ a := funext fun z ↦ by simp [stepProfile, ← e]
  rwa [he] at h

/-- The jump set of a `BV` function of one variable is countable. -/
theorem MemBV.countable_jumpSet_inter (hu : MemBV volume Ω u) :
    (jumpSet volume u ∩ Ω).Countable := by
  have := hu.isFiniteMeasure_variationMeasure
  have h := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := variationMeasure volume Ω u) (As := fun x : ℝ ↦ ({x} : Set ℝ))
    (fun x ↦ measurableSet_singleton x) (fun x y hxy ↦ by simpa [Function.onFun] using hxy)
  exact h.mono fun x hx ↦ pos_iff_ne_zero.2 ((hu.mem_jumpSet_iff hx.2).1 hx.1)

/-- The singular part has the same atoms as `|Du|`. -/
theorem MemBV.singularVariation_singleton (hu : MemBV volume Ω u) (x : ℝ) :
    singularVariation volume Ω u {x} = variationMeasure volume Ω u {x} := by
  rw [hu.variationMeasure_eq_add, add_apply, withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero _ _ ((Measure.restrict_le_self _).trans_eq (by simp)|>.antisymm
      zero_le), add_zero]

/-- **The jump part is the sum of the atoms**: `|Dʲu|(A) = ∑_{x ∈ A ∩ J_u} |Du|({x})`. -/
theorem MemBV.jumpVariation_apply (hu : MemBV volume Ω u) {A : Set ℝ} (hA : MeasurableSet A) :
    jumpVariation volume Ω u A =
      ∑' x : ↥(A ∩ (jumpSet volume u ∩ Ω)), variationMeasure volume Ω u {(x : ℝ)} := by
  have hc : (A ∩ (jumpSet volume u ∩ Ω)).Countable := hu.countable_jumpSet_inter.mono
    inter_subset_right
  rw [jumpVariation, Measure.restrict_apply hA]
  nth_rewrite 1 [← biUnion_of_singleton (A ∩ (jumpSet volume u ∩ Ω))]
  rw [measure_biUnion hc (pairwiseDisjoint_singleton' _) fun x _ ↦ measurableSet_singleton x]
  exact tsum_congr fun x ↦ hu.singularVariation_singleton x

/-- **The Cantor part has no atoms.** -/
theorem MemBV.cantorVariation_singleton (hu : MemBV volume Ω u) (x : ℝ) :
    cantorVariation volume Ω u {x} = 0 := by
  rw [cantorVariation, Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ jumpSet volume u ∩ Ω
  · rw [singleton_inter_eq_empty.2 (not_not.2 hx), measure_empty]
  · refine le_antisymm ((measure_mono inter_subset_left).trans ?_) zero_le
    rw [hu.singularVariation_singleton]
    by_cases hxΩ : x ∈ Ω
    · exact (not_not.1 fun h ↦ hx ⟨(hu.mem_jumpSet_iff hxΩ).2 h, hxΩ⟩).le
    · exact (measure_mono (singleton_subset_iff.2 hxΩ)).trans_eq variationMeasure_compl

end Real

end PDEResLib
