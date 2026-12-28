import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Product
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.BlowUp
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.SigmaFinite

/-!
# Special functions of bounded variation

Let `n = dim E`. A function `u ∈ BV(Ω; F)` is a *special* function of bounded variation if the
singular part of `|Du|` is concentrated on a Borel set which is `σ`-finite for the
`(n-1)`-dimensional Hausdorff measure. So the gradient consists of a density and a part carried by
"hypersurfaces", as in the Mumford–Shah functional.

A function whose Cantor part vanishes is special. The converse holds if the set `S_u \ J_u` is
`μH[n - 1]`-null, which is the Federer–Vol'pert theorem (not proved here), and it holds in
dimension one (Ambrosio–Fusco–Pallara, Section 4.1). With the definition used here the special
functions form a vector space without any appeal to that theorem.

## Main definitions

* `PDEResLib.MemSBV μ Ω u`.

## Main results

* `PDEResLib.memSBV_iff`: `|Du|` is absolutely continuous outside a `σ`-finite Borel set.
* `PDEResLib.MemWkp.memSBV`, `PDEResLib.memSBV_indicator`: `W^{1,1}` functions and indicator
  functions of sets of finite perimeter are special.
* `PDEResLib.MemSBV.add`, `.const_smul`, `.comp_lipschitzWith`, `.smul_of_lipschitzWith`.
* `PDEResLib.memSBV_of_tendsto_variation`: `SBV` is closed for the norm of `BV`.
* `PDEResLib.MemBV.memSBV_of_cantorVariation_eq_zero`, `PDEResLib.MemSBV.cantorVariation_eq_zero`,
  `PDEResLib.memSBV_iff_cantorVariation_eq_zero_real`.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u v : E → F}

/-- **Special functions of bounded variation**: the singular part of the gradient is concentrated on
a Borel set which is `σ`-finite for the `(n-1)`-dimensional Hausdorff measure. -/
def MemSBV (μ : Measure E) (Ω : Opens E) (u : E → F) : Prop :=
  MemBV μ Ω u ∧ ∃ S : Set E, MeasurableSet S ∧
    IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)] S ∧ singularVariation μ Ω u Sᶜ = 0

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- Special functions have bounded variation. -/
theorem MemSBV.memBV (hu : MemSBV μ Ω u) : MemBV μ Ω u := hu.1

/-- A function of bounded variation is special if and only if `|Du|` is absolutely continuous
outside a Borel set which is `σ`-finite for the `(n-1)`-dimensional Hausdorff measure. -/
theorem memSBV_iff : MemSBV μ Ω u ↔ MemBV μ Ω u ∧ ∃ S : Set E, MeasurableSet S ∧
    IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)] S ∧
      (variationMeasure μ Ω u).restrict Sᶜ ≪ μ := by
  refine and_congr_right fun hu ↦ exists_congr fun S ↦ and_congr_right fun hS ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hu.variationMeasure_eq_add, Measure.restrict_add, Measure.restrict_eq_zero.2 h, zero_add]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      ((withDensity_absolutelyContinuous _ _).trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
  · have h1 : (singularVariation μ Ω u).restrict Sᶜ ≪ μ :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono le_rfl singularVariation_le)).trans
        h
    have h2 : (singularVariation μ Ω u).restrict Sᶜ ⟂ₘ μ :=
      mutuallySingular_singularVariation.mono Measure.restrict_le_self le_rfl
    exact Measure.restrict_eq_zero.1
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h1 h2)

/-- The comparison principle for special functions: if `|Dv| ≤ C |Du| + ρ` with `ρ` absolutely
continuous and `u` is special, then `v` is special. -/
theorem MemSBV.of_variationMeasure_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] {w : E → G} (hu : MemSBV μ Ω u) (hw : MemBV μ Ω w) {C : ℝ≥0∞}
    {ρ : Measure E} (hρ : ρ ≪ μ) (h : variationMeasure μ Ω w ≤ C • variationMeasure μ Ω u + ρ) :
    MemSBV μ Ω w := by
  obtain ⟨-, S, hS, hσ, hac⟩ := memSBV_iff.1 hu
  refine memSBV_iff.2 ⟨hw, S, hS, hσ, ?_⟩
  refine (Measure.absolutelyContinuous_of_le (Measure.restrict_mono le_rfl h)).trans ?_
  rw [Measure.restrict_add, Measure.restrict_smul]
  exact Measure.AbsolutelyContinuous.add_left (hac.smul_left C)
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hρ)

/-- Being special depends only on the class of the function up to null sets. -/
theorem MemSBV.congr_ae (hu : MemSBV μ Ω u) (h : u =ᵐ[μ.restrict Ω] v) : MemSBV μ Ω v :=
  hu.of_variationMeasure_le (hu.1.congr_ae h) (C := 1) (ρ := 0)
    (Measure.AbsolutelyContinuous.zero μ)
    (by rw [one_smul, add_zero, variationMeasure_congr_ae h])

omit [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] in
/-- A function of bounded variation without singular part is special. -/
theorem MemBV.memSBV_of_singularVariation_eq_zero (hu : MemBV μ Ω u)
    (h : singularVariation μ Ω u = 0) : MemSBV μ Ω u :=
  ⟨hu, ∅, .empty, isSigmaFiniteSet_of_measure_lt_top (by simp), by simp [h]⟩

/-- Functions in `W^{1,1}(Ω)` are special functions of bounded variation. -/
theorem MemWkp.memSBV (hu : MemWkp μ Ω 1 1 u) : MemSBV μ Ω u :=
  have h := memWkp_one_one_iff_singularVariation.1 hu
  h.1.memSBV_of_singularVariation_eq_zero h.2

/-- **Indicator functions of sets of finite perimeter are special functions of bounded
variation.** -/
theorem memSBV_indicator (hn : 2 ≤ finrank ℝ E) {A : Set E}
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    MemSBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) :=
  ⟨hu, _, measurableSet_jumpSet_inter hu.1.aestronglyMeasurable, hu.isSigmaFiniteSet_jumpSet hn,
    measure_mono_null (compl_subset_compl.2 (reducedBoundary_subset_jumpSet hn hA hu))
      (le_antisymm ((singularVariation_le _).trans
        (perimeterMeasure_compl_reducedBoundary hu).le) zero_le)⟩

namespace MemSBV

/-- Sums of special functions are special. -/
theorem add (hu : MemSBV μ Ω u) (hv : MemSBV μ Ω v) : MemSBV μ Ω (u + v) := by
  obtain ⟨hu1, S, hS, hσ, h1⟩ := memSBV_iff.1 hu
  obtain ⟨hv1, T, hT, hτ, h2⟩ := memSBV_iff.1 hv
  refine memSBV_iff.2 ⟨hu1.add hv1, S ∪ T, hS.union hT, hσ.union hτ, ?_⟩
  refine (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono le_rfl (variationMeasure_add_le hu1 hv1))).trans ?_
  rw [Measure.restrict_add]
  exact Measure.AbsolutelyContinuous.add_left
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (compl_subset_compl.2 subset_union_left) le_rfl)).trans h1)
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (compl_subset_compl.2 subset_union_right) le_rfl)).trans h2)

/-- Multiples of special functions are special. -/
theorem const_smul (hu : MemSBV μ Ω u) (c : ℝ) : MemSBV μ Ω (c • u) :=
  hu.of_variationMeasure_le (hu.1.const_smul c) (C := ‖c‖ₑ) (ρ := 0)
    (Measure.AbsolutelyContinuous.zero μ) (by rw [add_zero, variationMeasure_const_smul hu.1])

/-- Special functions stay special on smaller open sets. -/
theorem mono (hu : MemSBV μ Ω u) {Ω' : Opens E} (h : Ω' ≤ Ω) : MemSBV μ Ω' u := by
  obtain ⟨hu1, S, hS, hσ, h1⟩ := memSBV_iff.1 hu
  refine memSBV_iff.2 ⟨hu1.mono h, S, hS, hσ, ?_⟩
  rw [← variationMeasure_restrict hu1 h]
  exact (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono le_rfl Measure.restrict_le_self)).trans h1

/-- Compositions of special functions with Lipschitz maps are special. -/
theorem comp_lipschitzWith {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] {g : F → G} {L : ℝ≥0} (hu : MemSBV μ Ω u) (hg : LipschitzWith L g)
    (hi : IntegrableOn (g ∘ u) Ω μ) : MemSBV μ Ω (g ∘ u) :=
  hu.of_variationMeasure_le (hu.1.comp_lipschitzWith hg hi) (C := L) (ρ := 0)
    (Measure.AbsolutelyContinuous.zero μ)
    (by rw [add_zero]; exact hu.1.variationMeasure_comp_le hg hi)

/-- Products of special functions with bounded Lipschitz functions are special. -/
theorem smul_of_lipschitzWith {f : E → ℝ} {L : ℝ≥0} {C : ℝ≥0} (hu : MemSBV μ Ω u)
    (hf : LipschitzWith L f) (hC : ∀ x, ‖f x‖ ≤ C) : MemSBV μ Ω (fun x ↦ f x • u x) := by
  have h1 : MemBV μ Ω (fun x ↦ f x • u x) := hu.1.smul_of_lipschitzWith hf fun x _ ↦ hC x
  have hfin := hu.1.isFiniteMeasure_variationMeasure
  have hfin' := h1.isFiniteMeasure_variationMeasure
  have hi : IsFiniteMeasure ((μ.restrict Ω).withDensity fun x ↦ (L : ℝ≥0∞) * ‖u x‖ₑ) := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (memLp_one_iff_integrable.1 hu.1.1).2.ne
  have hi' : IsFiniteMeasure ((C : ℝ≥0∞) • variationMeasure μ Ω u) :=
    ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  refine hu.of_variationMeasure_le h1 (C := C)
    (ρ := (μ.restrict Ω).withDensity fun x ↦ (L : ℝ≥0∞) * ‖u x‖ₑ)
    ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) ?_
  refine measure_le_of_forall_isOpen fun V hV ↦ ?_
  have h2 := variationMeasure_apply_of_isOpen h1.locallyIntegrableOn ⟨V, hV⟩
  have h3 := variationMeasure_apply_of_isOpen hu.1.locallyIntegrableOn ⟨V, hV⟩
  simp only [Opens.coe_mk] at h2 h3
  rw [h2, _root_.add_apply, _root_.smul_apply, h3, smul_eq_mul,
    withDensity_apply _ hV.measurableSet, Measure.restrict_restrict hV.measurableSet]
  refine ((hu.1.mono inf_le_right).variation_smul_le hf).trans (add_le_add ?_ ?_)
  · rw [← variationMeasure_univ (hu.1.mono inf_le_right).locallyIntegrableOn, ← lintegral_const]
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hC x)).trans_eq (ENNReal.ofReal_coe_nnreal)
  · refine lintegral_mono fun x ↦ ?_
    gcongr
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hf)).trans_eq
      ENNReal.ofReal_coe_nnreal

end MemSBV

/-- **`SBV` is closed for the norm of `BV`**: if `u ∈ BV(Ω)` is the limit of special functions `wₖ`
in the sense that `|D(u - wₖ)|(Ω) → 0`, then `u` is special. -/
theorem memSBV_of_tendsto_variation {w : ℕ → E → F} (hw : ∀ k, MemSBV μ Ω (w k))
    (hu : MemBV μ Ω u) (h : Tendsto (fun k ↦ variation μ Ω (u - w k)) atTop (𝓝 0)) :
    MemSBV μ Ω u := by
  have h1 (k : ℕ) := (memSBV_iff.1 (hw k)).2
  choose S hS hσ hac using h1
  refine memSBV_iff.2 ⟨hu, ⋃ k, S k, .iUnion hS, .iUnion hσ, ?_⟩
  intro A hA
  have hd (k : ℕ) : MemBV μ Ω (u - w k) := hu.sub (hw k).1
  refine le_antisymm (ge_of_tendsto h (.of_forall fun k ↦ ?_)) zero_le
  have e : u = w k + (u - w k) := by abel
  have h2 : (variationMeasure μ Ω (w k)).restrict (⋃ k, S k)ᶜ A = 0 :=
    le_antisymm ((Measure.restrict_mono (compl_subset_compl.2 (subset_iUnion S k)) le_rfl A).trans
      (hac k hA).le) zero_le
  calc (variationMeasure μ Ω u).restrict (⋃ k, S k)ᶜ A
      ≤ (variationMeasure μ Ω (w k) + variationMeasure μ Ω (u - w k)).restrict (⋃ k, S k)ᶜ A := by
        refine Measure.restrict_mono le_rfl ?_ A
        conv_lhs => rw [e]
        exact variationMeasure_add_le (hw k).1 (hd k)
    _ ≤ variation μ Ω (u - w k) := by
        rw [Measure.restrict_add, _root_.add_apply, h2, zero_add,
          ← variationMeasure_univ (hd k).locallyIntegrableOn]
        exact (Measure.restrict_le_self A).trans (measure_mono (subset_univ _))

/-! ### The Cantor part -/

/-- A function of bounded variation without Cantor part is special. -/
theorem MemBV.memSBV_of_cantorVariation_eq_zero (hn : 2 ≤ finrank ℝ E) (hu : MemBV μ Ω u)
    (h : cantorVariation μ Ω u = 0) : MemSBV μ Ω u :=
  ⟨hu, _, measurableSet_jumpSet_inter hu.1.aestronglyMeasurable, hu.isSigmaFiniteSet_jumpSet hn,
    Measure.restrict_eq_zero.1 h⟩

/-- Special functions have no Cantor part, provided that the set `S_u \ J_u` is
`μH[n - 1]`-null. -/
theorem MemSBV.cantorVariation_eq_zero (hn : 2 ≤ finrank ℝ E) (hu : MemSBV μ Ω u)
    (h : μH[((finrank ℝ E - 1 : ℕ) : ℝ)] ((approxDiscontinuitySet μ u ∩ Ω) \ jumpSet μ u) = 0) :
    cantorVariation μ Ω u = 0 := by
  obtain ⟨hu1, S, hS, hσ, h1⟩ := hu
  set N := (approxDiscontinuitySet μ u ∩ Ω) \ jumpSet μ u
  have hN : MeasurableSet N := by
    have e : N = (approxDiscontinuitySet μ u ∩ Ω) \ (jumpSet μ u ∩ Ω) := by
      ext x
      exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.1⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 ⟨h', h.1.2⟩⟩⟩
    rw [e]
    exact (measurableSet_approxDiscontinuitySet_inter hu1.1.aestronglyMeasurable).diff
      (measurableSet_jumpSet_inter hu1.1.aestronglyMeasurable)
  have h2 : cantorVariation μ Ω u (S \ N) = 0 :=
    hu1.cantorVariation_eq_zero_of_isSigmaFiniteSet hn (hS.diff hN) (hσ.mono sdiff_subset)
      disjoint_sdiff_left
  have h3 : cantorVariation μ Ω u N = 0 :=
    le_antisymm (((cantorVariation_le.trans singularVariation_le) N).trans
      (hu1.variationMeasure_absolutelyContinuous_hausdorffMeasure hn h).le) zero_le
  have h4 : cantorVariation μ Ω u Sᶜ = 0 := le_antisymm ((cantorVariation_le _).trans h1.le) zero_le
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun x _ ↦ ?_) (measure_union_null (measure_union_null h2 h3) h4)
  by_cases hxS : x ∈ S
  · by_cases hxN : x ∈ N
    · exact .inl (.inr hxN)
    · exact .inl (.inl ⟨hxS, hxN⟩)
  · exact .inr hxS

/-! ### Dimension one -/

section Real

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A set of finite `0`-dimensional Hausdorff measure is finite. -/
theorem finite_of_hausdorffMeasure_zero_lt_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} (h : μH[0] S < ⊤) : S.Finite := by
  by_contra hS
  obtain ⟨f, hf⟩ : ∃ f : ℕ ↪ X, range f ⊆ S :=
    ⟨(Set.Infinite.natEmbedding S hS).trans (Function.Embedding.subtype _), by
      rintro _ ⟨n, rfl⟩
      exact (Set.Infinite.natEmbedding S hS n).2⟩
  have h1 : μH[0] (range f) = ⊤ := by
    rw [← iUnion_singleton_eq_range, measure_iUnion (fun i j hij ↦ by
      simpa using fun h ↦ hij (f.injective h)) fun i ↦ measurableSet_singleton _]
    simp
  exact (h1 ▸ (measure_mono hf).trans_lt h).ne rfl

/-- **In dimension one the special functions are the functions of bounded variation without Cantor
part.** -/
theorem memSBV_iff_cantorVariation_eq_zero_real {Ω : Opens ℝ} {u : ℝ → F} :
    MemSBV volume Ω u ↔ MemBV volume Ω u ∧ cantorVariation volume Ω u = 0 := by
  have e : ((finrank ℝ ℝ - 1 : ℕ) : ℝ) = 0 := by simp
  constructor
  · rintro ⟨hu, S, -, hσ, h1⟩
    refine ⟨hu, ?_⟩
    rw [e] at hσ
    obtain ⟨s, hs, hSs⟩ := hσ
    have hc : S.Countable :=
      (countable_iUnion fun i ↦ (finite_of_hausdorffMeasure_zero_lt_top (hs i)).countable).mono hSs
    have h2 : cantorVariation volume Ω u S = 0 := by
      rw [← biUnion_of_singleton S]
      exact (measure_biUnion_null_iff hc).2 fun x _ ↦ hu.cantorVariation_singleton x
    rw [← Measure.measure_univ_eq_zero, ← union_compl_self S]
    exact measure_union_null h2 (le_antisymm ((cantorVariation_le _).trans h1.le) zero_le)
  · rintro ⟨hu, h⟩
    refine ⟨hu, _, measurableSet_jumpSet_inter hu.1.aestronglyMeasurable, ?_,
      Measure.restrict_eq_zero.1 h⟩
    rw [e]
    obtain hE | hE := (jumpSet volume u ∩ Ω).eq_empty_or_nonempty
    · rw [hE]
      exact isSigmaFiniteSet_of_measure_lt_top (by simp)
    · obtain ⟨f, hf⟩ := hu.countable_jumpSet_inter.exists_eq_range hE
      exact ⟨fun i ↦ {f i}, fun i ↦ by simp, by rw [hf, iUnion_singleton_eq_range]⟩

end Real

end PDEResLib
