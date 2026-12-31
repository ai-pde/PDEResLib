import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.EssentialBoundary
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.JumpPart

/-!
# The jump set and sets of finite `(n-1)`-dimensional measure

Let `n = dim E ≥ 2` and `u ∈ BV(Ω; F)`. The jump set of `u` in `Ω` is covered by countably many
sets of finite `(n-1)`-dimensional Hausdorff measure, namely by essential boundaries of superlevel
sets of the components. Conversely, outside the approximate discontinuity set `S_u` the measure
`|Du|` vanishes on every such set (Ambrosio–Fusco–Pallara, Proposition 3.92). So the Cantor part of
the gradient is more diffuse than any measure carried by a hypersurface, up to the set `S_u \ J_u`.

By the Federer–Vol'pert theorem `S_u \ J_u` is `μH[n - 1]`-null. That theorem is not proved here.

## Main definitions

* `PDEResLib.IsSigmaFiniteSet m S`: `S` is covered by countably many sets of finite outer measure.

## Main results

* `PDEResLib.HasProfile.not_tendsto_density`, `PDEResLib.HasApproxLimit.tendsto_density`:
  densities of superlevel sets at jump points and at points with an approximate limit.
* `PDEResLib.MemBV.isSigmaFiniteSet_jumpSet`: the jump set is `σ`-finite for `μH[n - 1]`.
* `PDEResLib.MemBV.variationMeasure_eq_zero_of_isSigmaFiniteSet`: `|Du|` does not charge
  `σ`-finite sets which do not meet `S_u`.
* `PDEResLib.MemBV.cantorVariation_eq_zero_of_isSigmaFiniteSet`.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Sets of `σ`-finite measure -/

/-- The set `S` is covered by countably many sets of finite `m`-measure. -/
def IsSigmaFiniteSet {X : Type*} [MeasurableSpace X] (m : Measure X) (S : Set X) : Prop :=
  ∃ s : ℕ → Set X, (∀ i, m (s i) < ⊤) ∧ S ⊆ ⋃ i, s i

section SigmaFinite

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {S T : Set X}

/-- A set of finite measure is `σ`-finite. -/
theorem isSigmaFiniteSet_of_measure_lt_top (h : m S < ⊤) : IsSigmaFiniteSet m S :=
  ⟨fun _ ↦ S, fun _ ↦ h, subset_iUnion (fun _ : ℕ ↦ S) 0⟩

/-- Subsets of `σ`-finite sets are `σ`-finite. -/
theorem IsSigmaFiniteSet.mono (h : IsSigmaFiniteSet m T) (hST : S ⊆ T) : IsSigmaFiniteSet m S := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, h1, hST.trans h2⟩

/-- Countable unions of `σ`-finite sets are `σ`-finite. -/
theorem IsSigmaFiniteSet.iUnion {ι : Type*} [Countable ι] {S : ι → Set X}
    (h : ∀ i, IsSigmaFiniteSet m (S i)) : IsSigmaFiniteSet m (⋃ i, S i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty]
    exact isSigmaFiniteSet_of_measure_lt_top (by simp)
  choose s h1 h2 using h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨fun k ↦ s (f k).1 (f k).2, fun k ↦ h1 _ _, iUnion_subset fun i x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 i hx)
  obtain ⟨k, hk⟩ := hf (i, j)
  exact mem_iUnion.2 ⟨k, by rwa [hk]⟩

/-- The union of two `σ`-finite sets is `σ`-finite. -/
theorem IsSigmaFiniteSet.union (hS : IsSigmaFiniteSet m S) (hT : IsSigmaFiniteSet m T) :
    IsSigmaFiniteSet m (S ∪ T) := by
  rw [union_eq_iUnion]
  exact .iUnion fun b ↦ by cases b <;> assumption

end SigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {x : E}

/-! ### Densities at jump points and at points with an approximate limit -/

section Density

variable {G : Type*} [NormedAddCommGroup G] {u : E → G} {w : E → G} {p : G} {T : Set E} {δ : ℝ}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [μ.IsAddHaarMeasure] in
/-- Chebyshev's inequality for the mean oscillation on a set where `u` is far from the profile. -/
private theorem measure_div_le_setLAverage (hu : AEStronglyMeasurable u μ)
    (hw : StronglyMeasurable w) (hδ : 0 < δ) {r : ℝ} {D : Set E} (hD : D ⊆ closedBall x r)
    (h : ∀ y ∈ D, δ ≤ ‖u y - w (y - x)‖) :
    μ D / μ (closedBall x r) ≤
      (ENNReal.ofReal δ)⁻¹ * ⨍⁻ y in closedBall x r, ‖u y - w (y - x)‖ₑ ∂μ := by
  have hm : AEMeasurable (fun y ↦ ‖u y - w (y - x)‖ₑ) (μ.restrict (closedBall x r)) :=
    (hu.restrict.sub (hw.comp_measurable
      (measurable_id.sub_const x)).aestronglyMeasurable).eNorm
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal δ)
  have h2 : μ D ≤ μ.restrict (closedBall x r)
      {y | ENNReal.ofReal δ ≤ ‖u y - w (y - x)‖ₑ} := by
    rw [Measure.restrict_apply' measurableSet_closedBall]
    refine measure_mono fun y hy ↦ ⟨?_, hD hy⟩
    rw [mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h y hy)
  have hδ' := ENNReal.ofReal_pos.2 hδ
  rw [setLAverage_eq, ← mul_div_assoc]
  gcongr
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hδ'.ne')
    (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul_right h2 _).trans h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `u` has at `x` a profile equal to `p` on a nonempty open cone and `u` stays away from `p`
outside `T`, then the density of `T` at `x` is not `0`. -/
theorem HasProfile.not_tendsto_density [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hu : AEStronglyMeasurable u μ) (hw : StronglyMeasurable w)
    (h : HasProfile μ u x w) {C : Set E} (hCo : IsOpen C) (hCn : C.Nonempty)
    (hC : ∀ t : ℝ, 0 < t → ∀ z ∈ C, t • z ∈ C) (hp : ∀ z ∈ C, w z = p) (hδ : 0 < δ)
    (hT : ∀ y ∉ T, δ ≤ ‖u y - p‖) :
    ¬ Tendsto (fun r ↦ μ.real (T ∩ closedBall x r) / μ.real (closedBall x r)) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
  intro h0
  have h1 : Tendsto (fun r ↦ μ (T ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal h0
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : 0 < μ.real (closedBall x r) :=
      ENNReal.toReal_pos (measure_closedBall_pos μ x hr).ne' measure_closedBall_lt_top.ne
    rw [ENNReal.ofReal_div_of_pos hpos, measureReal_def, measureReal_def, ENNReal.ofReal_toReal
        (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne),
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h3 := (ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal δ)⁻¹) h
    (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne'))).add h1
  rw [mul_zero, add_zero] at h3
  refine coneFraction_ne_zero (μ := μ) (x := x) hCo hCn hC (le_antisymm (ge_of_tendsto h3 ?_)
    zero_le)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← measure_closedBall_inter_cone hC hr]
  refine le_trans ?_ (add_le_add (measure_div_le_setLAverage hu hw hδ
    (D := (closedBall x r ∩ {y | y - x ∈ C}) \ T) (fun y hy ↦ hy.1.1) fun y hy ↦ ?_) le_rfl)
  · rw [← ENNReal.add_div]
    gcongr
    refine (measure_mono (t := (closedBall x r ∩ {y | y - x ∈ C}) \ T ∪ T ∩ closedBall x r)
      fun y hy ↦ ?_).trans (measure_union_le _ _)
    by_cases hyT : y ∈ T
    · exact .inr ⟨hyT, hy.1⟩
    · exact .inl ⟨hy, hyT⟩
  · rw [hp _ hy.1.2]
    exact hT y hy.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- If `u` has the approximate limit `p` at `x` and stays away from `p` on `T`, then the density of
`T` at `x` is `0`. -/
theorem HasApproxLimit.tendsto_density (hu : AEStronglyMeasurable u μ)
    (h : HasApproxLimit μ u x p) (hδ : 0 < δ) (hT : ∀ y ∈ T, δ ≤ ‖u y - p‖) :
    Tendsto (fun r ↦ μ.real (T ∩ closedBall x r) / μ.real (closedBall x r)) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
  have hc : (ENNReal.ofReal δ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne'
  have h3 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal δ)⁻¹) h (.inr hc)
  rw [mul_zero] at h3
  have h4 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun _ ↦ zero_le) fun r ↦ measure_div_le_setLAverage (w := fun _ ↦ p) hu
      stronglyMeasurable_const hδ (D := T ∩ closedBall x r) inter_subset_right
        fun y hy ↦ hT y hy.1
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4).congr fun r ↦ ?_
  rw [Function.comp_apply, ENNReal.toReal_div, measureReal_def, measureReal_def]

end Density

/-! ### Superlevel sets -/

section Superlevel

variable {u : E → ℝ} {a b t : ℝ} {ν : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A set and its complement have the same essential boundary. -/
theorem essentialBoundary_compl (A : Set E) :
    essentialBoundary μ Aᶜ = essentialBoundary μ A := by
  ext x
  have h1 (r : ℝ) : Aᶜ ∩ closedBall x r = closedBall x r \ A := by
    rw [sdiff_eq, inter_comm]
  have h2 (r : ℝ) : closedBall x r \ Aᶜ = A ∩ closedBall x r := by
    rw [sdiff_eq, compl_compl, inter_comm]
  simp only [essentialBoundary, mem_ofPred_eq, h1, h2]
  exact and_comm

/-- An approximate jump point of `u` lies in the essential boundary of `{u > t}` for every level `t`
strictly between the one-sided limits. -/
theorem HasApproxJump.mem_essentialBoundary (hu : AEStronglyMeasurable u μ)
    (h : HasApproxJump μ u x a b ν) (ht : (a < t ∧ t < b) ∨ (b < t ∧ t < a)) :
    x ∈ essentialBoundary μ {y | t < u y} := by
  obtain ⟨hν, -, hp⟩ := h
  have hw := stronglyMeasurable_stepProfile ν a b
  have hνν : (0 : ℝ) < ⟪ν, ν⟫ := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  -- the two open half-spaces
  have o1 : IsOpen {z : E | 0 < ⟪z, ν⟫} := isOpen_lt (by fun_prop) (by fun_prop)
  have o2 : IsOpen {z : E | ⟪z, ν⟫ < 0} := isOpen_lt (by fun_prop) (by fun_prop)
  have n1 : {z : E | 0 < ⟪z, ν⟫}.Nonempty := ⟨ν, hνν⟩
  have n2 : {z : E | ⟪z, ν⟫ < 0}.Nonempty :=
    ⟨-ν, by rw [mem_ofPred_eq, inner_neg_left]; linarith⟩
  have c1 : ∀ t : ℝ, 0 < t → ∀ z ∈ {z : E | 0 < ⟪z, ν⟫}, t • z ∈ {z : E | 0 < ⟪z, ν⟫} :=
    fun t ht z hz ↦ by
      rw [mem_ofPred_eq, real_inner_smul_left]
      exact mul_pos ht hz
  have c2 : ∀ t : ℝ, 0 < t → ∀ z ∈ {z : E | ⟪z, ν⟫ < 0}, t • z ∈ {z : E | ⟪z, ν⟫ < 0} :=
    fun t ht z hz ↦ by
      rw [mem_ofPred_eq, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg ht hz
  have p1 : ∀ z ∈ {z : E | 0 < ⟪z, ν⟫}, stepProfile ν a b z = a := fun z hz ↦ ite_eq_left hz
  have p2 : ∀ z ∈ {z : E | ⟪z, ν⟫ < 0}, stepProfile ν a b z = b :=
    fun z hz ↦ ite_eq_right (not_lt.2 (le_of_lt hz))
  have e (r : ℝ) : closedBall x r \ {y | t < u y} = {y | t < u y}ᶜ ∩ closedBall x r := by
    rw [sdiff_eq, inter_comm]
  have far {c : ℝ} (hc : t < c) : ∀ y ∉ {y | t < u y}, c - t ≤ ‖u y - c‖ := fun y hy ↦ by
    have h1 : u y ≤ t := not_lt.1 hy
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have far' {c : ℝ} (hc : c < t) : ∀ y ∉ {y | t < u y}ᶜ, t - c ≤ ‖u y - c‖ := fun y hy ↦ by
    have h1 : t < u y := not_not.1 hy
    rw [Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨hp.not_tendsto_density hu hw o2 n2 c2 p2 (sub_pos.2 h2) (far h2), ?_⟩
    simp only [e]
    exact hp.not_tendsto_density hu hw o1 n1 c1 p1 (sub_pos.2 h1) (far' h1)
  · refine ⟨hp.not_tendsto_density hu hw o1 n1 c1 p1 (sub_pos.2 h2) (far h2), ?_⟩
    simp only [e]
    exact hp.not_tendsto_density hu hw o2 n2 c2 p2 (sub_pos.2 h1) (far' h1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A point of the essential boundary of `{u > t}` at which `u` has an approximate limit is a point
where this limit is `t`. -/
theorem HasApproxLimit.eq_of_mem_essentialBoundary (hu : AEStronglyMeasurable u μ)
    (h : HasApproxLimit μ u x a) (hx : x ∈ essentialBoundary μ {y | t < u y}) : a = t := by
  rcases lt_trichotomy a t with h1 | h1 | h1
  · refine absurd (h.tendsto_density hu (sub_pos.2 h1) fun y (hy : t < u y) ↦ ?_) hx.1
    rw [Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  · exact h1
  · have h2 := h.tendsto_density (T := {y | t < u y}ᶜ) hu (sub_pos.2 h1) fun y hy ↦ by
      have h3 : u y ≤ t := not_lt.1 hy
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    refine absurd (h2.congr fun r ↦ ?_) hx.2
    rw [sdiff_eq, inter_comm]

/-- For `u ∈ L¹(Ω)` and `t ≠ 0` one of the sets `{u > t}`, `{u ≤ t}` has finite measure in `Ω`. So
if `{u > t}` has finite perimeter, one of the two indicator functions belongs to `BV(Ω)`. -/
theorem exists_memBV_indicator_superlevel (hu : MemLp u 1 (μ.restrict Ω)) (ht : t ≠ 0)
    (hP : perimeter μ Ω {y | t < u y} < ⊤) :
    ∃ A : Set E, (A = {y | t < u y} ∨ A = {y | t < u y}ᶜ) ∧ NullMeasurableSet A (μ.restrict Ω) ∧
      MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) := by
  have hN := nullMeasurableSet_superlevel hu.aestronglyMeasurable t
  have key {A : Set E} (hA : NullMeasurableSet A (μ.restrict Ω)) (hA' : perimeter μ Ω A < ⊤)
      (h : ∀ y ∈ A, |t| ≤ ‖u y‖) : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) := by
    refine ⟨memLp_one_iff_integrable.2 ((integrable_indicator_iff₀ hA).2
      (integrableOn_const (ne_of_lt ?_))), hA'⟩
    exact (measure_mono (t := {y | |t| ≤ ‖u y‖}) h).trans_lt
      ((memLp_one_iff_integrable.1 hu).measure_norm_ge_lt_top (abs_pos.2 ht))
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨_, .inr rfl, hN.compl, key hN.compl (by rwa [perimeter_compl hN]) fun y hy ↦ ?_⟩
    have h1 : u y ≤ t := not_lt.1 hy
    rw [Real.norm_eq_abs, abs_of_neg h, abs_of_neg (h1.trans_lt h)]
    exact neg_le_neg h1
  · refine ⟨_, .inl rfl, hN, key hN hP fun y (hy : t < u y) ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos h, abs_of_pos (h.trans hy)]
    exact hy.le

/-- The essential boundary of a superlevel set of finite perimeter is `σ`-finite. -/
theorem isSigmaFiniteSet_essentialBoundary_superlevel (hn : 2 ≤ finrank ℝ E)
    (hu : MemLp u 1 (μ.restrict Ω)) (ht : t ≠ 0) (hP : perimeter μ Ω {y | t < u y} < ⊤) :
    IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)]
      (essentialBoundary μ {y | t < u y} ∩ Ω) := by
  obtain ⟨A, hA, hAm, hAu⟩ := exists_memBV_indicator_superlevel hu ht hP
  have e : essentialBoundary μ {y | t < u y} = essentialBoundary μ A := by
    rcases hA with rfl | rfl
    · rfl
    · exact (essentialBoundary_compl _).symm
  rw [e]
  refine ((isSigmaFiniteSet_of_measure_lt_top
    (hausdorffMeasure_reducedBoundary_lt_top hn hAm hAu)).union
      (isSigmaFiniteSet_of_measure_lt_top ((hausdorffMeasure_essentialBoundary_diff_reducedBoundary
        hn hAm hAu).trans_lt ENNReal.zero_lt_top))).mono fun x hx ↦ ?_
  by_cases h : x ∈ reducedBoundary μ Ω A
  · exact .inl h
  · exact .inr ⟨hx, h⟩

/-- The perimeter measure of a superlevel set vanishes on every set whose intersection with the
essential boundary is `μH[n - 1]`-null. -/
theorem perimeterMeasure_superlevel_eq_zero (hn : 2 ≤ finrank ℝ E)
    (hu : MemLp u 1 (μ.restrict Ω)) (ht : t ≠ 0) (hP : perimeter μ Ω {y | t < u y} < ⊤) {S : Set E}
    (hS : μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ essentialBoundary μ {y | t < u y}) = 0) :
    perimeterMeasure μ Ω {y | t < u y} S = 0 := by
  obtain ⟨A, hA, hAm, hAu⟩ := exists_memBV_indicator_superlevel hu ht hP
  have hN := nullMeasurableSet_superlevel hu.aestronglyMeasurable t
  have e : essentialBoundary μ {y | t < u y} = essentialBoundary μ A ∧
      perimeterMeasure μ Ω {y | t < u y} = perimeterMeasure μ Ω A := by
    rcases hA with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨(essentialBoundary_compl _).symm, (perimeterMeasure_compl_set hN hP).symm⟩
  rw [e.1] at hS
  rw [e.2]
  have h1 : perimeterMeasure μ Ω A (S ∩ essentialBoundary μ A) = 0 :=
    hAu.variationMeasure_absolutelyContinuous_hausdorffMeasure hn hS
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null h1 (perimeterMeasure_compl_reducedBoundary hAu))
  by_cases h : x ∈ reducedBoundary μ Ω A
  · exact .inl ⟨hx, reducedBoundary_subset_essentialBoundary hn hAm hAu h⟩
  · exact .inr h

end Superlevel

/-! ### Functions of bounded variation -/

section Function

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {u : E → F}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ F] in
/-- Profiles of a function give profiles of its components. -/
theorem HasProfile.inner_left {w : E → F} (h : HasProfile μ u x w) (e : F) :
    HasProfile μ (fun y ↦ ⟪e, u y⟫) x fun z ↦ ⟪e, w z⟫ :=
  h.comp_lipschitzWith (innerSL ℝ e).lipschitzWith

/-- **The jump set of a function of bounded variation is `σ`-finite** with respect to the
`(n-1)`-dimensional Hausdorff measure. -/
theorem MemBV.isSigmaFiniteSet_jumpSet (hn : 2 ≤ finrank ℝ E) (hu : MemBV μ Ω u) :
    IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (jumpSet μ u ∩ Ω) := by
  have hΩ := Ω.isOpen.measurableSet
  let b := stdOrthonormalBasis ℝ F
  let v : Fin (finrank ℝ F) → E → ℝ := fun i y ↦ ⟪b i, (Ω : Set E).indicator u y⟫
  have hum : AEStronglyMeasurable ((Ω : Set E).indicator u) μ :=
    (aestronglyMeasurable_indicator_iff hΩ).2 hu.1.aestronglyMeasurable
  have hvm (i) : AEStronglyMeasurable (v i) μ := aestronglyMeasurable_const.inner hum
  have hv (i) : MemBV μ Ω (v i) := by
    refine (hu.clm_comp (innerSL ℝ (b i))).congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ] with y hy
    simp only [v, indicator_of_mem hy, innerSL_apply_apply]
  -- countably many good levels
  have hT (i) : ∃ T ⊆ {t : ℝ | t ≠ 0 ∧ perimeter μ Ω {y | t < v i y} < ⊤},
      T.Countable ∧ Dense T := by
    refine Dense.exists_countable_dense_subset (Measure.dense_of_ae (μ := volume) ?_)
    filter_upwards [(hv i).ae_perimeter_superlevel_lt_top, Measure.ae_ne volume (0 : ℝ)]
      with t h1 h2 using ⟨h2, h1⟩
  choose T hTs hTc hTd using hT
  have hc (i) : Countable (T i) := (hTc i).to_subtype
  refine (IsSigmaFiniteSet.iUnion fun i ↦ IsSigmaFiniteSet.iUnion fun t : T i ↦
    isSigmaFiniteSet_essentialBoundary_superlevel hn (hv i).1
      (hTs i t.property).1 (hTs i t.property).2).mono ?_
  rintro x ⟨hx, hxΩ⟩
  obtain ⟨p, q, ν, hν, hpq, hp⟩ := (mem_jumpSet_congr (indicator_eventuallyEq hxΩ)).2 hx
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, p⟫ ≠ ⟪b i, q⟫ := by
    by_contra! h
    exact hpq (b.repr.injective (by ext i; simpa [b.repr_apply_apply] using h i))
  have hj : HasApproxJump μ (v i) x ⟪b i, p⟫ ⟪b i, q⟫ ν := by
    refine ⟨hν, hi, ?_⟩
    have h1 := hp.inner_left (b i)
    have h2 : (fun z ↦ ⟪b i, stepProfile ν p q z⟫) = stepProfile ν ⟪b i, p⟫ ⟪b i, q⟫ := by
      funext z
      simp only [stepProfile]
      split_ifs <;> rfl
    rwa [h2] at h1
  obtain ⟨t, htT, ht⟩ : ∃ t ∈ T i,
      (⟪b i, p⟫ < t ∧ t < ⟪b i, q⟫) ∨ (⟪b i, q⟫ < t ∧ t < ⟪b i, p⟫) := by
    rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨t, h1, h2⟩ := (hTd i).exists_between h
      exact ⟨t, h1, .inl h2⟩
    · obtain ⟨t, h1, h2⟩ := (hTd i).exists_between h
      exact ⟨t, h1, .inr h2⟩
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨t, htT⟩, hj.mem_essentialBoundary (hvm i) ht, hxΩ⟩⟩

/-- For a real `BV` function, `|Du|` vanishes on `σ`-finite Borel sets of points at which `u` has an
approximate limit. -/
private theorem variationMeasure_eq_zero_of_hasApproxLimit {v : E → ℝ} (hn : 2 ≤ finrank ℝ E)
    (hv : MemBV μ Ω v) (hvm : AEStronglyMeasurable v μ) {S : Set E} (hS : MeasurableSet S)
    (hσ : IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)] S)
    (hl : ∀ x ∈ S, ∃ a, HasApproxLimit μ v x a) : variationMeasure μ Ω v S = 0 := by
  set m : Measure E := μH[((finrank ℝ E - 1 : ℕ) : ℝ)] with hm
  let A : ℝ → Set E := fun t ↦ S ∩ {x | meanOsc μ v x (fun _ ↦ t) = 0}
  have hA (t : ℝ) : MeasurableSet (A t) :=
    hS.inter (measurable_meanOsc hvm stronglyMeasurable_const (measurableSet_singleton 0))
  have hAd : Pairwise (Function.onFun Disjoint A) := fun s t hst ↦ disjoint_left.2 fun x h1 h2 ↦
    hst (HasApproxLimit.unique hvm (hasProfile_iff_meanOsc.2 h1.2) (hasProfile_iff_meanOsc.2 h2.2))
  have hcount : {t : ℝ | 0 < m (A t)}.Countable := by
    obtain ⟨s, hs, hSs⟩ := hσ
    refine (countable_iUnion fun i ↦ ?_).mono (s₁ := {t : ℝ | 0 < m (A t)})
      (s₂ := ⋃ i, {t : ℝ | 0 < m.restrict (toMeasurable m (s i)) (A t)}) fun t ht ↦ ?_
    · have : IsFiniteMeasure (m.restrict (toMeasurable m (s i))) :=
        ⟨by rw [Measure.restrict_apply_univ, measure_toMeasurable]; exact hs i⟩
      exact Measure.countable_meas_pos_of_disjoint_iUnion hA hAd
    · by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt, nonpos_iff_eq_zero] at h
      refine (ne_of_gt ht) (measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun i ↦
        (Measure.restrict_apply (hA t)).symm.trans (h i)))
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hSs hx.1)
      exact mem_iUnion.2 ⟨i, hx, subset_toMeasurable m _ hi⟩
  refine hv.variationMeasure_eq_zero_of_forall hS ?_
  filter_upwards [hv.ae_perimeter_superlevel_lt_top, Measure.ae_ne volume (0 : ℝ),
    hcount.ae_notMem volume] with t h1 h2 h3
  refine perimeterMeasure_superlevel_eq_zero hn hv.1 h2 h1 (measure_mono_null (t := A t) ?_ ?_)
  · rintro x ⟨hxS, hx⟩
    obtain ⟨a, ha⟩ := hl x hxS
    have h4 := ha.eq_of_mem_essentialBoundary hvm hx
    exact ⟨hxS, hasProfile_iff_meanOsc.1 (h4 ▸ ha)⟩
  · exact nonpos_iff_eq_zero.1 (not_lt.1 h3)

/-- **The gradient of a function of bounded variation does not charge small sets of approximate
continuity**: `|Du|(S) = 0` for every Borel set `S` which is `σ`-finite for the `(n-1)`-dimensional
Hausdorff measure and does not meet the approximate discontinuity set of `u`. -/
theorem MemBV.variationMeasure_eq_zero_of_isSigmaFiniteSet (hn : 2 ≤ finrank ℝ E)
    (hu : MemBV μ Ω u) {S : Set E} (hS : MeasurableSet S)
    (hσ : IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)] S)
    (hd : Disjoint S (approxDiscontinuitySet μ u ∩ Ω)) : variationMeasure μ Ω u S = 0 := by
  have hΩ := Ω.isOpen.measurableSet
  let b := stdOrthonormalBasis ℝ F
  let u' := (Ω : Set E).indicator u
  have e : u =ᵐ[μ.restrict Ω] u' := by
    filter_upwards [ae_restrict_mem hΩ] with y hy
    exact (indicator_of_mem hy _).symm
  have hu' : MemBV μ Ω u' := hu.congr_ae e
  have hum : AEStronglyMeasurable u' μ :=
    (aestronglyMeasurable_indicator_iff hΩ).2 hu.1.aestronglyMeasurable
  have h0 : variationMeasure μ Ω u' (S ∩ Ω) = 0 := by
    refine le_antisymm ((hu'.variationMeasure_le_sum_inner b (S ∩ Ω)).trans (le_of_eq ?_)) zero_le
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ variationMeasure_eq_zero_of_hasApproxLimit hn
      (hu'.clm_comp (innerSL ℝ (b i))) (aestronglyMeasurable_const.inner hum) (hS.inter hΩ)
        (hσ.mono inter_subset_left) fun x hx ↦ ?_
    have h1 : x ∉ approxDiscontinuitySet μ u' := fun h ↦ disjoint_left.1 hd hx.1
      ⟨(mem_approxDiscontinuitySet_congr (indicator_eventuallyEq hx.2)).1 h, hx.2⟩
    obtain ⟨a, ha⟩ : ∃ a, HasApproxLimit μ u' x a := not_not.1 h1
    exact ⟨⟪b i, a⟫, HasProfile.inner_left ha (b i)⟩
  rw [variationMeasure_congr_ae e]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null h0 (variationMeasure_compl (μ := μ) (Ω := Ω) (u := u')))
  by_cases h : x ∈ (Ω : Set E)
  · exact .inl ⟨hx, h⟩
  · exact .inr h

/-- **The Cantor part does not charge `σ`-finite sets**, up to the points of `S_u \ J_u`. -/
theorem MemBV.cantorVariation_eq_zero_of_isSigmaFiniteSet (hn : 2 ≤ finrank ℝ E)
    (hu : MemBV μ Ω u) {S : Set E} (hS : MeasurableSet S)
    (hσ : IsSigmaFiniteSet μH[((finrank ℝ E - 1 : ℕ) : ℝ)] S)
    (hd : Disjoint S ((approxDiscontinuitySet μ u ∩ Ω) \ jumpSet μ u)) :
    cantorVariation μ Ω u S = 0 := by
  have hJ := measurableSet_jumpSet_inter hu.1.aestronglyMeasurable
  rw [cantorVariation, Measure.restrict_apply hS]
  refine le_antisymm ((Measure.singularPart_le _ _ _).trans (le_of_eq ?_)) zero_le
  refine hu.variationMeasure_eq_zero_of_isSigmaFiniteSet hn (hS.inter hJ.compl)
    (hσ.mono inter_subset_left) (disjoint_left.2 fun x h1 h2 ↦ ?_)
  exact disjoint_left.1 hd h1.1 ⟨h2, fun h ↦ h1.2 ⟨h, h2.2⟩⟩

end Function

end PDEResLib
