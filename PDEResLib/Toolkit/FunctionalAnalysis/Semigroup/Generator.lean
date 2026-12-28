import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.ClosedOperatorIntegral
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Contraction.SemigroupGenerator
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The generator of a `C₀`-semigroup

For a `C₀`-semigroup `T` on `X`, the **generator** is the unbounded operator

* `D(A) = {x : lim_{h ↓ 0} h⁻¹ (T h x − x) exists}`,
* `A x = lim_{h ↓ 0} h⁻¹ (T h x − x)`,

packaged as a Mathlib partial linear map `T.generator : X →ₗ.[𝕜] X`.

`X` carries both a `𝕜`-structure (for the operators) and an `ℝ`-structure (for derivatives and
Bochner integrals in `t`), compatible through `IsScalarTower ℝ 𝕜 X`. For `𝕜 = ℂ` this is
automatic (`NormedSpace.complexToReal`); for `𝕜 = ℝ` take the same instance twice.

## Main statements

* `apply_mem_domain`, `generator_apply_apply`: `T t D(A) ⊆ D(A)` and `A T t = T t A` on `D(A)`;
* `hasDerivWithinAt_apply`, `hasDerivAt_apply`: `d/dt T t x = T t A x` for `x ∈ D(A)`;
* `sub_eq_integral`: `T t x − x = ∫₀ᵗ T s A x ds` for `x ∈ D(A)`;
* `integral_mem_domain`, `generator_integral`: `∫₀ᵗ T s x ds ∈ D(A)` and
  `A ∫₀ᵗ T s x ds = T t x − x` for every `x`;
* `dense_domain`: `D(A)` is dense;
* `isClosed_generator`: `A` is closed.

These generalise the contraction-semigroup results in
`Toolkit/FunctionalAnalysis/Semigroup/Contraction/SemigroupGenerator.lean`; the bridge
`ofContraction_generator_domain` identifies the two domains.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X]

variable (T : C0Semigroup 𝕜 X)

/-- `T.HasGenAt x y`: the difference quotients `h⁻¹ (T h x − x)` tend to `y` as `h ↓ 0`. -/
def HasGenAt (x y : X) : Prop :=
  Tendsto (fun h : ℝ ↦ h⁻¹ • (T h x - x)) (𝓝[>] 0) (𝓝 y)

namespace HasGenAt

variable {T}

omit [IsScalarTower ℝ 𝕜 X] in
/-- If the infinitesimal generator takes `x` to `y` and the infinitesimal generator takes `x` to
`y'`, then `y` equals `y'`. -/
theorem unique {x y y' : X} (h : T.HasGenAt x y) (h' : T.HasGenAt x y') : y = y' :=
  tendsto_nhds_unique h h'

omit [IsScalarTower ℝ 𝕜 X] in
/-- The infinitesimal generator takes `0` to `0`. -/
theorem zero : T.HasGenAt 0 0 := by
  have : (fun h : ℝ ↦ h⁻¹ • (T h 0 - 0)) = fun _ ↦ 0 := by funext h; simp
  unfold HasGenAt; rw [this]; exact tendsto_const_nhds

omit [IsScalarTower ℝ 𝕜 X] in
/-- If the infinitesimal generator takes `x` to `y` and the infinitesimal generator takes `x'` to
`y'`, then the infinitesimal generator takes `x + x'` to `y + y'`. -/
theorem add {x y x' y' : X} (h : T.HasGenAt x y) (h' : T.HasGenAt x' y') :
    T.HasGenAt (x + x') (y + y') := by
  refine (Filter.Tendsto.add h h').congr fun r ↦ ?_
  simp only [_root_.map_add, smul_sub, smul_add]
  abel

/-- If the infinitesimal generator takes `x` to `y`, then the infinitesimal generator takes `c •
x` to `c • y`. -/
theorem smul {x y : X} (c : 𝕜) (h : T.HasGenAt x y) : T.HasGenAt (c • x) (c • y) := by
  refine (h.const_smul c).congr fun r ↦ ?_
  simp only [_root_.map_smul, smul_sub, smul_comm r⁻¹ c]

end HasGenAt

/-- The domain `D(A)` of the generator. -/
def generatorDomain : Submodule 𝕜 X where
  carrier := {x | ∃ y, T.HasGenAt x y}
  zero_mem' := ⟨0, HasGenAt.zero⟩
  add_mem' := fun ⟨y, hy⟩ ⟨y', hy'⟩ ↦ ⟨y + y', hy.add hy'⟩
  smul_mem' := fun c _ ⟨y, hy⟩ ↦ ⟨c • y, hy.smul c⟩

/-- If `x ∈ T.generatorDomain`, then the infinitesimal generator takes `x` to `limUnder (𝓝[>] (0 :
ℝ)) (fun h : ℝ ↦ h⁻¹ • (T h x - x))`. -/
private theorem hasGenAt_limUnder {x : X} (hx : x ∈ T.generatorDomain) :
    T.HasGenAt x (limUnder (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ h⁻¹ • (T h x - x))) :=
  tendsto_nhds_limUnder hx

/-- The **generator** `A` of `T`, a partial linear map with domain `T.generatorDomain`. -/
def generator : X →ₗ.[𝕜] X where
  domain := T.generatorDomain
  toFun :=
    { toFun := fun x ↦ limUnder (𝓝[>] (0 : ℝ)) (fun h : ℝ ↦ h⁻¹ • (T h (x : X) - x))
      map_add' := fun x x' ↦
        ((hasGenAt_limUnder T (x + x').2).unique
          ((hasGenAt_limUnder T x.2).add (hasGenAt_limUnder T x'.2)))
      map_smul' := fun c x ↦
        ((hasGenAt_limUnder T (c • x).2).unique ((hasGenAt_limUnder T x.2).smul c)) }

/-- `T.generator.domain` equals `T.generatorDomain`. -/
@[simp] theorem generator_domain : T.generator.domain = T.generatorDomain := rfl

/-- `x` belongs to `T.generator.domain` if and only if there exists `y` such that the
infinitesimal generator takes `x` to `y`. -/
theorem mem_domain_iff {x : X} : x ∈ T.generator.domain ↔ ∃ y, T.HasGenAt x y := Iff.rfl

/-- If the infinitesimal generator takes `x` to `y`, then `x` belongs to `T.generator.domain`. -/
theorem mem_domain_of_hasGenAt {x y : X} (h : T.HasGenAt x y) : x ∈ T.generator.domain :=
  ⟨y, h⟩

/-- The infinitesimal generator takes `x` to `T.generator x`. -/
theorem hasGenAt_generator (x : T.generator.domain) : T.HasGenAt x (T.generator x) :=
  hasGenAt_limUnder T x.2

/-- If `x ∈ T.generator.domain` and the infinitesimal generator takes `x` to `y`, then
`T.generator ⟨x, hx⟩` equals `y`. -/
theorem generator_eq_of_hasGenAt {x y : X} (hx : x ∈ T.generator.domain) (h : T.HasGenAt x y) :
    T.generator ⟨x, hx⟩ = y :=
  (T.hasGenAt_generator ⟨x, hx⟩).unique h

/-- `HasGenAt` is preserved by `T t`. -/
theorem HasGenAt.apply {x y : X} (h : T.HasGenAt x y) {t : ℝ} (ht : 0 ≤ t) :
    T.HasGenAt (T t x) (T t y) := by
  have hc : Tendsto (fun r : ℝ ↦ T t (r⁻¹ • (T r x - x))) (𝓝[>] 0) (𝓝 (T t y)) :=
    ((T t).continuous.tendsto y).comp h
  refine hc.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  have hr' : 0 ≤ r := le_of_lt hr
  show T t (r⁻¹ • (T r x - x)) = r⁻¹ • (T r (T t x) - T t x)
  rw [ContinuousLinearMap.map_smul_of_tower, _root_.map_sub, ← map_add_apply T ht hr',
    ← map_add_apply T hr' ht, add_comm t r]

/-- If `x ∈ T.generator.domain` and `0 ≤ t`, then `T t x` belongs to `T.generator.domain`. -/
theorem apply_mem_domain {x : X} (hx : x ∈ T.generator.domain) {t : ℝ} (ht : 0 ≤ t) :
    T t x ∈ T.generator.domain :=
  let ⟨y, hy⟩ := hx
  ⟨T t y, hy.apply T ht⟩

/-- `A T t x = T t A x` for `x ∈ D(A)`. -/
theorem generator_apply_apply (x : T.generator.domain) {t : ℝ} (ht : 0 ≤ t) :
    T.generator ⟨T t x, T.apply_mem_domain x.2 ht⟩ = T t (T.generator x) :=
  T.generator_eq_of_hasGenAt _ ((T.hasGenAt_generator x).apply T ht)

/-- Right derivative of `s ↦ T s x` at `t ≥ 0`. -/
theorem hasDerivWithinAt_Ioi_apply {x y : X} (h : T.HasGenAt x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ T s x) (T t y) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hsub : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun s hs ↦ mem_Ioi.2 (sub_pos.2 hs))
    exact ((continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)).mono_left
      nhdsWithin_le_nhds
  refine ((h.apply T ht).comp hsub).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  simp only [Function.comp, slope_def_module]
  congr 2
  have h1 := T.map_add_apply (sub_nonneg.2 (le_of_lt hs)) ht x
  rw [sub_add_cancel] at h1
  exact h1.symm

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- If `0 ≤ a` and `0 ≤ b`, then the map `fun s ↦ T s x` is integrable between `a` and `b` with
respect to `volume`. -/
theorem intervalIntegrable_apply {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : X) :
    IntervalIntegrable (fun s ↦ T s x) volume a b :=
  ((T.continuousOn_apply x).mono fun _ (hs : _ ∈ uIcc a b) ↦ (le_min ha hb).trans hs.1).intervalIntegrable

variable [CompleteSpace X]

/-- Left derivative of `s ↦ T s x` at `t > 0`. -/
private theorem hasDerivWithinAt_Iio_apply {x y : X} (h : T.HasGenAt x y) {t : ℝ}
    (ht : 0 < t) : HasDerivWithinAt (fun s ↦ T s x) (T t y) (Iio t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
  have hq : Tendsto (fun s : ℝ ↦ (t - s)⁻¹ • (T (t - s) x - x)) (𝓝[<] t) (𝓝 y) := by
    have hsub : Tendsto (fun s : ℝ ↦ t - s) (𝓝[<] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun s hs ↦ mem_Ioi.2 (sub_pos.2 hs))
      exact ((continuous_const.sub continuous_id).tendsto' t 0 (sub_self t)).mono_left
        nhdsWithin_le_nhds
    exact h.comp hsub
  have hpair : Tendsto (fun s : ℝ ↦ (s, (t - s)⁻¹ • (T (t - s) x - x))) (𝓝[<] t)
      (𝓝[Ici 0 ×ˢ univ] (t, y)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hq) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact ⟨le_of_lt hs.1, trivial⟩
  have hcont := (T.continuousOn_uncurry (t, y) ⟨le_of_lt ht, trivial⟩).tendsto.comp hpair
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  simp only [Function.comp, slope_def_module]
  have h1 := T.map_add_apply (le_of_lt hs.1) (sub_nonneg.2 hs.2.le) x
  rw [add_sub_cancel] at h1
  rw [ContinuousLinearMap.map_smul_of_tower, _root_.map_sub, ← h1,
    show s - t = -(t - s) by ring, inv_neg, neg_smul, smul_sub, smul_sub]
  abel

/-- If `0 < t`, then the derivative of `fun s ↦ T s x` at `t` is `T t (T.generator x)`. -/
theorem hasDerivAt_apply (x : T.generator.domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ T s x) (T t (T.generator x)) t := by
  have hr := T.hasDerivWithinAt_Ioi_apply (T.hasGenAt_generator x) ht.le
  have hl := T.hasDerivWithinAt_Iio_apply (T.hasGenAt_generator x) ht
  rw [hasDerivWithinAt_Ioi_iff_Ici] at hr
  rw [hasDerivWithinAt_Iio_iff_Iic] at hl
  have := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- `d/dt T t x = T t A x` on `[0, ∞)` (one-sided at `t = 0`). -/
theorem hasDerivWithinAt_apply (x : T.generator.domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ T s x) (T t (T.generator x)) (Ici 0) t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have := T.hasDerivWithinAt_Ioi_apply (T.hasGenAt_generator x) le_rfl
    rwa [hasDerivWithinAt_Ioi_iff_Ici] at this
  · exact (T.hasDerivAt_apply x hpos).hasDerivWithinAt

/-- If `0 ≤ t`, then `T t x - x` is the integral `∫ s in (0 : ℝ)..t, T s (T.generator x)`. -/
theorem sub_eq_integral (x : T.generator.domain) {t : ℝ} (ht : 0 ≤ t) :
    T t x - x = ∫ s in (0 : ℝ)..t, T s (T.generator x) := by
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun s ↦ T s x)
    (f' := fun s ↦ T s (T.generator x)) (a := 0) (b := t)
    ((T.continuousOn_apply x).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
    (fun s hs ↦ T.hasDerivWithinAt_Ioi_apply (T.hasGenAt_generator x)
      (le_of_lt (by simpa [ht] using hs.1)))
    (T.intervalIntegrable_apply le_rfl ht _)
  rw [this, T.map_zero_apply]

omit [IsScalarTower ℝ 𝕜 X] in
/-- Averages `h⁻¹ ∫_t^{t+h} T s x ds → T t x` as `h ↓ 0`. -/
private theorem tendsto_avg (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in t..t + h, T s x) (𝓝[>] 0) (𝓝 (T t x)) := by
  have hd : HasDerivWithinAt (fun r : ℝ ↦ ∫ s in t..r, T s x) (T t x) (Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
      (T.intervalIntegrable_apply ht ht x)
      (((T.continuousOn_apply x).mono fun s hs ↦ ht.trans (le_of_lt hs)
        ).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t)
      ((T.continuousOn_apply x t ht).mono fun s hs ↦ ht.trans (le_of_lt hs))
  have hd' := hd.mono Ioi_subset_Ici_self
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd'
  have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun h hh ↦ mem_Ioi.2 (lt_add_of_pos_right t hh))
    exact ((continuous_const.add continuous_id).tendsto' 0 t (add_zero t)).mono_left
      nhdsWithin_le_nhds
  refine (hd'.comp hadd).congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
  simp [slope_def_module, intervalIntegral.integral_same]

omit [IsScalarTower ℝ 𝕜 X] in
/-- If `0 ≤ t`, then the infinitesimal generator takes `(∫ s in (0 : ℝ)..t, T s x)` to `T t x -
x`. -/
private theorem hasGenAt_integral (x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.HasGenAt (∫ s in (0 : ℝ)..t, T s x) (T t x - x) := by
  have h1 := T.tendsto_avg x ht
  have h0 := T.tendsto_avg x le_rfl
  rw [T.map_zero_apply] at h0
  refine (h1.sub h0).congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  have hh0 : 0 ≤ h := le_of_lt hh
  have hcomm : T h (∫ s in (0 : ℝ)..t, T s x) = ∫ s in h..t + h, T s x := by
    rw [← (T h).intervalIntegral_comp_comm (T.intervalIntegrable_apply le_rfl ht x)]
    have : ∫ s in (0 : ℝ)..t, T h (T s x) = ∫ s in (0 : ℝ)..t, T (s + h) x := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [add_comm, T.map_add_apply hh0 hs.1]
    rw [this, intervalIntegral.integral_comp_add_right (fun s ↦ T s x), zero_add]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (T.intervalIntegrable_apply le_rfl hh0 x)
    (T.intervalIntegrable_apply (a := h) (b := t + h) hh0 (by linarith) x)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (T.intervalIntegrable_apply le_rfl ht x)
    (T.intervalIntegrable_apply (a := t) (b := t + h) ht (by linarith) x)
  show h⁻¹ • (∫ s in t..t + h, T s x) - h⁻¹ • (∫ s in (0 : ℝ)..0 + h, T s x) =
    h⁻¹ • (T h (∫ s in (0 : ℝ)..t, T s x) - ∫ s in (0 : ℝ)..t, T s x)
  rw [hcomm, zero_add, ← smul_sub]
  congr 1
  have e1 : ∫ s in h..t + h, T s x =
      (∫ s in (0 : ℝ)..t + h, T s x) - ∫ s in (0 : ℝ)..h, T s x := by
    rw [← hadj1]; abel
  have e2 : ∫ s in t..t + h, T s x =
      (∫ s in (0 : ℝ)..t + h, T s x) - ∫ s in (0 : ℝ)..t, T s x := by
    rw [← hadj2]; abel
  rw [e1, e2]; abel

/-- If `0 ≤ t`, then `(∫ s in (0 : ℝ)..t, T s x)` belongs to `T.generator.domain`. -/
theorem integral_mem_domain (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, T s x) ∈ T.generator.domain :=
  T.mem_domain_of_hasGenAt (T.hasGenAt_integral x ht)

/-- If `0 ≤ t`, then `T.generator ⟨∫ s in (0 : ℝ)..t, T s x, T.integral_mem_domain x ht⟩` equals
`T t x - x`. -/
theorem generator_integral (x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.generator ⟨∫ s in (0 : ℝ)..t, T s x, T.integral_mem_domain x ht⟩ = T t x - x :=
  T.generator_eq_of_hasGenAt _ (T.hasGenAt_integral x ht)

/-- The domain of the generator is dense. -/
theorem dense_domain : Dense (T.generator.domain : Set X) := by
  intro x
  have h0 := T.tendsto_avg x le_rfl
  rw [T.map_zero_apply] at h0
  refine mem_closure_of_tendsto h0 (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  show h⁻¹ • (∫ s in (0 : ℝ)..0 + h, T s x) ∈ T.generator.domain
  rw [zero_add, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact T.generator.domain.smul_mem _ (T.integral_mem_domain x (le_of_lt hh))

/-- The generator is a closed operator. -/
theorem isClosed_generator : T.generator.IsClosed := by
  have hint : ∀ t, 0 ≤ t → Continuous fun y : X ↦ ∫ s in (0 : ℝ)..t, T s y := by
    intro t ht
    have hc : Continuous fun q : X × ℝ ↦ T (max q.2 0) q.1 :=
      T.continuousOn_uncurry.comp_continuous
        ((continuous_snd.max continuous_const).prodMk continuous_fst)
        fun q ↦ ⟨mem_Ici.2 (le_max_right q.2 0), trivial⟩
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun y s ↦ T (max s 0) y) hc 0 t
    refine this.congr fun y ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp only [max_eq_left hs.1]
  show IsClosed (T.generator.graph : Set (X × X))
  refine isClosed_of_closure_subset fun q hq ↦ ?_
  have key : ∀ t, 0 ≤ t → T t q.1 - q.1 = ∫ s in (0 : ℝ)..t, T s q.2 := by
    intro t ht
    have hcl : IsClosed {p : X × X | T t p.1 - p.1 = ∫ s in (0 : ℝ)..t, T s p.2} :=
      isClosed_eq (((T t).continuous.comp continuous_fst).sub continuous_fst)
        ((hint t ht).comp continuous_snd)
    refine hcl.closure_subset_iff.2 (fun p hp ↦ ?_) hq
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hp
    show T t p.1 - p.1 = ∫ s in (0 : ℝ)..t, T s p.2
    rw [← hy1, ← hy2]
    exact T.sub_eq_integral y ht
  have hgen : T.HasGenAt q.1 q.2 := by
    have h0 := T.tendsto_avg q.2 le_rfl
    rw [T.map_zero_apply] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    show r⁻¹ • ∫ s in (0 : ℝ)..0 + r, T s q.2 = r⁻¹ • (T r q.1 - q.1)
    rw [zero_add, key r (le_of_lt hr)]
  exact (LinearPMap.mem_graph_iff _).2
    ⟨⟨q.1, T.mem_domain_of_hasGenAt hgen⟩, rfl, T.generator_eq_of_hasGenAt _ hgen⟩

end C0Semigroup

/-! ### Bridge to pde_ai's contraction-semigroup generator -/

namespace C0Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ofContraction_generator_domain {S : ℝ → X →L[ℝ] X}
    (hS : ContractionSemigroup.IsContractionSemigroup S) :
    ((ofContraction hS).generator.domain : Set X) = ContractionSemigroup.generatorDomain S :=
  rfl

end C0Semigroup
