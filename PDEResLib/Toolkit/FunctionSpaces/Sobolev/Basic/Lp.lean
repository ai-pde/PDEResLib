import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Average

/-!
# Auxiliary facts on `Lᵖ` norms

General facts on Mathlib's `Lᵖ` seminorm `MeasureTheory.eLpNorm`, real-valued `Lᵖ` norm
`MeasureTheory.lpNorm` and `Lᵖ` spaces, used throughout the Sobolev core. Nothing here involves
derivatives.

## Main definitions

* `PDEResLib.lpOfLE`: the identity of functions as a linear map `Lᵖ(ν) → Lᵖ(ν')` for `ν' ≤ ν`
  (`PDEResLib.coeFn_lpOfLE`).
* `PDEResLib.continuousLinearMapOfAEEq i j hj T hT`: a map `T : X → Y` between Banach spaces
  with continuous linear maps `i : X → Lᵖ(ν)`, `j : Y → L^q(ν)` (`j` injective) which is the
  identity on the underlying functions, as a continuous linear map (closed graph theorem). It
  builds the inclusions `WkpSpace.inclusionOfMemWkp` and `WspSpace.inclusionOfMemWsp`.

## Main results

* `PDEResLib.lpNorm_congr_ae`: `lpNorm` only depends on the a.e. class of the function.
* `PDEResLib.lpNorm_rpow_eq_integral`: `‖f‖ₚᵖ = ∫ ‖f‖ᵖ` for `0 < p < ∞`, and its extended form
  `PDEResLib.eLpNorm_rpow_toReal_eq_lintegral` (`‖f‖ₚᵖ = ∫⁻ ‖f‖ₑᵖ`);
  `PDEResLib.eLpNorm_le_iff_lintegral_rpow_le`: `‖f‖ₚ ≤ K` iff `∫⁻ ‖f‖ₑᵖ ≤ Kᵖ`.
* `PDEResLib.eLpNorm_two_sq`, `PDEResLib.lintegral_enorm_sq_eq_enorm_sq`,
  `PDEResLib.lintegral_enorm_sq_lt_top_of_memLp`: squared `L²` norms as lower integrals.
* `PDEResLib.eLpNorm_restrict_iUnion_le`: an `Lᵖ` bound on every set of an increasing sequence
  passes to the union (`p < ∞`).
* `PDEResLib.exists_isCompact_exhaustion_of_isOpen`: an open set is exhausted by compact sets
  `K m ⊆ interior (K (m + 1))`.
* `PDEResLib.eLpNorm_restrict_union_le`, `PDEResLib.eLpNorm_restrict_le_sum`: `Lᵖ` norms over
  finite unions are at most the sum of the norms over the pieces.
* `PDEResLib.eLpNorm_le_of_tendsto_eLpNorm_sub`: bounds in `L^q` pass to limits in `Lᵖ`.
* `PDEResLib.tendsto_eLpNorm_zero_of_dominated`: **dominated convergence in `Lᵖ`** (`p < ∞`,
  along a countably generated filter); `ENNReal.tendsto_zero_of_tendsto_rpow`.
* `PDEResLib.eLpNorm_le_of_norm_le_of_support_subset`: `‖f‖_{Lᵖ} ≤ ν(K)^{1/p} C` for `‖f‖ ≤ C`
  vanishing off `K`, and the superadditivity `PDEResLib.sum_eLpNorm_rpow_restrict_le` of
  `S ↦ ‖f‖_{Lᵖ(S)}ᵖ` over a.e.-disjoint pieces.
* `MeasureTheory.MemLp.integrableOn_of_subset`: a function in `Lᵖ(U)`, `p ≥ 1`, is integrable on
  every `K ⊆ U` of finite measure.
* `PDEResLib.enorm_setAverage_le`: `‖⨍_B g‖ₑ ≤ μ(B)⁻¹ ∫_B ‖g‖ₑ`, and Jensen's inequality
  `PDEResLib.enorm_setAverage_sub_rpow_le` (`‖⨍_S φ - v‖ᴾ ≤ μ(S)⁻¹ ∫_S ‖φ - v‖ᴾ`, `1 ≤ P`), with
  the constant-first form `PDEResLib.enorm_const_sub_setAverage_rpow_le`.
* `PDEResLib.eLpNorm_rpow_smul`: `‖w^{1/p} g‖_{Lᵖ(μ)} = ‖g‖_{Lᵖ(w μ)}` for an a.e.-measurable
  weight `w ≥ 0`, every `g` and `0 < p < ∞` (`w μ = μ.withDensity (ofReal ∘ w)`).
* `PDEResLib.eLpNorm_comp_add_sub_le`: `‖g(· + h) - g‖_{Lᵖ} ≤ 2 ‖g‖_{Lᵖ}` for a
  right-invariant measure (`1 ≤ p`).
* `PDEResLib.eLpNorm_const_mul_ennreal`: `‖c f‖_{Lᵖ} = c ‖f‖_{Lᵖ}` for `ℝ≥0∞`-valued `f`.
* `PDEResLib.eLpNorm_le_ofReal_mul_sum_of_ae_norm_le`: `‖f‖ ≤ M ∑ᵢ ‖gᵢ‖` a.e. gives
  `‖f‖_{Lᵖ} ≤ M ∑ᵢ ‖gᵢ‖_{Lᵖ}` (`1 ≤ p`).
* `PDEResLib.ae_eq_of_tendsto_of_ae_eq`: limits in `Lᵖ` and in `L^q` of a.e. equal sequences
  agree a.e.
* `PDEResLib.tendsto_integral_smul_of_tendsto_Lp`: pairings against a fixed function of
  `L^{p'}(ν)` are continuous on `Lᵖ(ν)`.
* `PDEResLib.norm_toLp_comp_le_of_injective`: restricting a point of a finite `ℓᵖ` product to
  some of its coordinates does not increase the norm.
* `PDEResLib.tsum_indicator_dyadic_le`: the dyadic intervals `(τ 2ᵏ, τ 2ᵏ⁺¹)` are disjoint, so
  `∑ₖ 1_{(τ2ᵏ, τ2ᵏ⁺¹)}(t) c ≤ c`.
* Exponents through their reciprocals (`1/∞ = 0`): `ENNReal.le_iff_toReal_inv_le`
  (`u ≤ v ↔ 1/v ≤ 1/u` for `1 ≤ u, v`), and for the exponent `(ofReal x)⁻¹`:
  `ENNReal.toReal_inv_inv_ofReal`, `ENNReal.one_le_inv_ofReal`.
-/

open MeasureTheory Filter Set Topology Function
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### The real-valued `Lᵖ` norm -/

section LpNorm

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {G : Type*} [NormedAddCommGroup G]
  {p : ℝ≥0∞}

/-- `‖f‖ₚᵖ = ∫ ‖f‖ᵖ` for an a.e. strongly measurable `f` and `0 < p < ∞`. -/
theorem lpNorm_rpow_eq_integral {f : α → G} (hf : AEStronglyMeasurable f ν) (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) : lpNorm f p ν ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp hf, Real.rpow_inv_rpow
    (integral_nonneg fun x ↦ by positivity) (ENNReal.toReal_ne_zero.2 ⟨hp₀, hp⟩)]

/-- The `Lᵖ` norm only depends on the a.e. class of the function. -/
theorem lpNorm_congr_ae {f g : α → G} (hfg : f =ᵐ[ν] g) : lpNorm f p ν = lpNorm g p ν := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hfg]

end LpNorm

/-! ### The `Lᵖ` seminorm as an integral -/

/-- `‖f‖_{Lᵖ(ν)}ᵖ = ∫ ‖f‖ᵖ dν` for an a.e. strongly measurable `f` and `0 < p < ∞`. -/
theorem eLpNorm_rpow_toReal_eq_lintegral {α ε : Type*} [MeasurableSpace α] [NormedAddCommGroup ε]
    {ν : Measure α} {f : α → ε} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f p ν ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]

/-- `‖f‖_{Lᵖ} ≤ K` iff `∫ ‖f‖ᵖ ≤ Kᵖ`, for `0 < p < ∞`. -/
theorem eLpNorm_le_iff_lintegral_rpow_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {f : α → F} (hf : AEStronglyMeasurable f ν)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {K : ℝ≥0∞} : eLpNorm f p ν ≤ K ↔
      ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν ≤ K ^ p.toReal := by
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, ← ENNReal.rpow_le_rpow_iff hP0,
    ← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]

/-! ### Squared `L²` norms as lower integrals -/

section L2

variable {α G : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G]

/-- `‖g‖²_{L²} = ∫ ‖g‖²` for an a.e. strongly measurable `g`. -/
theorem eLpNorm_two_sq {g : α → G} (hg : AEStronglyMeasurable g ν) : eLpNorm g 2 ν ^ 2 =
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
  simpa using eLpNorm_rpow_toReal_eq_lintegral (f := g) (ν := ν)
    (p := 2) two_ne_zero ENNReal.ofNat_ne_top hg

/-- The square of the `L²` norm as a lower integral. -/
theorem lintegral_enorm_sq_eq_enorm_sq (u : Lp G 2 ν) : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂ν = ‖u‖ₑ ^ 2 := by
  rw [Lp.eNorm_def,
    eLpNorm_two_sq (Lp.aestronglyMeasurable u)]

/-- The `L²` norm of `x ↦ ‖g x‖` as a lower integral is finite for `g ∈ L²`. -/
theorem lintegral_enorm_sq_lt_top_of_memLp {g : α → G} (hg : MemLp g 2 ν) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν < ⊤ := by
  rw [← eLpNorm_two_sq hg.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hg.eLpNorm_lt_top

end L2

/-! ### Monotone exhaustion -/

/-- **Compact exhaustion of an open set**: an open set `U` is the union of compact sets `K m`
with `K m ⊆ interior (K (m + 1))`. -/
theorem exists_isCompact_exhaustion_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) :
    ∃ K : ℕ → Set E, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ interior (K (m + 1))) ∧
      ⋃ m, K m = U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  refine ⟨fun m ↦ (↑) '' K m, fun m ↦ (K.isCompact m).image continuous_subtypeVal, fun m ↦ ?_, ?_⟩
  · exact (Set.image_mono (K.subset_interior_succ m)).trans
      (hU.isOpenMap_subtypeVal.image_interior_subset _)
  · rw [← Set.image_iUnion, K.iUnion_eq, Set.image_univ, Subtype.range_coe]

/-- **`Lᵖ` bounds pass to increasing unions** (`0 < p < ∞`): if `‖g‖_{Lᵖ(A k)} ≤ C` for an
increasing sequence of measurable sets `A k`, then `‖g‖_{Lᵖ(⋃ A k)} ≤ C`. -/
theorem eLpNorm_restrict_iUnion_le {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {A : ℕ → Set α}
    (hA : ∀ k, MeasurableSet (A k)) (hmono : Monotone A) {g : α → G} {C : ℝ≥0∞}
    (h : ∀ k, eLpNorm g p (ν.restrict (A k)) ≤ C) :
    eLpNorm g p (ν.restrict (⋃ k, A k)) ≤ C := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set w : α → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ ^ p.toReal
  -- `C = ∞` is trivial; otherwise `g` is measurable on each piece, hence on the union
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  have hgm : AEStronglyMeasurable g (ν.restrict (⋃ k, A k)) :=
    aestronglyMeasurable_iUnion_iff.2 fun k ↦ by
      by_contra hk
      have := h k
      rw [eLpNorm_of_not_aestronglyMeasurable hk] at this
      exact hC (top_le_iff.1 this)
  have hS : ∀ S, MeasurableSet S → S ⊆ ⋃ k, A k →
      eLpNorm g p (ν.restrict S) = (ν.withDensity w S) ^ (1 / p.toReal) := by
    intro S hS hSA
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hgm.mono_set hSA), withDensity_apply _ hS]
  rw [hS _ (MeasurableSet.iUnion hA) subset_rfl, hmono.measure_iUnion]
  have hk : ∀ k, ν.withDensity w (A k) ≤ C ^ p.toReal := fun k ↦ by
    have := h k
    rw [hS _ (hA k) (subset_iUnion A k)] at this
    calc ν.withDensity w (A k) = ((ν.withDensity w (A k)) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
      _ ≤ C ^ p.toReal := ENNReal.rpow_le_rpow this hq.le
  calc (⨆ k, ν.withDensity w (A k)) ^ (1 / p.toReal) ≤ (C ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (iSup_le hk) (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Convergence in the Lᵖ norm implies convergence of the extended norms. -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    {ι α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter ι}
    {F : ι → α → G} {g : α → G}
    (hg : MemLp g p ν)
    (hlim : Tendsto (fun i ↦ eLpNorm (F i - g) p ν) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) p ν) l (𝓝 (eLpNorm g p ν)) := by
  have hu : Tendsto (fun i ↦ eLpNorm (F i - g) p ν + eLpNorm g p ν) l
      (𝓝 (eLpNorm g p ν)) := by simpa using hlim.add_const (eLpNorm g p ν)
  have hl : Tendsto (fun i ↦ eLpNorm g p ν - eLpNorm (F i - g) p ν) l
      (𝓝 (eLpNorm g p ν)) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm g p ν)) hlim
      (Or.inl hg.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i ↦ ?_) fun i ↦ ?_
  · rw [tsub_le_iff_right, ← eLpNorm_congr_ae (ae_of_all ν (fun x ↦
      show (F i - (F i - g)) x = g x by simp))]
    exact eLpNorm_sub_le Fact.out
  · rw [← eLpNorm_congr_ae (ae_of_all ν (fun x ↦ show (F i - g + g) x = F i x by simp))]
    exact eLpNorm_add_le Fact.out

/-- **Bounds pass to limits in `Lᵖ`**: let `fₙ → g` in `Lᵖ(ν)`, `p ≠ 0`, and let `ν' ≪ ν`. If
`‖fₙ‖_{L^q(ν')} ≤ Bₙ` and `Bₙ → b`, then `‖g‖_{L^q(ν')} ≤ b` (Fatou along an a.e. convergent
subsequence). -/
theorem eLpNorm_le_of_tendsto_eLpNorm_sub {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν ν' : Measure α} (hν : ν' ≪ ν) {p q : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → G} {g : α → G}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν') (hg : AEStronglyMeasurable g ν')
    (h : Tendsto (fun n ↦ eLpNorm (f n - g) p ν) atTop (𝓝 0)) {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 b)) (hle : ∀ n, eLpNorm (f n) q ν' ≤ B n) :
    eLpNorm g q ν' ≤ b := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp h).exists_seq_tendsto_ae
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hf (ns n)) _ hg (hν.ae_le hae)).trans
    ((liminf_le_liminf (.of_forall fun n ↦ hle (ns n))).trans_eq
      (hB.comp hns.tendsto_atTop).liminf_eq)

/-! ### `L^q` norms over finite unions -/

section Union

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : Type*} [NormedAddCommGroup F]

/-- `‖f‖_{L^q(S ∪ T)} ≤ ‖f‖_{L^q(S)} + ‖f‖_{L^q(T)}` for `1 ≤ q`. -/
theorem eLpNorm_restrict_union_le (S T : Set α) (f : α → F) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f q (ν.restrict (S ∪ T)) ≤
      eLpNorm f q (ν.restrict S) +
        eLpNorm f q (ν.restrict T) := by
  by_cases hS : AEStronglyMeasurable f (ν.restrict S)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hS, top_add]
    exact le_top
  by_cases hT : AEStronglyMeasurable f (ν.restrict T)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hT, add_top]
    exact le_top
  have hST := aestronglyMeasurable_union_iff.2 ⟨hS, hT⟩
  rcases eq_or_ne q ⊤ with rfl | hqt
  · rw [eLpNorm_exponent_top hST, eLpNorm_exponent_top hS, eLpNorm_exponent_top hT]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩)
    · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν.restrict S)] with x hx
      exact hx.trans le_self_add
    · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν.restrict T)] with x hx
      exact hx.trans le_add_self
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hQ : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hST,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hS,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hT]
  calc (∫⁻ x in S ∪ T, ‖f x‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal)
      ≤ (∫⁻ x in S, ‖f x‖ₑ ^ q.toReal ∂ν + ∫⁻ x in T, ‖f x‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_union_le _ _ _) (by positivity)
    _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
        ((div_le_one (by linarith)).2 hQ)

/-- `‖f‖_{L^q(A)} ≤ ∑ᵢ ‖f‖_{L^q(Bᵢ)}` if `A ⊆ ⋃ᵢ Bᵢ` (a finite union), `1 ≤ q`. -/
theorem eLpNorm_restrict_le_sum {ι : Type*} (s : Finset ι) {A : Set α} (B : ι → Set α)
    (hAB : A ⊆ ⋃ i ∈ s, B i) (f : α → F) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f q (ν.restrict A) ≤
      ∑ i ∈ s, eLpNorm f q (ν.restrict (B i)) := by
  classical
  suffices H : ∀ s : Finset ι,
      eLpNorm f q (ν.restrict (⋃ i ∈ s, B i)) ≤
        ∑ i ∈ s, eLpNorm f q (ν.restrict (B i)) from
    (eLpNorm_mono_measure _ (Measure.restrict_mono hAB le_rfl)).trans (H s)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (eLpNorm_restrict_union_le _ _ f hq).trans (add_le_add le_rfl ih)

end Union

/-! ### Dominated convergence in `Lᵖ` -/

section Dominated

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {G : Type*} [NormedAddCommGroup G]
  {p : ℝ≥0∞}

/-- **Dominated convergence in `Lᵖ`**, `p < ∞`: if `f i → 0` a.e. along a countably generated
filter and `‖f i‖ ≤ g` a.e. with `g ∈ Lᵖ`, then `‖f i‖_{Lᵖ} → 0`. -/
theorem tendsto_eLpNorm_zero_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → G} {g : α → ℝ} (hp : p ≠ ⊤) (hf : ∀ i, AEStronglyMeasurable (f i) ν)
    (hg : MemLp g p ν) (hfg : ∀ i, ∀ᵐ x ∂ν, ‖f i x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i ↦ f i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) p ν) l (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hzero : (fun i ↦ eLpNorm (f i) 0 ν) = fun _ ↦ 0 := by
      funext i
      exact eLpNorm_exponent_zero (hf i)
    rw [hzero]
    exact tendsto_const_nhds
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have key : Tendsto (fun i ↦ ∫⁻ x, ‖f i x‖ₑ ^ p.toReal ∂ν) l (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ ‖g x‖ₑ ^ p.toReal)
      (Eventually.of_forall fun i ↦ (hf i).eNorm.pow_const _)
      (Eventually.of_forall fun i ↦ (hfg i).mono fun x hx ↦ ?_)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hg.eLpNorm_lt_top).ne
      (hlim.mono fun x hx ↦ ?_)
    · refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
    · have := (hx.eNorm.ennrpow_const p.toReal)
      rwa [eNorm_zero, ENNReal.zero_rpow_of_pos hq] at this
  rw [lintegral_zero] at key
  have := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp key
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at this
  refine this.congr fun i ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf i)]
  rfl

/-- **Tails in `Lᵖ` vanish**, `p < ∞`: if `g ∈ Lᵖ` and almost every point eventually leaves the
measurable sets `A i`, along a countably generated filter, then `‖1_{A i} g‖_{Lᵖ} → 0`. -/
theorem tendsto_eLpNorm_indicator_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {A : ι → Set α} {g : α → G} (hg : MemLp g p ν) (hp : p ≠ ⊤) (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ᵐ x ∂ν, ∀ᶠ i in l, x ∉ A i) :
    Tendsto (fun i ↦ eLpNorm ((A i).indicator g) p ν) l (𝓝 0) :=
  tendsto_eLpNorm_zero_of_dominated hp (fun i ↦ hg.aestronglyMeasurable.indicator (hA i)) hg.norm
    (fun _ ↦ .of_forall fun x ↦ norm_indicator_le_norm_self g x)
    (h.mono fun _ hx ↦ tendsto_const_nhds.congr'
      (hx.mono fun _ hi ↦ (indicator_of_notMem hi g).symm))

/-- `a i ^ q → 0` implies `a i → 0` in `[0, ∞]`, for `q > 0`. -/
theorem _root_.ENNReal.tendsto_zero_of_tendsto_rpow {ι : Type*} {l : Filter ι} {a : ι → ℝ≥0∞}
    {q : ℝ} (hq : 0 < q) (h : Tendsto (fun i ↦ a i ^ q) l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  have := (ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto 0 |>.comp h
  simpa [Function.comp_def, ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] using this

/-- Uniform convergence of functions vanishing off a common compact set implies convergence in
`Lᵖ`, `p < ∞`. -/
theorem tendsto_eLpNorm_sub_of_tendstoUniformly [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] [IsFiniteMeasureOnCompacts ν]
    (hp : p ≠ ⊤) {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {u : ι → α → G} {f : α → G} (hu : ∀ i, AEStronglyMeasurable (u i) ν) {K : Set α}
    (hK : IsCompact K) (huK : ∀ i, ∀ x ∉ K, u i x = 0) (h : TendstoUniformly u f l) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ u i x - f x) p ν) l (𝓝 0) := by
  have hfK (x : α) (hx : x ∉ K) : f x = 0 := tendsto_nhds_unique (h.tendsto_at x)
    (tendsto_const_nhds.congr fun i ↦ (huK i x hx).symm)
  have hC : ν K ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨c, hc, hcε⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c * ν K ^ (1 / p.toReal) ≤ ε := by
    have h0 : Tendsto (fun c : ℝ ↦ ENNReal.ofReal c * ν K ^ (1 / p.toReal)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (.inr hC)
    exact (eventually_mem_nhdsWithin.and (ENNReal.tendsto_nhds_zero.1 h0 ε hε)).exists
  filter_upwards [Metric.tendstoUniformly_iff.1 h c hc] with i hi
  exact (eLpNorm_sub_le_of_dist_bdd ν hp hK.measurableSet.nullMeasurableSet hc.le
    ((hu i).sub (aestronglyMeasurable_of_tendsto_ae l hu (ae_of_all _ fun x ↦ h.tendsto_at x)))
    (fun x ↦ (dist_comm _ _).trans_le (hi x).le)
    (Function.support_subset_iff'.2 (huK i)) (Function.support_subset_iff'.2 hfK)).trans hcε

end Dominated

/-! ### Bounded functions and pieces -/

section Pieces

variable {α ε : Type*} [MeasurableSpace α] [NormedAddCommGroup ε]

/-- `‖f‖_{Lᵖ(ν)} ≤ ν(K)^{1/p} C` when `‖f‖ ≤ C` a.e. and `f = 0` outside `K` (any set). -/
theorem eLpNorm_le_of_norm_le_of_support_subset {ν : Measure α} {f : α → ε}
    (hf : AEStronglyMeasurable f ν) {K : Set α}
    (hK : support f ⊆ K) {C : ℝ} (hC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) (p : ℝ≥0∞) :
    eLpNorm f p ν ≤ ν K ^ p.toReal⁻¹ * ENNReal.ofReal C := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hf]
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa [eLpNorm_exponent_top hf] using eLpNormEssSup_le_of_ae_bound hC
  have hq := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, one_div]
  have hsupp : support (fun x ↦ ‖f x‖ₑ ^ p.toReal) ⊆ K := by
    intro x hx
    apply hK
    contrapose hx
    simp [notMem_support.mp hx, ENNReal.zero_rpow_of_pos hq]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  calc
    _ ≤ (∫⁻ _ in K, ENNReal.ofReal C ^ p.toReal ∂ν) ^ p.toReal⁻¹ :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_restrict_of_ae hC).mono fun x hx ↦ by
        rw [← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hq.le)) (by positivity)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.mul_rpow_of_nonneg _ _
        (by positivity), ← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one, mul_comm]

/-- **Superadditivity of `‖f‖ᵖ` over pieces**: for finitely many a.e.-disjoint null-measurable
`S i ⊆ T` and `0 < p < ∞`, `∑ᵢ ‖f‖_{Lᵖ(S i)}ᵖ ≤ ‖f‖_{Lᵖ(T)}ᵖ`. -/
theorem sum_eLpNorm_rpow_restrict_le (ν : Measure α) {ι : Type*} [Fintype ι] {S : ι → Set α}
    (hS : ∀ i, NullMeasurableSet (S i) ν) (hd : Pairwise (AEDisjoint ν on S)) {T : Set α}
    (hST : ∀ i, S i ⊆ T) {f : α → ε} (hf : AEStronglyMeasurable f (ν.restrict T)) {p : ℝ≥0∞}
      (hp₀ : p ≠ 0) (hp : p ≠ ⊤) :
    ∑ i, eLpNorm f p (ν.restrict (S i)) ^ p.toReal ≤ eLpNorm f p (ν.restrict T) ^ p.toReal := by
  rw [eLpNorm_rpow_toReal_eq_lintegral hp₀ hp hf, Finset.sum_congr rfl fun i _ ↦
    eLpNorm_rpow_toReal_eq_lintegral hp₀ hp (hf.mono_set (hST i))]
  rw [← tsum_fintype (L := SummationFilter.unconditional ι), ← lintegral_iUnion₀ hS hd]
  exact lintegral_mono_set (iUnion_subset hST)

end Pieces

/-! ### Integrability on subsets -/

/-- A function in `Lᵖ(U)`, `p ≥ 1`, is integrable on every `K ⊆ U` of finite measure. -/
theorem _root_.MeasureTheory.MemLp.integrableOn_of_subset {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞} {U K : Set E} {g : E → G}
    (hg : MemLp g p (μ.restrict U)) (hp : 1 ≤ p) (hKU : K ⊆ U) (hK : μ K ≠ ∞) :
    IntegrableOn g K μ := by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK
  exact (hg.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable hp

/-! ### Averages -/

/-- The average over `B` is bounded by the average of the norm: `‖⨍_B g‖ₑ ≤ μ(B)⁻¹ ∫_B ‖g‖ₑ`. -/
theorem enorm_setAverage_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (B : Set E) :
    ‖⨍ z in B, g z ∂μ‖ₑ ≤ (μ B)⁻¹ * ∫⁻ z in B, ‖g z‖ₑ ∂μ := by
  rw [average_eq', Measure.restrict_apply_univ]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- **Jensen's inequality for averages**: for `1 ≤ P`, a set `S` of finite positive measure, `φ`
integrable on `S` and any `v`, `‖⨍_S φ - v‖ᴾ ≤ μ(S)⁻¹ ∫_S ‖φ - v‖ᴾ`. -/
theorem enorm_setAverage_sub_rpow_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {S : Set α}
    (hS0 : ν S ≠ 0) (hSt : ν S ≠ ⊤) {φ : α → F} (hφ : IntegrableOn φ S ν) (v : F) {P : ℝ}
    (hP : 1 ≤ P) :
    ‖(⨍ y in S, φ y ∂ν) - v‖ₑ ^ P ≤ (ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
  have hP0 : 0 < P := by linarith
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 hSt
  have hreal : ν.real S ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hS0, hSt⟩
  have h1 : (⨍ y in S, φ y ∂ν) - v = (ν.real S)⁻¹ • ∫ y in S, (φ y - v) ∂ν := by
    rw [setAverage_eq, integral_sub hφ (integrable_const v), setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ hreal, one_smul]
  have hinv : ‖(ν.real S)⁻¹‖ₑ = (ν S)⁻¹ := by
    rw [Real.eNorm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
      ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hreal)),
      ofReal_measureReal hSt]
  have hm : AEMeasurable (fun y ↦ ‖φ y - v‖ₑ) (ν.restrict S) :=
    (hφ.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm
  -- Hölder: `(∫_S f)^P ≤ ν(S)^(P - 1) ∫_S f^P`
  have hHolder : (∫⁻ y in S, ‖φ y - v‖ₑ ∂ν) ^ P ≤
      ν S ^ (P - 1) * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
    rcases hP.eq_or_lt with rfl | hP1
    · simp
    have hconj := Real.HolderConjugate.conjExponent hP1
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) hconj hm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul] at h
    have e : 1 / Real.conjExponent P * P = P - 1 := by
      rw [one_div, ← hconj.one_sub_inv, sub_mul, one_mul, inv_mul_cancel₀ hP0.ne']
    calc (∫⁻ y in S, ‖φ y - v‖ₑ ∂ν) ^ P
        ≤ ((∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν) ^ (1 / P) *
            ν S ^ (1 / Real.conjExponent P)) ^ P := ENNReal.rpow_le_rpow h hP0.le
      _ = ν S ^ (P - 1) * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hP0.ne', ENNReal.rpow_one, e, mul_comm]
  calc ‖(⨍ y in S, φ y ∂ν) - v‖ₑ ^ P
      ≤ ((ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ∂ν) ^ P := by
        rw [h1, eNorm_smul, hinv]
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ (ν S)⁻¹ ^ P * (ν S ^ (P - 1) * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
        gcongr
    _ = (ν S)⁻¹ * ∫⁻ y in S, ‖φ y - v‖ₑ ^ P ∂ν := by
        rw [← mul_assoc, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hS0 hSt,
          show -P + (P - 1) = -1 by ring, ENNReal.rpow_neg_one]

/-- **Jensen's inequality for averages, constant form**: for `0 < μ(B) < ∞`, `g` integrable on
`B`, `1 ≤ p < ∞` and a constant `c`, `‖c - ⨍_B g‖ₑᵖ ≤ μ(B)⁻¹ ∫_B ‖c - g z‖ₑᵖ dz`. -/
theorem enorm_const_sub_setAverage_rpow_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {p : ℝ≥0∞}
    {g : E → G} {B : Set E}
    (hB0 : μ B ≠ 0) (hB : μ B ≠ ∞) (hg : IntegrableOn g B μ) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (c : G) :
    ‖c - ⨍ z in B, g z ∂μ‖ₑ ^ p.toReal ≤ (μ B)⁻¹ * ∫⁻ z in B, ‖c - g z‖ₑ ^ p.toReal ∂μ := by
  simp_rw [eNorm_sub_rev c]
  exact enorm_setAverage_sub_rpow_le hB0 hB hg c (by simpa using ENNReal.toReal_mono hp' hp)

/-! ### Weighted `Lᵖ` norms -/

/-- **Weighted `Lᵖ` norms**: `‖w^{1/p} g‖_{Lᵖ(μ)} = ‖g‖_{Lᵖ(w μ)}` for an a.e.-measurable weight
`w ≥ 0`, an a.e. strongly measurable `g` and `0 < p < ∞`. -/
theorem eLpNorm_rpow_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hw : AEMeasurable w μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ w x) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {g : α → E}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ w x ^ (1 / p.toReal) • g x) p μ =
      eLpNorm g p (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (AEStronglyMeasurable.fun_smul (hw.pow_const _).aestronglyMeasurable hg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (hg.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.ennreal_ofReal
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine lintegral_congr_ae (hnn.mono fun x hx ↦ ?_)
  simp only [Pi.mul_apply, eNorm_smul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le, Real.eNorm_of_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hpr.le, ← Real.rpow_mul hx,
    one_div_mul_cancel hpr.ne', Real.rpow_one]

/-! ### Translation differences -/

/-- `‖g(· + h) - g‖_{Lᵖ} ≤ 2 ‖g‖_{Lᵖ}` (`1 ≤ p`; triangle inequality and translation
invariance). -/
theorem eLpNorm_comp_add_sub_le {E G : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] [NormedAddCommGroup G] {p : ℝ≥0∞} {g : E → G}
    (hp1 : 1 ≤ p) (hg : AEStronglyMeasurable g μ) (h : E) :
    eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤ 2 * eLpNorm g p μ := by
  have hτ := measurePreserving_add_right μ h
  calc eLpNorm (fun x ↦ g (x + h) - g x) p μ
      ≤ eLpNorm (g ∘ (· + h)) p μ + eLpNorm g p μ :=
        eLpNorm_sub_le hp1
    _ = 2 * eLpNorm g p μ := by rw [eLpNorm_comp_measurePreserving hg hτ, two_mul]

/-! ### Comparing `Lᵖ` spaces of comparable measures -/

section LpOfLE

variable {X : Type*} [MeasurableSpace X] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ℝ≥0∞} {ν ν' : Measure X}

/-- The identity of functions as a linear map `Lᵖ(ν) → Lᵖ(ν')` for `ν' ≤ ν`. Mathlib's
`LpToLpRestrictCLM` lands in `Lᵖ((μ.restrict Ω).restrict Ω')`, which is not syntactically
`Lᵖ(μ.restrict Ω')`. -/
def lpOfLE (h : ν' ≤ ν) : Lp G p ν →ₗ[ℝ] Lp G p ν' where
  toFun u := ((Lp.memLp u).mono_measure h).toLp u
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_mono h (Lp.coeFn_add u v))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_mono h (Lp.coeFn_smul c u))

/-- `lpOfLE h u` is a.e. equal to `u` for `ν'`. -/
theorem coeFn_lpOfLE (h : ν' ≤ ν) (u : Lp G p ν) : (lpOfLE h u : X → G) =ᵐ[ν'] u :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h)

end LpOfLE

/-- `‖c f‖_{Lᵖ} = c ‖f‖_{Lᵖ}` for a.e.-measurable `ℝ≥0∞`-valued `f` and `0 < p < ∞`. -/
theorem eLpNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    eLpNorm (fun x ↦ c * f x) p ν = c * eLpNorm f p ν := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP.ne', ENNReal.rpow_one]

/-- If `‖f‖ ≤ M ∑ᵢ ‖gᵢ‖` a.e. and `1 ≤ p`, then `‖f‖_{Lᵖ} ≤ M ∑ᵢ ‖gᵢ‖_{Lᵖ}`. The `gᵢ` may take
values in different spaces, and no sign of `M` is assumed. -/
theorem eLpNorm_le_ofReal_mul_sum_of_ae_norm_le {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    {G : Type*} [NormedAddCommGroup G] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {s : Finset ι} {f : α → G} {g : ∀ i, α → H i} (hf : AEStronglyMeasurable f ν)
    (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) ν) {M : ℝ}
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ M * ∑ i ∈ s, ‖g i x‖) :
    eLpNorm f p ν ≤ ENNReal.ofReal M * ∑ i ∈ s, eLpNorm (g i) p ν := by
  have h' : ∀ᵐ x ∂ν, ‖f x‖ ≤ max M 0 * ‖∑ i ∈ s, ‖g i x‖‖ := h.mono fun x hx ↦ hx.trans (by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    gcongr
    exact le_max_left _ _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h' p).trans ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  gcongr
  calc _ = eLpNorm (∑ i ∈ s, fun x ↦ ‖g i x‖) p ν := by congr 1; ext x; simp
    _ ≤ ∑ i ∈ s, eLpNorm (fun x ↦ ‖g i x‖) p ν := eLpNorm_sum_le hp
    _ = _ := Finset.sum_congr rfl fun i hi ↦ eLpNorm_norm _ (hg i hi)

/-- At most one of the dyadic intervals `(τ 2ᵏ, τ 2ᵏ⁺¹)` contains a given `t`, so
`∑ₖ 1_{(τ2ᵏ, τ2ᵏ⁺¹)}(t) c ≤ c`. -/
theorem tsum_indicator_dyadic_le {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) (c : ℝ≥0∞) :
    ∑' k : ℕ, {s : ℝ | τ * 2 ^ k < s ∧ s < 2 * (τ * 2 ^ k)}.indicator (fun _ ↦ c) t ≤ c := by
  by_cases h : ∃ k : ℕ, τ * 2 ^ k < t ∧ t < 2 * (τ * 2 ^ k)
  · obtain ⟨k, hk⟩ := h
    rw [tsum_eq_single k fun j hj ↦ ?_]
    · simp [indicator, hk]
    simp only [indicator_apply_eq_zero, mem_ofPred_eq]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hj with hjk | hjk
    · have : τ * 2 ^ (j + 1) ≤ τ * 2 ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hjk) hτ
      rw [pow_succ] at this
      linarith
    · have : τ * 2 ^ (k + 1) ≤ τ * 2 ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hjk) hτ
      rw [pow_succ] at this
      linarith
  · push Not at h
    refine (tsum_eq_zero_iff.2 fun k ↦ ?_).trans_le bot_le
    simp only [indicator_apply_eq_zero, mem_ofPred_eq]
    exact fun h' ↦ absurd h'.2 (not_lt.2 (h k h'.1))

/-! ### Pairings against a fixed function -/

/-- **Continuity of pairings**: if `h i → h₀` in `Lᵖ(ν)`, `1 ≤ p`, and `ψ ∈ L^{p'}(ν)` for the
conjugate exponent `p'`, then `∫ ψ • h i dν → ∫ ψ • h₀ dν` (Hölder's inequality). -/
theorem tendsto_integral_smul_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : α → ℝ}
    (hψq : MemLp ψ p.conjExponent ν) {ι : Type*} {l : Filter ι} {h : ι → Lp G p ν}
    {h₀ : Lp G p ν} (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i ↦ ∫ x, ψ x • h i x ∂ν) l (𝓝 (∫ x, ψ x • h₀ x ∂ν)) := by
  have hint : ∀ g : Lp G p ν, Integrable (fun x ↦ ψ x • g x) ν :=
    fun g ↦ memLp_one_iff_integrable.1 (hψq.smul (Lp.memLp g))
  refine tendsto_integral_of_L1 _ (hint h₀).1 (Eventually.of_forall fun i ↦ hint (h i)) ?_
  have hlim := ENNReal.Tendsto.const_mul ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hh)
    (Or.inr hψq.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun i ↦ ?_
  calc ∫⁻ x, ‖ψ x • h i x - ψ x • h₀ x‖ₑ ∂ν
      = eLpNorm (ψ • (⇑(h i) - ⇑h₀)) 1 ν := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (hψq.aestronglyMeasurable.smul
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)))]
        simp [smul_sub]
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hψq.aestronglyMeasurable
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))

/-! ### Limits in different `Lᵖ` spaces and a closed graph construction -/

section ClosedGraph

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {G : Type*} [NormedAddCommGroup G]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Limits in `Lᵖ` and in `L^q` agree**: if `f k → a` in `Lᵖ(ν)`, `g k → b` in `L^q(ν)` and
`f k = g k` a.e. for every `k`, then `a = b` a.e. (both are limits in measure). -/
theorem ae_eq_of_tendsto_of_ae_eq {f : ℕ → Lp G p ν} {g : ℕ → Lp G q ν} {a : Lp G p ν}
    {b : Lp G q ν} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hfg : ∀ k, (f k : α → G) =ᵐ[ν] g k) : (a : α → G) =ᵐ[ν] b := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hf hg
  refine tendstoInMeasure_ae_unique (f := fun k ↦ (f k : α → G))
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hf)
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
      (hg.congr fun k ↦ (eLpNorm_congr_ae ((hfg k).sub EventuallyEq.rfl)).symm))

variable [NormedSpace ℝ G] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : X →L[ℝ] Lp G p ν) (j : Y →L[ℝ] Lp G q ν)
  (hj : Function.Injective j) (T : X → Y) (hT : ∀ x, (j (T x) : α → G) =ᵐ[ν] i x)

section Linear

include hj hT

/-- A map given almost everywhere by additive data is additive. -/
private theorem map_add_of_ae_eq (x y : X) : T (x + y) = T x + T y := by
  refine hj (Lp.ext ?_)
  filter_upwards [hT (x + y), hT x, hT y, Lp.coeFn_add (i x) (i y),
    Lp.coeFn_add (j (T x)) (j (T y))] with z h1 h2 h3 h4 h5
  rw [map_add j, h5, Pi.add_apply, h1, map_add i, h4, Pi.add_apply, h2, h3]

/-- A map given almost everywhere by homogeneous data is homogeneous. -/
private theorem map_smul_of_ae_eq (c : ℝ) (x : X) : T (c • x) = c • T x := by
  refine hj (Lp.ext ?_)
  filter_upwards [hT (c • x), hT x, Lp.coeFn_smul c (i x), Lp.coeFn_smul c (j (T x))]
    with z h1 h2 h3 h4
  rw [map_smul j, h4, Pi.smul_apply, h1, map_smul i, h3, Pi.smul_apply, h2]

end Linear

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Closed graph construction for inclusions of function spaces**: let `X`, `Y` be Banach spaces
with continuous linear maps `i : X → Lᵖ(ν)` and `j : Y → L^q(ν)`, `j` injective. A map
`T : X → Y` which is the identity on the underlying functions (`j (T x) = i x` a.e.) is a
continuous linear map (closed graph theorem, with `ae_eq_of_tendsto_of_ae_eq`). -/
def continuousLinearMapOfAEEq : X →L[ℝ] Y where
  toFun := T
  map_add' := map_add_of_ae_eq i j hj T hT
  map_smul' := map_smul_of_ae_eq i j hj T hT
  cont := by
    let L : X →ₗ[ℝ] Y :=
      ⟨⟨T, map_add_of_ae_eq i j hj T hT⟩, map_smul_of_ae_eq i j hj T hT⟩
    refine L.continuous_of_seq_closed_graph fun u x y hux huy ↦ hj (Lp.ext ?_)
    have e := ae_eq_of_tendsto_of_ae_eq ((i.continuous.tendsto x).comp hux)
      ((j.continuous.tendsto y).comp huy) fun k ↦ (hT (u k)).symm
    exact e.symm.trans (hT x).symm

/-- The bundled continuous linear map has the same values as `T`. -/
theorem continuousLinearMapOfAEEq_apply (x : X) : continuousLinearMapOfAEEq i j hj T hT x = T x :=
  rfl

end ClosedGraph

/-! ### Finite `ℓᵖ` products -/

/-- Restricting a point of a finite `ℓᵖ` product to some of its coordinates does not increase the
norm (`1 ≤ p ≤ ∞`). -/
theorem norm_toLp_comp_le_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {β : κ → Type*} [∀ i, SeminormedAddCommGroup (β i)] {e : ι → κ}
    (he : Function.Injective e) (x : PiLp p β) :
    ‖(WithLp.toLp p fun i ↦ x (e i) : PiLp p fun i ↦ β (e i))‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i ↦ le_ciSup_of_le (Set.finite_range _).bddAbove (e i) le_rfl)
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  · have h0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum h0, PiLp.norm_eq_sum h0]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact (Finset.sum_map Finset.univ ⟨e, he⟩ fun j ↦ ‖x j‖ ^ p.toReal).symm.trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)

/-! ### Exponents through their reciprocals -/

/-- For `1 ≤ u, v`, `u ≤ v` iff `1/v ≤ 1/u` (with `1/∞ = 0`). -/
theorem _root_.ENNReal.le_iff_toReal_inv_le {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u ≤ v ↔ v.toReal⁻¹ ≤ u.toReal⁻¹ := by
  rcases eq_or_ne v ⊤ with rfl | hvt
  · simp
  have hv0 : 0 < v.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hv).ne' hvt
  rcases eq_or_ne u ⊤ with rfl | hut
  · simp only [top_le_iff, hvt, ENNReal.toReal_top, inv_zero, false_iff, not_le]
    positivity
  have hu0 : 0 < u.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hu).ne' hut
  rw [← ENNReal.toReal_le_toReal hut hvt, inv_le_inv₀ hv0 hu0]

/-- The exponent `(ofReal x)⁻¹` has reciprocal `x` (`x ≥ 0`). -/
theorem _root_.ENNReal.toReal_inv_inv_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x)⁻¹).toReal⁻¹ = x := by
  rw [ENNReal.toReal_inv, inv_inv, ENNReal.toReal_ofReal hx]

/-- The exponent `(ofReal x)⁻¹` is at least `1` for `x ≤ 1`. -/
theorem _root_.ENNReal.one_le_inv_ofReal {x : ℝ} (hx : x ≤ 1) : 1 ≤ (ENNReal.ofReal x)⁻¹ :=
  ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hx)

/-- **Intermediate exponents**: for finite `p ≥ 1`, a real `L` and `δ > 0` there is a finite `a ≥ 1`
with `1/a ≤ max L 0 + δ` and `a ≤ p` or `L < 1/a`. -/
theorem _root_.ENNReal.exists_le_or_lt_toReal_inv {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (L : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, 1 ≤ a ∧ a ≠ ⊤ ∧ (a ≤ p ∨ L < a.toReal⁻¹) ∧ a.toReal⁻¹ ≤ max L 0 + δ := by
  have hP := inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp)
  have hx0 : 0 < min p.toReal⁻¹ (max L 0 + δ) := lt_min hP (by positivity)
  have hax := ENNReal.toReal_inv_inv_ofReal hx0.le
  have ha1 := ENNReal.one_le_inv_ofReal ((min_le_left p.toReal⁻¹ (max L 0 + δ)).trans
    (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)))
  refine ⟨_, ha1, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx0).ne', ?_,
    hax.trans_le (min_le_right _ _)⟩
  rw [ENNReal.le_iff_toReal_inv_le ha1 hp1, hax]
  rcases le_total p.toReal⁻¹ (max L 0 + δ) with h | h
  · exact .inl (min_eq_left h).ge
  · exact .inr (by rw [min_eq_right h]; linarith [le_max_left L 0])

end PDEResLib
