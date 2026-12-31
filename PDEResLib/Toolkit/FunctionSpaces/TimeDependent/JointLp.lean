import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PDEResLib.Toolkit.MeasureTheory.Lp.LpLimitUniqueness

/-!
# Bochner `Lᵖ` with values in `Lᵖ` versus joint `Lᵖ` on a product

For measure spaces `(T, μ)` and `(Y, ν)` and `1 ≤ p < ∞`, the Bochner space
`Lᵖ(μ; Lᵖ(ν; E))` and the joint space `Lᵖ(μ × ν; E)` are isometrically isomorphic: a function
`t ↦ G t` with values in `Lᵖ(ν; E)` corresponds to the function `(t, y) ↦ G t y` on the product.
In time-dependent problems (`μ = volume.restrict (Ioo a b)`, `p = 2`) this identifies
`L²(a, b; L²(ν))` with `L²((a, b) × Y)`, so that a solution produced in the Bochner space is a
function `f (t, y)` whose weak formulation is written with iterated integrals.

The map from the joint space to the Bochner space sends `g` to its sections `t ↦ [g (t, ·)]`
(`sectionLp`). The crux is the strong measurability of the sections as an `Lᵖ(ν)`-valued map; it
is proved from the measurability of the distances `t ↦ ‖[g (t, ·)] − x‖` (Tonelli) when
`Lᵖ(ν; E)` is separable, i.e. for `ν` separable (`MeasureTheory.IsSeparable`, e.g. `Y` countably
generated and `ν` s-finite) and `E` separable. The map is a linear isometry by Tonelli, and onto
because its range is closed and contains the indicators `1_s ⊗ c`, which span a dense subspace of
the Bochner space.

## Main definitions

* `PDEResLib.TimeDependent.sectionLp p ν f t`: the section `y ↦ f (t, y)` as an element of
  `Lᵖ(ν)` (zero when it is not in `Lᵖ(ν)`).
* `PDEResLib.TimeDependent.lpUncurry 𝕜 hp : Lp (Lp E p ν) p μ ≃ₗᵢ[𝕜] Lp E p (μ.prod ν)`.

## Main results

* `TimeDependent.stronglyMeasurable_of_measurable_dist`: in a second-countable pseudometric space,
  a map whose distances to all points are measurable is strongly measurable.
* `TimeDependent.ae_memLp_prodMk_left`, `TimeDependent.memLp_prod_iff_lintegral_lintegral`:
  sections of `Lᵖ(μ × ν)` functions, and the Tonelli criterion for `Lᵖ(μ × ν)`.
* `TimeDependent.memLp_sectionLp`, `TimeDependent.eLpNorm_sectionLp`: the sections form an element
  of `Lᵖ(μ; Lᵖ(ν))` with the same norm.
* `TimeDependent.continuous_sectionLp_of_hasCompactSupport`: for `f` continuous with compact
  support and `ν` finite on compact sets, `t ↦ [f (t, ·)] ∈ Lᵖ(ν)` is continuous, `1 ≤ p ≤ ∞`
  (sections: `TimeDependent.hasCompactSupport_prodMk_left`,
  `TimeDependent.memLp_prodMk_left_of_hasCompactSupport`).
* `TimeDependent.lpUncurry_symm_apply_ae`, `TimeDependent.ae_eq_lpUncurry_symm_iff`,
  `TimeDependent.lpUncurry_apply_ae`: the a.e. description in both directions;
  `TimeDependent.lpUncurry_toLp`: the class of `t ↦ [f (t, ·)]` is sent to the class of `f`.
* `TimeDependent.integral_inner_lpUncurry_symm` (iterated) and
  `TimeDependent.integral_inner_lpUncurry_symm_eq_integral_prod` (joint): the pairing
  `∫ ⟪(lpUncurry 𝕜 _).symm g t, [ψ (t, ·)]⟫ dμ = ∫∫ ⟪g, ψ⟫`, with real scalar forms
  `TimeDependent.integral_inner_lpUncurry_symm_real` and `…_eq_integral_prod_real`.
* `TimeDependent.exists_stronglyMeasurable_forall_ae_eq`: strongly measurable maps with values in
  `Lᵖ(ν)` have jointly measurable representatives, without exceptional times.

## Implementation notes

* Hypotheses: `ν` s-finite (Tonelli), `ν` and `E` separable (strong measurability of the
  sections), `E` complete (the range of the isometry is closed). `μ` is arbitrary; only the joint
  form of the pairing needs `μ` s-finite (Fubini). Separability is not necessary mathematically
  (sections of a product-measurable set involve only countably many sets of `Y`), but it holds in
  every application and keeps the proof short.
* `p` is explicit through `hp : p ≠ ∞` (there is no `Fact (2 ≠ ∞)` instance); for `p = 2` write
  `lpUncurry 𝕜 (p := 2) ENNReal.ofNat_ne_top`.
* For heavy types such as `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` the instance
  search for `IsSeparable volume` exceeds `synthInstance.maxSize`; supply it as
  `isSeparable_of_sigmaFinite _`.
-/

open MeasureTheory Set Filter TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PDEResLib.TimeDependent

/-- In a second-countable pseudometric space, a map is strongly measurable as soon as its distance
to every point is a measurable function. -/
theorem stronglyMeasurable_of_measurable_dist {T F : Type*} [MeasurableSpace T]
    [PseudoMetricSpace F] [SecondCountableTopology F] {g : T → F}
    (hg : ∀ x, Measurable fun t ↦ dist (g t) x) : StronglyMeasurable g := by
  borelize F
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU ↦ ?_)
  choose r hr0 hrU using fun x : U ↦ Metric.isOpen_iff.1 hU x x.property
  obtain ⟨S, hSc, hS⟩ := isOpen_iUnion_countable (fun x : U ↦ Metric.ball (x : F) (r x))
    fun _ ↦ Metric.isOpen_ball
  have hU' : U = ⋃ x ∈ S, Metric.ball (x : F) (r x) := by
    rw [hS]
    exact Subset.antisymm (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr0 _)⟩)
      (iUnion_subset fun x ↦ hrU x)
  rw [hU', preimage_iUnion₂]
  exact MeasurableSet.biUnion hSc fun x _ ↦ measurableSet_lt (hg x) measurable_const

variable {T Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {p : ℝ≥0∞} {ν : Measure Y}

/-! ### Sections of functions on a product -/

open scoped Classical in
variable (p ν) in
/-- The section `y ↦ f (t, y)` as an element of `Lᵖ(ν)`, and `0` when it is not in `Lᵖ(ν)`. -/
def sectionLp (f : T × Y → E) (t : T) : Lp E p ν :=
  if h : MemLp (fun y ↦ f (t, y)) p ν then h.toLp _ else 0

/-- If the map `fun y ↦ f (t, y)` belongs to $L^{p}$ with respect to `ν`, then `sectionLp p ν f
t` equals `h.toLp _`. -/
theorem sectionLp_of_memLp {f : T × Y → E} {t : T} (h : MemLp (fun y ↦ f (t, y)) p ν) :
    sectionLp p ν f t = h.toLp _ :=
  dite_eq_left h

/-- If `¬MemLp (fun y ↦ f (t, y)) p ν`, then `sectionLp p ν f t` vanishes. -/
theorem sectionLp_of_not_memLp {f : T × Y → E} {t : T} (h : ¬MemLp (fun y ↦ f (t, y)) p ν) :
    sectionLp p ν f t = 0 :=
  dite_eq_right h

/-- `sectionLp p ν f t` equals `sectionLp p ν f' t`. -/
theorem sectionLp_congr {f f' : T × Y → E} {t : T}
    (h : (fun y ↦ f (t, y)) =ᵐ[ν] fun y ↦ f' (t, y)) :
    sectionLp p ν f t = sectionLp p ν f' t := by
  by_cases hf : MemLp (fun y ↦ f (t, y)) p ν
  · rw [sectionLp_of_memLp hf, sectionLp_of_memLp (hf.ae_eq h)]
    exact MemLp.toLp_congr _ _ h
  · rw [sectionLp_of_not_memLp hf, sectionLp_of_not_memLp fun h' ↦ hf (h'.ae_eq h.symm)]

/-! ### Sections of continuous compactly supported functions -/

section Continuity

variable [TopologicalSpace T] [TopologicalSpace Y] [OpensMeasurableSpace Y]
  [IsFiniteMeasureOnCompacts ν] {f : T × Y → E}

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- The sections of a compactly supported function are supported in the compact set
`Prod.snd '' tsupport f`. -/
theorem hasCompactSupport_prodMk_left (hfc : HasCompactSupport f) (t : T) :
    HasCompactSupport fun y ↦ f (t, y) := by
  have hC : IsClosed ((fun y ↦ (t, y)) ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage (continuous_const.prodMk continuous_id)
  have hsub : tsupport (fun y ↦ f (t, y)) ⊆ (fun y ↦ (t, y)) ⁻¹' tsupport f :=
    closure_minimal (fun y hy ↦ subset_tsupport f hy) hC
  exact (hfc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans fun y hy ↦ ⟨(t, y), hy, rfl⟩)

/-- If `f` is continuous and `f` has compact support, then the map `fun y ↦ f (t, y)` belongs to
$L^{p}$ with respect to `ν`. -/
theorem memLp_prodMk_left_of_hasCompactSupport (hf : Continuous f)
    (hfc : HasCompactSupport f) (t : T) : MemLp (fun y ↦ f (t, y)) p ν :=
  (hf.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (hasCompactSupport_prodMk_left hfc t)

end Continuity

section Continuity

variable [PseudoMetricSpace T] [PseudoMetricSpace Y] [OpensMeasurableSpace Y]
  [IsFiniteMeasureOnCompacts ν] {f : T × Y → E}

/-- **Continuity of the sections in `Lᵖ`**: for `f` continuous with compact support and `ν` finite
on compact sets, `t ↦ [f (t, ·)]` is continuous with values in `Lᵖ(ν)`, `1 ≤ p ≤ ∞`. -/
theorem continuous_sectionLp_of_hasCompactSupport [Fact (1 ≤ p)] (hf : Continuous f)
    (hfc : HasCompactSupport f) : Continuous (sectionLp p ν f) := by
  refine Metric.continuous_iff.2 fun t ε hε ↦ ?_
  set K := Prod.snd '' tsupport f
  have hK : ν K ≠ ∞ := (hfc.image continuous_snd).measure_lt_top.ne
  set M : ℝ := (ν K).toReal ^ p.toReal⁻¹ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1
    (hfc.uniformContinuous_of_continuous hf) (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun t' ht' ↦ ?_⟩
  have h0 : ∀ s y, y ∉ K → f (s, y) = 0 := fun s y hy ↦ by
    by_contra h
    exact hy ⟨(s, y), subset_tsupport _ h, rfl⟩
  rw [sectionLp_of_memLp (memLp_prodMk_left_of_hasCompactSupport hf hfc t'),
    sectionLp_of_memLp (memLp_prodMk_left_of_hasCompactSupport hf hfc t), dist_eq_norm,
    ← MemLp.toLp_sub, Lp.norm_toLp]
  have hsupp : (Function.support fun y ↦ f (t', y) - f (t, y)) ⊆ K := fun y hy ↦ by
    by_contra h
    exact hy (by simp only [h0 t' y h, h0 t y h, sub_zero])
  have hb : ∀ᵐ y ∂(ν.restrict K), ‖f (t', y) - f (t, y)‖ ≤ ε / M := ae_of_all _ fun y ↦ by
    have hd : dist (t', y) (t, y) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt ht' hδ
    exact (dist_eq_norm (f (t', y)) _ ▸ hδf hd).le
  have hm : AEStronglyMeasurable (fun y ↦ f (t', y) - f (t, y)) ν :=
    ((memLp_prodMk_left_of_hasCompactSupport (p := p) hf hfc t').sub
      (memLp_prodMk_left_of_hasCompactSupport (p := p) hf hfc t)).aestronglyMeasurable
  have h1 := eLpNorm_le_of_ae_bound (p := p) hm.restrict hb
  rw [eLpNorm_restrict_eq_of_support_subset hm hsupp, Measure.restrict_apply_univ] at h1
  have hlt : (ν K) ^ p.toReal⁻¹ * ENNReal.ofReal (ε / M) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hlt h1).trans_lt ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (div_pos hε hM).le,
    mul_div_assoc', div_lt_iff₀ hM]
  have : 0 ≤ (ν K).toReal ^ p.toReal⁻¹ := by positivity
  nlinarith

end Continuity

variable [MeasurableSpace T] {μ : Measure T} [SFinite ν]

/-- **Tonelli's criterion** for `Lᵖ(μ × ν)`, `0 < p < ∞`. -/
theorem memLp_prod_iff_lintegral_lintegral (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : T × Y → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    MemLp f p (μ.prod ν) ↔ ∫⁻ t, ∫⁻ y, ‖f (t, y)‖ₑ ^ p.toReal ∂ν ∂μ < ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, ← lintegral_prod _ (hf.eNorm.pow_const _)]
  exact eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hf

/-- Almost every section of a function in `Lᵖ(μ × ν)` is in `Lᵖ(ν)`, `p < ∞`. -/
theorem ae_memLp_prodMk_left (hp : p ≠ ∞) {f : T × Y → E} (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun y ↦ f (t, y)) p ν := by
  by_cases hp0 : p = 0
  · subst hp0
    set s := toMeasurable (μ.prod ν) (Function.support f)
    have hs : (μ.prod ν) s ≠ ∞ := by
      rw [measure_toMeasurable]
      exact ((memLp_exponent_zero hf.aestronglyMeasurable).1 hf).ne
    filter_upwards [hf.aestronglyMeasurable.prodMk_left,
      Measure.ae_measure_lt_top (measurableSet_toMeasurable _ _) hs] with t ht hlt
    have hsub : Function.support (fun y ↦ f (t, y)) ⊆ Prod.mk t ⁻¹' s := fun y hy ↦
      subset_toMeasurable (μ.prod ν) (Function.support f) hy
    exact (memLp_exponent_zero ht).2 ((measure_mono hsub).trans_lt hlt)
  have hint := (memLp_prod_iff_lintegral_lintegral hp0 hp hf.aestronglyMeasurable).1 hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,
    ae_lt_top' (hf.aestronglyMeasurable.eNorm.pow_const _).lintegral_prod_right' hint.ne] with t ht
    hlt
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp ht).2 hlt)

/-- If `p ≠ ∞` and `f` belongs to $L^{p}$ with respect to `μ.prod ν`, then for almost every `t`
with respect to `μ`, `sectionLp p ν f t` agrees with the map `fun y ↦ f (t, y)` almost everywhere
with respect to `ν`. -/
theorem sectionLp_ae_eq (hp : p ≠ ∞) {f : T × Y → E} (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ t ∂μ, sectionLp p ν f t =ᵐ[ν] fun y ↦ f (t, y) := by
  filter_upwards [ae_memLp_prodMk_left hp hf] with t ht
  rw [sectionLp_of_memLp ht]
  exact ht.coeFn_toLp

variable [Fact (1 ≤ p)]

variable [IsSeparable ν] [SeparableSpace E]

/-- The sections of a strongly measurable function form a strongly measurable `Lᵖ(ν)`-valued
map, `1 ≤ p < ∞`, when `ν` and `E` are separable. -/
theorem stronglyMeasurable_sectionLp (hp : p ≠ ∞) {f : T × Y → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (sectionLp p ν f) := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine stronglyMeasurable_of_measurable_dist fun x ↦ ?_
  have hx := Lp.aestronglyMeasurable x
  have hm : Measurable fun t ↦ ∫⁻ y, ‖f (t, y)‖ₑ ^ p.toReal ∂ν :=
    (hf.eNorm.pow_const _).lintegral_prod_right'
  have hd : Measurable fun t ↦ ∫⁻ y, ‖f (t, y) - hx.mk x y‖ₑ ^ p.toReal ∂ν :=
    ((hf.sub (hx.stronglyMeasurable_mk.comp_measurable measurable_snd)).eNorm.pow_const
      _).lintegral_prod_right'
  classical
  set S := {t | ∫⁻ y, ‖f (t, y)‖ₑ ^ p.toReal ∂ν < ∞}
  have heq : (fun t ↦ dist (sectionLp p ν f t) x) = S.piecewise
      (fun t ↦ ((∫⁻ y, ‖f (t, y) - hx.mk x y‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal)).toReal)
      fun _ ↦ ‖x‖ := by
    ext t
    have hm₀ : AEStronglyMeasurable (fun y ↦ f (t, y)) ν :=
      (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    by_cases ht : t ∈ S
    · have hmem : MemLp (fun y ↦ f (t, y)) p ν :=
        (memLp_iff_eLpNorm_of_ne_zero hp0).2
          ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hm₀).2 ht)
      have hm' : AEStronglyMeasurable (fun y ↦ f (t, y) - hx.mk x y) ν :=
        hm₀.sub hx.stronglyMeasurable_mk.aestronglyMeasurable
      rw [piecewise_eq_of_mem _ _ _ ht, sectionLp_of_memLp hmem, Lp.dist_def,
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm']
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [hmem.coeFn_toLp, hx.ae_eq_mk] with y h1 h2
      simp [h1, h2]
    · have hmem : ¬MemLp (fun y ↦ f (t, y)) p ν := fun h ↦
        ht ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hm₀).1 h.eLpNorm_lt_top)
      rw [piecewise_eq_of_notMem _ _ _ ht, sectionLp_of_not_memLp hmem, dist_zero_left]
  rw [heq]
  exact Measurable.piecewise (measurableSet_lt hm measurable_const)
    (hd.pow_const _).ennreal_toReal measurable_const

/-- If `p ≠ ∞` and `f` is almost everywhere strongly measurable with respect to `μ.prod ν`, then
`sectionLp p ν f` is almost everywhere strongly measurable with respect to `μ`. -/
theorem aestronglyMeasurable_sectionLp (hp : p ≠ ∞) {f : T × Y → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) : AEStronglyMeasurable (sectionLp p ν f) μ := by
  refine (stronglyMeasurable_sectionLp hp hf.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with t ht
  exact (sectionLp_congr ht).symm

/-- Norm identity (Tonelli): `‖t ↦ [f (t, ·)]‖_{Lᵖ(μ; Lᵖ(ν))} = ‖f‖_{Lᵖ(μ × ν)}`. -/
theorem eLpNorm_sectionLp (hp : p ≠ ∞) {f : T × Y → E} (hf : MemLp f p (μ.prod ν)) :
    eLpNorm (sectionLp p ν f) p μ = eLpNorm f p (μ.prod ν) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hm := hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (aestronglyMeasurable_sectionLp hp hm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm, lintegral_prod _ (hm.eNorm.pow_const _)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memLp_prodMk_left hp hf] with t ht
  rw [sectionLp_of_memLp ht, Lp.eNorm_def, eLpNorm_congr_ae ht.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp ht.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hpr,
    ENNReal.rpow_one]

/-- The sections of a function in `Lᵖ(μ × ν)` form an element of `Lᵖ(μ; Lᵖ(ν))`. -/
theorem memLp_sectionLp (hp : p ≠ ∞) {f : T × Y → E} (hf : MemLp f p (μ.prod ν)) :
    MemLp (sectionLp p ν f) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne',
    eLpNorm_sectionLp hp hf]
  exact hf.eLpNorm_lt_top

/-- A map `F : T → Lᵖ(ν)` whose values are a.e. the sections of some `f ∈ Lᵖ(μ × ν)` is in
`Lᵖ(μ; Lᵖ(ν))`. -/
theorem memLp_of_ae_ae_eq (hp : p ≠ ∞) {f : T × Y → E} (hf : MemLp f p (μ.prod ν))
    {F : T → Lp E p ν} (hF : ∀ᵐ t ∂μ, F t =ᵐ[ν] fun y ↦ f (t, y)) : MemLp F p μ := by
  refine (memLp_sectionLp hp hf).ae_eq ?_
  filter_upwards [hF, sectionLp_ae_eq hp hf] with t h1 h2
  exact Lp.ext (h2.trans h1.symm)

/-! ### The isometric isomorphism -/

section Isometry

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]

omit [SFinite ν] [IsSeparable ν] [SeparableSpace E] in
/-- If `∀ᵐ t ∂μ, (G t : Y → E) =ᵐ[ν] H t`, then `G` equals `H`. -/
private theorem eq_of_ae_ae_eq {G H : Lp (Lp E p ν) p μ}
    (h : ∀ᵐ t ∂μ, (G t : Y → E) =ᵐ[ν] H t) : G = H :=
  Lp.ext (h.mono fun _ ht ↦ Lp.ext ht)

/-- If `p ≠ ∞`, then for almost every `t` with respect to `μ`, `((memLp_sectionLp hp (Lp.memLp
g)).toLp _ t : Y → E)` agrees with the map `fun y ↦ g (t, y)` almost everywhere with respect to
`ν`. -/
private theorem toLp_sectionLp_ae (hp : p ≠ ∞) (g : Lp E p (μ.prod ν)) :
    ∀ᵐ t ∂μ, ((memLp_sectionLp hp (Lp.memLp g)).toLp _ t : Y → E) =ᵐ[ν] fun y ↦ g (t, y) := by
  filter_upwards [(memLp_sectionLp hp (Lp.memLp g)).coeFn_toLp, sectionLp_ae_eq hp (Lp.memLp g)]
    with t h1 h2
  rw [h1]
  exact h2

/-- The sections map `Lᵖ(μ × ν; E) → Lᵖ(μ; Lᵖ(ν; E))`, as a linear isometry. -/
private def lpCurry (hp : p ≠ ∞) : Lp E p (μ.prod ν) →ₗᵢ[𝕜] Lp (Lp E p ν) p μ where
  toFun g := (memLp_sectionLp hp (Lp.memLp g)).toLp _
  map_add' g h := by
    refine eq_of_ae_ae_eq ?_
    filter_upwards [toLp_sectionLp_ae hp (g + h), toLp_sectionLp_ae hp g, toLp_sectionLp_ae hp h,
      Lp.coeFn_add ((memLp_sectionLp hp (Lp.memLp g)).toLp _)
        ((memLp_sectionLp hp (Lp.memLp h)).toLp _),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add g h)] with t h1 h2 h3 h4 h5
    rw [h4]
    filter_upwards [h1, h2, h3, h5, Lp.coeFn_add (μ := ν)
      ((memLp_sectionLp hp (Lp.memLp g)).toLp _ t) ((memLp_sectionLp hp (Lp.memLp h)).toLp _ t)]
      with y k1 k2 k3 k5 k6
    simp only [Pi.add_apply] at k5 k6 ⊢
    rw [k1, k6, k2, k3, k5]
  map_smul' c g := by
    refine eq_of_ae_ae_eq ?_
    filter_upwards [toLp_sectionLp_ae hp (c • g), toLp_sectionLp_ae hp g,
      Lp.coeFn_smul c ((memLp_sectionLp hp (Lp.memLp g)).toLp _),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c g)] with t h1 h2 h4 h5
    rw [RingHom.id_apply, h4]
    filter_upwards [h1, h2, h5, Lp.coeFn_smul (μ := ν) c
      ((memLp_sectionLp hp (Lp.memLp g)).toLp _ t)] with y k1 k2 k5 k6
    simp only [Pi.smul_apply] at k5 k6 ⊢
    rw [k1, k6, k2, k5]
  norm_map' g := by
    change ‖(memLp_sectionLp hp (Lp.memLp g)).toLp _‖ = ‖g‖
    rw [Lp.norm_toLp, eLpNorm_sectionLp hp (Lp.memLp g), Lp.norm_def]

/-- If `p ≠ ∞`, then for almost every `t` with respect to `μ`, `(lpCurry 𝕜 hp g t : Y → E)` agrees
with the map `fun y ↦ g (t, y)` almost everywhere with respect to `ν`. -/
private theorem lpCurry_apply_ae (hp : p ≠ ∞) (g : Lp E p (μ.prod ν)) :
    ∀ᵐ t ∂μ, (lpCurry 𝕜 hp g t : Y → E) =ᵐ[ν] fun y ↦ g (t, y) :=
  toLp_sectionLp_ae hp g

variable [CompleteSpace E]

/-- If `p ≠ ∞`, then `(lpCurry 𝕜 hp : Lp E p (μ.prod ν) → Lp (Lp E p ν) p μ)` is surjective. -/
private theorem lpCurry_surjective (hp : p ≠ ∞) :
    Function.Surjective (lpCurry 𝕜 hp : Lp E p (μ.prod ν) → Lp (Lp E p ν) p μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro G
  induction G using Lp.induction hp with
  | @indicatorConst c s hs hμs =>
    set f : T × Y → E := fun z ↦ s.indicator (fun _ ↦ (c : Y → E) z.2) z.1 with hf_def
    have hfm : AEStronglyMeasurable f (μ.prod ν) := by
      have : f = (s ×ˢ univ).indicator fun z ↦ (c : Y → E) z.2 := by
        ext z; by_cases hz : z.1 ∈ s <;> simp [f, indicator, hz]
      rw [this]
      exact (Lp.aestronglyMeasurable c).comp_snd.indicator (hs.prod MeasurableSet.univ)
    have hf : MemLp f p (μ.prod ν) := by
      refine (memLp_prod_iff_lintegral_lintegral hp0 hp hfm).2 ?_
      have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      have : (fun t ↦ ∫⁻ y, ‖f (t, y)‖ₑ ^ p.toReal ∂ν) =
          s.indicator fun _ ↦ ∫⁻ y, ‖(c : Y → E) y‖ₑ ^ p.toReal ∂ν := by
        ext t; by_cases ht : t ∈ s <;> simp [f, ht, ENNReal.zero_rpow_of_pos hpr]
      rw [this, lintegral_indicator_const hs]
      exact ENNReal.mul_lt_top (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp
        (Lp.memLp c).eLpNorm_lt_top) hμs
    refine ⟨hf.toLp f, ?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    refine eq_of_ae_ae_eq ?_
    filter_upwards [lpCurry_apply_ae 𝕜 hp (hf.toLp f), Measure.ae_ae_of_ae_prod hf.coeFn_toLp,
      indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs.ne) (c := c)] with t h1 h2 h3
    rw [h3]
    by_cases ht : t ∈ s
    · filter_upwards [h1, h2] with y k1 k2
      rw [k1, k2]
      simp [f, ht]
    · filter_upwards [h1, h2, Lp.coeFn_zero E p ν] with y k1 k2 k3
      rw [k1, k2, indicator_of_notMem ht, k3]
      simp [f, ht]
  | add hF hG _ hFr hGr =>
    obtain ⟨g₁, hg₁⟩ := hFr
    obtain ⟨g₂, hg₂⟩ := hGr
    exact ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂]⟩
  | isClosed => exact (lpCurry 𝕜 hp).isometry.isClosedEmbedding.isClosed_range

/-- **`Lᵖ(μ; Lᵖ(ν; E)) ≅ Lᵖ(μ × ν; E)`**, `1 ≤ p < ∞`, for `ν` s-finite and separable
(e.g. `Y` countably generated) and `E` separable: the function `t ↦ G t` with values in `Lᵖ(ν; E)`
corresponds to `(t, y) ↦ G t y` (`lpUncurry_apply_ae`, `lpUncurry_symm_apply_ae`). -/
def lpUncurry (hp : p ≠ ∞) : Lp (Lp E p ν) p μ ≃ₗᵢ[𝕜] Lp E p (μ.prod ν) :=
  (LinearIsometryEquiv.ofSurjective (lpCurry 𝕜 hp) (lpCurry_surjective 𝕜 hp)).symm

/-- For `g ∈ Lᵖ(μ × ν)`, `(lpUncurry 𝕜 hp).symm g` is the map of sections `t ↦ [g (t, ·)]`. -/
theorem lpUncurry_symm_apply_ae (hp : p ≠ ∞) (g : Lp E p (μ.prod ν)) :
    ∀ᵐ t ∂μ, (lpUncurry 𝕜 hp).symm g t =ᵐ[ν] fun y ↦ g (t, y) :=
  lpCurry_apply_ae 𝕜 hp g

/-- A function `F` represents the curried form of `g` exactly when `F t = g (t, ·)` almost
everywhere, for almost every `t`. -/
theorem ae_eq_lpUncurry_symm_iff (hp : p ≠ ∞) (g : Lp E p (μ.prod ν)) {F : T → Lp E p ν} :
    F =ᵐ[μ] (lpUncurry 𝕜 hp).symm g ↔ ∀ᵐ t ∂μ, F t =ᵐ[ν] fun y ↦ g (t, y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, lpUncurry_symm_apply_ae 𝕜 hp g] with t h1 h2
    rw [h1]
    exact h2
  · filter_upwards [h, lpUncurry_symm_apply_ae 𝕜 hp g] with t h1 h2
    exact Lp.ext (h1.trans h2.symm)

/-- For `G ∈ Lᵖ(μ; Lᵖ(ν))`, the sections of `lpUncurry 𝕜 hp G` are a.e. the values of `G`. -/
theorem lpUncurry_apply_ae (hp : p ≠ ∞) (G : Lp (Lp E p ν) p μ) :
    ∀ᵐ t ∂μ, (fun y ↦ lpUncurry 𝕜 hp G (t, y)) =ᵐ[ν] G t := by
  have := lpUncurry_symm_apply_ae 𝕜 hp (lpUncurry 𝕜 hp G)
  rw [LinearIsometryEquiv.symm_apply_apply] at this
  filter_upwards [this] with t ht using ht.symm

/-- `lpUncurry` sends the class of `t ↦ [f (t, ·)]` to the class of `f`. -/
theorem lpUncurry_toLp (hp : p ≠ ∞) {f : T × Y → E} (hf : MemLp f p (μ.prod ν))
    {F : T → Lp E p ν} (hF : ∀ᵐ t ∂μ, F t =ᵐ[ν] fun y ↦ f (t, y)) :
    lpUncurry 𝕜 hp ((memLp_of_ae_ae_eq hp hf hF).toLp F) = hf.toLp f := by
  apply (lpUncurry 𝕜 hp).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine (MemLp.toLp_congr _ (Lp.memLp _) ((ae_eq_lpUncurry_symm_iff 𝕜 hp _).2 ?_)).trans
    (Lp.toLp_coeFn _ _)
  filter_upwards [hF, Measure.ae_ae_of_ae_prod hf.coeFn_toLp] with t h1 h2
  exact h1.trans (h2.mono fun _ hy ↦ hy.symm)

end Isometry

/-! ### The pairing used by weak formulations (`p = 2`) -/

section Pairing

variable [CompleteSpace E] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]

/-- **Pairing identity, iterated form.** For `g ∈ L²(μ × ν; E)` and `Ψ t = [ψ (t, ·)]` a.e.,
`∫ ⟪(lpUncurry 𝕜 _).symm g t, Ψ t⟫ dμ = ∫ ∫ ⟪g (t, y), ψ (t, y)⟫ dν dμ` (no integrability needed:
the integrands agree a.e.). -/
theorem integral_inner_lpUncurry_symm (g : Lp E 2 (μ.prod ν)) {ψ : T × Y → E}
    {Ψ : T → Lp E 2 ν} (hΨ : ∀ᵐ t ∂μ, Ψ t =ᵐ[ν] fun y ↦ ψ (t, y)) :
    ∫ t, ⟪(lpUncurry 𝕜 (p := 2) ENNReal.ofNat_ne_top).symm g t, Ψ t⟫_𝕜 ∂μ =
      ∫ t, ∫ y, ⟪g (t, y), ψ (t, y)⟫_𝕜 ∂ν ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [lpUncurry_symm_apply_ae 𝕜 ENNReal.ofNat_ne_top g, hΨ] with t h1 h2
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with y k1 k2
  rw [k1, k2]

/-- **Pairing identity, joint form.** As `integral_inner_lpUncurry_symm`, with the iterated
integral written as an integral over `μ × ν` when `⟪g, ψ⟫` is integrable there. -/
theorem integral_inner_lpUncurry_symm_eq_integral_prod [SFinite μ] (g : Lp E 2 (μ.prod ν))
    {ψ : T × Y → E} {Ψ : T → Lp E 2 ν} (hΨ : ∀ᵐ t ∂μ, Ψ t =ᵐ[ν] fun y ↦ ψ (t, y))
    (hgψ : Integrable (fun z ↦ ⟪g z, ψ z⟫_𝕜) (μ.prod ν)) :
    ∫ t, ⟪(lpUncurry 𝕜 (p := 2) ENNReal.ofNat_ne_top).symm g t, Ψ t⟫_𝕜 ∂μ =
      ∫ z, ⟪g z, ψ z⟫_𝕜 ∂μ.prod ν := by
  rw [integral_inner_lpUncurry_symm g hΨ, integral_prod _ hgψ]

/-- Real scalar form of `integral_inner_lpUncurry_symm`. -/
theorem integral_inner_lpUncurry_symm_real (g : Lp ℝ 2 (μ.prod ν)) {ψ : T × Y → ℝ}
    {Ψ : T → Lp ℝ 2 ν} (hΨ : ∀ᵐ t ∂μ, Ψ t =ᵐ[ν] fun y ↦ ψ (t, y)) :
    ∫ t, ⟪(lpUncurry ℝ (p := 2) ENNReal.ofNat_ne_top).symm g t, Ψ t⟫_ℝ ∂μ =
      ∫ t, ∫ y, g (t, y) * ψ (t, y) ∂ν ∂μ := by
  simpa only [Real.inner_apply] using integral_inner_lpUncurry_symm (𝕜 := ℝ) g hΨ

/-- Real scalar form of `integral_inner_lpUncurry_symm_eq_integral_prod`. -/
theorem integral_inner_lpUncurry_symm_eq_integral_prod_real [SFinite μ] (g : Lp ℝ 2 (μ.prod ν))
    {ψ : T × Y → ℝ} {Ψ : T → Lp ℝ 2 ν} (hΨ : ∀ᵐ t ∂μ, Ψ t =ᵐ[ν] fun y ↦ ψ (t, y))
    (hgψ : Integrable (fun z ↦ g z * ψ z) (μ.prod ν)) :
    ∫ t, ⟪(lpUncurry ℝ (p := 2) ENNReal.ofNat_ne_top).symm g t, Ψ t⟫_ℝ ∂μ =
      ∫ z, g z * ψ z ∂μ.prod ν := by
  rw [integral_inner_lpUncurry_symm_real g hΨ, integral_prod _ hgψ]

end Pairing

/-- **A jointly measurable representative at every time**: a strongly measurable map with values in
`Lᵖ(ν)` is `t ↦ [f (t, ·)]` for a function `f`, strongly measurable in both variables. In contrast
to `lpUncurry_apply_ae` there is no exceptional set of times. -/
theorem exists_stronglyMeasurable_forall_ae_eq {T Y E : Type*} [MeasurableSpace T]
    [MeasurableSpace Y] {ν : Measure Y} [NormedAddCommGroup E] [CompleteSpace E]
    [SecondCountableTopology E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : T → Lp E p ν}
    (hF : StronglyMeasurable F) :
    ∃ f : T × Y → E, StronglyMeasurable f ∧ ∀ t, F t =ᵐ[ν] fun y ↦ f (t, y) := by
  borelize E
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, stronglyMeasurable_zero, fun t ↦ (hT.false t).elim⟩
  obtain ⟨c, hc, hd⟩ := hF.isSeparable_range
  have hcne : c.Nonempty := by
    obtain ⟨t⟩ := hT
    exact closure_nonempty_iff.1 ⟨_, hd (mem_range_self t)⟩
  obtain ⟨e, rfl⟩ := hc.exists_eq_range hcne
  have hex (k : ℕ) (t : T) : ∃ i, dist (F t) (e i) < (1 / 2 : ℝ) ^ k := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 (hd (mem_range_self t))
      ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨i, hi⟩
  classical
  set idx : ℕ → T → ℕ := fun k t ↦ Nat.find (hex k t)
  have hidx (k : ℕ) : Measurable (idx k) := measurable_find (hex k) fun i ↦
    measurableSet_lt (hF.dist stronglyMeasurable_const).measurable measurable_const
  have hdist (k : ℕ) (t : T) : dist (F t) (e (idx k t)) < (1 / 2 : ℝ) ^ k := Nat.find_spec (hex k t)
  set g : ℕ → T × Y → E := fun k z ↦ e (idx k z.1) z.2
  have hg (k : ℕ) : StronglyMeasurable (g k) := by
    have h1 : Measurable fun q : ℕ × Y ↦ (e q.1 : Y → E) q.2 :=
      measurable_from_prod_countable_right fun i ↦ (Lp.stronglyMeasurable (e i)).measurable
    exact (h1.comp (((hidx k).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hnorm (k : ℕ) (t : T) :
      eLpNorm ((fun y ↦ g k (t, y)) - (F t : Y → E)) p ν = ENNReal.ofReal (dist (F t) (e (idx k
      t))) := by
    rw [dist_comm, ← edist_dist, Lp.edist_def]
  refine ⟨fun z ↦ limUnder atTop fun k ↦ g k z, .limUnder hg, fun t ↦ ?_⟩
  have hm (k : ℕ) : AEStronglyMeasurable (fun y ↦ g k (t, y)) ν :=
    ((hg k).comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have h0 : Tendsto (fun k ↦ eLpNorm ((fun y ↦ g k (t, y)) - (F t : Y → E)) p ν) atTop (𝓝 0) := by
    simp only [hnorm]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist k t).le) ?_)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : ∀ᵐ y ∂ν, ∃ l : E, Tendsto (fun k ↦ g k (t, y)) atTop (𝓝 l) := by
    refine Lp.ae_tendsto_of_cauchy_eLpNorm (p := p) hm Fact.out
      (B := fun k ↦ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) ?_ fun N n m hn hm' ↦ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)]
      exact ENNReal.ofReal_ne_top
    · have h2 : eLpNorm ((fun y ↦ g n (t, y)) - fun y ↦ g m (t, y)) p ν =
          ENNReal.ofReal (dist (e (idx n t)) (e (idx m t))) := by
        rw [← edist_dist, Lp.edist_def]
      rw [h2]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have h3 (j : ℕ) (hj : N ≤ j) : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      linarith [dist_triangle_left (e (idx n t)) (e (idx m t)) (F t), hdist n t, hdist m t,
        h3 n hn, h3 m hm']
  exact LpCauchyLimit.ae_eq_of_tendsto_eLpNorm_of_tendsto_ae (zero_lt_one.trans_le Fact.out).ne' h0
    (h1.mono fun y hy ↦ tendsto_nhds_limUnder hy)

end PDEResLib.TimeDependent
