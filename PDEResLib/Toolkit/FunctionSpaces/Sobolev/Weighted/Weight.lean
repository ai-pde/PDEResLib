import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.SqrtIso
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Sets.Opens

/-!
# Continuous weights and weighted measures

A **continuous weight** on an open set `Ω` of a topological space `E` is a function `w : E → ℝ`
which is continuous and positive on `Ω` (its values off `Ω` are irrelevant). Typical examples are
`⟨x⟩^η` on `ℝⁿ` and powers `dist(x, ∂Ω)^α` of the distance to the boundary, which may vanish or
blow up at `∂Ω`. The weighted measure of `w` with respect to a measure `μ` is
`w μ = (μ.restrict Ω).withDensity (ofReal ∘ w)`, the measure `w dx` on `Ω`.

On every compact subset of `Ω` the weight is bounded above and below by positive constants, so
`w μ` and `μ` are comparable there: weighted `Lᵖ` functions are locally integrable on `Ω`.

## Main definitions

* `PDEResLib.ContinuousWeight Ω`: continuous weights on `Ω`, with `ContinuousWeight.one`.
* `PDEResLib.ContinuousWeight.measure w μ`: the weighted measure `w μ` on `Ω`.
* `PDEResLib.ContinuousWeight.sqrtIso`: the unitary map `f ↦ √w f : L²(w μ) ≃ L²(Ω)`, over
  `𝕜 = ℝ` or `ℂ`.

## Main results

* `ContinuousWeight.absolutelyContinuous_measure`, `ContinuousWeight.measure_absolutelyContinuous`:
  `w μ` and `μ.restrict Ω` have the same null sets; `ContinuousWeight.ae_measure_iff`.
* `ContinuousWeight.restrict_le_smul_measure_restrict`,
  `ContinuousWeight.measure_restrict_le_smul_restrict`: comparison of `w μ` and `μ` on compact
  subsets of `Ω`.
* `ContinuousWeight.locallyIntegrableOn_of_memLp`: a function in `Lᵖ(w μ)`, `1 ≤ p`, is locally
  integrable on `Ω` with respect to `μ`.
* `ContinuousWeight.integral_measure`: `∫ g d(w μ) = ∫_Ω w • g dμ`,
  `ContinuousWeight.integrable_measure_iff`, and
  `ContinuousWeight.setIntegral_smul_eq_integral_div_smul`: `∫_Ω ψ • h dμ = ∫ (ψ / w) • h d(w μ)`.
* `ContinuousWeight.memLp_div_of_hasCompactSupport`: `ψ / w ∈ Lᵖ(w μ)` for continuous `ψ` with
  compact support in `Ω`; `ContinuousWeight.memLp_of_hasCompactSupport`: continuous functions with
  compact support in `Ω` are in `Lᵖ(w μ)`.
* `PDEResLib.tendsto_integral_smul_of_tendsto_Lp`: pairings against a fixed function of
  `L^{p'}(ν)` are continuous on `Lᵖ(ν)`.
* `ContinuousWeight.measure_one`: the trivial weight gives `μ.restrict Ω`.
-/

open MeasureTheory TopologicalSpace Filter Topology
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-- A **continuous weight** on the open set `Ω`: a function `E → ℝ` which is continuous and
positive on `Ω` (its values off `Ω` are irrelevant). -/
structure ContinuousWeight {E : Type*} [TopologicalSpace E] (Ω : Opens E) where
  /-- The weight function. -/
  toFun : E → ℝ
  /-- The weight is continuous on `Ω`. -/
  continuousOn : ContinuousOn toFun Ω
  /-- The weight is positive on `Ω`. -/
  pos : ∀ x ∈ Ω, 0 < toFun x

namespace ContinuousWeight

section Basic

variable {E : Type*} [TopologicalSpace E] {Ω : Opens E}

/-- A continuous weight is a function. -/
instance : CoeFun (ContinuousWeight Ω) fun _ => E → ℝ :=
  ⟨ContinuousWeight.toFun⟩

variable (Ω) in
/-- The trivial weight `w = 1`. -/
def one : ContinuousWeight Ω where
  toFun _ := 1
  continuousOn := continuousOn_const
  pos _ _ := one_pos

/-- The trivial weight is `1`. -/
@[simp]
theorem one_apply (x : E) : (one Ω : E → ℝ) x = 1 := rfl

variable [MeasurableSpace E]

/-- The **weighted measure** `w μ = (μ.restrict Ω).withDensity (ofReal ∘ w)`: the measure
`w dx` on `Ω`. -/
def measure (w : ContinuousWeight Ω) (μ : Measure E) : Measure E :=
  (μ.restrict Ω).withDensity fun x => ENNReal.ofReal (w x)

variable (w : ContinuousWeight Ω) (μ : Measure E)

/-- The weighted measure of the trivial weight is `μ.restrict Ω`. -/
theorem measure_one : (one Ω).measure μ = μ.restrict Ω := by
  simp [measure, ENNReal.ofReal_one]

variable [OpensMeasurableSpace E]

/-- A continuous weight is a.e.-measurable on `Ω`. -/
theorem aemeasurable : AEMeasurable w (μ.restrict Ω) :=
  w.continuousOn.aemeasurable Ω.isOpen.measurableSet

/-- A continuous weight is a.e. positive on `Ω`. -/
theorem ae_pos : ∀ᵐ x ∂μ.restrict Ω, 0 < w x :=
  (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => w.pos x hx

omit [OpensMeasurableSpace E] in
/-- `w μ ≪ μ.restrict Ω`. -/
theorem measure_absolutelyContinuous : w.measure μ ≪ μ.restrict Ω :=
  withDensity_absolutelyContinuous _ _

/-- `μ.restrict Ω ≪ w μ`. -/
theorem absolutelyContinuous_measure : μ.restrict Ω ≪ w.measure μ :=
  absolutelyContinuous_withDensity_ofReal (w.aemeasurable μ) (w.ae_pos μ)

variable (𝕜 : Type*) [RCLike 𝕜] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- The unitary map `f ↦ √w f : L²(w μ; F) ≃ L²(Ω; F)` (`PDEResLib.sqrtWeightIso`), `𝕜`-linear
over `𝕜 = ℝ` or `ℂ` (`ℂ`-linear for complex-valued functions). -/
def sqrtIso : Lp F 2 (w.measure μ) ≃ₗᵢ[𝕜] Lp F 2 (μ.restrict Ω) :=
  sqrtWeightIso 𝕜 F (μ.restrict Ω) (w.aemeasurable μ) (w.ae_pos μ)

variable {𝕜 : Type*} [RCLike 𝕜] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- `w.sqrtIso` is multiplication by `√w`. -/
theorem sqrtIso_apply_ae (f : Lp F 2 (w.measure μ)) :
    (w.sqrtIso μ 𝕜 F f : E → F) =ᵐ[μ.restrict Ω] fun x => √(w x) • f x :=
  sqrtWeightIso_apply_ae (w.aemeasurable μ) (w.ae_pos μ) f

/-- `w μ`-a.e. is the same as `μ`-a.e. on `Ω`. -/
theorem ae_measure_iff {P : E → Prop} : (∀ᵐ x ∂w.measure μ, P x) ↔ ∀ᵐ x ∂μ.restrict Ω, P x :=
  ⟨fun h => w.absolutelyContinuous_measure μ |>.ae_le h,
    fun h => w.measure_absolutelyContinuous μ |>.ae_le h⟩

omit [OpensMeasurableSpace E] in
/-- The weighted measure restricted to `K ⊆ Ω`. -/
theorem measure_restrict_of_subset {K : Set E} (hK : MeasurableSet K) (hKΩ : K ⊆ Ω) :
    (w.measure μ).restrict K = (μ.restrict K).withDensity fun x => ENNReal.ofReal (w x) := by
  rw [measure, restrict_withDensity hK, Measure.restrict_restrict_of_subset hKΩ]

end Basic

/-! ### Comparison with `μ` on compact subsets of `Ω` -/

section Compact

variable {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Opens E} (w : ContinuousWeight Ω) (μ : Measure E)

omit [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- On a compact `K ⊆ Ω` the weight is bounded below by a positive constant. -/
theorem exists_pos_le {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ w x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (w.continuousOn.mono hKΩ)
  exact ⟨w x₀, w.pos x₀ (hKΩ hx₀), fun x hx => hmin hx⟩

omit [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- On a compact `K ⊆ Ω` the weight is bounded above. -/
theorem exists_le {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, w x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne (w.continuousOn.mono hKΩ)
  exact ⟨w x₀, (w.pos x₀ (hKΩ hx₀)).le, fun x hx => hmax hx⟩

/-- On a compact `K ⊆ Ω`, `μ ≤ c (w μ)` for some finite `c`. -/
theorem restrict_le_smul_measure_restrict {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ.restrict K ≤ c • (w.measure μ).restrict K := by
  obtain ⟨m, hm, hmK⟩ := w.exists_pos_le hK hKΩ
  refine ⟨(ENNReal.ofReal m)⁻¹, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne', ?_⟩
  rw [w.measure_restrict_of_subset μ hK.measurableSet hKΩ]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
  have h1 : ENNReal.ofReal m * (μ.restrict K) s ≤
      ∫⁻ x in s, ENNReal.ofReal (w x) ∂μ.restrict K := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (s := s) (ae_restrict_mem hK.measurableSet)] with x hx
    exact ENNReal.ofReal_le_ofReal (hmK x hx)
  calc (μ.restrict K) s = (ENNReal.ofReal m)⁻¹ * (ENNReal.ofReal m * (μ.restrict K) s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hm).ne' ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ _ := by gcongr

/-- On a compact `K ⊆ Ω`, `w μ ≤ c μ` for some finite `c`. -/
theorem measure_restrict_le_smul_restrict {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (w.measure μ).restrict K ≤ c • μ.restrict K := by
  obtain ⟨M, -, hMK⟩ := w.exists_le hK hKΩ
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, ?_⟩
  rw [w.measure_restrict_of_subset μ hK.measurableSet hKΩ]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (s := s) (ae_restrict_mem hK.measurableSet)] with x hx
  exact ENNReal.ofReal_le_ofReal (hMK x hx)

/-- A function in `Lᵖ(w μ)` with `1 ≤ p` is locally integrable on `Ω` with respect to `μ`, for a
measure `μ` finite on compact sets in a locally compact space. -/
theorem locallyIntegrableOn_of_memLp [LocallyCompactSpace E] [IsFiniteMeasureOnCompacts μ]
    {G : Type*} [NormedAddCommGroup G] {f : E → G} {p : ℝ≥0∞} (hf : MemLp f p (w.measure μ))
    (hp : 1 ≤ p) : LocallyIntegrableOn f Ω μ := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  obtain ⟨c, hc, hle⟩ := w.restrict_le_smul_measure_restrict μ hK hKΩ
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact ((hf.restrict K).of_measure_le_smul hc hle).integrable hp

/-- The weighted measure is finite on compact subsets of `Ω`. -/
theorem measure_lt_top_of_isCompact [IsFiniteMeasureOnCompacts μ] {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : w.measure μ K < ∞ := by
  obtain ⟨c, hc, hle⟩ := w.measure_restrict_le_smul_restrict μ hK hKΩ
  have h := hle K
  rw [Measure.restrict_apply_self, Measure.smul_apply, Measure.restrict_apply_self,
    smul_eq_mul] at h
  exact h.trans_lt (ENNReal.mul_lt_top hc.lt_top hK.measure_lt_top)

end Compact

/-! ### Integrals against the weighted measure -/

section Integral

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Opens E} (w : ContinuousWeight Ω) (μ : Measure E)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `∫_Ω ψ • h dμ = ∫ (ψ / w) • h d(w μ)`. -/
theorem setIntegral_smul_eq_integral_div_smul (ψ : E → ℝ) (h : E → G) :
    ∫ x in Ω, ψ x • h x ∂μ = ∫ x, (ψ x / w x) • h x ∂w.measure μ := by
  rw [measure, integral_withDensity_eq_integral_toReal_smul₀ (w.aemeasurable μ).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((w.ae_pos μ).mono fun x hx => ?_)
  change ψ x • h x = (ENNReal.ofReal (w x)).toReal • (ψ x / w x) • h x
  rw [ENNReal.toReal_ofReal hx.le, smul_smul, mul_div_cancel₀ _ hx.ne']

/-- Integrals against the weighted measure: `∫ g d(w μ) = ∫_Ω w • g dμ`. -/
theorem integral_measure (g : E → G) : ∫ x, g x ∂w.measure μ = ∫ x in Ω, w x • g x ∂μ := by
  rw [measure, integral_withDensity_eq_integral_toReal_smul₀ (w.aemeasurable μ).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((w.ae_pos μ).mono fun x hx => ?_)
  change (ENNReal.ofReal (w x)).toReal • g x = w x • g x
  rw [ENNReal.toReal_ofReal hx.le]

/-- Integrability against the weighted measure: `g ∈ L¹(w μ)` iff `w • g ∈ L¹(Ω)`. -/
theorem integrable_measure_iff {g : E → G} :
    Integrable g (w.measure μ) ↔ Integrable (fun x => w x • g x) (μ.restrict Ω) := by
  rw [measure, integrable_withDensity_iff_integrable_smul₀' (w.aemeasurable μ).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ((w.ae_pos μ).mono fun x hx => ?_)
  change (ENNReal.ofReal (w x)).toReal • g x = w x • g x
  rw [ENNReal.toReal_ofReal hx.le]

variable [T2Space E] [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ G] in
/-- A function vanishing outside a compact `K ⊆ Ω`, continuous on `K` and bounded there, is in
`Lᵖ(w μ)` for every `p`. -/
theorem memLp_of_continuousOn_of_compact {g : E → G} {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hg : ContinuousOn g K) (hzero : ∀ x ∉ K, g x = 0) {C : ℝ}
    (hC : ∀ x ∈ K, ‖g x‖ ≤ C) (p : ℝ≥0∞) : MemLp g p (w.measure μ) := by
  have hgK : K.indicator g = g := Set.indicator_eq_self.2 fun x hx =>
    by_contra fun h => hx (hzero x h)
  rw [← hgK, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
  have : IsFiniteMeasure ((w.measure μ).restrict K) :=
    isFiniteMeasure_restrict.2 (w.measure_lt_top_of_isCompact μ hK hKΩ).ne
  have hm : AEStronglyMeasurable g ((w.measure μ).restrict K) :=
    hg.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  refine MemLp.of_bound hm C ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hC x hx

omit [NormedSpace ℝ G] in
/-- Continuous functions with compact support in `Ω` are in `Lᵖ(w μ)` for every `p`. -/
theorem memLp_of_hasCompactSupport {g : E → G} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgΩ : tsupport g ⊆ Ω) (p : ℝ≥0∞) : MemLp g p (w.measure μ) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  exact w.memLp_of_continuousOn_of_compact μ hgc hgΩ hg.continuousOn
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) (fun x _ => hC x) p

/-- `ψ / w ∈ Lᵖ(w μ)` for `ψ` continuous with compact support in `Ω`. -/
theorem memLp_div_of_hasCompactSupport {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (p : ℝ≥0∞) : MemLp (fun x => ψ x / w x) p (w.measure μ) := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  obtain ⟨m, hm, hmK⟩ := w.exists_pos_le hψc hψΩ
  refine w.memLp_of_continuousOn_of_compact μ hψc hψΩ
    (hψ.continuousOn.div (w.continuousOn.mono hψΩ) fun x hx => (w.pos x (hψΩ hx)).ne')
    (fun x hx => by
      change ψ x / w x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_div]) (C := C / m)
    (fun x hx => ?_) p
  have hwx : 0 < w x := w.pos x (hψΩ hx)
  change ‖ψ x / w x‖ ≤ C / m
  rw [norm_div, Real.norm_of_nonneg hwx.le]
  exact div_le_div₀ ((norm_nonneg _).trans (hC x)) (hC x) hm (hmK x hx)

end Integral

end ContinuousWeight

/-- **Continuity of pairings**: if `h i → h₀` in `Lᵖ(ν)`, `1 ≤ p`, and `ψ ∈ L^{p'}(ν)` for the
conjugate exponent `p'`, then `∫ ψ • h i dν → ∫ ψ • h₀ dν` (Hölder's inequality). -/
theorem tendsto_integral_smul_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : α → ℝ}
    (hψq : MemLp ψ p.conjExponent ν) {ι : Type*} {l : Filter ι} {h : ι → Lp G p ν}
    {h₀ : Lp G p ν} (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun i => ∫ x, ψ x • h i x ∂ν) l (𝓝 (∫ x, ψ x • h₀ x ∂ν)) := by
  have hint : ∀ g : Lp G p ν, Integrable (fun x => ψ x • g x) ν :=
    fun g => memLp_one_iff_integrable.1 (hψq.smul (Lp.memLp g))
  refine tendsto_integral_of_L1 _ (hint h₀).1 (Eventually.of_forall fun i => hint (h i)) ?_
  have hlim := ENNReal.Tendsto.const_mul ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hh)
    (Or.inr hψq.eLpNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun i => ?_
  calc ∫⁻ x, ‖ψ x • h i x - ψ x • h₀ x‖ₑ ∂ν
      = eLpNorm (ψ • (⇑(h i) - ⇑h₀)) 1 ν := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (hψq.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)))]
        simp [smul_sub]
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hψq.aestronglyMeasurable
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))

end PDEResLib
