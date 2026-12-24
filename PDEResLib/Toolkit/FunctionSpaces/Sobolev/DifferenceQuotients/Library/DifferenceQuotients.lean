import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevBallExtension

/-!
# Difference quotients of Sobolev functions in invariant directions

For an open `U ⊆ ℝᵈ` invariant under translations in the `k`-th coordinate direction
(`Sobolev.IsTranslationInvariant U k`; e.g. `ℝᵈ`, or a half-space `{xₙ > 0}` with `k ≠ n`), the
difference quotient `D_k^h u(x) = h⁻¹ (u(x + h eₖ) − u(x))` (`Sobolev.diffQuot`) of
`u ∈ W^{m,p}(U)`:

* is again in `W^{m,p}(U)`: the operator `diffQuotWkpU = h⁻¹ • (translateWkpU h − id)`, with
  `diffQuotWkpU_coe` exposing the ambient fact `⇑(diffQuotWkpU … u) =ᵐ diffQuot h k u`, and
  `∂ˢ(D_k^h u) = D_k^h(∂ˢu)` (`weakDeriv_diffQuotWkpU_ae`);
* converges to `∂ₖu` in `Lᵖ(U)` as `h → 0`, `1 ≤ p < ∞` (`WkpU.tendsto_eLpNorm_diffQuot_sub`),
  and to `∂ₖu` in `W^{1,p}(U)` along `h = 1/(n+1)` when `∂ₖu ∈ W^{1,p}`
  (`tendsto_diffQuotWkpU`);
* maps `W₀^{1,p}(U)` into itself (`diffQuotWkpU_mem_WkpU0`).

Translations by arbitrary vectors on `ℝᵈ`: `Sobolev.translateClass h f = f(· + h)` on `L¹_loc`
classes (with `isWeakMultiDerivU_translateClass`), `Sobolev.translateWkp h u = u(· + h)` on
`W^{k,p}(ℝᵈ)` with exits `translateWkp_coe`, `weakDeriv_translateWkp_ae`, the isometry
`norm_translateWkp` and continuity of translations `tendsto_norm_translateWkp_sub`
(`1 ≤ p < ∞`, every `k`); shifted test functions `shift_mem_Cc_infty`; and for `u ∈ W^{k,p}(U)`
the weak derivatives of `u(· + σ)` on `U − σ` (`integral_translate_mul_iteratedFDeriv_eq`).

Also: continuity of translation in `Lᵖ(ℝᵈ)` (`tendsto_eLpNorm_translate_sub`), and second weak
derivatives `∂ₖ(∂ⱼf) = D^{(j,k)}f`, `D^{(j,k)}f = D^{(k,j)}f` for `f ∈ W^{2,p}(U)`.
These are the tools of the tangential-regularity (Nirenberg) method.

Adapted from `PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`,
`DifferenceQuotientEstimates.lean`, `TranslationContinuity.lean`,
`TangentialDifferenceQuotientW0.lean`.
-/

namespace Library

/-! ## L73: Difference quotients of Sobolev functions in invariant directions -/

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-- `U ⊆ ℝᵈ` is **invariant under every translation in the `k`-th coordinate direction**:
`x + t eₖ ∈ U ↔ x ∈ U` for all `t ∈ ℝ`.
Reference: `Sobolev.IsTranslationInvariant`
(`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`).
Reuse rationale: the domain hypothesis of every difference-quotient (tangential regularity)
argument — `ℝᵈ` in every direction, a half-space in its tangential directions. -/
def IsTranslationInvariant (U : Set (Fin d → ℝ)) (k : Fin d) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ), x + Pi.single k t ∈ U ↔ x ∈ U

/-- The **difference quotient** `D_k^h φ(x) = h⁻¹ (φ(x + h eₖ) − φ(x))` of a function on `ℝᵈ`.
Reference: `Sobolev.diffQuot` (`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotients.lean`).
Reuse rationale: the basic operator of the Nirenberg difference-quotient method (interior and
boundary `H²` regularity, characterisation of `W^{1,p}` by bounded difference quotients). -/
noncomputable def diffQuot (h : ℝ) (k : Fin d) (φ : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => h⁻¹ * (φ (x + Pi.single k h) - φ x)

variable {U : Set (Fin d → ℝ)} {k : Fin d}

/-- Translation in an invariant direction preserves `volume.restrict U`.
Reference: `Sobolev.IsTranslationInvariant.measurePreserving`
(`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`). Needed to define
`translateClassU`. -/
theorem IsTranslationInvariant.measurePreserving (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => x + Pi.single k t) (μU d U) (μU d U) := by
  have h := (measurePreserving_add_right volume (Pi.single k t : Fin d → ℝ)).restrict_preimage hU
  have hpre : (fun x : Fin d → ℝ => x + Pi.single k t) ⁻¹' U = U := by
    ext x; exact hinv t x
  rw [hpre] at h
  exact h

/-- Translates of locally integrable functions in an invariant direction are locally integrable.
Reference: `Sobolev.locallyIntegrableOn_comp_add_single`
(`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`). Needed to define
`translateClassU`. -/
theorem locallyIntegrableOn_comp_add_single (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) (s : ℝ) :
    LocallyIntegrableOn (fun x => u (x + Pi.single k s)) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hu ⊢
  intro C hCU hC
  have hS : IsCompact ((fun x : Fin d → ℝ => x + Pi.single k s) '' C) :=
    hC.image (continuous_id.add continuous_const)
  have hSU : (fun x : Fin d → ℝ => x + Pi.single k s) '' C ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact (hinv s x).mpr (hCU hx)
  have hpre : (fun x : Fin d → ℝ => x + Pi.single k s) ⁻¹'
      ((fun x : Fin d → ℝ => x + Pi.single k s) '' C) = C :=
    Set.preimage_image_eq C (add_left_injective _)
  have hmp := (measurePreserving_add_right volume (Pi.single k s : Fin d → ℝ)).restrict_preimage
    hS.measurableSet
  rw [hpre] at hmp
  exact (hmp.integrable_comp_emb (MeasurableEquiv.addRight _).measurableEmbedding).mpr
    (hu _ hSU hS)

section TranslationContinuity
open Metric

/-- [tbnode: ref:590352e1207c638ef23bc8d3] Translation is an `L^p` isometry:
`‖f(· + h)‖_p = ‖f‖_p`. -/
theorem eLpNorm_translate_eq {p : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f volume)
    (h : Fin d → ℝ) : eLpNorm (fun x => f (x + h)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume h)

/-- [tbnode: ref:edcdc45850de03c44105346b] Continuity of translations for continuous compactly
supported functions. -/
theorem tendsto_eLpNorm_translate_sub_of_continuous {p : ℝ≥0∞}
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun h : Fin d → ℝ => eLpNorm (fun x => g (x + h) - g x) p volume) (𝓝 0) (𝓝 0) := by
  set K : Set (Fin d → ℝ) := cthickening 1 (tsupport g) with hK
  have hKc : IsCompact K := hgc.cthickening
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  set A : ℝ≥0∞ := volume K ^ p.toReal⁻¹ with hA
  have hA_ne : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hKc.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `δ > 0` with `A * ofReal δ ≤ ε`
  have hlim : Tendsto (fun δ : ℝ => A * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have := ENNReal.Tendsto.const_mul h1 (Or.inr hA_ne)
    simpa using this
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.mp hlim ε hε).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  -- uniform continuity of `g`
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hg) δ hδ0
  have hmem : Metric.ball (0 : Fin d → ℝ) (min η 1) ∈ 𝓝 (0 : Fin d → ℝ) :=
    Metric.ball_mem_nhds _ (lt_min hη0 one_pos)
  filter_upwards [hmem] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
  have hhη : ‖h‖ < η := lt_of_lt_of_le hh (min_le_left _ _)
  -- the difference is supported in `K`
  have hsupp : (fun x => g (x + h) - g x) = K.indicator (fun x => g (x + h) - g x) := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h1 : x ∉ tsupport g := fun hx' => hx (self_subset_cthickening _ hx')
      have h2 : x + h ∉ tsupport g := fun hx' =>
        hx (Metric.mem_cthickening_of_dist_le x (x + h) 1 (tsupport g) hx'
          (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hh1))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero]
  -- pointwise bound by `δ`
  have hbound : ∀ x, ‖g (x + h) - g x‖ ≤ δ := by
    intro x
    have := hη (a := x + h) (b := x) (by rw [dist_eq_norm, add_sub_cancel_left]; exact hhη)
    rw [Real.dist_eq] at this
    exact this.le
  calc eLpNorm (fun x => g (x + h) - g x) p volume
      = eLpNorm (K.indicator fun x => g (x + h) - g x) p volume := by rw [← hsupp]
    _ = eLpNorm (fun x => g (x + h) - g x) p (volume.restrict K) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet
    _ ≤ (volume.restrict K) univ ^ p.toReal⁻¹ * ENNReal.ofReal δ :=
        eLpNorm_le_of_ae_bound
          (((hg.comp (continuous_add_const h)).sub hg).aestronglyMeasurable) (ae_of_all _ hbound)
    _ = A * ENNReal.ofReal δ := by rw [Measure.restrict_apply_univ]
    _ ≤ ε := hδε

/-- **Continuity of translations in `L^p(ℝᵈ)`**, `1 ≤ p < ∞`: `‖f(· + h) − f‖_p → 0` as `h → 0`. -/
theorem tendsto_eLpNorm_translate_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun h : Fin d → ℝ => eLpNorm (fun x => f (x + h) - f x) p volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨g, hgc, hfg, hg, hgLp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hpt hε3
  have hcont := tendsto_eLpNorm_translate_sub_of_continuous hg hgc (p := p)
  rw [ENNReal.tendsto_nhds_zero] at hcont
  filter_upwards [hcont (ε / 3) (pos_iff_ne_zero.mpr hε3)] with h hh
  have hsplit : (fun x => f (x + h) - f x) = fun x =>
      ((f (x + h) - g (x + h)) + (g (x + h) - g x)) + (g x - f x) := by
    funext x; ring
  have h1 : eLpNorm (fun x => f (x + h) - g (x + h)) p volume ≤ ε / 3 := by
    have := eLpNorm_translate_eq (p := p) (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) h
    simp only [Pi.sub_apply] at this
    rw [this]; exact hfg
  have h3 : eLpNorm (fun x => g x - f x) p volume ≤ ε / 3 := by
    have : (fun x => g x - f x) = g - f := rfl
    rw [this, eLpNorm_sub_comm]; exact hfg
  calc eLpNorm (fun x => f (x + h) - f x) p volume
      = eLpNorm (fun x => ((f (x + h) - g (x + h)) + (g (x + h) - g x)) + (g x - f x)) p volume := by
        rw [hsplit]
    _ ≤ eLpNorm (fun x => (f (x + h) - g (x + h)) + (g (x + h) - g x)) p volume
        + eLpNorm (fun x => g x - f x) p volume :=
        eLpNorm_add_le hp1
    _ ≤ (eLpNorm (fun x => f (x + h) - g (x + h)) p volume
        + eLpNorm (fun x => g (x + h) - g x) p volume) + eLpNorm (fun x => g x - f x) p volume :=
        add_le_add (eLpNorm_add_le hp1) le_rfl
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add (add_le_add h1 hh) h3
    _ = ε := ENNReal.add_thirds ε

end TranslationContinuity

/-- If `IsTranslationInvariant U k` and `x ∈ U`, then `x + Pi.single k t` belongs to `U`. -/
theorem IsTranslationInvariant.mem (hinv : IsTranslationInvariant U k) {x : Fin d → ℝ}
    (hx : x ∈ U) (t : ℝ) : x + Pi.single k t ∈ U := (hinv t x).mpr hx

/-- `(fun x : Fin d → ℝ => x + a)` is a measurable embedding. -/
theorem measurableEmbedding_add_single (a : Fin d → ℝ) :
    MeasurableEmbedding (fun x : Fin d → ℝ => x + a) :=
  (MeasurableEquiv.addRight a).measurableEmbedding

/-- Change of variables `∫_U F(x + t eₖ) dx = ∫_U F(x) dx` for an invariant `U`. -/
theorem IsTranslationInvariant.integral_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) (F : (Fin d → ℝ) → ℝ) :
    ∫ x, F (x + Pi.single k t) ∂(μU d U) = ∫ x, F x ∂(μU d U) :=
  (hinv.measurePreserving hU t).integral_comp (measurableEmbedding_add_single _) F

/-- If `IsTranslationInvariant U k` and `U` is measurable, then `∫⁻ x, F (x + Pi.single k t) ∂(μU
d U)` is the integral `∫⁻ x, F x ∂(μU d U)`. -/
theorem IsTranslationInvariant.lintegral_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) (F : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F (x + Pi.single k t) ∂(μU d U) = ∫⁻ x, F x ∂(μU d U) :=
  (hinv.measurePreserving hU t).lintegral_comp_emb (measurableEmbedding_add_single _) F

/-- Assume `IsTranslationInvariant U k`, `U` is measurable, and `F` is integrable with respect to
`μU d U`. Then `fun x => F (x + Pi.single k t)` is integrable with respect to `μU d U`. -/
theorem IsTranslationInvariant.integrable_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) {F : (Fin d → ℝ) → ℝ} (hF : Integrable F (μU d U)) :
    Integrable (fun x => F (x + Pi.single k t)) (μU d U) :=
  ((hinv.measurePreserving hU t).integrable_comp_emb (measurableEmbedding_add_single _)).mpr hF

/-- Shifted test functions are test functions on an invariant `U`.
Reference: `Sobolev.IsTranslationInvariant.translate_mem_Cc_inftyU`
(`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`). -/
theorem IsTranslationInvariant.translate_mem_Cc_inftyU (hinv : IsTranslationInvariant U k)
    (t : ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    (fun x => φ (x + Pi.single k t)) ∈ Cc_inftyU d U := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  refine ⟨hc.comp_homeomorph (Homeomorph.addRight (Pi.single k t : Fin d → ℝ)), ?_,
    hsm.comp (contDiff_id.add contDiff_const)⟩
  intro x hx
  have hsub' : tsupport (fun x => φ (x + Pi.single k t)) ⊆
      (fun x : Fin d → ℝ => x + Pi.single k t) ⁻¹' tsupport φ :=
    closure_minimal (fun y hy => subset_tsupport φ hy)
      ((isClosed_tsupport φ).preimage (continuous_add_const (Pi.single k t : Fin d → ℝ)))
  exact (hinv t x).mp (hsub (hsub' hx))

/-- Difference quotients of test functions are test functions on an invariant `U`.
Reference: `Sobolev.IsTranslationInvariant.diffQuot_mem_Cc_inftyU`
(`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`). -/
theorem IsTranslationInvariant.diffQuot_mem_Cc_inftyU (hinv : IsTranslationInvariant U k)
    (h : ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    diffQuot h k φ ∈ Cc_inftyU d U := by
  have h2 := (Cc_inftyU d U).sub_mem (hinv.translate_mem_Cc_inftyU h hφ) hφ
  have h3 : diffQuot h k φ = h⁻¹ • ((fun x => φ (x + Pi.single k h)) - φ) := by
    funext x; simp [diffQuot, smul_eq_mul]
  rw [h3]
  exact (Cc_inftyU d U).smul_mem _ h2

/-- `(Pi.single k a : Fin d → ℝ)` equals `a • (Pi.single k 1 : Fin d → ℝ)`. -/
theorem single_eq_smul_single_one (a : ℝ) :
    (Pi.single k a : Fin d → ℝ) = a • (Pi.single k 1 : Fin d → ℝ) := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- `fun t : ℝ => x + Pi.single k (t * h)` is continuous. -/
theorem continuous_add_single_mul (x : Fin d → ℝ) (h : ℝ) :
    Continuous fun t : ℝ => x + Pi.single k (t * h) := by
  have : (fun t : ℝ => x + Pi.single k (t * h)) =
      fun t => x + (t * h) • (Pi.single k 1 : Fin d → ℝ) := by
    funext t; rw [single_eq_smul_single_one]
  rw [this]
  exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)

/-- The segment `t ↦ x + t h eₖ`. -/
theorem hasDerivAt_add_single_mul (x : Fin d → ℝ) (h t : ℝ) :
    HasDerivAt (fun s : ℝ => x + Pi.single k (s * h)) (Pi.single k h) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * h) h t := by
    simpa using (hasDerivAt_id t).mul_const h
  have h2 : HasDerivAt (fun s : ℝ => (s * h) • (Pi.single k 1 : Fin d → ℝ))
      (h • (Pi.single k 1 : Fin d → ℝ)) t := h1.smul_const _
  have heq : (fun s : ℝ => x + Pi.single k (s * h)) =
      fun s => x + (s * h) • (Pi.single k 1 : Fin d → ℝ) := by
    funext s; rw [single_eq_smul_single_one]
  have h4 : HasDerivAt (fun s : ℝ => x + (s * h) • (Pi.single k 1 : Fin d → ℝ))
      (0 + h • (Pi.single k 1 : Fin d → ℝ)) t := (hasDerivAt_const t x).add h2
  rw [zero_add] at h4
  rw [heq, single_eq_smul_single_one h]
  exact h4

/-- `D_k^h φ (x) = ∫₀¹ ∂ₖφ(x + t h eₖ) dt` for `φ ∈ C¹` and `h ≠ 0`. -/
theorem diffQuot_eq_integral_fderiv {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) {h : ℝ}
    (hh : h ≠ 0) (x : Fin d → ℝ) :
    diffQuot h k φ x =
      ∫ t in Ioc (0:ℝ) 1, fderiv ℝ φ (x + Pi.single k (t * h)) (Pi.single k 1) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => φ (x + Pi.single k (s * h)))
      (h * fderiv ℝ φ (x + Pi.single k (t * h)) (Pi.single k 1)) t := by
    intro t
    let line (s : ℝ) : Fin d → ℝ := x + Pi.single k (s * h)
    have hl : HasDerivAt line (Pi.single k h) t := hasDerivAt_add_single_mul (k := k) x h t
    have hφ' : HasFDerivAt φ (fderiv ℝ φ (line t)) (line t) := (hφd (line t)).hasFDerivAt
    have h1 := hφ'.comp_hasDerivAt t hl
    rw [single_eq_smul_single_one h, map_smul, smul_eq_mul] at h1
    apply hasDerivAt_iff_tendsto_slope.mpr
    exact h1.tendsto_slope
  have hcont : Continuous fun t : ℝ => h * fderiv ℝ φ (x + Pi.single k (t * h)) (Pi.single k 1) :=
    continuous_const.mul (((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_add_single_mul x h)).clm_apply continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hder t) (hcont.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, Pi.single_zero, add_zero] at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  rw [diffQuot, ← intervalIntegral.integral_of_le zero_le_one, ← hFTC]
  field_simp

/-- Lebesgue measure on the unit interval `(0,1]` (a probability measure). -/
noncomputable abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

/-- `unitMeasure` has total mass one. -/
instance : IsProbabilityMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

/-- `avgTranslate h k v x = ∫₀¹ v(x + t h eₖ) dt`. -/
noncomputable def avgTranslate (h : ℝ) (k : Fin d) (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ t, v (x + Pi.single k (t * h)) ∂unitMeasure

/-- The shear `(x, t) ↦ x + t h eₖ`. -/
theorem continuous_shear (h : ℝ) :
    Continuous fun p : (Fin d → ℝ) × ℝ => p.1 + Pi.single k (p.2 * h) := by
  have : (fun p : (Fin d → ℝ) × ℝ => p.1 + Pi.single k (p.2 * h)) =
      fun p => p.1 + (p.2 * h) • (Pi.single k 1 : Fin d → ℝ) := by
    funext p; rw [single_eq_smul_single_one]
  rw [this]
  exact continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)

/-- `fun p : (Fin d → ℝ) × ℝ => p.1 + Pi.single k (p.2 * h)` is measurable. -/
theorem measurable_shear (h : ℝ) :
    Measurable fun p : (Fin d → ℝ) × ℝ => p.1 + Pi.single k (p.2 * h) :=
  (continuous_shear h).measurable

/-- `x + Pi.single k a + Pi.single k b` equals `x + Pi.single k (a + b)`. -/
theorem add_single_add_single (x : Fin d → ℝ) (a b : ℝ) :
    x + Pi.single k a + Pi.single k b = x + Pi.single k (a + b) := by
  rw [add_assoc, Pi.single_add]

/-- Restricted spatial Lebesgue measure is s-finite. -/
instance instSFinite_μU : SFinite (μU d U) := by unfold μU; infer_instance

/-- **Tonelli for the shear**: `∫_U ∫₀¹ F(x + t h eₖ) dt dx = ∫_U F` on an invariant `U`. -/
theorem lintegral_shear (hU : MeasurableSet U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    {F : (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1 + Pi.single k (p.2 * h)) ∂((μU d U).prod unitMeasure) = ∫⁻ x, F x ∂(μU d U) := by
  have hm : AEMeasurable (fun p : (Fin d → ℝ) × ℝ => F (p.1 + Pi.single k (p.2 * h)))
      ((μU d U).prod unitMeasure) := (hF.comp (measurable_shear h)).aemeasurable
  rw [lintegral_prod_symm _ hm]
  simp only [hinv.lintegral_comp hU]
  rw [lintegral_const, measure_univ, mul_one]

/-- A shifted integrable function is integrable on the product `U × (0,1]`. -/
theorem integrable_shear (hU : MeasurableSet U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    {w : (Fin d → ℝ) → ℝ} (hw : StronglyMeasurable w) (hwi : Integrable w (μU d U)) :
    Integrable (fun p : (Fin d → ℝ) × ℝ => w (p.1 + Pi.single k (p.2 * h)))
      ((μU d U).prod unitMeasure) := by
  refine ⟨(hw.comp_measurable (measurable_shear h)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have := lintegral_shear hU hinv h (F := fun x => ‖w x‖ₑ) hw.enorm
  rw [this]
  exact hasFiniteIntegral_iff_enorm.mp hwi.2

/-- If `w` is integrable with respect to `μU d U`, then `(fun p : (Fin d → ℝ) × ℝ => w p.1)` is
integrable with respect to `(μU d U).prod unitMeasure`. -/
theorem integrable_fst_prod_unit {w : (Fin d → ℝ) → ℝ} (hwi : Integrable w (μU d U)) :
    Integrable (fun p : (Fin d → ℝ) × ℝ => w p.1) ((μU d U).prod unitMeasure) :=
  (Integrable.comp_fst_iff (IsProbabilityMeasure.ne_zero unitMeasure)).mpr hwi

/-- For almost every `p` with respect to `(μU d U).prod unitMeasure`, `p.2` belongs to `Ioc (0:ℝ)
1`. -/
theorem ae_prod_snd_mem_Ioc :
    ∀ᵐ p ∂((μU d U).prod unitMeasure), p.2 ∈ Ioc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

/-- If `K` is measurable and `∀ x ∈ C, x + a ∈ K`, then `∫⁻ x in C, F (x + a)` is bounded above by
`∫⁻ x in K, F x`. -/
theorem lintegral_restrict_comp_add_le {F : (Fin d → ℝ) → ℝ≥0∞} {C K : Set (Fin d → ℝ)}
    (hK : MeasurableSet K) (a : Fin d → ℝ) (hCK : ∀ x ∈ C, x + a ∈ K) :
    ∫⁻ x in C, F (x + a) ≤ ∫⁻ x in K, F x := by
  have h1 : ∫⁻ x in C, F (x + a) ≤ ∫⁻ x in (fun x => x + a) ⁻¹' K, F (x + a) :=
    lintegral_mono_set (fun x hx => hCK x hx)
  have h2 : ∫⁻ x in (fun x => x + a) ⁻¹' K, F (x + a) = ∫⁻ x in K, F x :=
    ((measurePreserving_add_right volume a).restrict_preimage hK).lintegral_comp_emb
      (measurableEmbedding_add_single a) F
  exact h1.trans h2.le

/-- If `c` is continuous and `c` has compact support, then there exists `M : ℝ` such that `M` is
nonnegative and for every `x`, the absolute value of `c x` is bounded above by `M`. -/
theorem exists_abs_le_of_hasCompactSupport' {c : (Fin d → ℝ) → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |c x| ≤ M := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport c
  · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

/-- `u ∈ L¹_loc(U)` times a test function is integrable on `U`. -/
theorem integrable_mul_test {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrableOn u U volume) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    Integrable (fun x => u x * φ x) (μU d U) := by
  have h1 : IntegrableOn (fun x => u x * φ x) (tsupport φ) volume :=
    (hu.integrableOn_compact_subset hφ.2.1 hφ.1).mul_continuousOn hφ.2.2.continuous.continuousOn
      hφ.1
  have h2 : Integrable (fun x => u x * φ x) volume :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right u φ).trans (subset_tsupport φ))).mp h1
  exact h2.mono_measure Measure.restrict_le_self


/-- Assume `U` is open, `IsTranslationInvariant U k`, and `u` is locally integrable on `U` with
respect to `volume`. Then `diffQuot h k u` is locally integrable on `U` with respect to `volume`.
-/
theorem locallyIntegrableOn_diffQuot (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) (h : ℝ) :
    LocallyIntegrableOn (diffQuot h k u) U volume := by
  have : diffQuot h k u = h⁻¹ • ((fun x => u (x + Pi.single k h)) - u) := by
    funext x; simp [diffQuot]
  rw [this]
  exact ((locallyIntegrableOn_comp_add_single hU hinv hu h).sub hu).smul _

/-- Assume `U` is open, `IsTranslationInvariant U k`, `v` is strongly measurable, and `v` is
locally integrable on `U` with respect to `volume`. Then `avgTranslate h k v` is locally
integrable on `U` with respect to `volume`. -/
theorem locallyIntegrableOn_avgTranslate (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (hvloc : LocallyIntegrableOn v U volume)
    (h : ℝ) : LocallyIntegrableOn (avgTranslate h k v) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hvloc ⊢
  intro C hCU hC
  set K := (fun p : (Fin d → ℝ) × ℝ => p.1 + Pi.single k (p.2 * h)) '' (C ×ˢ Icc (0:ℝ) 1) with hK
  have hKc : IsCompact K := (hC.prod isCompact_Icc).image (continuous_shear h)
  have hKU : K ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hinv.mem (hCU hp.1) _
  have hvK : Integrable v (volume.restrict K) := hvloc K hKU hKc
  have hint : Integrable (fun p : (Fin d → ℝ) × ℝ => v (p.1 + Pi.single k (p.2 * h)))
      ((volume.restrict C).prod unitMeasure) := by
    refine ⟨(hv.comp_measurable (measurable_shear h)).aestronglyMeasurable, ?_⟩
    have hm : AEMeasurable (fun p : (Fin d → ℝ) × ℝ => ‖v (p.1 + Pi.single k (p.2 * h))‖ₑ)
        ((volume.restrict C).prod unitMeasure) := (hv.enorm.comp (measurable_shear h)).aemeasurable
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hm]
    calc ∫⁻ t, (∫⁻ x in C, ‖v (x + Pi.single k (t * h))‖ₑ) ∂unitMeasure
        ≤ ∫⁻ _t, (∫⁻ x in K, ‖v x‖ₑ) ∂unitMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact lintegral_restrict_comp_add_le (F := fun x => ‖v x‖ₑ)
            hKc.measurableSet (Pi.single k (t * h))
            (fun x hx => ⟨(x, t), ⟨hx, Ioc_subset_Icc_self ht⟩, rfl⟩)
      _ = ∫⁻ x in K, ‖v x‖ₑ := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := hasFiniteIntegral_iff_enorm.mp hvK.2
  exact hint.integral_prod_left

/-- `∫_U D_k^h u · φ = −∫_U u · D_k^{−h} φ` for `φ ∈ C_c^∞(U)` and an invariant `U`. -/
theorem integral_diffQuot_mul (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (h : ℝ) :
    ∫ x, diffQuot h k u x * φ x ∂(μU d U) = - ∫ x, u x * diffQuot (-h) k φ x ∂(μU d U) := by
  have hφ' : (fun y => φ (y + Pi.single k (-h))) ∈ Cc_inftyU d U :=
    hinv.translate_mem_Cc_inftyU (-h) hφ
  have hi1 : Integrable (fun x => u x * φ x) (μU d U) := integrable_mul_test hu hφ
  have hi2 : Integrable (fun x => u x * φ (x + Pi.single k (-h))) (μU d U) :=
    integrable_mul_test hu hφ'
  have hcv : ∫ x, u (x + Pi.single k h) * φ x ∂(μU d U)
      = ∫ x, u x * φ (x + Pi.single k (-h)) ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet h (fun x => u x * φ (x + Pi.single k (-h)))
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have hi3 : Integrable (fun x => u (x + Pi.single k h) * φ x) (μU d U) := by
    have := hinv.integrable_comp hU.measurableSet h hi2
    refine this.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have e1 : ∫ x, diffQuot h k u x * φ x ∂(μU d U)
      = h⁻¹ * ∫ x, u (x + Pi.single k h) * φ x ∂(μU d U) - h⁻¹ * ∫ x, u x * φ x ∂(μU d U) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi3.const_mul _) (hi1.const_mul _)]
    congr 1; funext x; simp only [diffQuot]; ring
  have e2 : ∫ x, u x * diffQuot (-h) k φ x ∂(μU d U)
      = (-h)⁻¹ * ∫ x, u x * φ (x + Pi.single k (-h)) ∂(μU d U)
        - (-h)⁻¹ * ∫ x, u x * φ x ∂(μU d U) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi2.const_mul _) (hi1.const_mul _)]
    congr 1; funext x; simp only [diffQuot]; ring
  rw [e1, e2, hcv]
  ring

/-- **Averaging formula for difference quotients.** If `v = ∂ₖu` weakly on the invariant open set
`U`, then `D_k^h u (x) = ∫₀¹ v(x + t h eₖ) dt` for a.e. `x ∈ U`. -/
theorem diffQuot_ae_eq_avgTranslate (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u v : (Fin d → ℝ) → ℝ} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (huloc : LocallyIntegrableOn u U volume) (hvloc : LocallyIntegrableOn v U volume)
    (hweak : ∀ φ ∈ Cc_inftyU d U,
      ∫ x, u x * fderiv ℝ φ x (Pi.single k 1) ∂(μU d U) = -∫ x, v x * φ x ∂(μU d U))
    {h : ℝ} (hh : h ≠ 0) :
    diffQuot h k u =ᵐ[μU d U] avgTranslate h k v := by
  have hloc1 : LocallyIntegrableOn (diffQuot h k u) U volume :=
    locallyIntegrableOn_diffQuot hU hinv huloc h
  have hloc2 : LocallyIntegrableOn (avgTranslate h k v) U volume :=
    locallyIntegrableOn_avgTranslate hU hinv hv hvloc h
  -- the key identity against test functions
  have key : ∀ φ ∈ Cc_inftyU d U, ∫ x, diffQuot h k u x * φ x ∂(μU d U)
      = ∫ x, avgTranslate h k v x * φ x ∂(μU d U) := by
    intro φ hφ
    have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφc : HasCompactSupport φ := hφ.1
    set K := (fun p : (Fin d → ℝ) × ℝ => p.1 + Pi.single k (p.2 * h)) ''
      (tsupport φ ×ˢ Icc (0:ℝ) 1) with hKdef
    have hKc : IsCompact K := ((hφc : IsCompact (tsupport φ)).prod isCompact_Icc).image
      (continuous_shear h)
    have hKU : K ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hinv.mem (hφ.2.1 hp.1) _
    have hKm : MeasurableSet K := hKc.measurableSet
    -- the partial derivative of `φ` is continuous, bounded and compactly supported
    have hDc : Continuous fun y => fderiv ℝ φ y (Pi.single k 1) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDcs : HasCompactSupport fun y => fderiv ℝ φ y (Pi.single k 1) :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ => T (Pi.single k 1)) rfl
    obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_hasCompactSupport' hDc hDcs
    obtain ⟨M', hM'0, hM'⟩ := exists_abs_le_of_hasCompactSupport' hφ.2.2.continuous hφc
    -- integrable indicator functions
    have hw₁ : Integrable (K.indicator u) (μU d U) :=
      ((integrable_indicator_iff hKm).mpr (huloc.integrableOn_compact_subset hKU hKc)).mono_measure
        Measure.restrict_le_self
    have hw₂ : Integrable (K.indicator v) (μU d U) :=
      ((integrable_indicator_iff hKm).mpr (hvloc.integrableOn_compact_subset hKU hKc)).mono_measure
        Measure.restrict_le_self
    -- Step 1: discrete integration by parts
    have step1 := integral_diffQuot_mul hU hinv huloc hφ h
    -- Step 2: FTC for the test function
    have step2 : ∫ x, u x * diffQuot (-h) k φ x ∂(μU d U)
        = ∫ x, ∫ t, u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1) ∂unitMeasure
            ∂(μU d U) := by
      congr 1; funext x
      rw [diffQuot_eq_integral_fderiv hφ1 (neg_ne_zero.mpr hh) x, ← integral_const_mul]
    -- Step 3: Fubini
    let F₁ (x : Fin d → ℝ) (t : ℝ) := u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1)
    have hint1 : Integrable (fun p : (Fin d → ℝ) × ℝ => F₁ p.1 p.2)
        ((μU d U).prod unitMeasure) := by
      dsimp only [F₁]
      refine Integrable.mono' ((integrable_fst_prod_unit hw₁).norm.const_mul M) ?_ ?_
      · exact ((hu.comp_measurable measurable_fst).mul
          (hDc.comp (continuous_shear (-h))).stronglyMeasurable).aestronglyMeasurable
      · filter_upwards [ae_prod_snd_mem_Ioc (d := d) (U := U)] with p hp
        by_cases hz : fderiv ℝ φ (p.1 + Pi.single k (p.2 * -h)) (Pi.single k 1) = 0
        · rw [hz, mul_zero, norm_zero]; positivity
        · have hmem : p.1 + Pi.single k (p.2 * -h) ∈ tsupport φ := by
            have h1 : fderiv ℝ φ (p.1 + Pi.single k (p.2 * -h)) ≠ 0 :=
              fun h0 => hz (by rw [h0]; rfl)
            exact tsupport_fderiv_subset ℝ (subset_tsupport _ h1)
          have hK1 : p.1 ∈ K := by
            refine ⟨(p.1 + Pi.single k (p.2 * -h), p.2), ⟨hmem, Ioc_subset_Icc_self hp⟩, ?_⟩
            show p.1 + Pi.single k (p.2 * -h) + Pi.single k (p.2 * h) = p.1
            rw [add_single_add_single]
            have : p.2 * -h + p.2 * h = 0 := by ring
            rw [this, Pi.single_zero, add_zero]
          rw [indicator_of_mem hK1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    have step3 := integral_integral_swap (f := F₁) hint1
    dsimp only [F₁] at step3
    -- Step 4: the weak derivative against the shifted test function
    have step4 : ∀ t : ℝ, ∫ x, u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1) ∂(μU d U)
        = -∫ x, v x * φ (x + Pi.single k (t * -h)) ∂(μU d U) := by
      intro t
      have := hweak _ (hinv.translate_mem_Cc_inftyU (t * -h) hφ)
      have e : ∀ x, fderiv ℝ (fun y => φ (y + Pi.single k (t * -h))) x = fderiv ℝ φ (x + Pi.single k (t * -h)) :=
        fun x => fderiv_comp_add_right (f := φ) (x := x) _
      simp only [e] at this
      exact this
    -- Step 5: change of variables
    have step5 : ∀ t : ℝ, ∫ x, v x * φ (x + Pi.single k (t * -h)) ∂(μU d U)
        = ∫ x, v (x + Pi.single k (t * h)) * φ x ∂(μU d U) := by
      intro t
      have := hinv.integral_comp hU.measurableSet (t * h)
        (fun x => v x * φ (x + Pi.single k (t * -h)))
      rw [← this]
      congr 1; funext x
      rw [add_single_add_single]
      have : t * h + t * -h = 0 := by ring
      rw [this, Pi.single_zero, add_zero]
    -- Step 6: Fubini back
    let F₂ (x : Fin d → ℝ) (t : ℝ) := v (x + Pi.single k (t * h)) * φ x
    have hint2 : Integrable (fun p : (Fin d → ℝ) × ℝ => F₂ p.1 p.2)
        ((μU d U).prod unitMeasure) := by
      dsimp only [F₂]
      refine Integrable.mono'
        ((integrable_shear hU.measurableSet hinv h (hv.indicator hKm) hw₂).norm.const_mul M') ?_ ?_
      · exact ((hv.comp_measurable (measurable_shear h)).mul
          (hφ.2.2.continuous.comp continuous_fst).stronglyMeasurable).aestronglyMeasurable
      · filter_upwards [ae_prod_snd_mem_Ioc (d := d) (U := U)] with p hp
        by_cases hz : φ p.1 = 0
        · rw [hz, mul_zero, norm_zero]; positivity
        · have hK1 : p.1 + Pi.single k (p.2 * h) ∈ K :=
            ⟨p, ⟨subset_tsupport _ hz, Ioc_subset_Icc_self hp⟩, rfl⟩
          rw [indicator_of_mem hK1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM' _) (abs_nonneg _)
    have step6 := integral_integral_swap (f := F₂) hint2
    dsimp only [F₂] at step6
    -- Step 7: pull `φ x` out of the inner integral
    have step7 : ∀ x, ∫ t, v (x + Pi.single k (t * h)) * φ x ∂unitMeasure
        = avgTranslate h k v x * φ x := fun x => integral_mul_const (φ x) _
    calc ∫ x, diffQuot h k u x * φ x ∂(μU d U)
        = -∫ x, u x * diffQuot (-h) k φ x ∂(μU d U) := step1
      _ = -∫ x, ∫ t, u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1) ∂unitMeasure
            ∂(μU d U) := by rw [step2]
      _ = -∫ t, ∫ x, u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1) ∂(μU d U)
            ∂unitMeasure := by rw [step3]
      _ = -∫ t, -∫ x, v x * φ (x + Pi.single k (t * -h)) ∂(μU d U) ∂unitMeasure := by
            simp only [step4]
      _ = ∫ t, ∫ x, v (x + Pi.single k (t * h)) * φ x ∂(μU d U) ∂unitMeasure := by
            rw [integral_neg, neg_neg]; simp only [step5]
      _ = ∫ x, ∫ t, v (x + Pi.single k (t * h)) * φ x ∂unitMeasure ∂(μU d U) := by rw [step6]
      _ = ∫ x, avgTranslate h k v x * φ x ∂(μU d U) := by simp only [step7]
  -- du Bois-Reymond
  have hzero : ∀ᵐ x ∂volume, x ∈ U → (diffQuot h k u - avgTranslate h k v) x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc1.sub hloc2) ?_
    intro g hg hgc hgs
    have hgm : g ∈ Cc_inftyU d U := ⟨hgc, hgs, hg⟩
    rw [← integral_muU_eq_volume_of_Cc hU hgm]
    have hi1 := integrable_mul_test hloc1 hgm
    have hi2 := integrable_mul_test hloc2 hgm
    have : ∫ x, g x • (diffQuot h k u - avgTranslate h k v) x ∂(μU d U)
        = ∫ x, diffQuot h k u x * g x ∂(μU d U) - ∫ x, avgTranslate h k v x * g x ∂(μU d U) := by
      rw [← integral_sub hi1 hi2]
      congr 1; funext x; simp only [Pi.sub_apply, smul_eq_mul]; ring
    rw [this, key g hgm, sub_self]
  show diffQuot h k u =ᵐ[volume.restrict U] avgTranslate h k v
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [hzero] with x hx hxU
  have := hx hxU
  rw [Pi.sub_apply, sub_eq_zero] at this
  exact this

/-- Jensen: `‖∫ G‖ₑ^p ≤ ∫⁻ ‖G‖ₑ^p` for a probability measure and `1 ≤ p`. -/
theorem enorm_integral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {G : α → ℝ} (hG : AEStronglyMeasurable G μ) {p : ℝ} (hp : 1 ≤ p) :
    ‖∫ t, G t ∂μ‖ₑ ^ p ≤ ∫⁻ t, ‖G t‖ₑ ^ p ∂μ :=
  calc ‖∫ t, G t ∂μ‖ₑ ^ p ≤ (∫⁻ t, ‖G t‖ₑ ∂μ) ^ p :=
        ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by linarith)
    _ ≤ ∫⁻ t, ‖G t‖ₑ ^ p ∂μ := lintegral_pow_le_of_probability measure_univ hG.enorm hp

/-- Pointwise Jensen bound for `avgTranslate h k v x − v x` (with the convention that a
non-integrable integrand gives `∫ = 0`, which makes the right side infinite). -/
theorem enorm_avgTranslate_sub_rpow_le {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (h : ℝ)
    (x : Fin d → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ‖avgTranslate h k v x - v x‖ₑ ^ p
      ≤ ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p ∂unitMeasure := by
  have hmeas : AEStronglyMeasurable (fun t => v (x + Pi.single k (t * h))) unitMeasure :=
    (hv.comp_measurable (continuous_add_single_mul x h).measurable).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun t => v (x + Pi.single k (t * h)) - v x) unitMeasure :=
    hmeas.sub aestronglyMeasurable_const
  by_cases hint : Integrable (fun t => v (x + Pi.single k (t * h))) unitMeasure
  · have e : avgTranslate h k v x - v x
        = ∫ t, (v (x + Pi.single k (t * h)) - v x) ∂unitMeasure := by
      rw [integral_sub hint (integrable_const _), integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    rw [e]
    exact enorm_integral_rpow_le hmeas' hp
  · have htop : ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p ∂unitMeasure = ⊤ := by
      by_contra hne
      have hlt : ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p ∂unitMeasure < ⊤ :=
        lt_top_iff_ne_top.mpr hne
      have h1 : (∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ∂unitMeasure) ^ p < ⊤ :=
        lt_of_le_of_lt (lintegral_pow_le_of_probability measure_univ hmeas'.enorm hp) hlt
      have h2 : ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ∂unitMeasure < ⊤ := by
        by_contra h2
        rw [not_lt, top_le_iff] at h2
        rw [h2, ENNReal.top_rpow_of_pos (by linarith)] at h1
        exact lt_irrefl _ h1
      have hint2 : Integrable (fun t => v (x + Pi.single k (t * h)) - v x) unitMeasure :=
        ⟨hmeas', hasFiniteIntegral_iff_enorm.mpr h2⟩
      have := hint2.add (integrable_const (v x))
      exact hint (this.congr (Eventually.of_forall fun t => by simp))
    rw [htop]; exact le_top

/-- Translation continuity in `L^p(U)` along an invariant direction. -/
theorem tendsto_eLpNorm_translate_single_sub (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) (hvp : MemLp v p (μU d U)) :
    Tendsto (fun a : ℝ => eLpNorm (fun x => v (x + Pi.single k a) - v x) p (μU d U)) (𝓝 0) (𝓝 0) := by
  have hf : MemLp (U.indicator v) p volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hvp
  have htr := tendsto_eLpNorm_translate_sub hp1 hpt hf
  have hsingle : Tendsto (fun a : ℝ => (Pi.single k a : Fin d → ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun a : ℝ => (Pi.single k a : Fin d → ℝ) := by
      have : (fun a : ℝ => (Pi.single k a : Fin d → ℝ)) = fun a => a • (Pi.single k 1 : Fin d → ℝ) := by
        funext a; rw [single_eq_smul_single_one]
      rw [this]; exact continuous_id.smul continuous_const
    have := hc.tendsto 0
    rwa [Pi.single_zero] at this
  have hle : ∀ a : ℝ, eLpNorm (fun x => v (x + Pi.single k a) - v x) p (μU d U)
      ≤ eLpNorm (fun x => U.indicator v (x + Pi.single k a) - U.indicator v x) p volume := by
    intro a
    have e1 : eLpNorm (fun x => v (x + Pi.single k a) - v x) p (μU d U)
        = eLpNorm (fun x => U.indicator v (x + Pi.single k a) - U.indicator v x) p (μU d U) := by
      refine eLpNorm_congr_ae ?_
      unfold μU
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [indicator_of_mem hx, indicator_of_mem (hinv.mem hx a)]
    rw [e1]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htr.comp hsingle)
    (fun _ => bot_le) hle

/-- **Convergence of the averages**: `∫₀¹ v(· + t h eₖ) dt → v` in `L^p(U)` as `h → 0`
(`1 ≤ p < ∞`, `v ∈ L^p(U)`). -/
theorem tendsto_eLpNorm_avgTranslate_sub (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hvp : MemLp v p (μU d U)) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => avgTranslate h k v x - v x) p (μU d U)) (𝓝 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp1
    rwa [ENNReal.toReal_one] at this
  have hq0 : 0 < p.toReal := by linarith
  have htr := tendsto_eLpNorm_translate_single_sub hU hinv hp1 hpt hvp
  rw [ENNReal.tendsto_nhds_zero] at htr ⊢
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (htr ε hε)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ0, fun h hh => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hh
  -- for every `t ∈ (0,1]`, `‖τ_{th} v − v‖_p ≤ ε`
  have hslice : ∀ t ∈ Ioc (0:ℝ) 1,
      ∫⁻ x, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂(μU d U) ≤ ε ^ p.toReal := by
    intro t ht
    have hth : dist (t * h) 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
      calc |t| * |h| ≤ 1 * |h| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        _ = |h| := one_mul _
        _ < δ := hh
    have h1 := hδ hth
    have hmeas : AEStronglyMeasurable (fun x => v (x + Pi.single k (t * h)) - v x) (μU d U) :=
      ((hv.comp_measurable (measurable_id.add measurable_const)).sub hv).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hmeas] at h1
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
    exact ENNReal.rpow_le_rpow h1 hq0.le
  have hm : AEMeasurable
      (fun z : (Fin d → ℝ) × ℝ => ‖v (z.1 + Pi.single k (z.2 * h)) - v z.1‖ₑ ^ p.toReal)
      ((μU d U).prod unitMeasure) :=
    (((hv.comp_measurable (measurable_shear h)).sub (hv.comp_measurable measurable_fst)).enorm.pow_const
      p.toReal).aemeasurable
  have hb1 : ∫⁻ x, ‖avgTranslate h k v x - v x‖ₑ ^ p.toReal ∂(μU d U)
      ≤ ∫⁻ x, ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂unitMeasure ∂(μU d U) :=
    lintegral_mono fun x => enorm_avgTranslate_sub_rpow_le hv h x hq1
  have hb2 : ∫⁻ x, ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂unitMeasure ∂(μU d U)
      = ∫⁻ t, (∫⁻ x, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂(μU d U)) ∂unitMeasure := by
    rw [← lintegral_prod _ hm, lintegral_prod_symm _ hm]
  have hb3 : ∫⁻ t, (∫⁻ x, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂(μU d U)) ∂unitMeasure
      ≤ ε ^ p.toReal := by
    calc ∫⁻ t, (∫⁻ x, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂(μU d U)) ∂unitMeasure
        ≤ ∫⁻ _t, ε ^ p.toReal ∂unitMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hslice t ht
      _ = ε ^ p.toReal := by rw [lintegral_const, measure_univ, mul_one]
  have hbound : ∫⁻ x, ‖avgTranslate h k v x - v x‖ₑ ^ p.toReal ∂(μU d U) ≤ ε ^ p.toReal :=
    hb1.trans (hb2 ▸ hb3)
  have havg : StronglyMeasurable (avgTranslate h k v) :=
    (hv.comp_measurable (measurable_shear h)).integral_prod_right'
  have havgSub : AEStronglyMeasurable (fun x => avgTranslate h k v x - v x) (μU d U) :=
    (havg.sub hv).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hp0 hpt havgSub,
    eLpNorm'_eq_lintegral_enorm]
  calc (∫⁻ x, ‖avgTranslate h k v x - v x‖ₑ ^ p.toReal ∂(μU d U)) ^ (1 / p.toReal)
      ≤ (ε ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hbound (by positivity)
    _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- The translate `τ_t f = f(· + t eₖ)` of an `L¹_loc(U)` class, `U` invariant in direction `k`.
Reference: `Sobolev.translateClassU`
(`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`). -/
noncomputable def translateClassU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (f : Lp_locU d 1 U) : Lp_locU d 1 U :=
  ⟨(f : (Fin d → ℝ) →ₘ[μU d U] ℝ).compMeasurePreserving (fun x => x + Pi.single k t)
      (hinv.measurePreserving hU.measurableSet t), by
    intro C hC hCU
    have hae : ⇑((f : (Fin d → ℝ) →ₘ[μU d U] ℝ).compMeasurePreserving (fun x => x + Pi.single k t)
        (hinv.measurePreserving hU.measurableSet t)) =ᵐ[μU d U]
        fun x => (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) :=
      AEEqFun.coeFn_compMeasurePreserving _ _
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl) hae)).mpr ?_
    have h := locallyIntegrableOn_comp_add_single hU hinv
      (LplocLocallyIntegU d 1 le_rfl U hU f.prop) t
    rw [locallyIntegrableOn_iff hU.isLocallyClosed] at h
    exact memLp_one_iff_integrable.mpr (h C hCU hC)⟩

/-- Reference: `Sobolev.translateClassU_coe`. -/
theorem translateClassU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (f : Lp_locU d 1 U) :
    ((translateClassU hU hinv t f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) :=
  AEEqFun.coeFn_compMeasurePreserving _ (hinv.measurePreserving hU.measurableSet t)

/-- **Weak derivatives commute with translation** on an invariant open set: if `Df = ∂ˢf` weakly
on `U`, then `τ_t Df = ∂ˢ(τ_t f)`.
Reference: `Sobolev.isWeakMultiDerivU_translateClassU`
(`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`).
[uses: translateClassU_coe, IsTranslationInvariant.measurePreserving,
Library.isWeakMultiDerivU_iff] -/
theorem isWeakMultiDerivU_translateClassU (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    (t : ℝ) {n : ℕ} (s : Fin n → Fin d) {f Df : Lp_locU d 1 U}
    (hf : IsWeakMultiDerivU U s f Df) :
    IsWeakMultiDerivU U s (translateClassU hU hinv t f) (translateClassU hU hinv t Df) := by
  intro ψ hψ
  have hψ' : (fun y => ψ (y + Pi.single k (-t))) ∈ Cc_inftyU d U :=
    hinv.translate_mem_Cc_inftyU (-t) hψ
  have hD : ∀ y, iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s)
      = iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s) := by
    intro y; rw [iteratedFDeriv_comp_add_right]
  have step1 : ∫ x, ((translateClassU hU hinv t f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x •
        iteratedFDeriv ℝ n ψ x (unitSeq s) ∂(μU d U)
      = ∫ x, (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) • iteratedFDeriv ℝ n ψ x (unitSeq s)
          ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClassU_coe hU hinv t f] with x hx
    rw [hx]
  have step2 : ∫ x, (f : (Fin d → ℝ) → ℝ) (x + Pi.single k t) • iteratedFDeriv ℝ n ψ x (unitSeq s)
        ∂(μU d U)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s)
          ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet t
      (fun y => (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s))
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have step3 : ∫ y, (f : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ n ψ (y + Pi.single k (-t)) (unitSeq s)
        ∂(μU d U)
      = ∫ y, (f : (Fin d → ℝ) → ℝ) y •
          iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s) ∂(μU d U) := by
    congr 1; funext y; rw [hD]
  have step4 : ∫ y, (f : (Fin d → ℝ) → ℝ) y •
        iteratedFDeriv ℝ n (fun z => ψ (z + Pi.single k (-t))) y (unitSeq s) ∂(μU d U)
      = (-1 : ℝ) ^ n • ∫ y, ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U) :=
    (isWeakMultiDerivU_iff.mp hf) _ hψ'
  have step5 : ∫ y, ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y ∂(μU d U)
      = ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + Pi.single k t) ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet t
      (fun y => ψ (y + Pi.single k (-t)) • (Df : (Fin d → ℝ) → ℝ) y)
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have step6 : ∫ x, ψ x • (Df : (Fin d → ℝ) → ℝ) (x + Pi.single k t) ∂(μU d U)
      = ∫ x, ψ x • ((translateClassU hU hinv t Df : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x
          ∂(μU d U) := by
    refine integral_congr_ae ?_
    filter_upwards [translateClassU_coe hU hinv t Df] with x hx
    rw [hx]
  rw [step1, step2, step3, step4, step5, step6]

variable {m : ℕ} {p : ℝ≥0∞}

variable {m : ℕ} {p : ℝ≥0∞}

/-- The translate `τ_t u = u(· + t eₖ) ∈ W^{m,p}(U)` of `u ∈ W^{m,p}(U)`, `U` invariant.
Reference: `Sobolev.translateWkpU`
(`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`). -/
noncomputable def translateWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) : WkpU d m p U hU :=
  ⟨translateClassU hU hinv t u.val, by
    refine ⟨?_, fun n hn s => ?_⟩
    · refine (memLp_congr_ae (translateClassU_coe hU hinv t u.val)).mpr ?_
      exact (WkpU.memLp u).comp_measurePreserving (hinv.measurePreserving hU.measurableSet t)
    · have hIs := isWeakMultiDerivU_translateClassU hU hinv t s
        (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
      refine ⟨⟨_, hIs⟩, ?_⟩
      have huniq := WeakmultiderivU_unique hU s (translateClassU hU hinv t u.val) ⟨_, hIs⟩ _ hIs
      refine (memLp_congr_ae huniq).mpr ?_
      refine (memLp_congr_ae (translateClassU_coe hU hinv t _)).mpr ?_
      exact (WkpU.weakDeriv_memLp u n hn s).comp_measurePreserving
        (hinv.measurePreserving hU.measurableSet t)⟩

/-- Reference: `Sobolev.translateWkpU_coe`. -/
theorem translateWkpU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) :
    ⇑(translateWkpU hU hinv t u) =ᵐ[μU d U] fun x => u (x + Pi.single k t) :=
  translateClassU_coe hU hinv t u.val

/-- `D^s (τ_t u) = τ_t (D^s u)` a.e.
Reference: `Sobolev.weakDeriv_translateWkpU_ae`. -/
theorem weakDeriv_translateWkpU_ae (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (t : ℝ)
    (u : WkpU d m p U hU) (n : ℕ+) (hn : n ≤ m) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (translateWkpU hU hinv t u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) (x + Pi.single k t) := by
  have hIs := isWeakMultiDerivU_translateClassU hU hinv t s
    (WeakmultiderivU_spec U u.val s (WkpU.hasWeakDeriv u n hn s))
  have huniq := WeakmultiderivU_unique hU s (translateClassU hU hinv t u.val)
    (WkpU.hasWeakDeriv (translateWkpU hU hinv t u) n hn s) _ hIs
  exact huniq.trans (translateClassU_coe hU hinv t _)

/-- The **difference quotient operator** `D_k^h u = h⁻¹ (τ_h u − u) ∈ W^{m,p}(U)`.
Encoding: the Sobolev-valued operator of the reference, the natural constructor;
`diffQuotWkpU_coe` exposes its ambient description `⇑(D_k^h u) =ᵐ diffQuot h k u`.
Reference: `Sobolev.diffQuotWkpU`
(`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`). -/
noncomputable def diffQuotWkpU (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) : WkpU d m p U hU :=
  h⁻¹ • (translateWkpU hU hinv h u - u)

/-- The difference quotient operator is the function-level difference quotient a.e.
Reference: `Sobolev.diffQuotWkpU_coe`. -/
theorem diffQuotWkpU_coe (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) :
    ⇑(diffQuotWkpU hU hinv h u) =ᵐ[μU d U] diffQuot h k (u : (Fin d → ℝ) → ℝ) := by
  filter_upwards [WkpU.coeFn_smul h⁻¹ (translateWkpU hU hinv h u - u),
    WkpU.coeFn_sub' (translateWkpU hU hinv h u) u, translateWkpU_coe hU hinv h u] with x h1 h2 h3
  rw [diffQuotWkpU]
  rw [h1, h2, h3]
  rfl

/-- [tbnode: ref:524bf32519344cde9d2fa480] **Weak derivatives commute with difference
quotients**: for `U` open and invariant in direction `eₖ`, `u ∈ W^{m,p}(U)` and a weak derivative
`∂ˢ` of order `1 ≤ n ≤ m`, `∂ˢ(D_k^h u) = D_k^h(∂ˢu)` a.e. on `U`.
Reference: `Sobolev.weakDeriv_diffQuotWkpU_ae`
(`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`). -/
theorem weakDeriv_diffQuotWkpU_ae (hU : IsOpen U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    (u : WkpU d m p U hU) (n : ℕ+) (hn : n ≤ m) (s : Fin n → Fin d) :
    (WkpU.weakDeriv (diffQuotWkpU hU hinv h u) n hn s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] diffQuot h k (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) := by
  filter_upwards [WkpU.weakDeriv_smul h⁻¹ (translateWkpU hU hinv h u - u) n hn s,
    WkpU.weakDeriv_sub (translateWkpU hU hinv h u) u n hn s,
    weakDeriv_translateWkpU_ae hU hinv h u n hn s] with x h1 h2 h3
  rw [diffQuotWkpU]
  rw [h1, h2, h3]
  rfl

/-- [tbnode: ref:26b4696c26c91eff30e388d3] **Convergence of difference quotients in `Lᵖ`**: if
`U ⊆ ℝᵈ` is open and invariant in direction `eₖ`, `1 ≤ p < ∞` and `u ∈ W^{1,p}(U)`, then
`‖D_k^h u − ∂ₖu‖_{Lᵖ(U)} → 0` as `h → 0`, `h ≠ 0`.
Reference: `Sobolev.WkpU.tendsto_eLpNorm_diffQuot_sub`
(`PDE/FunctionSpaces/SobolevSpace/DifferenceQuotientEstimates.lean`).
[uses: IsTranslationInvariant.measurePreserving, locallyIntegrableOn_comp_add_single] -/
theorem WkpU.tendsto_eLpNorm_diffQuot_sub {hU : IsOpen U} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (hinv : IsTranslationInvariant U k) (u : WkpU d 1 p U hU) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => diffQuot h k (u : (Fin d → ℝ) → ℝ) x -
        (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) x) p (μU d U))
      (𝓝[≠] 0) (𝓝 0) := by
  have hspec := WeakmultiderivU_spec U u.val (fun _ : Fin 1 => k) (WkpU.hasWeakDeriv u 1 le_rfl _)
  have hweak : ∀ φ ∈ Cc_inftyU d U,
      ∫ x, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single k 1) ∂(μU d U)
        = -∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U) :=
    (isWeakMultiDerivU_fin_one_iff k u.val _).mp hspec
  have havg : ∀ {h : ℝ}, h ≠ 0 → diffQuot h k (u : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      avgTranslate h k (WkpU.weakDeriv u 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ) := fun hh =>
    diffQuot_ae_eq_avgTranslate hU hinv (AEEqFun.stronglyMeasurable _)
      (AEEqFun.stronglyMeasurable _) (LplocLocallyIntegU d 1 le_rfl U hU u.val.prop)
      (LplocLocallyIntegU d 1 le_rfl U hU
        (WeakmultiderivU U u.val (fun _ : Fin 1 => k) (WkpU.hasWeakDeriv u 1 le_rfl _)).prop)
      hweak hh
  have h1 := (tendsto_eLpNorm_avgTranslate_sub hU hinv (AEEqFun.stronglyMeasurable _) Fact.out hpt
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => k))).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine (eLpNorm_congr_ae ?_).symm
  filter_upwards [havg hh] with x hx
  rw [hx]

/-- [tbnode: ref:e9ec35f828206b80ee4cd227] **Tangential difference quotients preserve
`W₀^{1,p}`**: let `U ⊆ ℝᵈ` be open and invariant in direction `eₖ`, `1 ≤ p`. If
`u ∈ W₀^{1,p}(U)` (the `W^{1,p}`-closure of `C_c^∞(U)`), then for every `h` the difference
quotient `D_k^h u` also lies in `W₀^{1,p}(U)`.
Reference: `Sobolev.diffQuotWkpU_mem_WkpU0`
(`PDE/FunctionSpaces/SobolevSpace/TangentialDifferenceQuotientW0.lean`).
[uses: diffQuotWkpU_coe, weakDeriv_diffQuotWkpU_ae, IsTranslationInvariant.measurePreserving,
Library.WkpU.tendsto_iff_all_derivELpNorm] -/
theorem diffQuotWkpU_mem_WkpU0 (hU : IsOpen U) (hinv : IsTranslationInvariant U k) [Fact (1 ≤ p)]
    (h : ℝ) {u : WkpU d 1 p U hU} (hu : u ∈ WkpU0 d 1 p U hU) :
    diffQuotWkpU hU hinv h u ∈ WkpU0 d 1 p U hU := by
  have eLpNorm_diffQuot_le_const_mul : ∀ {v : (Fin d → ℝ) → ℝ},
      AEStronglyMeasurable v (μU d U) →
      eLpNorm (diffQuot h k v) p (μU d U) ≤ (2 * ‖h⁻¹‖ₑ) * eLpNorm v p (μU d U) := by
    intro v hv
    have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hmp := hinv.measurePreserving hU.measurableSet h
    have h1 := eLpNorm_sub_le (f := fun x => v (x + Pi.single k h)) (g := v) (μ := μU d U) hp1
    have h2 := eLpNorm_comp_measurePreserving (p := p) (g := v) hv hmp
    have h3 : eLpNorm (fun x => v (x + Pi.single k h)) p (μU d U) = eLpNorm v p (μU d U) := h2
    rw [h3, ← two_mul] at h1
    have h1' : eLpNorm (fun x => v (x + Pi.single k h) - v x) p (μU d U)
        ≤ 2 * eLpNorm v p (μU d U) := h1
    have h4 : diffQuot h k v = h⁻¹ • (fun x => v (x + Pi.single k h) - v x) := by
      funext x; simp only [diffQuot, Pi.smul_apply, smul_eq_mul]
    rw [h4, eLpNorm_const_smul]
    have h5 : ‖h⁻¹‖ₑ * eLpNorm (fun x => v (x + Pi.single k h) - v x) p (μU d U)
        ≤ ‖h⁻¹‖ₑ * (2 * eLpNorm v p (μU d U)) := mul_le_mul' le_rfl h1'
    rw [mul_left_comm, ← mul_assoc] at h5
    exact h5
  have hu' : u ∈ closure (WkpU0.baseSet d 1 p U hU) := hu
  obtain ⟨φ, hφb, hφlim⟩ := mem_closure_iff_seq_limit.mp hu'
  choose ψ hψ hφψ using hφb
  have hC : (2 * ‖h⁻¹‖ₑ) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) enorm_ne_top
  show diffQuotWkpU hU hinv h u ∈ closure (WkpU0.baseSet d 1 p U hU)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => diffQuotWkpU hU hinv h (φ n)) ?_
    (Eventually.of_forall fun n => ?_)
  · rw [WkpU.tendsto_iff_all_derivELpNorm] at hφlim ⊢
    intro n s
    have hlim := hφlim n s
    rcases n with ⟨m, hm⟩
    cases m with
    | zero =>
      simp only [WkpU.derivELpNorm] at hlim ⊢
      have hbound : ∀ j, eLpNorm ⇑(diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u) p (μU d U)
          ≤ (2 * ‖h⁻¹‖ₑ) * eLpNorm ⇑(φ j - u) p (μU d U) := by
        intro j
        have e1 : ⇑(diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u) =ᵐ[μU d U]
            diffQuot h k ((φ j : (Fin d → ℝ) → ℝ) - (u : (Fin d → ℝ) → ℝ)) := by
          filter_upwards [WkpU.coeFn_sub' (diffQuotWkpU hU hinv h (φ j)) (diffQuotWkpU hU hinv h u),
            diffQuotWkpU_coe hU hinv h (φ j), diffQuotWkpU_coe hU hinv h u] with x h1 h2 h3
          rw [h1, h2, h3]; simp only [diffQuot, Pi.sub_apply]; ring
        rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae (WkpU.coeFn_sub' (φ j) u)]
        exact eLpNorm_diffQuot_le_const_mul
          ((φ j).val.val.aestronglyMeasurable.sub u.val.val.aestronglyMeasurable)
      have h2 := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
      rw [mul_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) hbound
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [WkpU.derivELpNorm] at hlim ⊢
      split_ifs at hlim ⊢ with hn
      · have hbound : ∀ j, eLpNorm
            ⇑(WkpU.weakDeriv (diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u) ⟨0 + 1, Nat.succ_pos 0⟩ hn s)
              p (μU d U)
            ≤ (2 * ‖h⁻¹‖ₑ) * eLpNorm ⇑(WkpU.weakDeriv (φ j - u) ⟨0 + 1, Nat.succ_pos 0⟩ hn s) p (μU d U) := by
          intro j
          have e1 : ⇑(WkpU.weakDeriv (diffQuotWkpU hU hinv h (φ j) - diffQuotWkpU hU hinv h u)
              ⟨0 + 1, Nat.succ_pos 0⟩ hn s) =ᵐ[μU d U]
              diffQuot h k ((WkpU.weakDeriv (φ j) ⟨0 + 1, Nat.succ_pos 0⟩ hn s : (Fin d → ℝ) → ℝ)
                - (WkpU.weakDeriv u ⟨0 + 1, Nat.succ_pos 0⟩ hn s : (Fin d → ℝ) → ℝ)) := by
            filter_upwards [WkpU.weakDeriv_sub (diffQuotWkpU hU hinv h (φ j)) (diffQuotWkpU hU hinv h u)
              ⟨0 + 1, Nat.succ_pos 0⟩ hn s,
              weakDeriv_diffQuotWkpU_ae hU hinv h (φ j) ⟨0 + 1, Nat.succ_pos 0⟩ hn s,
              weakDeriv_diffQuotWkpU_ae hU hinv h u ⟨0 + 1, Nat.succ_pos 0⟩ hn s] with x h1 h2 h3
            rw [h1, h2, h3]; simp only [diffQuot, Pi.sub_apply]; ring
          rw [eLpNorm_congr_ae e1,
            eLpNorm_congr_ae (WkpU.weakDeriv_sub (φ j) u ⟨0 + 1, Nat.succ_pos 0⟩ hn s)]
          exact eLpNorm_diffQuot_le_const_mul
            ((WkpU.weakDeriv (φ j) ⟨0 + 1, Nat.succ_pos 0⟩ hn s).aestronglyMeasurable.sub
              (WkpU.weakDeriv u ⟨0 + 1, Nat.succ_pos 0⟩ hn s).aestronglyMeasurable)
        have h2 := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
        rw [mul_zero] at h2
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) hbound
      · exact tendsto_const_nhds
  · refine ⟨diffQuot h k (ψ n), hinv.diffQuot_mem_Cc_inftyU h (hψ n), ?_⟩
    have h2 : (fun x => (φ n : (Fin d → ℝ) → ℝ) (x + Pi.single k h)) =ᵐ[μU d U]
        fun x => ψ n (x + Pi.single k h) :=
      (hinv.measurePreserving hU.measurableSet h).quasiMeasurePreserving.ae_eq_comp (hφψ n)
    filter_upwards [diffQuotWkpU_coe hU hinv h (φ n), h2, hφψ n] with x hx1 hx2 hx3
    have hx2' : (φ n : (Fin d → ℝ) → ℝ) (x + Pi.single k h) = ψ n (x + Pi.single k h) := hx2
    rw [hx1]
    simp only [diffQuot]
    rw [hx2', hx3]

end Sobolev

end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

/-- [tbnode: ref:85f3494878d892932c3c1170] **`∂ⱼf ∈ W^{1,p}(U)` for `f ∈ W^{2,p}(U)`, with weak
derivatives the second weak derivatives of `f`**: `∂ₖ(∂ⱼf) = D^{(j,k)}f` a.e. on `U`.
The element is the Library's `Library.Sobolev.WkpU.derivElem f j` (`W^{k+1,p} → W^{k,p}`; the
reference's `WkpU.partialElem` is the same construction at `k = 1`, so no second definition is
introduced); this theorem is its derivative clause (the reference's
`WkpU.weakDeriv_partialElem_ae`).
[uses: Library.Sobolev.WkpU.isWeakMultiDerivU_weakDerivClass_cons,
Library.WeakmultiderivU_unique] -/
theorem WkpU.weakDeriv_derivElem_ae {U : Set (Fin d → ℝ)} {hU : IsOpen U} {p : ℝ≥0∞}
    (f : WkpU d 2 p U hU) (j k : Fin d) :
    (WkpU.weakDeriv (WkpU.derivElem f j) 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (WkpU.weakDeriv f 2 le_rfl ![j, k] : (Fin d → ℝ) → ℝ) := by
  have h := WkpU.isWeakMultiDerivU_weakDerivClass_cons (k := 1) f j (n := 1) le_rfl (fun _ => k)
  have hs : (Fin.cons j (fun _ : Fin 1 => k) : Fin 2 → Fin d) = ![j, k] := by
    funext a; fin_cases a <;> rfl
  have h2 : ∀ s : Fin 2 → Fin d, s = ![j, k] →
      IsWeakMultiDerivU U (fun _ : Fin 1 => k) (WkpU.derivElem f j).val
        (WkpU.weakDerivClass f 2 le_rfl s) →
      (WkpU.weakDeriv (WkpU.derivElem f j) 1 le_rfl (fun _ => k) : (Fin d → ℝ) → ℝ)
        =ᵐ[μU d U] (WkpU.weakDeriv f 2 le_rfl ![j, k] : (Fin d → ℝ) → ℝ) := by
    intro s hs hh
    subst hs
    exact WeakmultiderivU_unique hU (fun _ : Fin 1 => k) (WkpU.derivElem f j).val
      (WkpU.hasWeakDeriv (WkpU.derivElem f j) 1 le_rfl _) _ hh
  exact h2 _ hs h

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {k : Fin d} {p : ℝ≥0∞}

end Sobolev

end

end Library
