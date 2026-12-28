import PDE.FunctionSpaces.SobolevSpace.DifferenceQuotients
import PDE.FunctionSpaces.SobolevSpace.TranslationContinuity
import PDE.Background.FunctionalAnalysis.HilbertBoundedSeqWeakSubseq

/-!
# `L^p` estimates for difference quotients of Sobolev functions

For an open set `U ⊆ ℝᵈ` invariant under all translations in the `k`-th coordinate direction
(`Sobolev.IsTranslationInvariant U k`; e.g. `U = ℝᵈ`, or a half-space `{xₙ > 0}` with `k ≠ n`)
and `u ∈ W^{1,p}(U)` with weak partial derivative `v = ∂ₖu`, the difference quotient
`D_k^h u (x) = (u(x + h eₖ) − u(x))/h` satisfies, for every `h ≠ 0`,

* the **averaging formula** `D_k^h u (x) = ∫₀¹ v(x + t h eₖ) dt` for a.e. `x ∈ U`
  (`Sobolev.diffQuot_ae_eq_avgTranslate`), proved by testing against `C_c^∞(U)`: the discrete
  integration by parts `∫ D_k^h u φ = −∫ u D_k^{−h} φ`, the fundamental theorem of calculus for
  the test function, Fubini and the definition of the weak derivative;
* the **`L^p` bound** `‖D_k^h u‖_{L^p(U)} ≤ ‖∂ₖu‖_{L^p(U)}` (`Sobolev.eLpNorm_diffQuot_le`),
  by Jensen's inequality on `[0,1]`, Tonelli and translation invariance;
* the **convergence** `D_k^h u → ∂ₖu` in `L^p(U)` as `h → 0` for `1 ≤ p < ∞`
  (`Sobolev.tendsto_eLpNorm_diffQuot_sub`), from the same formula and the continuity of
  translations in `L^p`.

Conversely (`Sobolev.exists_weakDeriv_of_diffQuot_bounded`), if `u ∈ L²(ℝᵈ)` and
`‖D_k^h u‖_{L²} ≤ A` for all `h ≠ 0`, then the weak derivative `∂ₖu` exists, lies in `L²(ℝᵈ)` and
`‖∂ₖu‖_{L²} ≤ A` (weak sequential compactness of bounded sequences in the Hilbert space `L²`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

/-! ## Translation-invariant open sets -/

/-- `U` is invariant under every translation in the `k`-th coordinate direction. -/
def IsTranslationInvariant (U : Set (Fin d → ℝ)) (k : Fin d) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ), x + Pi.single k t ∈ U ↔ x ∈ U

theorem isTranslationInvariant_univ (k : Fin d) : IsTranslationInvariant (Set.univ) k :=
  fun _ _ ↦ by simp

theorem isTranslationInvariant_halfSpace {n k : Fin d} (hk : k ≠ n) :
    IsTranslationInvariant (halfSpace d n) k :=
  fun t x ↦ add_single_mem_halfSpace_iff hk t x

variable {U : Set (Fin d → ℝ)} {k : Fin d}

theorem IsTranslationInvariant.preimage (hinv : IsTranslationInvariant U k) (t : ℝ) :
    (fun x : Fin d → ℝ ↦ x + Pi.single k t) ⁻¹' U = U := by
  ext x; exact hinv t x

theorem IsTranslationInvariant.mem (hinv : IsTranslationInvariant U k) {x : Fin d → ℝ}
    (hx : x ∈ U) (t : ℝ) : x + Pi.single k t ∈ U := (hinv t x).mpr hx

/-- Translation in an invariant direction preserves `volume.restrict U`. -/
theorem IsTranslationInvariant.measurePreserving (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ ↦ x + Pi.single k t) (μU d U) (μU d U) := by
  have h := (measurePreserving_add_right volume (Pi.single k t : Fin d → ℝ)).restrict_preimage hU
  rw [hinv.preimage t] at h
  exact h

theorem measurableEmbedding_add_single (a : Fin d → ℝ) :
    MeasurableEmbedding (fun x : Fin d → ℝ ↦ x + a) :=
  (MeasurableEquiv.addRight a).measurableEmbedding

/-- Change of variables `∫_U F(x + t eₖ) dx = ∫_U F(x) dx` for an invariant `U`. -/
theorem IsTranslationInvariant.integral_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) (F : (Fin d → ℝ) → ℝ) :
    ∫ x, F (x + Pi.single k t) ∂(μU d U) = ∫ x, F x ∂(μU d U) :=
  (hinv.measurePreserving hU t).integral_comp (measurableEmbedding_add_single _) F

theorem IsTranslationInvariant.lintegral_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) (F : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F (x + Pi.single k t) ∂(μU d U) = ∫⁻ x, F x ∂(μU d U) :=
  (hinv.measurePreserving hU t).lintegral_comp_emb (measurableEmbedding_add_single _) F

theorem IsTranslationInvariant.integrable_comp (hinv : IsTranslationInvariant U k)
    (hU : MeasurableSet U) (t : ℝ) {F : (Fin d → ℝ) → ℝ} (hF : Integrable F (μU d U)) :
    Integrable (fun x ↦ F (x + Pi.single k t)) (μU d U) :=
  ((hinv.measurePreserving hU t).integrable_comp_emb (measurableEmbedding_add_single _)).mpr hF

/-- Shifted test functions are test functions on an invariant `U`. -/
theorem IsTranslationInvariant.translate_mem_Cc_inftyU (hinv : IsTranslationInvariant U k)
    (t : ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    translate t k φ ∈ Cc_inftyU d U := by
  obtain ⟨hc, hsub, hsm⟩ := hφ
  refine ⟨hasCompactSupport_translate hc t k, ?_, contDiff_translate hsm t k⟩
  intro x hx
  exact (hinv t x).mp (hsub (tsupport_translate_subset t k φ hx))

theorem IsTranslationInvariant.diffQuot_mem_Cc_inftyU (hinv : IsTranslationInvariant U k)
    (h : ℝ) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    diffQuot h k φ ∈ Cc_inftyU d U := by
  rw [diffQuot_eq]
  have h1 := hinv.translate_mem_Cc_inftyU h hφ
  have h2 : translate h k φ - φ ∈ Cc_inftyU d U := (Cc_inftyU d U).sub_mem h1 hφ
  have h3 : (fun _ : Fin d → ℝ ↦ h⁻¹) * (translate h k φ - φ) = h⁻¹ • (translate h k φ - φ) := by
    funext x; simp [smul_eq_mul]
  rw [h3]
  exact (Cc_inftyU d U).smul_mem _ h2

/-! ## The fundamental theorem of calculus for the difference quotient of a `C¹` function -/

theorem single_eq_smul_single_one (a : ℝ) :
    (Pi.single k a : Fin d → ℝ) = a • (Pi.single k 1 : Fin d → ℝ) := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

theorem continuous_add_single_mul (x : Fin d → ℝ) (h : ℝ) :
    Continuous fun t : ℝ ↦ x + Pi.single k (t * h) := by
  have : (fun t : ℝ ↦ x + Pi.single k (t * h)) =
      fun t ↦ x + (t * h) • (Pi.single k 1 : Fin d → ℝ) := by
    funext t; rw [single_eq_smul_single_one]
  rw [this]
  exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)

/-- The segment `t ↦ x + t h eₖ`. -/
theorem hasDerivAt_add_single_mul (x : Fin d → ℝ) (h t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + Pi.single k (s * h)) (Pi.single k h) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * h) h t := by
    simpa using (hasDerivAt_id t).mul_const h
  have h2 : HasDerivAt (fun s : ℝ ↦ (s * h) • (Pi.single k 1 : Fin d → ℝ))
      (h • (Pi.single k 1 : Fin d → ℝ)) t := h1.smul_const _
  have heq : (fun s : ℝ ↦ x + Pi.single k (s * h)) =
      fun s ↦ x + (s * h) • (Pi.single k 1 : Fin d → ℝ) := by
    funext s; rw [single_eq_smul_single_one]
  have h4 : HasDerivAt (fun s : ℝ ↦ x + (s * h) • (Pi.single k 1 : Fin d → ℝ))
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
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (x + Pi.single k (s * h)))
      (h * fderiv ℝ φ (x + Pi.single k (t * h)) (Pi.single k 1)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + Pi.single k (s * h)))
        (fderiv ℝ φ (x + Pi.single k (t * h)) (Pi.single k h)) t := by
      exact HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun s : ℝ ↦ x + Pi.single k (s * h)) t
        (hφd _).hasFDerivAt (hasDerivAt_add_single_mul (k := k) x h t)
    rw [single_eq_smul_single_one h, map_smul, smul_eq_mul] at h1
    exact h1
  have hcont : Continuous fun t : ℝ ↦ h * fderiv ℝ φ (x + Pi.single k (t * h)) (Pi.single k 1) := by
    have hs := continuous_add_single_mul (k := k) x h
    have hc := (hφ.continuous_fderiv one_ne_zero).comp hs
    exact continuous_const.fun_mul (hc.clm_apply continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ ↦ hder t) (hcont.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, Pi.single_zero, add_zero] at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  rw [diffQuot, ← intervalIntegral.integral_of_le zero_le_one, ← hFTC]
  field_simp


/-! ## Averaging over the unit interval along a coordinate direction -/

/-- Lebesgue measure on the unit interval `(0,1]` (a probability measure). -/
noncomputable abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

/-- `avgTranslate h k v x = ∫₀¹ v(x + t h eₖ) dt`. -/
noncomputable def avgTranslate (h : ℝ) (k : Fin d) (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ t, v (x + Pi.single k (t * h)) ∂unitMeasure

/-- The shear `(x, t) ↦ x + t h eₖ`. -/
theorem continuous_shear (h : ℝ) :
    Continuous fun p : (Fin d → ℝ) × ℝ ↦ p.1 + Pi.single k (p.2 * h) := by
  have : (fun p : (Fin d → ℝ) × ℝ ↦ p.1 + Pi.single k (p.2 * h)) =
      fun p ↦ p.1 + (p.2 * h) • (Pi.single k 1 : Fin d → ℝ) := by
    funext p; rw [single_eq_smul_single_one]
  rw [this]
  exact continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)

theorem measurable_shear (h : ℝ) :
    Measurable fun p : (Fin d → ℝ) × ℝ ↦ p.1 + Pi.single k (p.2 * h) :=
  (continuous_shear h).measurable

theorem add_single_add_single (x : Fin d → ℝ) (a b : ℝ) :
    x + Pi.single k a + Pi.single k b = x + Pi.single k (a + b) := by
  rw [add_assoc, Pi.single_add]

instance instSFinite_μU : SFinite (μU d U) := by unfold μU; infer_instance

/-- **Tonelli for the shear**: `∫_U ∫₀¹ F(x + t h eₖ) dt dx = ∫_U F` on an invariant `U`. -/
theorem lintegral_shear (hU : MeasurableSet U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    {F : (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1 + Pi.single k (p.2 * h)) ∂((μU d U).prod unitMeasure) = ∫⁻ x, F x ∂(μU d U) := by
  have hm : AEMeasurable (fun p : (Fin d → ℝ) × ℝ ↦ F (p.1 + Pi.single k (p.2 * h)))
      ((μU d U).prod unitMeasure) := (hF.comp (measurable_shear h)).aemeasurable
  rw [lintegral_prod_symm _ hm]
  simp only [hinv.lintegral_comp hU]
  rw [lintegral_const, measure_univ, mul_one]

/-- A shifted integrable function is integrable on the product `U × (0,1]`. -/
theorem integrable_shear (hU : MeasurableSet U) (hinv : IsTranslationInvariant U k) (h : ℝ)
    {w : (Fin d → ℝ) → ℝ} (hw : StronglyMeasurable w) (hwi : Integrable w (μU d U)) :
    Integrable (fun p : (Fin d → ℝ) × ℝ ↦ w (p.1 + Pi.single k (p.2 * h)))
      ((μU d U).prod unitMeasure) := by
  refine ⟨(hw.comp_measurable (measurable_shear h)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have := lintegral_shear hU hinv h (F := fun x ↦ ‖w x‖ₑ) hw.enorm
  rw [this]
  exact hasFiniteIntegral_iff_enorm.mp hwi.2

theorem integrable_fst_prod_unit {w : (Fin d → ℝ) → ℝ} (hwi : Integrable w (μU d U)) :
    Integrable (fun p : (Fin d → ℝ) × ℝ ↦ w p.1) ((μU d U).prod unitMeasure) :=
  (Integrable.comp_fst_iff (IsProbabilityMeasure.ne_zero unitMeasure)).mpr hwi

theorem ae_prod_snd_mem_Ioc :
    ∀ᵐ p ∂((μU d U).prod unitMeasure), p.2 ∈ Ioc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)

theorem lintegral_restrict_comp_add_le {F : (Fin d → ℝ) → ℝ≥0∞} {C K : Set (Fin d → ℝ)}
    (hK : MeasurableSet K) (a : Fin d → ℝ) (hCK : ∀ x ∈ C, x + a ∈ K) :
    ∫⁻ x in C, F (x + a) ≤ ∫⁻ x in K, F x := by
  have h1 : ∫⁻ x in C, F (x + a) ≤ ∫⁻ x in (fun x ↦ x + a) ⁻¹' K, F (x + a) :=
    lintegral_mono_set (fun x hx ↦ hCK x hx)
  have h2 : ∫⁻ x in (fun x ↦ x + a) ⁻¹' K, F (x + a) = ∫⁻ x in K, F x :=
    ((measurePreserving_add_right volume a).restrict_preimage hK).lintegral_comp_emb
      (measurableEmbedding_add_single a) F
  exact h1.trans h2.le

/-! ## Local integrability -/

theorem exists_abs_le_of_hasCompactSupport' {c : (Fin d → ℝ) → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |c x| ≤ M := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport c
  · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _

/-- `u ∈ L¹_loc(U)` times a test function is integrable on `U`. -/
theorem integrable_mul_test {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrableOn u U volume) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    Integrable (fun x ↦ u x * φ x) (μU d U) := by
  have h1 : IntegrableOn (fun x ↦ u x * φ x) (tsupport φ) volume :=
    (hu.integrableOn_compact_subset hφ.2.1 hφ.1).mul_continuousOn hφ.2.2.continuous.continuousOn
      hφ.1
  have h2 : Integrable (fun x ↦ u x * φ x) volume :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right u φ).trans (subset_tsupport φ))).mp h1
  exact h2.mono_measure Measure.restrict_le_self

theorem locallyIntegrableOn_comp_add_single (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) (s : ℝ) :
    LocallyIntegrableOn (fun x ↦ u (x + Pi.single k s)) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hu ⊢
  intro C hCU hC
  have hS : IsCompact ((fun x : Fin d → ℝ ↦ x + Pi.single k s) '' C) :=
    hC.image (continuous_id.add continuous_const)
  have hSU : (fun x : Fin d → ℝ ↦ x + Pi.single k s) '' C ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact hinv.mem (hCU hx) s
  have hpre : (fun x : Fin d → ℝ ↦ x + Pi.single k s) ⁻¹'
      ((fun x : Fin d → ℝ ↦ x + Pi.single k s) '' C) = C :=
    Set.preimage_image_eq C (add_left_injective _)
  have hmp := (measurePreserving_add_right volume (Pi.single k s : Fin d → ℝ)).restrict_preimage
    hS.measurableSet
  rw [hpre] at hmp
  exact (hmp.integrable_comp_emb (measurableEmbedding_add_single _)).mpr (hu _ hSU hS)

theorem locallyIntegrableOn_diffQuot (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) (h : ℝ) :
    LocallyIntegrableOn (diffQuot h k u) U volume := by
  have : diffQuot h k u = h⁻¹ • ((fun x ↦ u (x + Pi.single k h)) - u) := by
    funext x; simp [diffQuot]
  rw [this]
  exact ((locallyIntegrableOn_comp_add_single hU hinv hu h).sub hu).smul _

theorem locallyIntegrableOn_avgTranslate (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (hvloc : LocallyIntegrableOn v U volume)
    (h : ℝ) : LocallyIntegrableOn (avgTranslate h k v) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hvloc ⊢
  intro C hCU hC
  set K := (fun p : (Fin d → ℝ) × ℝ ↦ p.1 + Pi.single k (p.2 * h)) '' (C ×ˢ Icc (0:ℝ) 1) with hK
  have hKc : IsCompact K := (hC.prod isCompact_Icc).image (continuous_shear h)
  have hKU : K ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hinv.mem (hCU hp.1) _
  have hvK : Integrable v (volume.restrict K) := hvloc K hKU hKc
  have hint : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ v (p.1 + Pi.single k (p.2 * h)))
      ((volume.restrict C).prod unitMeasure) := by
    refine ⟨(hv.comp_measurable (measurable_shear h)).aestronglyMeasurable, ?_⟩
    have hm : AEMeasurable (fun p : (Fin d → ℝ) × ℝ ↦ ‖v (p.1 + Pi.single k (p.2 * h))‖ₑ)
        ((volume.restrict C).prod unitMeasure) := by
      have hs := measurable_shear (k := k) h
      exact (hv.enorm.comp hs).aemeasurable
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hm]
    calc ∫⁻ t, (∫⁻ x in C, ‖v (x + Pi.single k (t * h))‖ₑ) ∂unitMeasure
        ≤ ∫⁻ _t, (∫⁻ x in K, ‖v x‖ₑ) ∂unitMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact lintegral_restrict_comp_add_le (F := fun x ↦ ‖v x‖ₑ) hKc.measurableSet (Pi.single k (t * h))
            (fun x hx ↦ ⟨(x, t), ⟨hx, Ioc_subset_Icc_self ht⟩, rfl⟩)
      _ = ∫⁻ x in K, ‖v x‖ₑ := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := hasFiniteIntegral_iff_enorm.mp hvK.2
  exact hint.integral_prod_left

/-! ## Discrete integration by parts -/

/-- `∫_U D_k^h u · φ = −∫_U u · D_k^{−h} φ` for `φ ∈ C_c^∞(U)` and an invariant `U`. -/
theorem integral_diffQuot_mul (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {u : (Fin d → ℝ) → ℝ} (hu : LocallyIntegrableOn u U volume) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (h : ℝ) :
    ∫ x, diffQuot h k u x * φ x ∂(μU d U) = - ∫ x, u x * diffQuot (-h) k φ x ∂(μU d U) := by
  have hφ' : (fun y ↦ φ (y + Pi.single k (-h))) ∈ Cc_inftyU d U :=
    hinv.translate_mem_Cc_inftyU (-h) hφ
  have hi1 : Integrable (fun x ↦ u x * φ x) (μU d U) := integrable_mul_test hu hφ
  have hi2 : Integrable (fun x ↦ u x * φ (x + Pi.single k (-h))) (μU d U) :=
    integrable_mul_test hu hφ'
  have hcv : ∫ x, u (x + Pi.single k h) * φ x ∂(μU d U)
      = ∫ x, u x * φ (x + Pi.single k (-h)) ∂(μU d U) := by
    have := hinv.integral_comp hU.measurableSet h (fun x ↦ u x * φ (x + Pi.single k (-h)))
    rw [← this]
    congr 1; funext x
    rw [add_single_add_single, add_neg_cancel, Pi.single_zero, add_zero]
  have hi3 : Integrable (fun x ↦ u (x + Pi.single k h) * φ x) (μU d U) := by
    have := hinv.integrable_comp hU.measurableSet h hi2
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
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

/-! ## The averaging formula -/

set_option maxHeartbeats 800000 in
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
    set K := (fun p : (Fin d → ℝ) × ℝ ↦ p.1 + Pi.single k (p.2 * h)) ''
      (tsupport φ ×ˢ Icc (0:ℝ) 1) with hKdef
    have hKc : IsCompact K := ((hφc : IsCompact (tsupport φ)).prod isCompact_Icc).image
      (continuous_shear h)
    have hKU : K ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hinv.mem (hφ.2.1 hp.1) _
    have hKm : MeasurableSet K := hKc.measurableSet
    -- the partial derivative of `φ` is continuous, bounded and compactly supported
    have hDc : Continuous fun y ↦ fderiv ℝ φ y (Pi.single k 1) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDcs : HasCompactSupport fun y ↦ fderiv ℝ φ y (Pi.single k 1) :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ ↦ T (Pi.single k 1)) rfl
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
    have hint1 : Integrable (Function.uncurry fun (x : Fin d → ℝ) (t : ℝ) ↦
        u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1))
        ((μU d U).prod unitMeasure) := by
      have hs := continuous_shear (k := k) (-h)
      have hDs := (hDc.comp hs).stronglyMeasurable
      refine Integrable.mono' ((integrable_fst_prod_unit hw₁).norm.const_mul M) ?_ ?_
      · exact ((hu.comp_measurable measurable_fst).mul
          hDs).aestronglyMeasurable
      · filter_upwards [ae_prod_snd_mem_Ioc (d := d) (U := U)] with p hp
        simp only [Function.uncurry]
        by_cases hz : fderiv ℝ φ (p.1 + Pi.single k (p.2 * -h)) (Pi.single k 1) = 0
        · rw [hz, mul_zero, norm_zero]; positivity
        · have hmem : p.1 + Pi.single k (p.2 * -h) ∈ tsupport φ := by
            have h1 : fderiv ℝ φ (p.1 + Pi.single k (p.2 * -h)) ≠ 0 :=
              fun h0 ↦ hz (by rw [h0]; rfl)
            exact tsupport_fderiv_subset ℝ (subset_tsupport _ h1)
          have hK1 : p.1 ∈ K := by
            refine ⟨(p.1 + Pi.single k (p.2 * -h), p.2), ⟨hmem, Ioc_subset_Icc_self hp⟩, ?_⟩
            show p.1 + Pi.single k (p.2 * -h) + Pi.single k (p.2 * h) = p.1
            rw [add_single_add_single]
            have : p.2 * -h + p.2 * h = 0 := by ring
            rw [this, Pi.single_zero, add_zero]
          rw [indicator_of_mem hK1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    have step3 := integral_integral_swap hint1
    -- Step 4: the weak derivative against the shifted test function
    have step4 : ∀ t : ℝ, ∫ x, u x * fderiv ℝ φ (x + Pi.single k (t * -h)) (Pi.single k 1) ∂(μU d U)
        = -∫ x, v x * φ (x + Pi.single k (t * -h)) ∂(μU d U) := by
      intro t
      have := hweak _ (hinv.translate_mem_Cc_inftyU (t * -h) hφ)
      have e : ∀ x, fderiv ℝ (translate (t * -h) k φ) x = fderiv ℝ φ (x + Pi.single k (t * -h)) :=
        fun x ↦ fderiv_comp_add_right (f := φ) (x := x) _
      simp only [e, translate] at this
      exact this
    -- Step 5: change of variables
    have step5 : ∀ t : ℝ, ∫ x, v x * φ (x + Pi.single k (t * -h)) ∂(μU d U)
        = ∫ x, v (x + Pi.single k (t * h)) * φ x ∂(μU d U) := by
      intro t
      have := hinv.integral_comp hU.measurableSet (t * h)
        (fun x ↦ v x * φ (x + Pi.single k (t * -h)))
      rw [← this]
      congr 1; funext x
      rw [add_single_add_single]
      have : t * h + t * -h = 0 := by ring
      rw [this, Pi.single_zero, add_zero]
    -- Step 6: Fubini back
    have hint2 : Integrable (Function.uncurry fun (x : Fin d → ℝ) (t : ℝ) ↦
        v (x + Pi.single k (t * h)) * φ x) ((μU d U).prod unitMeasure) := by
      show Integrable (fun p : (Fin d → ℝ) × ℝ ↦ v (p.1 + Pi.single k (p.2 * h)) * φ p.1) _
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
    have step6 := integral_integral_swap hint2
    -- Step 7: pull `φ x` out of the inner integral
    have step7 : ∀ x, ∫ t, v (x + Pi.single k (t * h)) * φ x ∂unitMeasure
        = avgTranslate h k v x * φ x := fun x ↦ integral_mul_const (φ x) _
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


/-! ## `L^p` bounds for the average -/

/-- Jensen: `‖∫ G‖ₑ^p ≤ ∫⁻ ‖G‖ₑ^p` for a probability measure and `1 ≤ p`. -/
theorem enorm_integral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {G : α → ℝ} (hG : AEStronglyMeasurable G μ) {p : ℝ} (hp : 1 ≤ p) :
    ‖∫ t, G t ∂μ‖ₑ ^ p ≤ ∫⁻ t, ‖G t‖ₑ ^ p ∂μ :=
  calc ‖∫ t, G t ∂μ‖ₑ ^ p ≤ (∫⁻ t, ‖G t‖ₑ ∂μ) ^ p :=
        ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by linarith)
    _ ≤ ∫⁻ t, ‖G t‖ₑ ^ p ∂μ := lintegral_pow_le_of_probability measure_univ hG.enorm hp

theorem lintegral_rpow_avgTranslate_le (hU : MeasurableSet U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (h : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖avgTranslate h k v x‖ₑ ^ p ∂(μU d U) ≤ ∫⁻ x, ‖v x‖ₑ ^ p ∂(μU d U) := by
  have h1 : ∀ x, ‖avgTranslate h k v x‖ₑ ^ p
      ≤ ∫⁻ t, ‖v (x + Pi.single k (t * h))‖ₑ ^ p ∂unitMeasure := by
    intro x
    have hs := (continuous_add_single_mul (k := k) x h).measurable
    have hvs : AEStronglyMeasurable (fun t : ℝ ↦ v (x + Pi.single k (t * h))) unitMeasure :=
      (hv.comp_measurable hs).aestronglyMeasurable
    exact enorm_integral_rpow_le hvs hp
  have hm : AEMeasurable (fun q : (Fin d → ℝ) × ℝ ↦ ‖v (q.1 + Pi.single k (q.2 * h))‖ₑ ^ p)
      ((μU d U).prod unitMeasure) := by
    have hs := measurable_shear (k := k) h
    exact ((hv.enorm.pow_const p).comp hs).aemeasurable
  have h2 : ∫⁻ q, ‖v (q.1 + Pi.single k (q.2 * h))‖ₑ ^ p ∂((μU d U).prod unitMeasure)
      = ∫⁻ x, ∫⁻ t, ‖v (x + Pi.single k (t * h))‖ₑ ^ p ∂unitMeasure ∂(μU d U) :=
    lintegral_prod _ hm
  have h3 : ∫⁻ q, ‖v (q.1 + Pi.single k (q.2 * h))‖ₑ ^ p ∂((μU d U).prod unitMeasure)
      = ∫⁻ x, ‖v x‖ₑ ^ p ∂(μU d U) :=
    lintegral_shear hU hinv h (F := fun x ↦ ‖v x‖ₑ ^ p) (hv.enorm.pow_const p)
  rw [← h3, h2]
  exact lintegral_mono h1

/-- The average of a strongly measurable function is strongly measurable. -/
theorem stronglyMeasurable_avgTranslate {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (h : ℝ) :
    StronglyMeasurable (avgTranslate h k v) := by
  have hs := measurable_shear (k := k) h
  have hvs := hv.comp_measurable hs
  exact hvs.integral_prod_right'

/-- **`L^p` bound for the average**: `‖∫₀¹ v(· + t h eₖ) dt‖_{L^p(U)} ≤ ‖v‖_{L^p(U)}`. -/
theorem eLpNorm_avgTranslate_le (hU : MeasurableSet U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (h : ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) :
    eLpNorm (avgTranslate h k v) p (μU d U) ≤ eLpNorm v p (μU d U) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp1' : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp1
    rwa [ENNReal.toReal_one] at this
  rw [eLpNorm_eq_eLpNorm' hp0 hpt (stronglyMeasurable_avgTranslate hv h).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hpt hv.aestronglyMeasurable, eLpNorm'_eq_lintegral_enorm,
    eLpNorm'_eq_lintegral_enorm]
  exact ENNReal.rpow_le_rpow (lintegral_rpow_avgTranslate_le hU hinv hv h hp1') (by positivity)

/-- Pointwise Jensen bound for `avgTranslate h k v x − v x` (with the convention that a
non-integrable integrand gives `∫ = 0`, which makes the right side infinite). -/
theorem enorm_avgTranslate_sub_rpow_le {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) (h : ℝ)
    (x : Fin d → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ‖avgTranslate h k v x - v x‖ₑ ^ p
      ≤ ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p ∂unitMeasure := by
  have hmeas : AEStronglyMeasurable (fun t ↦ v (x + Pi.single k (t * h))) unitMeasure :=
    (hv.comp_measurable (continuous_add_single_mul x h).measurable).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun t ↦ v (x + Pi.single k (t * h)) - v x) unitMeasure :=
    hmeas.sub aestronglyMeasurable_const
  by_cases hint : Integrable (fun t ↦ v (x + Pi.single k (t * h))) unitMeasure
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
      have hint2 : Integrable (fun t ↦ v (x + Pi.single k (t * h)) - v x) unitMeasure :=
        ⟨hmeas', hasFiniteIntegral_iff_enorm.mpr h2⟩
      have := hint2.add (integrable_const (v x))
      exact hint (this.congr (Eventually.of_forall fun t ↦ by simp))
    rw [htop]; exact le_top

/-- Translation continuity in `L^p(U)` along an invariant direction. -/
theorem tendsto_eLpNorm_translate_single_sub (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) (hvp : MemLp v p (μU d U)) :
    Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ v (x + Pi.single k a) - v x) p (μU d U)) (𝓝 0) (𝓝 0) := by
  have hf : MemLp (U.indicator v) p volume := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hvp
  have htr := tendsto_eLpNorm_translate_sub hp1 hpt hf
  have hsingle : Tendsto (fun a : ℝ ↦ (Pi.single k a : Fin d → ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun a : ℝ ↦ (Pi.single k a : Fin d → ℝ) := by
      have : (fun a : ℝ ↦ (Pi.single k a : Fin d → ℝ)) = fun a ↦ a • (Pi.single k 1 : Fin d → ℝ) := by
        funext a; rw [single_eq_smul_single_one]
      rw [this]; exact continuous_id.smul continuous_const
    have := hc.tendsto 0
    rwa [Pi.single_zero] at this
  have hle : ∀ a : ℝ, eLpNorm (fun x ↦ v (x + Pi.single k a) - v x) p (μU d U)
      ≤ eLpNorm (fun x ↦ U.indicator v (x + Pi.single k a) - U.indicator v x) p volume := by
    intro a
    have e1 : eLpNorm (fun x ↦ v (x + Pi.single k a) - v x) p (μU d U)
        = eLpNorm (fun x ↦ U.indicator v (x + Pi.single k a) - U.indicator v x) p (μU d U) := by
      refine eLpNorm_congr_ae ?_
      unfold μU
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [indicator_of_mem hx, indicator_of_mem (hinv.mem hx a)]
    rw [e1]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htr.comp hsingle)
    (fun _ ↦ bot_le) hle

/-- **Convergence of the averages**: `∫₀¹ v(· + t h eₖ) dt → v` in `L^p(U)` as `h → 0`
(`1 ≤ p < ∞`, `v ∈ L^p(U)`). -/
theorem tendsto_eLpNorm_avgTranslate_sub (hU : IsOpen U) (hinv : IsTranslationInvariant U k)
    {v : (Fin d → ℝ) → ℝ} (hv : StronglyMeasurable v) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hvp : MemLp v p (μU d U)) :
    Tendsto (fun h : ℝ ↦ eLpNorm (fun x ↦ avgTranslate h k v x - v x) p (μU d U)) (𝓝 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp1
    rwa [ENNReal.toReal_one] at this
  have hq0 : 0 < p.toReal := by linarith
  have htr := tendsto_eLpNorm_translate_single_sub hU hinv hp1 hpt hvp
  rw [ENNReal.tendsto_nhds_zero] at htr ⊢
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (htr ε hε)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ0, fun h hh ↦ ?_⟩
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
    rw [eLpNorm_eq_eLpNorm' hp0 hpt (by fun_prop)] at h1
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
    exact ENNReal.rpow_le_rpow h1 hq0.le
  have hm : AEMeasurable
      (fun z : (Fin d → ℝ) × ℝ ↦ ‖v (z.1 + Pi.single k (z.2 * h)) - v z.1‖ₑ ^ p.toReal)
      ((μU d U).prod unitMeasure) :=
    (((hv.comp_measurable (measurable_shear h)).sub (hv.comp_measurable measurable_fst)).enorm.pow_const
      p.toReal).aemeasurable
  have hb1 : ∫⁻ x, ‖avgTranslate h k v x - v x‖ₑ ^ p.toReal ∂(μU d U)
      ≤ ∫⁻ x, ∫⁻ t, ‖v (x + Pi.single k (t * h)) - v x‖ₑ ^ p.toReal ∂unitMeasure ∂(μU d U) :=
    lintegral_mono fun x ↦ enorm_avgTranslate_sub_rpow_le hv h x hq1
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
  have hsm : AEStronglyMeasurable (fun x ↦ avgTranslate h k v x - v x) (μU d U) :=
    ((stronglyMeasurable_avgTranslate (k := k) hv h).sub hv).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hp0 hpt hsm, eLpNorm'_eq_lintegral_enorm]
  calc (∫⁻ x, ‖avgTranslate h k v x - v x‖ₑ ^ p.toReal ∂(μU d U)) ^ (1 / p.toReal)
      ≤ (ε ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hbound (by positivity)
    _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]


/-! ## Difference quotients of Sobolev functions -/

section SobolevFunctions

variable {p : ℝ≥0∞} {hU : IsOpen U}

/-- The defining identity of the first weak partial derivative `∂ₖu` of `u ∈ W^{1,p}(U)`. -/
theorem WkpU.integral_mul_fderiv_eq_neg (u : WkpU d 1 p U hU) (k : Fin d) :
    ∀ φ ∈ Cc_inftyU d U,
      ∫ x, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single k 1) ∂(μU d U)
        = -∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ k) : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U) := by
  have hspec := WeakmultiderivU_spec U u.val (fun _ : Fin 1 ↦ k) (WkpU.hasWeakDeriv u 1 le_rfl _)
  exact (isWeakMultiDerivU_fin_one_iff k u.val _).mp hspec

/-- **Averaging formula** for `u ∈ W^{1,p}(U)`, `U` invariant in direction `k`:
`D_k^h u = ∫₀¹ ∂ₖu(· + t h eₖ) dt` a.e. on `U`. -/
theorem WkpU.diffQuot_ae_eq_avgTranslate (hinv : IsTranslationInvariant U k)
    (u : WkpU d 1 p U hU) {h : ℝ} (hh : h ≠ 0) :
    diffQuot h k (u : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      avgTranslate h k (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ k) : (Fin d → ℝ) → ℝ) :=
  Sobolev.diffQuot_ae_eq_avgTranslate hU hinv (AEEqFun.stronglyMeasurable _)
    (AEEqFun.stronglyMeasurable _) (LplocLocallyIntegU d 1 le_rfl U hU u.val.prop)
    (LplocLocallyIntegU d 1 le_rfl U hU
      (WeakmultiderivU U u.val (fun _ : Fin 1 ↦ k) (WkpU.hasWeakDeriv u 1 le_rfl _)).prop)
    (WkpU.integral_mul_fderiv_eq_neg u k) hh

/-- **`L^p` bound for difference quotients** (Evans §5.8.2, Thm 3 (i)): for `u ∈ W^{1,p}(U)`,
`1 ≤ p < ∞`, `U` invariant in direction `k`, and `h ≠ 0`,
`‖D_k^h u‖_{L^p(U)} ≤ ‖∂ₖu‖_{L^p(U)}`. -/
theorem WkpU.eLpNorm_diffQuot_le [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hinv : IsTranslationInvariant U k)
    (u : WkpU d 1 p U hU) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (diffQuot h k (u : (Fin d → ℝ) → ℝ)) p (μU d U)
      ≤ eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ k) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  rw [eLpNorm_congr_ae (WkpU.diffQuot_ae_eq_avgTranslate hinv u hh)]
  exact eLpNorm_avgTranslate_le hU.measurableSet hinv (AEEqFun.stronglyMeasurable _) h Fact.out hpt

/-- **Convergence of difference quotients**: for `u ∈ W^{1,p}(U)`, `1 ≤ p < ∞`, `U` invariant in
direction `k`, `D_k^h u → ∂ₖu` in `L^p(U)` as `h → 0`. -/
theorem WkpU.tendsto_eLpNorm_diffQuot_sub [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hinv : IsTranslationInvariant U k) (u : WkpU d 1 p U hU) :
    Tendsto (fun h : ℝ ↦ eLpNorm (fun x ↦ diffQuot h k (u : (Fin d → ℝ) → ℝ) x
      - (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ k) : (Fin d → ℝ) → ℝ) x) p (μU d U))
      (𝓝[≠] 0) (𝓝 0) := by
  have h1 := (tendsto_eLpNorm_avgTranslate_sub hU hinv (AEEqFun.stronglyMeasurable _) Fact.out hpt
    (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ ↦ k))).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine (eLpNorm_congr_ae ?_).symm
  filter_upwards [WkpU.diffQuot_ae_eq_avgTranslate hinv u hh] with x hx
  rw [hx]

end SobolevFunctions

/-! ## Converse: bounded difference quotients in `L²(ℝᵈ)` give a weak derivative -/

theorem stronglyMeasurable_diffQuot {u : (Fin d → ℝ) → ℝ} (hu : StronglyMeasurable u) (h : ℝ)
    (k : Fin d) : StronglyMeasurable (diffQuot h k u) := by
  have : diffQuot h k u = fun x ↦ h⁻¹ * (u (x + Pi.single k h) - u x) := rfl
  rw [this]
  exact stronglyMeasurable_const.mul
    ((hu.comp_measurable (measurable_id.add_const _)).sub hu)

/-- `D_k^h φ = ∫₀¹ ∂ₖφ(· + t h eₖ) dt` exactly, for `φ ∈ C¹` and `h ≠ 0`. -/
theorem diffQuot_eq_avgTranslate_fderiv {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) {h : ℝ}
    (hh : h ≠ 0) :
    diffQuot h k φ = avgTranslate h k (fun y ↦ fderiv ℝ φ y (Pi.single k 1)) := by
  funext x
  exact diffQuot_eq_integral_fderiv hφ hh x

/-- **Bounded difference quotients ⇒ weak derivative in `L²`** (Evans §5.8.2, Thm 3 (ii)),
sequential form: if `u ∈ L²(ℝᵈ)` and `‖D_k^{1/(n+1)} u‖_{L²} ≤ A` for every `n`, then the weak
partial derivative `∂ₖu` exists, lies in `L²(ℝᵈ)`, and `‖∂ₖu‖_{L²} ≤ A` (weak sequential
compactness of the bounded sequence `D_k^{1/(n+1)} u` in the Hilbert space `L²`). -/
theorem exists_weakDeriv_of_diffQuot_seq_bounded (u : Lp_locU d 1 Set.univ)
    (hu : MemLp (u : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ)) (k : Fin d) {A : ℝ}
    (hA : ∀ n : ℕ, eLpNorm (diffQuot (1 / ((n : ℝ) + 1)) k (u : (Fin d → ℝ) → ℝ)) 2 (μU d Set.univ)
      ≤ ENNReal.ofReal A) :
    ∃ v : Lp_locU d 1 Set.univ, IsWeakMultiDerivU Set.univ (fun _ : Fin 1 ↦ k) u v ∧
      MemLp (v : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ) ∧
      eLpNorm (v : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ) ≤ ENNReal.ofReal A := by
  classical
  set μ := μU d Set.univ with hμdef
  set A' := max A 0 with hA'def
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have hA' : ∀ n : ℕ,
      eLpNorm (diffQuot (1 / ((n : ℝ) + 1)) k (u : (Fin d → ℝ) → ℝ)) 2 μ ≤ ENNReal.ofReal A' :=
    fun n ↦ (hA n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hofReal : ENNReal.ofReal A' = ENNReal.ofReal A := by
    rcases le_or_gt 0 A with h0 | h0
    · rw [hA'def, max_eq_left h0]
    · rw [hA'def, max_eq_right h0.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0.le]
  have hu_sm : StronglyMeasurable (u : (Fin d → ℝ) → ℝ) := AEEqFun.stronglyMeasurable _
  have hinv : IsTranslationInvariant (Set.univ : Set (Fin d → ℝ)) k := isTranslationInvariant_univ k
  have huloc : LocallyIntegrableOn (u : (Fin d → ℝ) → ℝ) Set.univ volume :=
    LplocLocallyIntegU d 1 le_rfl Set.univ isOpen_univ u.prop
  -- the sequence of difference quotients `h_n = 1/(n+1)` as elements of `L²`
  have hn : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := fun n ↦ by positivity
  have hmem : ∀ n : ℕ, MemLp (diffQuot (1 / ((n : ℝ) + 1)) k (u : (Fin d → ℝ) → ℝ)) 2 μ := fun n ↦
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hA' n) ENNReal.ofReal_lt_top))
  set g : ℕ → Lp ℝ 2 μ := fun n ↦ (hmem n).toLp _ with hgdef
  have hbdd : ∀ n, ‖g n‖ ≤ A' := by
    intro n
    rw [hgdef]
    dsimp only
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hA'0 (hA' n)
  obtain ⟨s, a, hs, hconv⟩ := bounded_seq_weak_subseq hbdd
  -- the norm bound on the weak limit
  have ha_norm : ‖a‖ ≤ A' := by
    have hle : ∀ n, inner ℝ (g (s n)) a ≤ A' * ‖a‖ := fun n ↦
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _))
    have hlim := le_of_tendsto' (hconv a) hle
    rw [real_inner_self_eq_norm_sq] at hlim
    by_contra hcon
    have hlt : A' < ‖a‖ := lt_of_not_ge hcon
    nlinarith [norm_nonneg a]
  -- the weak limit as an `L¹_loc` class
  refine ⟨⟨(a : (Fin d → ℝ) →ₘ[μ] ℝ), Lp.mem_Lp_locU a⟩, ?_, Lp.memLp a, ?_⟩
  · -- the weak derivative identity
    rw [isWeakMultiDerivU_fin_one_iff]
    intro φ hφ
    have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφc : HasCompactSupport φ := hφ.1
    set Dφ : (Fin d → ℝ) → ℝ := fun y ↦ fderiv ℝ φ y (Pi.single k 1) with hDφ
    have hDc : Continuous Dφ := (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDcs : HasCompactSupport Dφ :=
      (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : (Fin d → ℝ) →L[ℝ] ℝ ↦ T (Pi.single k 1)) rfl
    have hφmem : MemLp φ 2 μ :=
      (hφ.2.2.continuous.memLp_of_hasCompactSupport hφc).mono_measure Measure.restrict_le_self
    have hDmem : MemLp Dφ 2 μ :=
      (hDc.memLp_of_hasCompactSupport hDcs).mono_measure Measure.restrict_le_self
    have hDQmem : ∀ n : ℕ, MemLp (diffQuot (-(1 / ((n : ℝ) + 1))) k φ) 2 μ := fun n ↦
      ((contDiff_diffQuot hφ.2.2 _ k).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_diffQuot hφc _ k)).mono_measure Measure.restrict_le_self
    set φL : Lp ℝ 2 μ := hφmem.toLp φ with hφL
    set uL : Lp ℝ 2 μ := hu.toLp _ with huL
    set W : ℕ → Lp ℝ 2 μ := fun n ↦ (hDQmem n).toLp _ with hWdef
    set Winf : Lp ℝ 2 μ := hDmem.toLp Dφ with hWinf
    -- `⟪g (s n), φL⟫ = −⟪uL, W (s n)⟫`
    have hinner : ∀ n, inner ℝ (g (s n)) φL = -inner ℝ uL (W (s n)) := by
      intro n
      rw [L2.inner_def, L2.inner_def]
      have e1 : ∫ x, inner ℝ (g (s n) x) (φL x) ∂μ
          = ∫ x, diffQuot (1 / ((s n : ℝ) + 1)) k (u : (Fin d → ℝ) → ℝ) x * φ x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hmem (s n)).coeFn_toLp, hφmem.coeFn_toLp] with x hx1 hx2
        show inner ℝ (((hmem (s n)).toLp _ : Lp ℝ 2 μ) x) ((hφmem.toLp φ : Lp ℝ 2 μ) x) = _
        rw [hx1, hx2]; simp [mul_comm]
      have e2 : ∫ x, inner ℝ (uL x) (W (s n) x) ∂μ
          = ∫ x, (u : (Fin d → ℝ) → ℝ) x * diffQuot (-(1 / ((s n : ℝ) + 1))) k φ x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp, (hDQmem (s n)).coeFn_toLp] with x hx1 hx2
        show inner ℝ ((hu.toLp _ : Lp ℝ 2 μ) x) (((hDQmem (s n)).toLp _ : Lp ℝ 2 μ) x) = _
        rw [hx1, hx2]; simp [mul_comm]
      rw [e1, e2]
      exact integral_diffQuot_mul isOpen_univ hinv huloc hφ _
    -- `W n → Winf` in `L²`
    have hWconv : Tendsto W atTop (𝓝 Winf) := by
      have hDsm : StronglyMeasurable Dφ := hDc.stronglyMeasurable
      have h1 := tendsto_eLpNorm_avgTranslate_sub isOpen_univ hinv hDsm (by norm_num : (1:ℝ≥0∞) ≤ 2)
        (by norm_num) hDmem
      have hseq : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1:ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
        rwa [neg_zero] at this
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp hseq)
      rw [ENNReal.toReal_zero] at h2
      rw [tendsto_iff_dist_tendsto_zero]
      refine h2.congr fun n ↦ ?_
      simp only [Function.comp, hWdef, hWinf]
      rw [dist_edist, Lp.edist_toLp_toLp]
      congr 2
      funext x
      rw [Pi.sub_apply, diffQuot_eq_avgTranslate_fderiv hφ1 (neg_ne_zero.mpr (hn n))]
    have hlimW : Tendsto (fun n ↦ -inner ℝ uL (W (s n))) atTop (𝓝 (-inner ℝ uL Winf)) :=
      ((continuous_const.inner continuous_id).tendsto Winf |>.comp (hWconv.comp hs.tendsto_atTop)).neg
    have hlimg : Tendsto (fun n ↦ inner ℝ (g (s n)) φL) atTop (𝓝 (inner ℝ a φL)) := hconv φL
    have heq : inner ℝ a φL = -inner ℝ uL Winf :=
      tendsto_nhds_unique hlimg (hlimW.congr fun n ↦ (hinner n).symm)
    -- unfold both inner products
    have e3 : inner ℝ a φL = ∫ x, a x * φ x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφmem.coeFn_toLp] with x hx
      show inner ℝ (a x) ((hφmem.toLp φ : Lp ℝ 2 μ) x) = _
      rw [hx]; simp [mul_comm]
    have e4 : inner ℝ uL Winf = ∫ x, (u : (Fin d → ℝ) → ℝ) x * Dφ x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, hDmem.coeFn_toLp] with x hx1 hx2
      show inner ℝ ((hu.toLp _ : Lp ℝ 2 μ) x) ((hDmem.toLp Dφ : Lp ℝ 2 μ) x) = _
      rw [hx1, hx2]; simp [mul_comm]
    rw [e3, e4] at heq
    show ∫ x, (u : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single k 1) ∂μ = -∫ x, a x * φ x ∂μ
    rw [heq, neg_neg]
  · -- the norm bound
    show eLpNorm (a : (Fin d → ℝ) → ℝ) 2 μ ≤ ENNReal.ofReal A
    rw [← hofReal]
    have h1 : eLpNorm (a : (Fin d → ℝ) → ℝ) 2 μ = ENNReal.ofReal ‖a‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top a)]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal ha_norm


/-- **Bounded difference quotients ⇒ weak derivative in `L²`** (Evans §5.8.2, Thm 3 (ii)):
if `u ∈ L²(ℝᵈ)` and `‖D_k^h u‖_{L²} ≤ A` for every `h ≠ 0`, then the weak partial derivative `∂ₖu`
exists, lies in `L²(ℝᵈ)`, and `‖∂ₖu‖_{L²} ≤ A`. -/
theorem exists_weakDeriv_of_diffQuot_bounded (u : Lp_locU d 1 Set.univ)
    (hu : MemLp (u : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ)) (k : Fin d) {A : ℝ}
    (hA : ∀ h : ℝ, h ≠ 0 →
      eLpNorm (diffQuot h k (u : (Fin d → ℝ) → ℝ)) 2 (μU d Set.univ) ≤ ENNReal.ofReal A) :
    ∃ v : Lp_locU d 1 Set.univ, IsWeakMultiDerivU Set.univ (fun _ : Fin 1 ↦ k) u v ∧
      MemLp (v : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ) ∧
      eLpNorm (v : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ) ≤ ENNReal.ofReal A :=
  exists_weakDeriv_of_diffQuot_seq_bounded u hu k fun n ↦ hA _ (by positivity)

/-- **Difference-quotient characterisation of `W^{1,2}(ℝᵈ)`, converse direction**: if
`u ∈ L²(ℝᵈ)` and for every direction `k` the difference quotients `D_k^{1/(n+1)} u` are bounded
in `L²`, then `u ∈ W^{1,2}(ℝᵈ)`. -/
theorem exists_mem_WkpU_of_diffQuot_seq_bounded (u : Lp_locU d 1 Set.univ)
    (hu : MemLp (u : (Fin d → ℝ) → ℝ) 2 (μU d Set.univ))
    (hA : ∀ k : Fin d, ∃ A : ℝ, ∀ n : ℕ,
      eLpNorm (diffQuot (1 / ((n : ℝ) + 1)) k (u : (Fin d → ℝ) → ℝ)) 2 (μU d Set.univ)
        ≤ ENNReal.ofReal A) :
    u ∈ WkpU d 1 2 Set.univ isOpen_univ := by
  refine ⟨hu, fun n hn s ↦ ?_⟩
  have h1 : n = 1 := PNat.eq (le_antisymm hn n.pos)
  subst h1
  set j : Fin ((1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).pos⟩ with hj
  have hs : s = fun _ ↦ s j := by
    funext i; congr 1
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  rw [hs]
  obtain ⟨A, hAk⟩ := hA (s j)
  obtain ⟨v, hv, hvmem, -⟩ := exists_weakDeriv_of_diffQuot_seq_bounded u hu _ hAk
  refine ⟨⟨v, hv⟩, ?_⟩
  have huniq := WeakmultiderivU_unique isOpen_univ (fun _ : Fin 1 ↦ s j) u ⟨v, hv⟩ v hv
  exact (memLp_congr_ae huniq).mpr hvmem

end Sobolev
