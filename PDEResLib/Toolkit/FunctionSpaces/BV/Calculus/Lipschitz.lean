import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Exhaustion
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Convergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChainRule

/-!
# Composition of `BV` functions with Lipschitz functions

For `u : E → F` locally integrable on `Ω` and `G : F → H` Lipschitz with constant `L`,
`|D(G ∘ u)| ≤ L |Du|`. In particular truncations, `|u|` and `u⁺` have at most the variation of `u`.

## Main results

* `PDEResLib.exists_contDiff_lipschitzWith_dist_le`: a Lipschitz function is a uniform limit of
  smooth functions with the same Lipschitz constant.
* `PDEResLib.variation_comp_le_of_lipschitzWith`: `|D(G ∘ u)|(Ω) ≤ L |Du|(Ω)`.
* `PDEResLib.MemBV.comp_lipschitzWith`: `G ∘ u ∈ BV(Ω)` if it is integrable.
* `PDEResLib.MemBV.variationMeasure_comp_le`: `|D(G ∘ u)| ≤ L |Du|` as measures.
* `PDEResLib.variation_norm_le`, `PDEResLib.MemBV.norm`, `PDEResLib.MemBV.posPart`: the case of
  `|u|` and `u⁺`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Convolution

noncomputable section

namespace PDEResLib

/-- **Smoothing of Lipschitz functions**: a Lipschitz function is a uniform limit of smooth
functions with the same Lipschitz constant. -/
theorem exists_contDiff_lipschitzWith_dist_le {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {G : F → H} {L : ℝ≥0} (hG : LipschitzWith L G) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : F → H, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' ∧ LipschitzWith L G' ∧
      ∀ y, dist (G' y) (G y) ≤ ε := by
  borelize F
  let m : Measure F := Measure.addHaar
  let r : ℝ := ε / (L + 1)
  have hr : 0 < r := by positivity
  let φ : ContDiffBump (0 : F) := ⟨r / 2, r, by positivity, by linarith⟩
  have hint (y : F) : Integrable (fun t ↦ φ.normed m t • G (y - t)) m :=
    (φ.continuous_normed.smul (hG.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  refine ⟨φ.normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] G, ?_, ?_, fun y ↦ ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hG.continuous.locallyIntegrable
  · refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [dist_eq_norm, ← integral_sub (hint y) (hint z)]
    have hb : ∀ t, ‖φ.normed m t • G (y - t) - φ.normed m t • G (z - t)‖ ≤
        φ.normed m t * (L * dist y z) := fun t ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t), ← dist_eq_norm]
      refine mul_le_mul_of_nonneg_left ((hG.dist_le_mul _ _).trans_eq ?_) (φ.nonneg_normed t)
      rw [dist_sub_right]
    refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      (.of_forall hb)).trans_eq ?_
    rw [integral_mul_const, φ.integral_normed, one_mul]
  · refine φ.dist_normed_convolution_le hG.continuous.aestronglyMeasurable fun z hz ↦ ?_
    refine (hG.dist_le_mul _ _).trans ?_
    have hz' : dist z y < r := hz
    calc (L : ℝ) * dist z y ≤ L * r := by gcongr
      _ = ε * (L / (L + 1)) := by simp only [r]; ring
      _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ε := mul_one ε

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {u : E → F} {G : F → H} {L : ℝ≥0}

/-- The case of `C¹` functions `G` and weakly differentiable `u`. -/
private theorem variation_comp_le_of_hasWeakFDeriv {Du : E → E →L[ℝ] F}
    (hu : HasWeakFDeriv μ Ω u Du) (hG : ContDiff ℝ 1 G) (hL : LipschitzWith L G) :
    variation μ Ω (G ∘ u) ≤ L * variation μ Ω u := by
  have hD (y : F) : ‖fderiv ℝ G y‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
  have h := hu.comp_contDiff hG hD
  change variation μ Ω (fun x ↦ G (u x)) ≤ _
  rw [h.variation_eq, hu.variation_eq, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have e : HSHom.ofCLM E H ((fderiv ℝ G (u x)).comp (Du x)) =
      HSHom.postcomp (fderiv ℝ G (u x)) (HSHom.ofCLM E F (Du x)) :=
    HSHom.ext_eval fun v ↦ by simp
  rw [e, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul L.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal ((HSHom.norm_postcomp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup E] in
/-- Composition with a Lipschitz function preserves convergence in `L¹`. -/
theorem tendsto_eLpNorm_comp_sub_of_lipschitzWith {ι : Type*} {l : Filter ι} {ν : Measure E}
    {w : ι → E → F} (hG : LipschitzWith L G) (hw : ∀ i, AEStronglyMeasurable (w i) ν)
    (hu : AEStronglyMeasurable u ν)
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 ν) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (G ∘ w i - G ∘ u) 1 ν) l (𝓝 0) := by
  have h0 : Tendsto (fun i ↦ ENNReal.ofReal L * eLpNorm (w i - u) 1 ν) l (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) h (.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun i ↦ ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hG.continuous.comp_aestronglyMeasurable (hw i)).sub
    (hG.continuous.comp_aestronglyMeasurable hu)) (.of_forall fun x ↦ ?_) 1
  have h1 := hG.dist_le_mul (w i x) (u x)
  rwa [dist_eq_norm, dist_eq_norm] at h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup E] in
/-- A Lipschitz function of a function in `L¹` of a set of finite measure is integrable. -/
theorem integrable_comp_of_lipschitzWith {ν : Measure E} [IsFiniteMeasure ν]
    (hG : LipschitzWith L G) (hu : Integrable u ν) : Integrable (G ∘ u) ν := by
  refine ((integrable_const ‖G 0‖).add (hu.norm.const_mul L)).mono'
    (hG.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  have h := hG.dist_le_mul (u x) 0
  rw [dist_zero_right, dist_eq_norm] at h
  have h2 := norm_le_insert' (G (u x)) (G 0)
  simp only [Function.comp_apply, Pi.add_apply]
  linarith

omit [BorelSpace E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A Lipschitz function of a locally integrable function is locally integrable. -/
theorem locallyIntegrableOn_comp_of_lipschitzWith [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hG : LipschitzWith L G)
    (hu : LocallyIntegrableOn u Ω μ) : LocallyIntegrableOn (G ∘ u) Ω μ := by
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK ↦ ?_
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact integrable_comp_of_lipschitzWith hG (hu.integrableOn_compact_subset hKΩ hK)

/-- The case of `C¹` functions `G`. -/
private theorem variation_comp_le_of_contDiff (hu : MemLp u 1 (μ.restrict Ω))
    (hG : ContDiff ℝ 1 G) (hL : LipschitzWith L G) :
    variation μ Ω (G ∘ u) ≤ L * variation μ Ω u := by
  rcases eq_or_ne (variation μ Ω u) ∞ with hi | hi
  · rcases eq_or_ne L 0 with rfl | hL0
    · have : G ∘ u = fun _ ↦ G 0 := funext fun x ↦ by
        have := hL.dist_le_mul (u x) 0
        simpa using this
      rw [this, variation_const]
      exact zero_le
    · rw [hi, ENNReal.mul_top (by simpa using hL0)]
      exact le_top
  obtain ⟨g, -, hgW, h1, hv⟩ := MemBV.exists_memWkp_tendsto_variation (μ := μ) (Ω := Ω)
    ⟨hu, hi.lt_top⟩
  have hui : LocallyIntegrableOn u Ω μ :=
    IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hu)
  have hgi := fun n ↦ (hgW n).memBV.locallyIntegrableOn
  refine (variation_le_liminf (l := atTop)
    (fun n ↦ locallyIntegrableOn_comp_of_lipschitzWith hL (hgi n))
    (locallyIntegrableOn_comp_of_lipschitzWith hL hui) fun K hK hKc ↦ ?_).trans ?_
  · exact tendsto_eLpNorm_comp_sub_of_lipschitzWith hL
      (fun n ↦ ((hgi n).integrableOn_compact_subset hK hKc).aestronglyMeasurable)
      (hui.integrableOn_compact_subset hK hKc).aestronglyMeasurable
      (tendsto_eLpNorm_restrict_of_subset h1 hK)
  · have ht : Tendsto (fun n ↦ L * variation μ Ω (g n)) atTop (𝓝 (L * variation μ Ω u)) :=
      ENNReal.Tendsto.const_mul hv (.inr ENNReal.coe_ne_top)
    rw [← ht.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    obtain ⟨-, Dg, hDg, -⟩ := memWkp_one_iff.1 (hgW n)
    exact variation_comp_le_of_hasWeakFDeriv hDg hG hL

/-- **The variation of a Lipschitz function of `u`**: `|D(G ∘ u)|(Ω) ≤ L |Du|(Ω)` for `G` Lipschitz
with constant `L`. -/
theorem variation_comp_le_of_lipschitzWith (hu : LocallyIntegrableOn u Ω μ)
    (hG : LipschitzWith L G) : variation μ Ω (G ∘ u) ≤ L * variation μ Ω u := by
  -- first on relatively compact subsets
  have key (V : Opens E) (hVc : IsCompact (closure (V : Set E))) (hV : closure (V : Set E) ⊆ Ω) :
      variation μ V (G ∘ u) ≤ L * variation μ Ω u := by
    have hVΩ : V ≤ Ω := subset_closure.trans hV
    have hfin : IsFiniteMeasure (μ.restrict V) :=
      ⟨by simpa using (measure_mono subset_closure).trans_lt hVc.measure_lt_top⟩
    have huV : IntegrableOn u V μ := (hu.integrableOn_compact_subset hV hVc).mono_set subset_closure
    choose G' hG'c hG'L hG'd using fun n : ℕ ↦
      exists_contDiff_lipschitzWith_dist_le hG (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    have hGi {T : F → H} (hT : LipschitzWith L T) : IntegrableOn (T ∘ u) V μ :=
      integrable_comp_of_lipschitzWith hT huV
    refine (variation_le_liminf (l := atTop) (w := fun n ↦ G' n ∘ u)
      (fun n ↦ (hGi (hG'L n)).locallyIntegrableOn) (hGi hG).locallyIntegrableOn
      fun K hK _ ↦ tendsto_eLpNorm_restrict_of_subset ?_ hK).trans ?_
    · have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ.restrict V univ) atTop
          (𝓝 0) := by
        have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        rw [ENNReal.ofReal_zero] at this
        simpa using ENNReal.Tendsto.mul_const this (.inr (measure_ne_top (μ.restrict V) univ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
        fun n ↦ ?_
      dsimp only
      rw [eLpNorm_one_eq_lintegral_eNorm ((hGi (hG'L n)).sub (hGi hG)).aestronglyMeasurable,
        ← lintegral_const]
      refine lintegral_mono fun x ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hG'd n (u x)
      rwa [dist_eq_norm] at h1
    · refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
      refine (variation_comp_le_of_contDiff (memLp_one_iff_integrable.2 huV)
        ((hG'c n).of_le (by simp)) (hG'L n)).trans ?_
      gcongr
      exact variation_mono hVΩ
  obtain ⟨U, -, hUc, hUΩ, hUK⟩ := exists_opens_exhaustion Ω
  rw [variation_eq_iSup_of_exhaustion (fun k ↦ subset_closure.trans (hUΩ k)) hUK]
  exact iSup_le fun k ↦ key _ (hUc k) (hUΩ k)

/-- `|D|u||(Ω) ≤ |Du|(Ω)`. -/
theorem variation_norm_le (hu : LocallyIntegrableOn u Ω μ) :
    variation μ Ω (fun x ↦ ‖u x‖) ≤ variation μ Ω u := by
  have h := variation_comp_le_of_lipschitzWith hu lipschitzWith_one_norm
  rwa [ENNReal.coe_one, one_mul] at h

namespace MemBV

/-- **A Lipschitz function of a `BV` function is in `BV`**, if it is integrable. -/
theorem comp_lipschitzWith (hu : MemBV μ Ω u) (hG : LipschitzWith L G)
    (hi : IntegrableOn (G ∘ u) Ω μ) : MemBV μ Ω (G ∘ u) :=
  ⟨memLp_one_iff_integrable.2 hi,
    (variation_comp_le_of_lipschitzWith hu.locallyIntegrableOn hG).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.2)⟩

/-- A Lipschitz function of a `BV` function is in `BV` if `G 0 = 0`. -/
theorem comp_lipschitzWith_of_map_zero (hu : MemBV μ Ω u) (hG : LipschitzWith L G)
    (h0 : G 0 = 0) : MemBV μ Ω (G ∘ u) := by
  refine hu.comp_lipschitzWith hG ((hu.integrableOn.norm.const_mul L).mono'
    (hG.continuous.comp_aestronglyMeasurable hu.integrableOn.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_))
  simpa [h0] using hG.dist_le_mul (u x) 0

/-- **`|D(G ∘ u)| ≤ L |Du|` as measures.** -/
theorem variationMeasure_comp_le (hu : MemBV μ Ω u) (hG : LipschitzWith L G)
    (hi : IntegrableOn (G ∘ u) Ω μ) :
    variationMeasure μ Ω (G ∘ u) ≤ (L : ℝ≥0∞) • variationMeasure μ Ω u := by
  have := hu.isFiniteMeasure_variationMeasure
  have : IsFiniteMeasure ((L : ℝ≥0∞) • variationMeasure μ Ω u) :=
    Measure.smul_finite _ ENNReal.coe_ne_top
  refine measure_le_of_forall_isOpen fun V hV ↦ ?_
  have h1 := variationMeasure_apply_of_isOpen (hu.comp_lipschitzWith hG hi).locallyIntegrableOn
    ⟨V, hV⟩
  have h2 := variationMeasure_apply_of_isOpen hu.locallyIntegrableOn ⟨V, hV⟩
  simp only [Opens.coe_mk] at h1 h2
  rw [smul_apply, h1, h2, smul_eq_mul]
  exact variation_comp_le_of_lipschitzWith (hu.mono inf_le_right).locallyIntegrableOn hG

/-- `|u| ∈ BV(Ω)` for `u ∈ BV(Ω)`. -/
theorem norm (hu : MemBV μ Ω u) : MemBV μ Ω (fun x ↦ ‖u x‖) :=
  hu.comp_lipschitzWith_of_map_zero lipschitzWith_one_norm norm_zero

/-- `u⁺ ∈ BV(Ω)` for real-valued `u ∈ BV(Ω)`. -/
theorem posPart {u : E → ℝ} (hu : MemBV μ Ω u) : MemBV μ Ω (fun x ↦ Max.max (u x) 0) :=
  hu.comp_lipschitzWith_of_map_zero (LipschitzWith.id.max_const 0) (by simp)

end MemBV

end PDEResLib
