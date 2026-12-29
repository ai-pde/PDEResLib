import PDEResLib.Toolkit.FunctionSpaces.BMO.VMO.Approximation

/-!
# Sarason's characterisations of `VMO`

For `f ∈ BMO(ℝⁿ)` the following are equivalent:

* `f ∈ VMO`;
* `f` is a limit in `BMO` of smooth, uniformly continuous functions;
* `f(· - h) → f` in `BMO` as `h → 0`;
* the mollifications of `f` converge to `f` in `BMO`.

## Main results

* `BMO.seminorm_sub_mollify_le_of_translation`: `‖f - f_δ‖_BMO ≤ sup_{|h| ≤ δ} ‖f - f(· - h)‖_BMO`;
* `BMO.memVMO_tfae`: the equivalences;
* `BMO.closure_uniformContinuous_eq_vmo`: `VMO` is the closure in `BMO` of the uniformly continuous
  functions.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace BMO

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f g : EuclideanSpace ℝ (Fin n) → F}

/-- `f(x) - f_δ(x) = ∫ k(t) (f(x) - f(x - t)) dt`. -/
theorem sub_mollify_eq (hf : LocallyIntegrable f) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    f x - mollify f δ x = ∫ t, kernel n δ t • (f x - f (x - t)) := by
  have h1 := mollify_sub_const hf δ x (f x)
  rw [← neg_sub, h1, ← integral_neg,
    ← integral_sub_left_eq_self (fun t ↦ kernel n δ t • (f x - f (x - t))) volume x]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [sub_sub_cancel, ← smul_neg, neg_sub]

omit [CompleteSpace F] in
/-- On `Q × ℝⁿ`, the function `k(t) (f(x) - f(x - t))` is integrable. -/
theorem integrable_kernel_smul_sub (hf : ∀ c r, IntegrableOn f (cube c r)) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      kernel n δ p.2 • (f p.1 - f (p.1 - p.2))) ((volume.restrict (cube c r)).prod volume) := by
  set b := (cube c (r + δ)).indicator f
  have hb : Integrable b := (hf c (r + δ)).integrable_indicator (measurableSet_cube _ _)
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      kernel n δ p.2 • b (p.1 - p.2)) ((volume.restrict (cube c r)).prod volume) :=
    ((integrable_kernel δ).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hb).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      kernel n δ p.2 • f p.1) ((volume.restrict (cube c r)).prod volume) := by
    have h3 := ((integrable_kernel (n := n) δ).smul_prod (hf c r)).swap
    exact h3
  refine (h2.sub h1).congr ?_
  have hae : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict (cube c r)).prod volume), p.1 ∈ cube c r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_cube c r))
  filter_upwards [hae] with p hp
  rw [Pi.sub_apply, ← smul_sub]
  by_cases h0 : ‖p.2‖ < δ
  · have h3 : p.1 - p.2 ∈ cube c (r + δ) := fun i ↦ by
      have h4 := (PiLp.norm_apply_le p.2 i).trans_lt h0
      rw [Real.norm_eq_abs] at h4
      have e : (p.1 - p.2) i - c i = (p.1 i - c i) - p.2 i := by rw [PiLp.sub_apply]; ring
      rw [e]
      exact (abs_sub _ _).trans_lt (add_lt_add (hp i) h4)
    rw [show b (p.1 - p.2) = f (p.1 - p.2) from indicator_of_mem h3 f]
  · rw [kernel_eq_zero hδ (not_lt.1 h0), zero_smul, zero_smul]

/-- **Minkowski's inequality for the mollification**: if `‖f - f(· - h)‖_BMO ≤ A` for `|h| < δ`,
then `‖f - f_δ‖_BMO ≤ A`. -/
theorem seminorm_sub_mollify_le_of_translation (hf : MemBMO f) {δ : ℝ} (hδ : 0 < δ) {A : ℝ≥0∞}
    (hA : ∀ h, ‖h‖ < δ → seminorm (fun x ↦ f x - f (x - h)) ≤ A) :
    seminorm (f - mollify f δ) ≤ A := by
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  refine seminormOn_le_of_forall fun c r hr _ ↦ ?_
  have hV0 := (volume_cube_pos c hr).ne'
  have hVt := volume_cube_ne_top c r
  set Q := cube c r
  have hint := integrable_kernel_smul_sub hf.integrableOn_cube hδ c r
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → F := fun t x ↦ f x - f (x - t)
  -- the average of `f - f_δ`
  have hav : ⨍ y in Q, (f - mollify f δ) y = ∫ t, kernel n δ t • ⨍ y in Q, T t y := by
    have e1 : ∫ y in Q, (f - mollify f δ) y = ∫ t, ∫ y in Q, kernel n δ t • T t y := by
      rw [← integral_integral_swap hint]
      exact integral_congr_ae (.of_forall fun y ↦ sub_mollify_eq hfl δ y)
    rw [setAverage_eq, e1, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [setAverage_eq, integral_smul]
    rw [smul_comm]
  have hint2 : Integrable fun t ↦ kernel n δ t • ⨍ y in Q, T t y := by
    have h1 := (hint.swap.integral_prod_left).smul ((volume.real Q)⁻¹)
    refine h1.congr (.of_forall fun t ↦ ?_)
    simp only [Pi.smul_apply, setAverage_eq, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
      integral_smul, T]
    rw [smul_comm]
  have hmeas : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖kernel n δ p.2 • (T p.2 p.1 - ⨍ y in Q, T p.2 y)‖ₑ)
      ((volume.restrict Q).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        kernel n δ p.2 • ⨍ y in Q, T p.2 y) ((volume.restrict Q).prod volume) :=
      hint2.aestronglyMeasurable.comp_snd
    refine (hint.aestronglyMeasurable.sub h1).eNorm.congr (.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply, smul_sub, T]
  have hslice : ∀ᵐ x ∂(volume.restrict Q), Integrable fun t ↦ kernel n δ t • T t x :=
    hint.prod_right_ae
  rw [meanOsc, setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in Q, ‖(f - mollify f δ) x - ⨍ y in Q, (f - mollify f δ) y‖ₑ
      ≤ ∫⁻ x in Q, ∫⁻ t, ‖kernel n δ t • (T t x - ⨍ y in Q, T t y)‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hslice] with x hx
        have e : (f - mollify f δ) x - ⨍ y in Q, (f - mollify f δ) y =
            ∫ t, kernel n δ t • (T t x - ⨍ y in Q, T t y) := by
          simp only [smul_sub]
          rw [hav, Pi.sub_apply, sub_mollify_eq hfl, ← integral_sub hx hint2]
        rw [e]
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ t, ∫⁻ x in Q, ‖kernel n δ t • (T t x - ⨍ y in Q, T t y)‖ₑ :=
        lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ t, ‖kernel n δ t‖ₑ * (A * volume Q) := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : ‖t‖ < δ
        · simp only [eNorm_smul]
          rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_eq_volume_mul_meanOsc hV0 hVt,
            mul_comm A]
          gcongr
          exact (meanOsc_le_seminormOn hr (subset_univ _)).trans (hA t ht)
        · simp [kernel_eq_zero hδ (not_lt.1 ht)]
    _ = A * volume Q := by
        rw [lintegral_mul_const'' _ (integrable_kernel δ).aestronglyMeasurable.eNorm]
        have h1 : ∫⁻ t, ‖kernel n δ t‖ₑ = 1 := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel δ)]
          simp only [Real.norm_of_nonneg (kernel_nonneg δ _), integral_kernel, ENNReal.ofReal_one]
        rw [h1, one_mul]

omit [CompleteSpace F] in
/-- For a uniformly continuous function `g`, `g(· - h) → g` in `BMO` as `h → 0`. -/
theorem tendsto_seminorm_translation_of_uniformContinuous (hg : UniformContinuous g) :
    Tendsto (fun h ↦ seminorm fun x ↦ g x - g (x - h)) (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (2 * η) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hεt), ?_⟩
      rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal hεt]
  obtain ⟨d, hd, hdg⟩ := Metric.uniformContinuous_iff.1 hg η hη
  filter_upwards [Metric.ball_mem_nhds 0 hd] with h hh
  refine (seminormOn_le_of_ae_norm_le (.of_forall fun x ↦ ?_)).trans hηε
  rw [← dist_eq_norm]
  refine (hdg ?_).le
  rw [dist_eq_norm, sub_sub_cancel]
  exact mem_ball_zero_iff.1 hh

/-- For `f ∈ VMO`, `f(· - h) → f` in `BMO` as `h → 0`. -/
theorem MemVMO.tendsto_seminorm_translation (hf : MemVMO f) :
    Tendsto (fun h ↦ seminorm fun x ↦ f x - f (x - h)) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC, hle⟩ := exists_seminorm_sub_mollify_le n F
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by finiteness)
  -- choose the scale of the mollification
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ C * oscModulus f (2 * δ) ≤ ε / 3 := by
    have h1 : Tendsto (fun s ↦ C * oscModulus f s) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := C) hf.tendsto_oscModulus (.inr hC)
    obtain ⟨s, h2, h3⟩ := (((ENNReal.tendsto_nhds_zero.1 h1) _ hε3).and self_mem_nhdsWithin).exists
    exact ⟨s / 2, half_pos h3, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  have hg := memBMO_mollify hf.memBMO hδ
  have hfg : MemBMO (f - mollify f δ) := MemBMO.sub hf.memBMO hg
  have hfgε := (hle f hf.memBMO δ hδ).trans hδε
  have h1 := tendsto_seminorm_translation_of_uniformContinuous
    (uniformContinuous_mollify hf.memBMO hδ)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h1) _ hε3] with h hh
  have htr {u : EuclideanSpace ℝ (Fin n) → F} (hu : MemBMO u) : MemBMO fun x ↦ u (x - h) := by
    refine ⟨fun c r _ _ ↦ ?_, ?_⟩
    · have h2 := (hu.integrableOn_cube (c - h) r)
      have h3 : (fun x ↦ x - h) ⁻¹' cube (c - h) r = cube c r := by
        ext x
        simp [cube]
      rw [← h3]
      exact ((measurePreserving_sub_right volume h).integrableOn_comp_preimage
        (MeasurableEquiv.subRight h).measurableEmbedding).2 h2
    · have h2 := seminorm_comp_add (f := u) (-h)
      simp only [← sub_eq_add_neg] at h2
      exact h2.trans_lt hu.seminorm_ne_top.lt_top
  have h4 : seminorm (fun x ↦ (f - mollify f δ) (x - h)) = seminorm (f - mollify f δ) := by
    have h2 := seminorm_comp_add (f := f - mollify f δ) (-h)
    simpa only [← sub_eq_add_neg] using h2
  have e : (fun x ↦ f x - f (x - h)) = ((f - mollify f δ) +
      fun x ↦ mollify f δ x - mollify f δ (x - h)) - fun x ↦ (f - mollify f δ) (x - h) := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  have hg' : MemBMO fun x ↦ mollify f δ x - mollify f δ (x - h) := MemBMO.sub hg (htr hg)
  rw [e]
  calc seminorm _ ≤ seminorm ((f - mollify f δ) + fun x ↦ mollify f δ x - mollify f δ (x - h)) +
        seminorm (fun x ↦ (f - mollify f δ) (x - h)) :=
        seminormOn_sub_le (MemBMOOn.integrableOn (MemBMO.add hfg hg'))
          (MemBMOOn.integrableOn (htr hfg))
    _ ≤ (seminorm (f - mollify f δ) + seminorm fun x ↦ mollify f δ x - mollify f δ (x - h)) +
        seminorm (f - mollify f δ) := by
        rw [h4]
        gcongr
        exact seminormOn_add_le (MemBMOOn.integrableOn hfg) (MemBMOOn.integrableOn hg')
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := by gcongr
    _ = ε := ENNReal.add_thirds ε

/-- **Sarason's characterisations of `VMO`.** -/
theorem memVMO_tfae (hf : MemBMO f) : List.TFAE [
    MemVMO f,
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : EuclideanSpace ℝ (Fin n) → F, MemBMO g ∧ UniformContinuous g ∧
      ContDiff ℝ ∞ g ∧ seminorm (f - g) ≤ ε,
    Tendsto (fun h ↦ seminorm fun x ↦ f x - f (x - h)) (𝓝 0) (𝓝 0),
    Tendsto (fun δ ↦ seminorm (f - mollify f δ)) (𝓝[>] 0) (𝓝 0)] := by
  have hfl : LocallyIntegrable f := locallyIntegrable_of_cube hf.integrableOn_cube
  tfae_have 1 → 3 := fun h ↦ h.tendsto_seminorm_translation
  tfae_have 3 → 4 := fun h ↦ by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨d, hd, hdε⟩ := Metric.eventually_nhds_iff_ball.1 ((ENNReal.tendsto_nhds_zero.1 h) ε hε)
    filter_upwards [Ioc_mem_nhdsGT hd] with δ hδ
    exact seminorm_sub_mollify_le_of_translation hf hδ.1 fun h hh ↦
      hdε h (mem_ball_zero_iff.2 (hh.trans_le hδ.2))
  tfae_have 4 → 2 := fun h ε hε ↦ by
    obtain ⟨δ, h1, h2⟩ := (((ENNReal.tendsto_nhds_zero.1 h) ε hε).and self_mem_nhdsWithin).exists
    exact ⟨mollify f δ, memBMO_mollify hf h2, uniformContinuous_mollify hf h2,
      contDiff_mollify hfl δ, h1⟩
  tfae_have 2 → 1 := fun h ↦ .of_forall_exists hf fun ε hε ↦
    let ⟨g, hg, hgu, _, hfg⟩ := h ε hε
    ⟨g, memVMO_of_uniformContinuous hg hgu, hfg⟩
  tfae_finish

/-- **`VMO` is the closure in `BMO` of the uniformly continuous functions.** -/
theorem closure_uniformContinuous_eq_vmo :
    closure {f : Space n F | ∃ g : EuclideanSpace ℝ (Fin n) → F, UniformContinuous g ∧
      f.toFun =ᵐ[volume] g} = vmo n F := by
  refine subset_antisymm (closure_minimal ?_ isClosed_vmo) fun f hf ↦ ?_
  · rintro f ⟨g, hg, hfg⟩
    exact (memVMO_of_uniformContinuous (MemBMO.congr f.memBMO hfg) hg).congr hfg.symm
  · refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    have h12 := (memVMO_tfae f.memBMO).out 1 2
    obtain ⟨g, hg, hgu, -, hfg⟩ := h12.1 hf
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
    have hgm := hgu.continuous.aestronglyMeasurable (μ := volume)
    refine ⟨Space.mk g hg hgm, ⟨g, hgu, Space.toFun_mk g hg hgm⟩, ?_⟩
    have e : f.toFun - (Space.mk g hg hgm).toFun =ᵐ[volume] f.toFun - g :=
      (EventuallyEq.refl _ _).sub (Space.toFun_mk g hg hgm)
    rw [Space.dist_eq, seminorm_congr_ae e]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hfg).trans_lt (half_lt_self hε)

end BMO
