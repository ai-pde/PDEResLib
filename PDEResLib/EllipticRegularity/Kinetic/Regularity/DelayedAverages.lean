import PDEResLib.EllipticRegularity.Kinetic.Trajectories.Kernel
import PDEResLib.EllipticRegularity.Kinetic.Trajectories.Representation

/-!
# Bounds of kinetic subsolutions by averages at earlier times

If a subsolution `0 ≤ u ≤ L` vanishes on a given proportion of a fixed set of earlier times, then
the trajectory inequality, averaged over the final time of the trajectories, improves the upper
bound `L` near the origin by a fixed factor, up to averages of the velocity gradient, the flux and
the source.

## Main definitions

* `pastCylinder d`: the set `(-9, -4) × B₁ × B₁` of earlier times.

## Main results

* `exists_le_lintegral_volume_trajectory`: a fixed proportion of the trajectories from `z ∈ B₁` meet
  a given proportion of `pastCylinder d`.
* `exists_ae_sub_le_lintegral_trajectory`: the improved upper bound.
* `exists_eLpNorm_sub_le_of_eq_zero`: the improved upper bound in `L²`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The set `(-9, -4) × B₁ × B₁` of earlier times. -/
abbrev pastCylinder (d : ℕ) : Set (Phase d) :=
  Ioo (-9 : ℝ) (-4) ×ˢ ball 0 1 ×ˢ ball 0 1

/-- The set `pastCylinder d` has positive and finite measure. -/
theorem volume_pastCylinder_pos_lt_top (d : ℕ) :
    0 < volume (pastCylinder d) ∧ volume (pastCylinder d) < ⊤ := by
  refine ⟨(isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)).measure_pos volume
    ⟨(-5, 0, 0), by norm_num, by simp, by simp⟩,
    ((isBounded_Ioo _ _).prod (isBounded_ball.prod isBounded_ball)).measure_lt_top⟩

/-- Seen from a point of the unit ball, `pastCylinder d` lies in `(-16, -1) × B₁₂ × B₁₂`. -/
theorem kinv_kmul_mem_of_mem_pastCylinder {z w : Phase d} (hz : z ∈ ball 0 1)
    (hw : w ∈ pastCylinder d) :
    kmul (kinv z) w ∈ Ioo (-16 : ℝ) (-1) ×ˢ closedBall 0 12 ×ˢ closedBall 0 12 := by
  obtain ⟨⟨h1, h2⟩, hx, hv⟩ := hw
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hz hx hv
  obtain ⟨⟨z1, z2⟩, zx, zv⟩ := hz
  have b1 : ‖z.1 • z.2.2‖ ≤ 1 * 1 :=
    (norm_smul _ _).trans_le (mul_le_mul (abs_le.2 ⟨z1.le, z2.le⟩) zv.le (norm_nonneg _) one_pos.le)
  have b2 : ‖w.1 • -z.2.2‖ ≤ 9 * 1 :=
    (norm_smul _ _).trans_le (mul_le_mul (abs_le.2 ⟨h1.le, by linarith⟩) (by simpa using zv.le)
      (norm_nonneg _) (by norm_num))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [kmul, kinv, mem_closedBall_zero_iff]
  · linarith
  · linarith
  · linarith [norm_add₃_le (a := -z.2.1 + z.1 • z.2.2) (b := w.2.1) (c := w.1 • -z.2.2),
      norm_add_le (-z.2.1) (z.1 • z.2.2), norm_neg z.2.1]
  · linarith [norm_add_le (-z.2.2) w.2.2, norm_neg z.2.2]

/-- **A fixed proportion of the trajectories from `z ∈ B₁` meet every subset of the set of earlier
times with a proportion `ν` of its measure.** -/
theorem exists_le_lintegral_volume_trajectory (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ν : ℝ, 0 < ν → ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ ball (0 : Phase d) 1,
      ∀ B ⊆ pastCylinder d, MeasurableSet B →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume B → ENNReal.ofReal κ ≤
        ∫⁻ σ in Ioc (1 : ℝ) 2, volume {m ∈ closedBall 0 M | kmul z (trajectory σ m) ∈ B} := by
  obtain ⟨M, C, hM, hC, h⟩ := exists_setLIntegral_le_lintegral_trajectory d 12
  obtain ⟨h0, htop⟩ := volume_pastCylinder_pos_lt_top d
  refine ⟨M, hM, fun ν hν ↦ ⟨ν * (volume (pastCylinder d)).toReal / C,
    div_pos (mul_pos hν (ENNReal.toReal_pos h0.ne' htop.ne)) hC, fun z hz B hB hBm hv ↦ ?_⟩⟩
  have hm : MeasurableSet (kmul z ⁻¹' B) := hBm.preimage (isKernel_kmul.left z).measurable
  have hsub : kmul z ⁻¹' B ⊆ Ioo (-16 : ℝ) (-1) ×ˢ closedBall 0 12 ×ˢ closedBall 0 12 :=
    fun c hc ↦ by simpa [← kmul_assoc] using kinv_kmul_mem_of_mem_pastCylinder hz (hB hc)
  have key := h ((kmul z ⁻¹' B).indicator 1) (measurable_one.indicator hm)
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm, inter_eq_left.2 hsub,
    (isKernel_kmul.left z).measure_preimage hBm.nullMeasurableSet] at key
  have hσ (σ : ℝ) : ∫⁻ m in closedBall 0 M, (kmul z ⁻¹' B).indicator 1 (trajectory σ m) =
      volume {m ∈ closedBall 0 M | kmul z (trajectory σ m) ∈ B} := by
    have hσm := hm.preimage (continuous_trajectory σ).measurable
    exact (lintegral_indicator_one hσm).trans
      ((Measure.restrict_apply hσm).trans (congrArg _ (inter_comm _ _)))
  simp only [hσ] at key
  rw [ENNReal.ofReal_div_of_pos hC, ENNReal.ofReal_mul hν.le, ENNReal.ofReal_toReal htop.ne]
  exact ENNReal.div_le_of_le_mul' (hv.trans key)

/-- There are smooth probability densities with support in `B_{M+1}` and a positive lower bound on
`B_M`. -/
theorem exists_contDiff_integral_eq_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {M : ℝ} (hM : 0 < M) :
    ∃ (ψ : E → ℝ) (c : ℝ), ContDiff ℝ ∞ ψ ∧ (∀ m, 0 ≤ ψ m) ∧ ∫ m, ψ m ∂μ = 1 ∧
      tsupport ψ ⊆ closedBall 0 (M + 1) ∧ 0 < c ∧ ∀ m ∈ closedBall 0 M, c ≤ ψ m := by
  let b : ContDiffBump (0 : E) := ⟨M, M + 1, hM, lt_add_one M⟩
  refine ⟨b.normed μ, (∫ x, b x ∂μ)⁻¹, b.contDiff_normed, b.nonneg_normed, b.integral_normed,
    b.tsupport_normed_eq.subset, inv_pos.2 b.integral_pos, fun m hm ↦ ?_⟩
  rw [ContDiffBump.normed_def, b.one_of_mem_closedBall hm, one_div]

/-- The average of a function `v ≤ L` with respect to a probability density `ψ` is smaller than `L`
by a fixed factor if `v` vanishes on a set where `ψ` is bounded from below. -/
theorem integral_mul_le_of_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ v : α → ℝ}
    {A : Set α} {c κ L : ℝ} (hψ : Integrable ψ μ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x ∂μ = 1)
    (hv0 : ∀ x, 0 ≤ v x) (hvL : ∀ x, v x ≤ L) (hL : 0 ≤ L) (hA : MeasurableSet A)
    (hvA : ∀ x ∈ A, v x = 0) (hc : 0 < c) (hcA : ∀ x ∈ A, c ≤ ψ x)
    (hκ : ENNReal.ofReal κ ≤ μ A) : ∫ x, ψ x * v x ∂μ ≤ (1 - c * κ) * L := by
  have hμA : μ A ≠ ⊤ := ((measure_mono (show A ⊆ {x | c ≤ ψ x} from hcA)).trans_lt
    (hψ.measure_ge_lt_top hc)).ne
  have h1 : c * κ ≤ ∫ x in A, ψ x ∂μ :=
    (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hμA).1 hκ) hc.le).trans
      (setIntegral_ge_of_const_le_real hA hμA hcA hψ.integrableOn)
  have h2 := integral_add_compl hA hψ
  calc _ ≤ ∫ x, Aᶜ.indicator ψ x * L ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hψ0 x) (hv0 x))
          ((hψ.indicator hA.compl).mul_const L) (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ A
        · simp [hx, hvA x hx]
        · simpa [hx] using mul_le_mul_of_nonneg_left (hvL x) (hψ0 x)
    _ = (∫ x in Aᶜ, ψ x ∂μ) * L := by rw [integral_mul_const, integral_indicator hA.compl]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL

/-- Estimates that hold for every `s ∈ T` at almost every point hold at almost every point for
almost every `s ∈ T`. -/
private theorem ae_ae_le_of_forall {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {T : Set β} (hT : MeasurableSet T)
    {F : α × β → ℝ≥0∞} (hF : Measurable F) {E : α → ℝ≥0∞} (hE : AEMeasurable E μ)
    (h : ∀ s ∈ T, ∀ᵐ z ∂μ, F (z, s) ≤ E z) : ∀ᵐ z ∂μ, ∀ᵐ s ∂ν.restrict T, F (z, s) ≤ E z := by
  have h' : ∀ᵐ s ∂ν.restrict T, ∀ᵐ z ∂μ, F (z, s) ≤ hE.mk E z :=
    (ae_restrict_mem hT).mono fun s hs ↦ by
      filter_upwards [h s hs, hE.ae_eq_mk] with z h1 h2 using h1.trans_eq h2
  have hm : MeasurableSet {p : α × β | F p ≤ hE.mk E p.1} :=
    measurableSet_le hF (hE.measurable_mk.comp measurable_fst)
  filter_upwards [(Measure.ae_ae_comm hm).2 h', hE.ae_eq_mk] with z h1 h2
  rwa [h2]

/-- The trajectories up to time `R ≤ R'` are among those up to time `R'`. -/
theorem trajectoryMeasure_mono {R R' : ℝ} (h : R ≤ R') (M : ℝ) :
    trajectoryMeasure d R M ≤ trajectoryMeasure d R' M :=
  Measure.map_mono (Measure.restrict_mono (prod_mono_left (Ioc_subset_Ioc_right h)) le_rfl)
    measurable_trajectory

/-- If the trajectories from `z` up to time `R'` stay in `K`, then averages over them up to time
`R ≤ R'` only depend on the values on `K`. -/
private theorem lintegral_trajectoryMeasure_le_indicator {R R' M : ℝ} (hR : R ≤ R')
    {K : Set (Phase d)} (hK : MeasurableSet K) {z : Phase d}
    (h : ∀ σ ∈ Icc 0 R', ∀ m ∈ closedBall 0 M, kmul z (trajectory σ m) ∈ K) (g : Phase d → ℝ≥0∞) :
    ∫⁻ y, g (kmul z y) ∂trajectoryMeasure d R M ≤
      ∫⁻ y, K.indicator g (kmul z y) ∂trajectoryMeasure d R' M := by
  refine (lintegral_mono' (trajectoryMeasure_mono hR M) le_rfl).trans (lintegral_mono_ae ?_)
  have hae : ∀ᵐ y ∂trajectoryMeasure d R' M, kmul z y ∈ K :=
    (ae_map_iff measurable_trajectory.aemeasurable
      (hK.preimage (isKernel_kmul.left z).measurable)).2
      ((ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall)).mono
        fun q hq ↦ h _ (Ioc_subset_Icc_self hq.1) _ hq.2)
  exact hae.mono fun y hy ↦ (indicator_of_mem hy g).ge

/-- The difference of a function to its averages over end points of trajectories is measurable. -/
private theorem measurable_sub_integral_trajectory {ψ : (𝔼 d) × (𝔼 d) → ℝ} (hψ : Measurable ψ)
    {u : Phase d → ℝ} (hu : Measurable u) : Measurable fun q : Phase d × ℝ ↦
      ENNReal.ofReal (u q.1 - ∫ m, ψ m * u (kmul q.1 (trajectory q.2 m))) := by
  have h : Measurable fun p : (Phase d × ℝ) × (𝔼 d) × (𝔼 d) ↦ kmul p.1.1 (trajectory p.1.2 p.2) :=
    isKernel_kmul.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_trajectory.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h' : Measurable fun p : (Phase d × ℝ) × (𝔼 d) × (𝔼 d) ↦
      ψ p.2 * u (kmul p.1.1 (trajectory p.1.2 p.2)) := (hψ.comp measurable_snd).mul (hu.comp h)
  exact ((hu.comp measurable_fst).sub
    h'.stronglyMeasurable.integral_prod_right'.measurable).ennreal_ofReal

/-- **Averages over end points of trajectories.** If `0 ≤ u ≤ L` vanishes on a proportion
`ν` of the set of earlier times, then for many final times `s ∈ (1, 2]` the average of `u` is at
most `(1 - c) L`. -/
theorem exists_integral_trajectory_le (d : ℕ) :
    ∃ (M : ℝ) (ψ : (𝔼 d) × (𝔼 d) → ℝ), ContDiff ℝ ∞ ψ ∧ (∀ m, 0 ≤ ψ m) ∧ ∫ m, ψ m = 1 ∧
      tsupport ψ ⊆ closedBall 0 M ∧ ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (B : Set (Phase d)) (u : Phase d → ℝ) (L : ℝ),
      (∀ z, 0 ≤ u z) → (∀ z, u z ≤ L) → B ⊆ pastCylinder d → MeasurableSet B →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume B → (∀ z ∈ B, u z = 0) →
      ∀ z ∈ ball 0 1, ∀ P : ℝ → Prop, (∀ᵐ s ∂volume.restrict (Ioc 1 2), P s) →
      ∃ s, P s ∧ ∫ m, ψ m * u (kmul z (trajectory s m)) ≤ (1 - c) * L := by
  obtain ⟨M, hM, hpar⟩ := exists_le_lintegral_volume_trajectory d
  have : (volume : Measure ((𝔼 d) × 𝔼 d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨ψ, c, hψ, hψ0, hψ1, hψM, hc, hcψ⟩ :=
    exists_contDiff_integral_eq_one_le (volume : Measure ((𝔼 d) × 𝔼 d)) hM
  refine ⟨M + 1, ψ, hψ, hψ0, hψ1, hψM, fun ν hν ↦ ?_⟩
  obtain ⟨κ, hκ, hpar⟩ := hpar ν hν
  refine ⟨min (c * κ) 1, by positivity, min_le_right _ _,
    fun B u L hu0 huL hB hBm hBv huB z hz P hP ↦ ?_⟩
  have hL : 0 ≤ L := (hu0 0).trans (huL 0)
  have hψi : Integrable ψ := by
    by_contra h
    simp [integral_undef h] at hψ1
  have : IsProbabilityMeasure (volume.restrict (Ioc (1 : ℝ) 2)) := ⟨by norm_num⟩
  have hfin : ∫⁻ σ in Ioc (1 : ℝ) 2, volume {m ∈ closedBall (0 : (𝔼 d) × 𝔼 d) M |
      kmul z (trajectory σ m) ∈ B} ≠ ⊤ := ((lintegral_mono fun σ ↦
    measure_mono (sep_subset _ _)).trans_lt (by simp [measure_closedBall_lt_top])).ne
  obtain ⟨s, hs, hκs⟩ := exists_notMem_null_lintegral_le hfin (ae_iff.1 hP)
  have hzs : Measurable fun m : (𝔼 d) × 𝔼 d ↦ kmul z (trajectory s m) :=
    (isKernel_kmul.left z).measurable.comp (continuous_trajectory s).measurable
  refine ⟨s, not_not.1 hs, (integral_mul_le_of_eq_zero hψi hψ0 hψ1
    (fun m ↦ hu0 (kmul z (trajectory s m))) (fun m ↦ huL _) hL
    (measurableSet_closedBall.inter (hzs hBm)) (fun m hm ↦ huB _ hm.2) hc
    (fun m hm ↦ hcψ m hm.1) ((hpar z hz B hB hBm hBv).trans hκs)).trans ?_⟩
  gcongr
  exact min_le_left _ _

/-- The sum of the sizes of the gradient, the flux and the source is measurable. -/
private theorem IsKineticSub.aemeasurable_error {U K : Set (Phase d)} {f g : Phase d → ℝ}
    {H S : Phase d → (𝔼 d)} (h : IsKineticSub U f H S g) (hK : IsCompact K) (hKU : K ⊆ U) :
    AEMeasurable (fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖g z‖ₑ) (volume.restrict K) :=
  ((h.memLp_grad K hKU hK).aestronglyMeasurable.eNorm.add
    (h.memLp_flux K hKU hK).aestronglyMeasurable.eNorm).add
      (h.integrableOn K hKU hK).aestronglyMeasurable.eNorm

/-- **The improved upper bound.** If a subsolution `0 ≤ u ≤ L` vanishes on a proportion `ν` of the
set of earlier times, then `u ≤ (1 - c) L` near the origin up to averages over trajectories. -/
theorem exists_ae_sub_le_lintegral_trajectory (d : ℕ) :
    ∃ M : ℝ, ∀ ν : ℝ, 0 < ν → ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
      ∀ (U K B : Set (Phase d)) (u g : Phase d → ℝ) (H S : Phase d → (𝔼 d)) (L : ℝ), IsOpen U →
      IsCompact K → K ⊆ U → IsKineticSub U u H S g → Measurable u → (∀ z, 0 ≤ u z) →
      (∀ z, u z ≤ L) → B ⊆ pastCylinder d → MeasurableSet B →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume B →
      (∀ z ∈ B, u z = 0) →
      (∀ z ∈ ball 0 1, ∀ σ ∈ Icc (0 : ℝ) 2, ∀ m ∈ closedBall 0 M, kmul z (trajectory σ m) ∈ K) →
      ∀ᵐ z ∂volume.restrict (ball 0 1), ENNReal.ofReal (u z - (1 - c) * L) ≤ ENNReal.ofReal C *
        ∫⁻ y, K.indicator (fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖g z‖ₑ) (kmul z y)
          ∂trajectoryMeasure d 2 M := by
  obtain ⟨M, ψ, hψ, hψ0, hψ1, hψM, havg⟩ := exists_integral_trajectory_le d
  obtain ⟨C, hC, htr⟩ := exists_ae_le_trajectory hψ hψ0 hψ1 hψM 2
  refine ⟨M, fun ν hν ↦ ?_⟩
  obtain ⟨c, hc, hc1, havg⟩ := havg ν hν
  refine ⟨c, C, hc, hc1, hC, fun U K B u g H S L hU hK hKU h hu hu0 huL hB hBm hBv huB hVK ↦ ?_⟩
  have hh := (aemeasurable_indicator_iff hK.measurableSet).2 (h.aemeasurable_error hK hKU)
  have hE := ((aemeasurable_comp_kmul (ν := trajectoryMeasure d 2 M) measurable_id
    hh).lintegral_prod_right'.const_mul (ENNReal.ofReal C)).restrict (s := ball 0 1)
  have key := ae_ae_le_of_forall (ν := volume) (measurableSet_Ioc (a := (1 : ℝ)) (b := 2))
    (measurable_sub_integral_trajectory hψ.continuous.measurable hu) hE fun s hs ↦ by
      filter_upwards [htr U (ball 0 1) K u g H S hU measurableSet_ball hK hKU h hVK s
        (one_pos.trans hs.1) hs.2, ae_restrict_mem measurableSet_ball] with z hz hzV
      exact hz.trans (mul_le_mul_right (lintegral_trajectoryMeasure_le_indicator hs.2
        hK.measurableSet (hVK z hzV) fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖g z‖ₑ) _)
  filter_upwards [key, ae_restrict_mem measurableSet_ball] with z hz hzV
  obtain ⟨s, hs, hle⟩ := havg B u L hu0 huL hB hBm hBv huB z hzV _ hz
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left hle _)).trans hs

/-- **The improved upper bound in `L²`.** -/
theorem exists_eLpNorm_sub_le_of_eq_zero (d : ℕ) :
    ∃ M : ℝ, ∀ ν : ℝ, 0 < ν → ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
      ∀ (U K B : Set (Phase d)) (u g : Phase d → ℝ) (H S : Phase d → (𝔼 d)) (L : ℝ), IsOpen U →
      IsCompact K → K ⊆ U → IsKineticSub U u H S g → Measurable u → (∀ z, 0 ≤ u z) →
      (∀ z, u z ≤ L) → B ⊆ pastCylinder d → MeasurableSet B →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume B →
      (∀ z ∈ B, u z = 0) →
      (∀ z ∈ ball 0 1, ∀ σ ∈ Icc (0 : ℝ) 2, ∀ m ∈ closedBall 0 M, kmul z (trajectory σ m) ∈ K) →
      eLpNorm (fun z ↦ max (u z - (1 - c) * L) 0) 2 (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal C * eLpNorm (fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖g z‖ₑ) 2 (volume.restrict K) := by
  obtain ⟨M, hmain⟩ := exists_ae_sub_le_lintegral_trajectory d
  obtain ⟨p, hp, hgain⟩ := exists_eLpNorm_lintegral_trajectoryMeasure_le d
  obtain ⟨C', hC', hgain⟩ := hgain 2 M
  set a := volume (ball (0 : Phase d) 1) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)
  have ha : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [ENNReal.toReal_ofReal (by linarith)]
    simpa using inv_anti₀ two_pos hp.le) measure_ball_lt_top.ne
  refine ⟨M, fun ν hν ↦ ?_⟩
  obtain ⟨c, C, hc, hc1, hC, hmain⟩ := hmain ν hν
  refine ⟨c, C * (C' * a.toReal), hc, hc1, by positivity,
    fun U K B u g H S L hU hK hKU h hu hu0 huL hB hBm hBv huB hVK ↦ ?_⟩
  have hh := (aemeasurable_indicator_iff hK.measurableSet).2 (h.aemeasurable_error hK hKU)
  have hG := (aemeasurable_comp_kmul (ν := trajectoryMeasure d 2 M) measurable_id
    hh).lintegral_prod_right'.aestronglyMeasurable
  have h1 := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ENNReal.ofReal p)
    (by simpa using ENNReal.ofReal_le_ofReal hp.le) (hG.restrict (s := ball 0 1))).trans
      (mul_le_mul_left ((eLpNorm_restrict_le _ _ _ _).trans (hgain _ hh)) _)
  rw [Measure.restrict_apply_univ] at h1
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal C) 2 (by fun_prop)
    ((hmain U K B u g H S L hU hK hKU h hu hu0 huL hB hBm hBv huB hVK).mono
      fun z hz ↦ ?_)).trans ((mul_le_mul_right h1 _).trans_eq ?_)
  · rw [Real.eNorm_of_nonneg (le_max_right _ _), ENNReal.ofReal_max]
    simpa using hz
  · rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC', ENNReal.ofReal_toReal ha,
      eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    ring

end EllipticRegularity.Kinetic
