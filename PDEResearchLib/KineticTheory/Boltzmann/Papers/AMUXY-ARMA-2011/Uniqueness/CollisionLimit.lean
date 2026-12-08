import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.SliceCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».SharedWeakEquation

/-! # Compact spacetime tests and the angular limit of the collision term -/

open Filter MeasureTheory PDEResLib Set Metric
open scoped NNReal ENNReal ContDiff SchwartzMap Topology RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open NonCutoff WeakSolutions

local notation "V" => Vel 3
local notation "Phase" => PhaseSpace 3 3
local notation "Y" => ℝ × Phase
local notation "Ω" => sphere (0 : V) 1

private theorem measurable_modifiedCutoff_pairing
    {J : CollisionKernel 3} (hk : Measurable J.kin) (ha : Measurable J.ang)
    (ρ κ : ℝ) {f g h : Y → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun p : ℝ × V => modifiedCutoffWeakCollision J ρ κ p.1
      (fun v => f (p.1, p.2, v)) (fun v => g (p.1, p.2, v)) (fun v => h (p.1, p.2, v))) := by
  simp_rw [modifiedCutoffWeakCollision_eq_gain_loss]
  let q (z : ((ℝ × V) × V) × V) : ℝ × V := z.1.1
  let v (z : ((ℝ × V) × V) × V) : V := z.1.2
  let u (z : ((ℝ × V) × V) × V) : V := z.2
  let V' (r : (((ℝ × V) × V) × V) × Ω) := postVel (v r.1) (u r.1) r.2
  let U' (r : (((ℝ × V) × V) × V) × Ω) := postVelStar (v r.1) (u r.1) r.2
  have hV' : Measurable V' := by unfold V' v u; fun_prop
  have hU' : Measurable U' := by unfold U' v u; fun_prop
  let L (r : (((ℝ × V) × V) × V) × Ω) :=
    (J.B (v r.1 - u r.1) r.2 * f ((q r.1).1, (q r.1).2, u r.1) *
    g ((q r.1).1, (q r.1).2, v r.1)) *
    (muKappa ρ κ (q r.1).1 (U' r) * h ((q r.1).1, (q r.1).2, V' r) -
      muKappa ρ κ (q r.1).1 (u r.1) * h ((q r.1).1, (q r.1).2, v r.1))
  have hB : Measurable (fun r : (((ℝ × V) × V) × V) × Ω => J.B (v r.1 - u r.1) r.2) := by
    apply J.measurable_B_comp hk ha
    · unfold v u; fun_prop
    · exact measurable_subtype_coe.comp measurable_snd
  have hL : Measurable L := by unfold L muKappa q v u; fun_prop
  exact (hL.stronglyMeasurable.integral_prod_right' (ν := sphereMeasure 3) |>.integral_prod_right'
    (ν := volume)).integral_prod_right' (ν := volume) |>.measurable

private theorem measurable_modifiedCutoff_pairing_of_powerLaw
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ε ρ κ : ℝ) {f g h : Y → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun p : ℝ × V => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ p.1
      (fun v => f (p.1, p.2, v)) (fun v => g (p.1, p.2, v)) (fun v => h (p.1, p.2, v))) := by
  obtain ⟨R, hR, hk, hkin, _, hang⟩ := hK.exists_kinetic_representative_eq_ang
  have he (p : ℝ × V) : modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ p.1
      (fun v => f (p.1, p.2, v)) (fun v => g (p.1, p.2, v))
      (fun v => h (p.1, p.2, v)) = modifiedCutoffWeakCollision (R.angularTruncation ε)
      ρ κ p.1 (fun v => f (p.1, p.2, v)) (fun v => g (p.1, p.2, v))
        (fun v => h (p.1, p.2, v)) := by
    unfold modifiedCutoffWeakCollision
    apply cutoffWeakCollision_congr_kin_of_pos
    · intro r hr
      exact (hK.kinetic_power r hr).trans (hkin r hr.le).symm
    · change angularTruncation (fun _ θ => K.ang θ) ε 0 =
        angularTruncation (fun _ θ => R.ang θ) ε 0
      rw [hang]
  rw [funext he]
  exact measurable_modifiedCutoff_pairing (J := R.angularTruncation ε) hk
    (R.measurable_angularTruncation_ang hR.measurable_angular ε)
    ρ κ hf hg hh

private theorem measurable_modifiedCutoff_time
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ε ρ κ : ℝ) (f g h : 𝓢(V, ℝ)) :
    Measurable (fun t : ℝ => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h) := by
  have he (a : 𝓢(V, ℝ)) : Measurable (fun y : Y => a y.2.2) :=
    a.continuous.measurable.comp (measurable_snd.comp measurable_snd)
  let j (t : ℝ) : ℝ × V := (t, 0)
  have hj : Measurable j := measurable_id.prodMk measurable_const
  have hm := (measurable_modifiedCutoff_pairing_of_powerLaw hK ε ρ κ (he f) (he g) (he h)).comp hj
  simpa only [Function.comp_def, j] using hm

/-- The mixed collision pairing on Schwartz functions is measurable in time. -/
theorem measurable_modifiedWeakCollision_time
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hδ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (f g h : 𝓢(V, ℝ)) :
    Measurable (fun t : Icc (0 : ℝ) T => modifiedWeakCollision K ρ κ t f g h) := by
  haveI : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  let c (ε : ℝ) (t : Icc (0 : ℝ) T) :=
    modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h
  have hc (ε : ℝ) : Measurable (c ε) :=
    (measurable_modifiedCutoff_time hK ε ρ κ f g h).comp measurable_subtype_coe
  have hlim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (fun t : Icc (0 : ℝ) T =>
      modifiedWeakCollision K ρ κ t f g h)) :=
    tendsto_pi_nhds.mpr fun t => tendsto_modifiedWeakCollision hK hδ hκ hT₀ hT t t.2 f g h
  exact measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ)) hc hlim

/-- The inverse Gaussian times a compact phase test has uniform velocity derivative bounds. -/
private theorem exists_gaussian_test_velocity_bounds {T : ℝ} (φ : PhaseTest 3 T) (ρ κ : ℝ) :
    ∃ B : ℝ≥0, ∀ (t : ℝ) (x : V),
      let ψ (v : V) := gaussianGauge ρ κ (t, x, v) * φ.toFun (t, x, v)
      Differentiable ℝ ψ ∧ (∀ v, ‖ψ v‖ ≤ B) ∧
        (∀ v, ‖fderiv ℝ ψ v‖ ≤ B) ∧ LipschitzWith B (fderiv ℝ ψ) := by
  let Ψ := (φ.compact.mul_left (f := gaussianGauge ρ κ)).toSchwartzMap
    ((contDiff_gaussianGauge ρ κ).mul φ.smooth)
  let D := SchwartzMap.fderivCLM ℝ Y ℝ Ψ
  let E := SchwartzMap.fderivCLM ℝ Y (Y →L[ℝ] ℝ) D
  let B₀ := SchwartzMap.seminorm ℝ 0 0 Ψ
  let B₁ := SchwartzMap.seminorm ℝ 0 0 D
  let B₂ : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 E, apply_nonneg _ _⟩
  let B : ℝ≥0 := ⟨max (max B₀ B₁) B₂, (show 0 ≤ B₀ from apply_nonneg _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hLip : LipschitzWith B₂ D := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable fun z => ?_
    change ‖E z‖₊ ≤ B₂
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ E z
  refine ⟨B, fun t x => ?_⟩
  intro ψ
  let L : V →L[ℝ] Y :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ V V)
  let e (v : V) : Y := (t, x, v)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    change ‖((0 : ℝ), (0 : V), v)‖ ≤ 1 * ‖v‖
    simp [Prod.norm_def]
  have he (v : V) : HasFDerivAt e L v := by
    have heq : e = fun v => (t, x, (0 : V)) + L v := by
      ext w <;> simp [e, L]
    rw [heq]
    exact L.hasFDerivAt.const_add _
  have hψ (v : V) : HasFDerivAt ψ ((D (e v)).comp L) v :=
    (Ψ.differentiableAt.hasFDerivAt.comp v (he v))
  refine ⟨fun v => (hψ v).differentiableAt, fun v => ?_, fun v => ?_, ?_⟩
  · exact (SchwartzMap.norm_le_seminorm ℝ Ψ (e v)).trans
      ((le_max_left B₀ B₁).trans (le_max_left _ _))
  · rw [(hψ v).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans
        ((SchwartzMap.norm_le_seminorm ℝ D (e v)).trans
          ((le_max_right B₀ B₁).trans (le_max_left _ _))))
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, (hψ v).fderiv, (hψ w).fderiv, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans ?_)
    have hd := hLip.dist_le_mul (e v) (e w)
    rw [dist_eq_norm, dist_eq_norm] at hd
    change ‖D (e v) - D (e w)‖ ≤ (B₂ : ℝ) * ‖((t - t : ℝ), x - x, v - w)‖ at hd
    simp only [sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- For compact spacetime tests, the integrated angular limit is the integral of
the slice angular limits. The inputs need only a uniform velocity L² bound. -/
theorem tendsto_modifiedCutoffPhaseCollision_integral
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T)
    (φ : PhaseTest 3 T) {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hfg : ∀ᵐ p : ℝ × V ∂(volume.restrict (Ioo 0 T)).prod volume,
      eLpNorm (fun v => f (p.1, p.2, v)) 2 volume ≤ M ∧
      eLpNorm (fun v => g (p.1, p.2, v)) 2 volume ≤ N) :
    let q (p : ℝ × V) := limUnder (𝓝[>] (0 : ℝ)) fun ε =>
      modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ p.1
        (fun v => f (p.1, p.2, v)) (fun v => g (p.1, p.2, v)) (fun v => φ.toFun (p.1, p.2, v))
    Integrable q ((volume.restrict (Ioo 0 T)).prod volume) ∧
    Tendsto (fun ε => ∫ t in Ioo 0 T, modifiedCutoffPhaseCollision K ε ρ κ t
      (fun z => f (t, z)) (fun z => g (t, z)) (fun z => φ.toFun (t, z)))
      (𝓝[>] 0) (𝓝 (∫ p, q p ∂(volume.restrict (Ioo 0 T)).prod volume)) := by
  intro q
  let ν := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × V) := ν.prod volume
  let c (ε : ℝ) (p : ℝ × V) := modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ p.1
    (fun v => f (p.1, p.2, v)) (fun v => g (p.1, p.2, v)) (fun v => φ.toFun (p.1, p.2, v))
  have hc (ε : ℝ) : Measurable (c ε) :=
    measurable_modifiedCutoff_pairing_of_powerLaw hK ε ρ κ hf hg φ.smooth.continuous.measurable
  obtain ⟨A, hA, hb⟩ := exists_norm_modifiedCutoffWeakCollision_le_of_testBounds hK hκ hT
  obtain ⟨B, hB⟩ := exists_gaussian_test_velocity_bounds φ ρ κ
  let X := (fun y : Y => y.2.1) '' tsupport φ.toFun
  have hX : IsCompact X := φ.compact.isCompact.image (continuous_fst.comp continuous_snd)
  let bound (p : ℝ × V) := X.indicator (fun _ : V => A * B * M.toReal * N.toReal) p.2
  have hbound : Integrable bound μ := by
    refine (integrable_prod_iff (((measurable_const.indicator hX.measurableSet).comp
      measurable_snd).aestronglyMeasurable (μ := μ))).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun _ => (integrableOn_const hX.measure_lt_top.ne).integrable_indicator
        hX.measurableSet
    · haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
      change Integrable (fun _ : ℝ => ∫ y : V,
        ‖X.indicator (fun _ : V => A * B * M.toReal * N.toReal) y‖) ν
      exact integrable_const _
  have hTime : ∀ᵐ p ∂μ, p.1 ∈ Ioo 0 T := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ae_of_all _ fun _ => ht
  have sliceMem {p : ℝ × V}
      (hp : eLpNorm (fun v => f (p.1, p.2, v)) 2 volume ≤ M ∧
        eLpNorm (fun v => g (p.1, p.2, v)) 2 volume ≤ N) :
      MemLp (fun v => f (p.1, p.2, v)) 2 volume ∧
        MemLp (fun v => g (p.1, p.2, v)) 2 volume :=
    ⟨⟨(hf.comp (by fun_prop)).aestronglyMeasurable, hp.1.trans_lt hM.lt_top⟩,
      ⟨(hg.comp (by fun_prop)).aestronglyMeasurable, hp.2.trans_lt hN.lt_top⟩⟩
  have hdom (ε : ℝ) (he : 0 < ε) : ∀ᵐ p ∂μ, ‖c ε p‖ ≤ bound p := by
    filter_upwards [hfg, hTime] with p hp ht
    by_cases hx : p.2 ∈ X
    · have hψ := hB p.1 p.2
      have hGauge (v : V) : gaussianGauge ρ κ (p.1, p.2, v) =
          (muKappa ρ κ p.1 v)⁻¹ := by
        simp only [muKappa, gaussianGauge, Real.exp_neg, inv_inv]
      have hb' := hb p.1 ht.2.le ε he (hf.comp (by fun_prop)) (hg.comp (by fun_prop))
        (sliceMem hp).1 (sliceMem hp).2 (h := fun v => φ.toFun (p.1, p.2, v)) (B := B)
      dsimp only at hb'
      dsimp only at hψ
      simp only [hGauge] at hψ
      refine (hb' hψ.1 hψ.2.1 hψ.2.2.1 hψ.2.2.2).trans ?_
      dsimp only [bound]
      rw [indicator_of_mem hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hM hp.1) (by positivity))
        (ENNReal.toReal_mono hN hp.2) ENNReal.toReal_nonneg (by positivity)
    · have hz (v : V) : φ.toFun (p.1, p.2, v) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hv => hx ⟨(p.1, p.2, v), hv, rfl⟩)
      simp [c, modifiedCutoffWeakCollision, Cutoff.weakCollision, hz, bound, hx]
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun ε => c ε p) (𝓝[>] 0) (𝓝 (q p)) := by
    filter_upwards [hfg, hTime] with p hp ht
    let η (v : V) := φ.toFun (p.1, p.2, v)
    have hs : ContDiff ℝ ∞ η := φ.smooth.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hη : HasCompactSupport η := by
      refine HasCompactSupport.intro (φ.compact.isCompact.image
        (continuous_snd.comp continuous_snd)) fun v hv => ?_
      exact image_eq_zero_of_notMem_tsupport (f := φ.toFun)
        (fun h => hv ⟨(p.1, p.2, v), h, rfl⟩)
    have ht' := hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2.le hκ) ρ)
    obtain ⟨z, hz⟩ := exists_tendsto_modifiedCutoffWeakCollision_of_memLp_compact
      hK ht' (hf.comp (by fun_prop)) (hg.comp (by fun_prop)) (sliceMem hp).1 (sliceMem hp).2
      (hη.toSchwartzMap hs) hη
    have hh : Tendsto (fun ε => c ε p) (𝓝[>] 0) (𝓝 z) := hz
    simpa only [q, ← hh.limUnder_eq] using hh
  have hPositive : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨εs, hεs⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  have hQm : AEMeasurable q μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hc (εs n)).aemeasurable)
      (hlim.mono fun p hp => hp.comp hεs)
  have hQb : ∀ᵐ p ∂μ, ‖q p‖ ≤ bound p := by
    have hCount : ∀ᵐ p ∂μ, ∀ n, 0 < εs n → ‖c (εs n) p‖ ≤ bound p :=
      ae_all_iff.mpr fun n => by
        by_cases hn : 0 < εs n
        · exact (hdom _ hn).mono fun _ h _ => h
        · exact ae_of_all _ fun _ hn' => (hn hn').elim
    filter_upwards [hlim, hCount] with p hp hnp
    exact le_of_tendsto (hp.norm.comp hεs) ((hεs.eventually hPositive).mono hnp)
  refine ⟨hbound.mono' hQm.aestronglyMeasurable hQb, ?_⟩
  have hInt := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun ε => (hc ε).aestronglyMeasurable)
    (hPositive.mono hdom) hbound hlim
  apply hInt.congr'
  filter_upwards [hPositive] with ε he
  exact integral_prod _ (hbound.mono' (hc ε).aestronglyMeasurable (hdom ε he))

/-- The difference of two quadratic collision limits has the two frozen-background
terms used in the uniqueness equation. -/
theorem modifiedWeakCollision_limit_sub_self
    {K : CollisionKernel 3} {s γ ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ht : 0 < ρ - κ * t) {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (h : 𝓢(V, ℝ))
    (hC : HasCompactSupport (h : V → ℝ)) :
    let Q (a b : V → ℝ) := limUnder (𝓝[>] (0 : ℝ)) fun ε =>
      modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t a b h
    Q f f - Q g g = Q f (f - g) + Q (f - g) g := by
  intro Q
  obtain ⟨_, _, U, _, hb⟩ := exists_modifiedCutoffWeakCollision_compact_density hK ht h hC
  let μ : Measure (V × V) := volume.prod volume
  let I (a b : V → ℝ) (z : V × V) := a z.2 * b z.1 * U z
  have hI {a b : V → ℝ} (ha : Measurable a) (hb' : Measurable b)
      (ha₂ : MemLp a 2 volume) (hb₂ : MemLp b 2 volume) :
      Integrable (I a b) μ ∧ Q a b = ∫ z, I a b z ∂μ := by
    obtain ⟨hi, hl, _⟩ := hb ha hb' ha₂ hb₂
    exact ⟨hi, hl.limUnder_eq⟩
  obtain ⟨hff, heff⟩ := hI hf hf hf₂ hf₂
  obtain ⟨hgg, hegg⟩ := hI hg hg hg₂ hg₂
  obtain ⟨hfd, hefd⟩ := hI hf (hf.sub hg) hf₂ (hf₂.sub hg₂)
  obtain ⟨hdg, hedg⟩ := hI (hf.sub hg) hg (hf₂.sub hg₂) hg₂
  rw [heff, hegg, hefd, hedg, ← integral_sub hff hgg, ← integral_add hfd hdg]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [I, Pi.sub_apply]; ring

/-- The velocity L² norm of a measurable phase field is measurable in time and position. -/
theorem measurable_slice_eLpNorm {f : Y → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × V => eLpNorm (fun v => f (p.1, p.2, v)) 2 volume) := by
  have h : Measurable (fun z : (ℝ × V) × V => ‖f (z.1.1, z.1.2, z.2)‖ₑ ^ 2) :=
    (hf.comp (by fun_prop)).enorm.pow_const 2
  have h₂ : Measurable (fun p : ℝ × V => eLpNorm (fun v => f (p.1, p.2, v)) 2 volume ^ 2) := by
    simp only [eLpNorm_two_sq]
    exact h.lintegral_prod_right'
  have he (r : ℝ≥0∞) : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  simpa only [Function.comp_def, he] using
    (ENNReal.continuous_rpow_const (y := 1 / 2)).measurable.comp h₂

/-- The Gaussian profile of a paper-class solution has uniformly bounded velocity L² slices. -/
theorem ae_eLpNorm_gaussianProfile_le
    {T ρ κ ρ₀ M : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (fun y : Y => f y.1 y.2))
    (hρ : ρ ≤ ρ₀) (hκ : 0 ≤ κ)
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ (f t) x) M) :
    ∀ᵐ p : ℝ × V ∂(volume.restrict (Ioo 0 T)).prod volume,
      eLpNorm (fun v => gaussianProfile ρ κ f p.1 (p.2, v)) 2 volume ≤ ENNReal.ofReal M := by
  have hfm : Measurable (fun y : Y => gaussianProfile ρ κ f y.1 y.2) :=
    (contDiff_gaussianGauge ρ κ).continuous.measurable.mul hf
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (measurable_slice_eLpNorm hfm) measurable_const)).2
  filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht htI
  filter_upwards [ht] with x hx
  refine (eLpNorm_mono fun v => ?_).trans (hx.eLpNorm_le le_rfl)
  unfold gaussianProfile gaussianGauge gaussianWeightedSlice
  simp only [bracket_sq, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (mul_nonneg hκ htI.1.le)).trans hρ) (by positivity))) (abs_nonneg _)

/-- The integrated cutoff limit on a compact phase test. -/
def compactModifiedCollision {T : ℝ} (K : CollisionKernel 3) (ρ κ : ℝ)
    (f g : Y → ℝ) (φ : PhaseTest 3 T) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ t in Ioo 0 T, modifiedCutoffPhaseCollision K ε ρ κ t
    (fun z => f (t, z)) (fun z => g (t, z)) (fun z => φ.toFun (t, z))

/-- Polarization of the collision source in the weighted difference equation. -/
theorem compactModifiedCollision_sub_self
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) (φ : PhaseTest 3 T)
    {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ≥0∞} (hM : M ≠ ⊤) (hN : N ≠ ⊤)
    (hfg : ∀ᵐ p : ℝ × V ∂(volume.restrict (Ioo 0 T)).prod volume,
      eLpNorm (fun v => f (p.1, p.2, v)) 2 volume ≤ M ∧
      eLpNorm (fun v => g (p.1, p.2, v)) 2 volume ≤ N) :
    compactModifiedCollision K ρ κ f f φ - compactModifiedCollision K ρ κ g g φ =
      compactModifiedCollision K ρ κ f (f - g) φ + compactModifiedCollision K ρ κ (f - g) g φ := by
  let μ : Measure (ℝ × V) := (volume.restrict (Ioo 0 T)).prod volume
  let q (a b : Y → ℝ) (p : ℝ × V) := limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ p.1
      (fun v => a (p.1, p.2, v)) (fun v => b (p.1, p.2, v)) (fun v => φ.toFun (p.1, p.2, v))
  have hQ {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
      {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
      (h : ∀ᵐ p : ℝ × V ∂μ, eLpNorm (fun v => a (p.1, p.2, v)) 2 volume ≤ A ∧
        eLpNorm (fun v => b (p.1, p.2, v)) 2 volume ≤ B) :
      Integrable (q a b) μ ∧ compactModifiedCollision K ρ κ a b φ = ∫ p, q a b p ∂μ := by
    obtain ⟨hi, hl⟩ := tendsto_modifiedCutoffPhaseCollision_integral hK hκ hT φ ha hb hA hB h
    exact ⟨hi, hl.limUnder_eq⟩
  have hδ : ∀ᵐ p : ℝ × V ∂μ, eLpNorm (fun v => (f - g) (p.1, p.2, v)) 2 volume ≤ M + N := by
    filter_upwards [hfg] with p hp
    exact (eLpNorm_sub_le (hf.comp (by fun_prop)).aestronglyMeasurable
      (hg.comp (by fun_prop)).aestronglyMeasurable (by norm_num)).trans (add_le_add hp.1 hp.2)
  obtain ⟨hff, eff⟩ := hQ hf hf hM hM (hfg.mono fun _ hp => ⟨hp.1, hp.1⟩)
  obtain ⟨hgg, egg⟩ := hQ hg hg hN hN (hfg.mono fun _ hp => ⟨hp.2, hp.2⟩)
  obtain ⟨hfd, efd⟩ := hQ hf (hf.sub hg) hM (ENNReal.add_ne_top.mpr ⟨hM, hN⟩)
    ((hfg.mono fun _ hp => hp.1).and hδ)
  obtain ⟨hdg, edg⟩ := hQ (hf.sub hg) hg (ENNReal.add_ne_top.mpr ⟨hM, hN⟩) hN
    (hδ.and (hfg.mono fun _ hp => hp.2))
  rw [eff, egg, efd, edg, ← integral_sub hff hgg, ← integral_add hfd hdg]
  apply integral_congr_ae
  have hTime : ∀ᵐ p : ℝ × V ∂μ, p.1 ∈ Ioo (0 : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).2
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => ae_of_all _ fun _ => h)
  filter_upwards [hfg, hTime] with p hp ht
  let η (v : V) := φ.toFun (p.1, p.2, v)
  have hs : ContDiff ℝ ∞ η := φ.smooth.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hη : HasCompactSupport η := by
    refine HasCompactSupport.intro (φ.compact.isCompact.image
      (continuous_snd.comp continuous_snd)) fun v hv => ?_
    exact image_eq_zero_of_notMem_tsupport (f := φ.toFun)
      (fun h => hv ⟨(p.1, p.2, v), h, rfl⟩)
  have ht' := hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2.le hκ) ρ)
  have hf' : Measurable (fun v => f (p.1, p.2, v)) := hf.comp (by fun_prop)
  have hg' : Measurable (fun v => g (p.1, p.2, v)) := hg.comp (by fun_prop)
  exact modifiedWeakCollision_limit_sub_self hK ht' hf' hg'
    ⟨hf'.aestronglyMeasurable, hp.1.trans_lt hM.lt_top⟩
    ⟨hg'.aestronglyMeasurable, hp.2.trans_lt hN.lt_top⟩ (hη.toSchwartzMap hs) hη

end KineticTheory.Boltzmann.AMUXY.ARMA
