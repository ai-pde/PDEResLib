import PDEResLib.EllipticRegularity.Kinetic.Equation.Logarithm
import PDEResLib.EllipticRegularity.Kinetic.Regularity.DelayedAverages
import PDEResLib.EllipticRegularity.Kinetic.Regularity.LocalBound
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# From measure to pointwise bounds for kinetic subsolutions

A subsolution `f ≤ 1` that is nonpositive on a fixed proportion of a set of earlier times is
bounded by `1 - θ` near the origin. The logarithm `W = (-log (1 - f + ε))₊ ≤ L = log (1 / ε)` is a
subsolution whose velocity gradient is of order `√L` in `L²`. Since `W` vanishes where `f ≤ 0`, the
averages of `W` at earlier times are at most `(1 - c) L`, so `W ≤ (1 - c) L + O(√L)` by the
trajectory inequality and the local bound. For small `ε` this is less than `(1 - c / 2) L`.

## Main results

* `exists_eLpNorm_logPart_sub_le`: the bound of `(W - (1 - c) L)₊` in `L²`.
* `exists_ae_logPart_le`: the pointwise bound of `W`.
* `exists_ae_le_one_sub_of_isEllipticSub`: the measure-to-pointwise estimate.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-! ### Changes of the representative -/

/-- A function with values in `[0, L]` almost everywhere, which vanishes on a measurable set `B`,
has a measurable representative with these properties everywhere. -/
private theorem exists_measurable_ae_eq_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {W : α → ℝ} (hW : AEStronglyMeasurable W μ) {L : ℝ} (hL : 0 ≤ L) (h0 : ∀ z, 0 ≤ W z)
    (hWL : ∀ᵐ z ∂μ, W z ≤ L) {B : Set α} (hB : MeasurableSet B) (hWB : ∀ z ∈ B, W z = 0) :
    ∃ u : α → ℝ, Measurable u ∧ (∀ z, 0 ≤ u z) ∧ (∀ z, u z ≤ L) ∧ (∀ z ∈ B, u z = 0) ∧
      u =ᵐ[μ] W := by
  refine ⟨Bᶜ.indicator fun z ↦ max 0 (min L (hW.mk W z)), (measurable_const.max
    (measurable_const.min hW.stronglyMeasurable_mk.measurable)).indicator hB.compl,
    fun z ↦ indicator_nonneg (fun _ _ ↦ le_max_left _ _) z,
    fun z ↦ indicator_le' (fun _ _ ↦ max_le hL (min_le_left _ _)) (fun _ _ ↦ hL) z,
    fun z hz ↦ indicator_of_notMem (not_not.2 hz) _, ?_⟩
  filter_upwards [hW.ae_eq_mk, hWL] with z h1 h2
  by_cases hz : z ∈ B
  · simp [hz, hWB z hz]
  · simp [hz, ← h1, h2, h0 z]

/-- The set where an almost everywhere measurable function is nonpositive contains a measurable set
of the same measure. -/
private theorem exists_measurableSet_subset_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : Set α} (hP : MeasurableSet P) {f : α → ℝ} (hf : AEMeasurable f (μ.restrict P)) :
    ∃ B ⊆ {z ∈ P | f z ≤ 0}, MeasurableSet B ∧ μ B = μ {z ∈ P | f z ≤ 0} := by
  have h : NullMeasurableSet {z ∈ P | f z ≤ 0} μ := by
    have := (nullMeasurableSet_restrict hP.nullMeasurableSet).1
      (nullMeasurableSet_le hf (aemeasurable_const (b := (0 : ℝ))))
    rwa [inter_comm] at this
  obtain ⟨B, hB, hBm, hBe⟩ := h.exists_measurable_subset_ae_eq
  exact ⟨B, hB, hBm, measure_congr hBe⟩

/-! ### The logarithm -/

/-- The logarithm is nonnegative. -/
private theorem logPart_nonneg (ε : ℝ) (f : Phase d → ℝ) (z : Phase d) : 0 ≤ logPart ε f z :=
  le_max_right _ _

/-- The logarithm vanishes where `f ≤ 0`. -/
private theorem logPart_eq_zero {ε : ℝ} (hε : 0 ≤ ε) {f : Phase d → ℝ} {z : Phase d}
    (hz : f z ≤ 0) : logPart ε f z = 0 :=
  max_eq_right (neg_nonpos.2 (Real.log_nonneg (by linarith)))

/-- The logarithm is at most `log (1 / ε)` where `f ≤ 1`. -/
private theorem logPart_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f : Phase d → ℝ} {z : Phase d}
    (hz : f z ≤ 1) : logPart ε f z ≤ Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]
  exact max_le (neg_le_neg (Real.log_le_log hε (by linarith)))
    (neg_nonneg.2 (Real.log_nonpos hε.le hε1))

/-- An upper bound of the logarithm gives an upper bound of the function. -/
private theorem le_of_logPart_le {ε a : ℝ} (hε : 0 < ε) {f : Phase d → ℝ} {z : Phase d}
    (hz : f z ≤ 1) (h : logPart ε f z ≤ a) : f z ≤ 1 - (Real.exp (-a) - ε) := by
  have h1 := (Real.le_log_iff_exp_le (by linarith : 0 < 1 - f z + ε)).1
    (neg_le.1 ((le_max_left _ _).trans h))
  linarith

/-! ### The bound in `L²` -/

/-- There are a compact ball that contains the earlier times and the trajectories from the unit
ball, and a cutoff which is one on it. -/
private theorem exists_closedBall_isTest (d : ℕ) (M : ℝ) :
    ∃ (r : ℝ) (η : Phase d → ℝ), 10 ≤ r ∧ IsTest (ball 0 (r + 1)) η ∧
      (∀ z ∈ closedBall 0 r, η z = 1) ∧ ∀ z ∈ ball (0 : Phase d) 1, ∀ σ ∈ Icc (0 : ℝ) 2,
        ∀ m ∈ closedBall 0 M, kmul z (trajectory σ m) ∈ closedBall 0 r := by
  have hc : Continuous fun q : Phase d × ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      kmul q.1 (trajectory q.2.1 q.2.2) :=
    contDiff_kmul.continuous.comp
      (continuous_fst.prodMk (contDiff_trajectory.continuous.comp continuous_snd))
  obtain ⟨r, hr⟩ := (((isCompact_closedBall 0 1).prod (isCompact_Icc.prod
    (isCompact_closedBall 0 M))).image hc).isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : Phase d) := ⟨max r 10, max r 10 + 1 / 2, by positivity, by simp⟩
  refine ⟨max r 10, b, le_max_right _ _, ⟨b.contDiff, b.hasCompactSupport, ?_⟩,
    fun z hz ↦ b.one_of_mem_closedBall hz, fun z hz σ hσ m hm ↦
      closedBall_subset_closedBall (le_max_left _ _) (hr ⟨(z, σ, m),
        ⟨ball_subset_closedBall hz, hσ, hm⟩, rfl⟩)⟩
  rw [b.tsupport_eq]
  exact closedBall_subset_ball (by simp [b]; norm_num)

/-- The set of earlier times lies in the ball of radius ten. -/
private theorem pastCylinder_subset_closedBall (d : ℕ) : pastCylinder d ⊆ closedBall 0 10 := by
  rintro z ⟨⟨h1, h2⟩, hx, hv⟩
  simp only [mem_ball_zero_iff] at hx hv
  simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The integral over `K` is bounded by the one with a weight that is one on `K`. -/
private theorem setIntegral_norm_sq_le {U K : Set (Phase d)} {η : Phase d → ℝ} (hη : IsTest U η)
    (hK : IsCompact K) (hηK : ∀ z ∈ K, η z = 1) {H : Phase d → EuclideanSpace ℝ (Fin d)}
    (hH : MemLp H 2 (volume.restrict (tsupport η))) :
    ∫ z in K, ‖H z‖ ^ 2 ≤ ∫ z, η z ^ 2 * ‖H z‖ ^ 2 := by
  have hi : Integrable fun z ↦ η z ^ 2 * ‖H z‖ ^ 2 :=
    (IntegrableOn.continuousOn_mul (hη.contDiff.continuous.pow 2).continuousOn
      (hH.integrable_norm_pow two_ne_zero)
      hη.hasCompactSupport.isCompact).integrable_of_forall_notMem_eq_zero
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]
  exact (setIntegral_congr_fun hK.measurableSet fun z hz ↦ by simp [hηK z hz]).trans_le
    (setIntegral_le_integral hi (.of_forall fun z ↦ by positivity))

/-- The size of the gradient, the flux and the source of a subsolution in `L²(K)`, if the gradient
is bounded in `L²` with a weight that is one on `K`. -/
private theorem IsEllipticSub.eLpNorm_error_le {U K : Set (Phase d)} {lam Lam D : ℝ}
    (hLam : 0 ≤ Lam) {W η : Phase d → ℝ} {H S : Phase d → EuclideanSpace ℝ (Fin d)}
    (h : IsEllipticSub U lam Lam W H S fun _ ↦ 1) (hη : IsTest U η) (hK : IsCompact K)
    (hKU : K ⊆ U) (hηK : ∀ z ∈ K, η z = 1) (hD : ∫ z, η z ^ 2 * ‖H z‖ ^ 2 ≤ D) :
    eLpNorm (fun z ↦ ‖H z‖ₑ + ‖S z‖ₑ + ‖Lam * ‖H z‖ + 1‖ₑ) 2 (volume.restrict K) ≤
      ENNReal.ofReal ((1 + 2 * Lam) * √D + √(volume.real K)) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hH := h.sub.memLp_grad K hKU hK
  have h1 : MemLp (fun _ : Phase d ↦ (1 : ℝ)) 2 (volume.restrict K) := memLp_const 1
  have hHD : eLpNorm H 2 (volume.restrict K) ≤ ENNReal.ofReal √D := by
    rw [← ENNReal.ofReal_toReal hH.eLpNorm_ne_top,
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hH]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      ((setIntegral_norm_sq_le hη hK hηK
        (h.sub.memLp_grad _ hη.tsupport_subset hη.hasCompactSupport)).trans hD))
  have h1e : eLpNorm (fun _ : Phase d ↦ (1 : ℝ)) 2 (volume.restrict K) =
      ENNReal.ofReal √(volume.real K) := by
    rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top,
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq h1]
    simp
  have hc : 0 ≤ 1 + 2 * Lam := by positivity
  calc _ ≤ eLpNorm ((1 + 2 * Lam) • (fun z ↦ ‖H z‖) + fun _ ↦ 1) 2 (volume.restrict K) := by
        refine eLpNorm_mono_eNorm_ae ((hH.aestronglyMeasurable.eNorm.add
          (h.sub.memLp_flux K hKU hK).aestronglyMeasurable.eNorm).add
            (h.sub.integrableOn K hKU hK).aestronglyMeasurable.eNorm).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU h.flux.upper] with z hz
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eNorm_eq_self]
        rw [← ofReal_norm (H z), ← ofReal_norm (S z), Real.eNorm_of_nonneg (by positivity),
          Real.eNorm_of_nonneg (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := by
        refine (eLpNorm_add_le one_le_two).trans ?_
        rw [eLpNorm_const_smul, eLpNorm_norm _ hH.aestronglyMeasurable, h1e,
          Real.eNorm_of_nonneg hc,
          ENNReal.ofReal_add (mul_nonneg hc (Real.sqrt_nonneg D)) (Real.sqrt_nonneg _),
          ENNReal.ofReal_mul hc]
        gcongr

/-- **The logarithm in `L²`.** Up to a multiple of `√(1 + L)` in `L²`, the logarithm of a
subsolution that is nonpositive on a proportion `ν` of the set of earlier times is at most
`(1 - c) L`, where `L = log (1 / ε)`. -/
theorem exists_eLpNorm_logPart_sub_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R : ℝ, 10 ≤ R ∧ ∀ ν : ℝ, 0 < ν → ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ ∀ (f : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (ε A : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ A → A ≤ ε →
      IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), f z ≤ 1) →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume {z ∈ pastCylinder d | f z ≤ 0} →
      ∃ H' S' : Phase d → EuclideanSpace ℝ (Fin d),
        IsEllipticSub (ball 0 R) lam Lam (logPart ε f) H' S' (fun _ ↦ 1) ∧
        eLpNorm (fun z ↦ max (logPart ε f z - (1 - c) * Real.log (1 / ε)) 0) 2
          (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (C * √(1 + Real.log (1 / ε))) := by
  obtain ⟨M, hmain⟩ := exists_eLpNorm_sub_le_of_eq_zero d
  obtain ⟨r, η, hr, hη, hη1, htr⟩ := exists_closedBall_isTest d M
  obtain ⟨C₂, hC₂, hlog⟩ := exists_isEllipticSub_logPart isOpen_ball hlam hη
  have hKU : closedBall (0 : Phase d) r ⊆ ball 0 (r + 1) := closedBall_subset_ball (lt_add_one r)
  have hpast : pastCylinder d ⊆ ball 0 (r + 1) :=
    (pastCylinder_subset_closedBall d).trans ((closedBall_subset_closedBall hr).trans hKU)
  have hK := isCompact_closedBall (0 : Phase d) r
  refine ⟨r + 1, by linarith, fun ν hν ↦ ?_⟩
  obtain ⟨c, C₁, hc, hc1, hC₁, hmain⟩ := hmain ν hν
  refine ⟨c, C₁ * ((1 + 2 * Lam) * √C₂ + √(volume.real (closedBall (0 : Phase d) r))),
    hc, hc1, by positivity, fun f H S ε A hε hε1 hA hAε hf hf1 hhalf ↦ ?_⟩
  obtain ⟨H', S', hW, hD⟩ := hlog f H S ε A hε hε1 hA hAε hf hf1
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨B, hB, hBm, hBv⟩ := exists_measurableSet_subset_nonpos (P := pastCylinder d)
    (measurableSet_Ioo.prod (measurableSet_ball.prod measurableSet_ball))
    ((hf.sub.aestronglyMeasurable isOpen_ball).mono_measure
      (Measure.restrict_mono hpast le_rfl)).aemeasurable
  obtain ⟨u, hu, hu0, huL, huB, huW⟩ := exists_measurable_ae_eq_mem_Icc
    (hW.sub.aestronglyMeasurable isOpen_ball) hL (logPart_nonneg ε f)
    (hf1.mono fun z hz ↦ logPart_le hε hε1 hz) hBm fun z hz ↦ logPart_eq_zero hε.le (hB hz).2
  refine ⟨H', S', hW, ?_⟩
  have hw := hmain _ _ B u _ H' S' _ isOpen_ball hK hKU (hW.sub.congr huW.symm) hu hu0 huL
    (hB.trans (sep_subset _ _)) hBm (hBv ▸ hhalf) huB htr
  rw [eLpNorm_congr_ae (g := fun z ↦ max (u z - (1 - c) * Real.log (1 / ε)) 0)
    ((ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huW).mono
      fun z hz ↦ by simp only [hz])]
  refine hw.trans ((mul_le_mul_right (hW.eLpNorm_error_le hLam hη hK hKU hη1 hD) _).trans ?_)
  rw [← ENNReal.ofReal_mul hC₁, mul_assoc C₁]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC₁)
  rw [Real.sqrt_mul hC₂]
  linarith [le_mul_of_one_le_right (Real.sqrt_nonneg (volume.real (closedBall (0 : Phase d) r)))
    (Real.one_le_sqrt.2 (le_add_of_nonneg_right hL))]

/-! ### The pointwise bound -/

/-- **The logarithm near the origin.** It is at most `(1 - c) L` up to a multiple of `√(1 + L)`. -/
theorem exists_ae_logPart_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ R : ℝ, 10 ≤ R ∧ ∀ ν : ℝ, 0 < ν → ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ (f : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (ε A : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ A → A ≤ ε →
      IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), f z ≤ 1) →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume {z ∈ pastCylinder d | f z ≤ 0} →
      ∀ᵐ z ∂volume.restrict (ball 0 (1 / 2)),
        logPart ε f z ≤ (1 - c) * Real.log (1 / ε) + C * √(1 + Real.log (1 / ε)) := by
  obtain ⟨R, hR, h⟩ := exists_eLpNorm_logPart_sub_le d hlam hLam
  obtain ⟨C', hC', hloc⟩ := exists_ae_le_of_isEllipticSub d hlam hLam one_pos
  refine ⟨R, hR, fun ν hν ↦ ?_⟩
  obtain ⟨c, C, hc, hc1, hC, h⟩ := h ν hν
  refine ⟨c, C' * (C + 1), hc, hc1, by positivity,
    fun f H S ε A hε hε1 hA hAε hf hf1 hhalf ↦ ?_⟩
  obtain ⟨H', S', hW, hL2⟩ := h f H S ε A hε hε1 hA hAε hf hf1 hhalf
  set L := Real.log (1 / ε)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hw := (hW.mono (V := ball 0 1) (ball_subset_ball (by linarith))).posPart_sub_const
    isOpen_ball hlam.le ((1 - c) * L)
  have hw1 (K : Set (Phase d)) (hK : K ⊆ ball 0 1) (hc : IsCompact K) :
      IntegrableOn (fun z ↦ Lam * ‖{z | (1 - c) * L < logPart ε f z}.indicator H' z‖ + 1) K := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
    exact ((hw.sub.memLp_grad K hK hc).integrable one_le_two).norm.const_mul Lam |>.add
      (integrable_const 1)
  have hw' : IsEllipticSub (ball 0 1) lam Lam _ _ _ fun _ ↦ 1 := ⟨hw.sub.mono_source hw1
    (.of_forall fun z ↦ add_le_add_right (indicator_le_self' (by simp) z) _), hw.flux⟩
  have hm : MemLp (fun z ↦ max (logPart ε f z - (1 - c) * L) 0) 2 (volume.restrict (ball 0 1)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hL2.trans_lt ENNReal.ofReal_lt_top)
  have key := hloc _ _ _ 1 zero_le_one hw' (by simpa using hm)
  filter_upwards [key] with z hz
  simp only [max_eq_left (le_max_right _ _)] at hz
  have h1 : 1 ≤ √(1 + L) := Real.one_le_sqrt.2 (by linarith)
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hL2
  nlinarith [(le_max_left _ _).trans hz]

/-- **The measure-to-pointwise estimate**: if `f ≤ 1` on a large ball and `f ≤ 0` on a
proportion `ν` of a set of earlier times, then `f ≤ 1 - θ` near the origin. The ball does not depend
on `ν`. -/
theorem exists_ae_le_one_sub_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R : ℝ, 10 ≤ R ∧ ∀ ν : ℝ, 0 < ν → ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ ∀ (f : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ), 0 ≤ A → A ≤ δ →
      IsEllipticSub (ball 0 R) lam Lam f H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), f z ≤ 1) →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume {z ∈ pastCylinder d | f z ≤ 0} →
      ∀ᵐ z ∂volume.restrict (ball 0 (1 / 2)), f z ≤ 1 - θ := by
  obtain ⟨R, hR, h⟩ := exists_ae_logPart_le d hlam hLam
  refine ⟨R, hR, fun ν hν ↦ ?_⟩
  obtain ⟨c, C, hc, hc1, hC, h⟩ := h ν hν
  obtain ⟨T, hT, hTc⟩ : ∃ T : ℝ, 1 < T ∧ C * T ≤ c / 2 * (T ^ 2 - 1) := by
    refine ⟨2 * C / c + 1, lt_add_of_pos_left _ (by positivity), ?_⟩
    have : c / 2 * ((2 * C / c + 1) ^ 2 - 1) = C * (2 * C / c + 2) := by field_simp; ring
    rw [this]
    gcongr
    norm_num
  have hL : 0 < T ^ 2 - 1 := by nlinarith
  have hε : Real.log (1 / Real.exp (-(T ^ 2 - 1))) = T ^ 2 - 1 := by simp
  refine ⟨Real.exp (-((1 - c / 2) * (T ^ 2 - 1))) - Real.exp (-(T ^ 2 - 1)),
    Real.exp (-(T ^ 2 - 1)), ?_, ?_, Real.exp_pos _,
    fun f H S A hA hAδ hf hf1 hhalf ↦ ?_⟩
  · exact sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith))
  · have : Real.exp (-((1 - c / 2) * (T ^ 2 - 1))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) hL.le))
    linarith [Real.exp_pos (-(T ^ 2 - 1))]
  · filter_upwards [h f H S _ A (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)) hA hAδ hf
      hf1 hhalf, ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hf1]
      with z hz hz1
    refine le_of_logPart_le (Real.exp_pos _) hz1 (hz.trans ?_)
    rw [hε, add_sub_cancel, Real.sqrt_sq (by linarith)]
    linarith

end EllipticRegularity.Kinetic
