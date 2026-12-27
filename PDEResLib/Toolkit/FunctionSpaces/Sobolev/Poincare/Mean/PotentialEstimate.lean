import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.RieszPotential
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.StarShaped

/-!
# The potential estimate on convex sets

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`, `U ⊆ E` an
open convex set of diameter at most `D`, and `S ⊆ U` a measurable set of positive measure. The
**potential estimate** (Gilbarg–Trudinger, Lemma 7.16) bounds the oscillation of a function around
its mean over `S` by the Riesz potential of its gradient:

`|u(x) - ⨍_S u| ≤ (Dⁿ / (n μ(S))) ∫_U |x - z|^{1-n} |Du(z)| dz`.

## Main results

* `PDEResLib.enorm_sub_setAverage_le_of_contDiffOn`: the estimate for every `x ∈ U` and
  `u ∈ C¹(U)` integrable on `S`. Proof: `|u(x) - u(y)| ≤ |y - x| ∫₀¹ |Du(x + s(y - x))| ds`, and
  for fixed `s` the substitution `z = x + s(y - x)` (a homothety of ratio `s`, which maps `S` into
  `U ∩ B(x, sD)` by convexity) gives `s^{-n-1} ∫_{U ∩ B(x, sD)} |z - x| |Du(z)| dz`; finally
  `∫_{|z - x|/D}^1 s^{-n-1} ds ≤ Dⁿ / (n |z - x|ⁿ)`.
* `PDEResLib.MemWkp.ae_enorm_sub_setAverage_le`: the estimate for a.e. `x ∈ U` and
  `u ∈ W^{1,1}(U; F)`, `U` bounded: approximate `u` by test functions in `W^{1,1}(U)`
  (`MemWkp.exists_testFunction_tendsto_of_convex`) and pass to the limit in `L¹(U)`, using the
  kernel bound `PDEResLib.exists_lintegral_rieszKernel_le` to control the potentials.

Auxiliary: `PDEResLib.lintegral_rpow_indicator_Ici_le` (`∫_a^1 s^{-n-1} ds ≤ a^{-n}/n`) and
`PDEResLib.measurable_lintegral_rieszKernel_mul` (measurability of the potential).
-/

open MeasureTheory Set Metric Module Filter Topology TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `∫_{[0,1] ∩ [a, ∞)} s^{-n-1} ds ≤ a^{-n} / n` for `a > 0` and `n ≥ 1`. -/
theorem lintegral_rpow_indicator_Ici_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * (Ici a).indicator 1 s ≤
      ENNReal.ofReal (a ^ (-(n : ℝ)) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hset : Icc (0 : ℝ) 1 ∩ Ici a = Icc a 1 := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨ha.le.trans h1, h2⟩, h1⟩
  have e : ∀ s, ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * (Ici a).indicator 1 s =
      (Ici a).indicator (fun s => ENNReal.ofReal (s ^ (-(n : ℝ) - 1))) s := fun s => by
    by_cases hs : s ∈ Ici a <;> simp [hs]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_comm, hset]
  rcases le_or_gt a 1 with ha1 | ha1
  · have hcont : ContinuousOn (fun s : ℝ => s ^ (-(n : ℝ) - 1)) (Icc a 1) := fun s hs =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (ha.trans_le hs.1).ne')).continuousWithinAt
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
        Real.rpow_nonneg (ha.le.trans hs.1) _), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha1, integral_rpow (Or.inr ⟨by
        intro h; linarith, by
        rw [uIcc_of_le ha1]; exact fun h => (lt_irrefl _ (ha.trans_le h.1))⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(n : ℝ) - 1 + 1 = -(n : ℝ) by ring, Real.one_rpow, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [zero_lt_one (α := ℝ)]) hnR.le
  · rw [Icc_eq_empty (not_le.2 ha1)]
    simp

/-- **The potential estimate for `C¹` functions** (Gilbarg–Trudinger, Lemma 7.16): for `U` open and
convex of diameter at most `D`, `S ⊆ U` measurable with `0 < μ(S) < ∞`, `φ ∈ C¹(U)` integrable on
`S` and `x ∈ U`, `|φ(x) - ⨍_S φ| ≤ μ(S)⁻¹ (Dⁿ / n) ∫_U |x - z|^{1-n} |Dφ(z)| dz`. -/
theorem enorm_sub_setAverage_le_of_contDiffOn (hn : 0 < finrank ℝ E) {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ D) {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hS0 : μ S ≠ 0) (hSt : μ S ≠ ∞) {φ : E → F} (hφ : ContDiffOn ℝ 1 φ U)
    (hint : IntegrableOn φ S μ) {x : E} (hx : x ∈ U) :
    ‖φ x - ⨍ y in S, φ y ∂μ‖ₑ ≤ (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
      ∫⁻ z in U, rieszKernel (x - z) * ‖fderiv ℝ φ z‖ₑ ∂μ := by
  set n := finrank ℝ E
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set g : E → ℝ≥0∞ := fun z => ‖fderiv ℝ φ z‖ₑ
  have hg : Measurable g := (measurable_fderiv ℝ φ).enorm
  set T : ℝ → E → E := fun s y => x + s • (y - x)
  have hTm : Measurable fun p : E × ℝ => T p.2 p.1 :=
    measurable_const.add (measurable_snd.smul (measurable_fst.sub_const x))
  -- Step 1: the mean value
  have h1 : ‖φ x - ⨍ y in S, φ y ∂μ‖ₑ ≤ (μ S)⁻¹ * ∫⁻ y in S, ‖φ y - φ x‖ₑ ∂μ := by
    haveI : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSt
    have hμS : (μ S).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hS0, hSt⟩
    have e : φ x - ⨍ y in S, φ y ∂μ = (μ S).toReal⁻¹ • ∫ y in S, (φ x - φ y) ∂μ := by
      rw [setAverage_eq, integral_sub (integrable_const _) hint, setIntegral_const,
        measureReal_def, smul_sub, smul_smul, inv_mul_cancel₀ hμS, one_smul]
    rw [e, enorm_smul, Real.enorm_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hS0 hSt), ENNReal.ofReal_toReal hSt]
    refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
      (le_of_eq (lintegral_congr fun y => enorm_sub_rev _ _))) _
  -- Step 2: the fundamental theorem of calculus along segments
  have h2 : ∀ y ∈ S, ‖φ y - φ x‖ₑ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖y - x‖ₑ * g (T s y) := by
    intro y hy
    have e : ∀ s : ℝ, x - s • (x - y) = T s y := fun s => by
      simp only [T]; rw [← neg_sub y x, smul_neg, sub_neg_eq_add]
    have h := enorm_sub_le_lintegral_enorm_fderiv hU hφ (x := x) (t := x - y) fun s hs => by
      rw [e]; exact hconv.add_smul_sub_mem hx (hSU hy) ⟨hs.1, hs.2⟩
    rw [sub_sub_cancel] at h
    simp only [e] at h
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    rw [enorm_sub_rev y x]; exact h
  -- Step 3: Tonelli
  have hF3 : AEMeasurable (Function.uncurry fun y s => ‖y - x‖ₑ * g (T s y))
      ((μ.restrict S).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    ((measurable_fst.sub_const x).enorm.mul (hg.comp hTm)).aemeasurable
  have h3 : ∫⁻ y in S, ∫⁻ s in Icc (0 : ℝ) 1, ‖y - x‖ₑ * g (T s y) ∂volume ∂μ =
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ y in S, ‖y - x‖ₑ * g (T s y) ∂μ ∂volume :=
    lintegral_lintegral_swap hF3
  -- Step 4: the substitution `z = x + s (y - x)` for fixed `s ∈ (0, 1]`
  set B : ℝ → E → ℝ≥0∞ := fun s z => (closedBall x (s * D)).indicator (fun z => ‖z - x‖ₑ * g z) z
  have h4 : ∀ s ∈ Ioc (0 : ℝ) 1, ∫⁻ y in S, ‖y - x‖ₑ * g (T s y) ∂μ ≤
      ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * ∫⁻ z in U, B s z ∂μ := by
    intro s hs
    set H : E → ℝ≥0∞ := U.indicator (B s)
    have hHm : Measurable H := ((((measurable_id.sub_const x).enorm.mul hg).indicator
      measurableSet_closedBall)).indicator hU.measurableSet
    have hpt : ∀ y ∈ S, ‖y - x‖ₑ * g (T s y) = ENNReal.ofReal s⁻¹ * H (T s y) := by
      intro y hy
      have hTU : T s y ∈ U := hconv.add_smul_sub_mem hx (hSU hy) ⟨hs.1.le, hs.2⟩
      have hTx : T s y - x = s • (y - x) := by simp [T]
      have hnorm : ‖T s y - x‖ₑ = ENNReal.ofReal s * ‖y - x‖ₑ := by
        rw [hTx, enorm_smul, Real.enorm_of_nonneg hs.1.le]
      have hTB : T s y ∈ closedBall x (s * D) := by
        rw [mem_closedBall, dist_eq_norm, hTx, norm_smul, Real.norm_of_nonneg hs.1.le]
        exact mul_le_mul_of_nonneg_left (hdiam y (hSU hy) x hx) hs.1.le
      simp only [H, B, indicator_of_mem hTU, indicator_of_mem hTB, hnorm, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hs.1.le), inv_mul_cancel₀ hs.1.ne',
        ENNReal.ofReal_one, one_mul]
    have hcomp := lintegral_comp_homothety (μ := μ) x hs.1.ne' H
    calc ∫⁻ y in S, ‖y - x‖ₑ * g (T s y) ∂μ
        = ∫⁻ y in S, ENNReal.ofReal s⁻¹ * H (T s y) ∂μ := setLIntegral_congr_fun hS hpt
      _ ≤ ∫⁻ y, ENNReal.ofReal s⁻¹ * H (T s y) ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal |s ^ n|⁻¹ * ∫⁻ z, H z ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rw [← hcomp]
      _ = ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * ∫⁻ z in U, B s z ∂μ := by
        rw [lintegral_indicator hU.measurableSet, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hs.1.le)]
        congr 2
        rw [abs_of_pos (pow_pos hs.1 n), show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring,
          Real.rpow_neg hs.1.le, Real.rpow_add hs.1, Real.rpow_natCast, Real.rpow_one, mul_inv,
          mul_comm]
  -- Step 5: Tonelli again, integrating out `s`
  have hIci : ∀ s z, B s z = (Ici (‖z - x‖ / D)).indicator 1 s * (‖z - x‖ₑ * g z) := by
    intro s z
    have hiff : z ∈ closedBall x (s * D) ↔ s ∈ Ici (‖z - x‖ / D) := by
      rw [mem_closedBall, dist_eq_norm, mem_Ici, div_le_iff₀ hD]
    simp only [B]
    by_cases h : s ∈ Ici (‖z - x‖ / D)
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]; simp
  set J : E → ℝ≥0∞ := fun z => ∫⁻ s in Icc (0 : ℝ) 1,
    ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * (Ici (‖z - x‖ / D)).indicator 1 s
  have hind : Measurable fun p : ℝ × E => (Ici (‖p.2 - x‖ / D)).indicator (1 : ℝ → ℝ≥0∞) p.1 := by
    have e : (fun p : ℝ × E => (Ici (‖p.2 - x‖ / D)).indicator (1 : ℝ → ℝ≥0∞) p.1) =
        {p : ℝ × E | ‖p.2 - x‖ / D ≤ p.1}.indicator 1 := by
      ext p; simp [indicator, mem_Ici]
    rw [e]
    exact measurable_one.indicator
      (measurableSet_le ((measurable_snd.sub_const x).norm.div_const D) measurable_fst)
  have hpow : Measurable fun p : ℝ × E => ENNReal.ofReal (p.1 ^ (-(n : ℝ) - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
  have h5 : ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * ∫⁻ z in U, B s z ∂μ =
      ∫⁻ z in U, J z * (‖z - x‖ₑ * g z) ∂μ := by
    simp_rw [hIci, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_lintegral_swap ((hpow.mul (hind.mul
      ((measurable_snd.sub_const x).enorm.mul (hg.comp measurable_snd)))).aemeasurable)]
    refine lintegral_congr fun z => ?_
    simp only [J]
    rw [← lintegral_mul_const' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
    simp_rw [mul_assoc]
    rfl
  -- Step 6: `∫_{|z - x|/D}^1 s^{-n-1} ds ≤ Dⁿ / (n |z - x|ⁿ)`
  have hJ : ∀ z, J z * (‖z - x‖ₑ * g z) ≤
      ENNReal.ofReal (D ^ n / n) * (rieszKernel (x - z) * g z) := by
    intro z
    rcases eq_or_ne z x with rfl | hz
    · simp
    have hr : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    calc J z * (‖z - x‖ₑ * g z)
        ≤ ENNReal.ofReal ((‖z - x‖ / D) ^ (-(n : ℝ)) / n) * (‖z - x‖ₑ * g z) :=
          mul_le_mul_left (lintegral_rpow_indicator_Ici_le hn (div_pos hr hD)) _
      _ = ENNReal.ofReal (D ^ n / n) * (rieszKernel (x - z) * g z) := by
        rw [← mul_assoc, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
          rieszKernel, ← ENNReal.ofReal_mul (by positivity), norm_sub_rev x z]
        congr 2
        rw [show (1 - (n : ℝ)) = 1 + -(n : ℝ) by ring, Real.rpow_add hr, Real.rpow_one,
          Real.div_rpow hr.le hD.le, Real.rpow_neg hr.le, Real.rpow_neg hD.le]
        simp only [Real.rpow_natCast]
        field_simp
  -- Step 7: assembling
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by simp [ae_iff]
  calc ‖φ x - ⨍ y in S, φ y ∂μ‖ₑ
      ≤ (μ S)⁻¹ * ∫⁻ y in S, ‖φ y - φ x‖ₑ ∂μ := h1
    _ ≤ (μ S)⁻¹ * ∫⁻ y in S, ∫⁻ s in Icc (0 : ℝ) 1, ‖y - x‖ₑ * g (T s y) ∂volume ∂μ :=
        mul_le_mul_right (setLIntegral_mono' hS h2) _
    _ = (μ S)⁻¹ * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ y in S, ‖y - x‖ₑ * g (T s y) ∂μ ∂volume := by
        rw [h3]
    _ ≤ (μ S)⁻¹ * ∫⁻ s in Icc (0 : ℝ) 1,
          ENNReal.ofReal (s ^ (-(n : ℝ) - 1)) * ∫⁻ z in U, B s z ∂μ ∂volume := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs hs0
        exact h4 s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
    _ = (μ S)⁻¹ * ∫⁻ z in U, J z * (‖z - x‖ₑ * g z) ∂μ := by rw [h5]
    _ ≤ (μ S)⁻¹ * ∫⁻ z in U, ENNReal.ofReal (D ^ n / n) * (rieszKernel (x - z) * g z) ∂μ :=
        mul_le_mul_right (lintegral_mono hJ) _
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]

/-- The Riesz potential `x ↦ ∫_Ω |x - z|^{1-n} h(z) dz` of an a.e.-measurable `h` is measurable. -/
theorem measurable_lintegral_rieszKernel_mul {Ω : Set E} {h : E → ℝ≥0∞}
    (hh : AEMeasurable h (μ.restrict Ω)) :
    Measurable fun x => ∫⁻ z in Ω, rieszKernel (x - z) * h z ∂μ := by
  have e : (fun x => ∫⁻ z in Ω, rieszKernel (x - z) * h z ∂μ) =
      fun x => ∫⁻ z in Ω, rieszKernel (x - z) * hh.mk h z ∂μ := funext fun x =>
    lintegral_congr_ae (hh.ae_eq_mk.mono fun z hz => by simp only [hz])
  rw [e]
  exact ((measurable_rieszKernel.comp measurable_sub).mul
    (hh.measurable_mk.comp measurable_snd)).lintegral_prod_right'

/-- **The potential estimate for `W^{1,1}` functions** on a convex set: for `Ω` open, convex, of
diameter at most `D`, `S ⊆ Ω` measurable with `μ(S) > 0` and `u ∈ W^{1,1}(Ω; F)`,
`|u(x) - ⨍_S u| ≤ μ(S)⁻¹ (Dⁿ / n) ∫_Ω |x - z|^{1-n} |Du(z)| dz` for a.e. `x ∈ Ω`. -/
theorem MemWkp.ae_enorm_sub_setAverage_le (hn : 0 < finrank ℝ E) {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D) {S : Set E}
    (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) (hS0 : μ S ≠ 0) {u : E → F} (hu : MemWkp μ Ω 1 1 u) :
    ∀ᵐ x ∂μ.restrict Ω, ‖u x - ⨍ y in S, u y ∂μ‖ₑ ≤
      (μ S)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        ∫⁻ z in Ω, rieszKernel (x - z) * ‖weakFDeriv μ Ω u z‖ₑ ∂μ := by
  set n := finrank ℝ E
  set ν := μ.restrict (Ω : Set E)
  have hb : Bornology.IsBounded (Ω : Set E) :=
    Metric.isBounded_iff.2 ⟨D, fun x hx y hy => by rw [dist_eq_norm]; exact hdiam x hx y hy⟩
  have hΩt : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  have hSt : μ S ≠ ∞ := ne_top_of_le_ne_top hΩt (measure_mono hSΩ)
  obtain ⟨K, hK⟩ := exists_lintegral_rieszKernel_le μ hn
  obtain ⟨φ, hφ⟩ := hu.exists_testFunction_tendsto_of_convex le_rfl ENNReal.one_ne_top hb hconv
  set c : ℝ≥0∞ := (μ S)⁻¹ * ENNReal.ofReal (D ^ n / n)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hS0) ENNReal.ofReal_ne_top
  set L : E → ℝ≥0∞ := fun x => ‖u x - ⨍ y in S, u y ∂μ‖ₑ
  set Du : E → ℝ≥0∞ := fun z => ‖weakFDeriv μ Ω u z‖ₑ
  set R : E → ℝ≥0∞ := fun x => ∫⁻ z in Ω, rieszKernel (x - z) * Du z ∂μ
  set δ : ℕ → E → ℝ≥0∞ := fun m z =>
    ‖iteratedFDeriv ℝ 1 (φ m) z - weakIteratedFDeriv μ Ω 1 u z‖ₑ
  set e : ℕ → E → ℝ≥0∞ := fun m x => ‖φ m x - u x‖ₑ
  have hDu : AEMeasurable Du ν := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm
  have huS : IntegrableOn u S μ :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.1 hu.memLp) hSΩ
  have hφi : ∀ m, Integrable (φ m) μ := fun m =>
    (φ m).continuous.integrable_of_hasCompactSupport (φ m).hasCompactSupport
  -- the convergences
  have hm (j m : ℕ) (hj : j ≤ 1) : AEStronglyMeasurable (fun x =>
      iteratedFDeriv ℝ j (φ m) x - weakIteratedFDeriv μ Ω j u x) ν :=
    (((φ m).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable.sub
      (hu.memLp_weakIteratedFDeriv hj).aestronglyMeasurable)
  have he : Tendsto (fun m => ∫⁻ x in Ω, e m x ∂μ) atTop (𝓝 0) := by
    refine (hφ 0 (Nat.zero_le 1)).congr fun m => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hm 0 m (Nat.zero_le 1))]
    refine lintegral_congr fun x => ?_
    rw [weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.enorm_map]
  have hδ : Tendsto (fun m => ∫⁻ z in Ω, δ m z ∂μ) atTop (𝓝 0) := by
    refine (hφ 1 le_rfl).congr fun m => ?_
    exact eLpNorm_one_eq_lintegral_eNorm (hm 1 m le_rfl)
  have hkm : ∀ x, Measurable fun z : E => rieszKernel (x - z) := fun x =>
    measurable_rieszKernel.comp (measurable_const.sub measurable_id)
  have hδm : ∀ m, AEMeasurable (δ m) ν := fun m =>
    (((φ m).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable.sub
      (hu.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).enorm
  set V : ℕ → E → ℝ≥0∞ := fun m x => ∫⁻ z in Ω, rieszKernel (x - z) * δ m z ∂μ
  set a : ℕ → ℝ≥0∞ := fun m => (μ S)⁻¹ * ∫⁻ y in Ω, e m y ∂μ
  -- the pointwise bound
  have hpt : ∀ m, ∀ x ∈ (Ω : Set E), L x ≤ e m x + a m + c * (R x + V m x) := by
    intro m x hx
    have hA := enorm_sub_setAverage_le_of_contDiffOn (μ := μ) hn Ω.isOpen hconv hD hdiam hS hSΩ
      hS0 hSt ((φ m).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn
      (hφi m).integrableOn hx
    have hfd : ∀ z, ‖fderiv ℝ (φ m) z‖ₑ ≤ Du z + δ m z := fun z => by
      have e1 : ‖fderiv ℝ (φ m) z‖ₑ = ‖iteratedFDeriv ℝ 1 (φ m) z‖ₑ := by
        simp only [← ofReal_norm, norm_iteratedFDeriv_one]
      have e2 : Du z = ‖weakIteratedFDeriv μ Ω 1 u z‖ₑ := by
        simp only [Du, ← ofReal_norm, norm_weakFDeriv]
      rw [e1, e2]
      simp only [δ, ← ofReal_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖iteratedFDeriv ℝ 1 (φ m) z‖
          = ‖weakIteratedFDeriv μ Ω 1 u z +
              (iteratedFDeriv ℝ 1 (φ m) z - weakIteratedFDeriv μ Ω 1 u z)‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have hRm : ∫⁻ z in Ω, rieszKernel (x - z) * ‖fderiv ℝ (φ m) z‖ₑ ∂μ ≤ R x + V m x := by
      calc _ ≤ ∫⁻ z in Ω, (rieszKernel (x - z) * Du z + rieszKernel (x - z) * δ m z) ∂μ :=
            lintegral_mono fun z => by rw [← mul_add]; exact mul_le_mul_right (hfd z) _
        _ = _ := lintegral_add_left' ((hkm x).aemeasurable.mul hDu) _
    have havg : ‖⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ‖ₑ ≤ a m := by
      have hsub : ⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ = ⨍ y in S, (φ m y - u y) ∂μ := by
        simp only [setAverage_eq, ← smul_sub, integral_sub (hφi m).integrableOn huS]
      rw [hsub]
      exact (enorm_setAverage_le _ S).trans
        (mul_le_mul_right (lintegral_mono_set hSΩ) _)
    calc L x = ‖(u x - φ m x) + (φ m x - ⨍ y in S, φ m y ∂μ) +
          (⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ)‖ₑ := by simp only [L]; congr 1; abel
      _ ≤ ‖u x - φ m x‖ₑ + ‖φ m x - ⨍ y in S, φ m y ∂μ‖ₑ +
          ‖⨍ y in S, φ m y ∂μ - ⨍ y in S, u y ∂μ‖ₑ :=
        (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
      _ ≤ e m x + c * (R x + V m x) + a m := by
        refine add_le_add (add_le_add (by rw [enorm_sub_rev]) (hA.trans ?_)) havg
        exact mul_le_mul_right hRm _
      _ = e m x + a m + c * (R x + V m x) := add_right_comm _ _ _
  -- the integrated bound
  have hV : ∀ m, ∫⁻ x in Ω, V m x ∂μ ≤ K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ := by
    intro m
    have hprod : AEMeasurable (Function.uncurry fun x z => rieszKernel (x - z) * δ m z)
        (ν.prod ν) :=
      (measurable_rieszKernel.comp measurable_sub).aemeasurable.mul
        ((hδm m).comp_snd (μ := ν))
    simp only [V]
    rw [lintegral_lintegral_swap hprod]
    calc ∫⁻ z in Ω, ∫⁻ x in Ω, rieszKernel (x - z) * δ m z ∂μ ∂μ
        = ∫⁻ z in Ω, (∫⁻ x in Ω, rieszKernel (z - x) ∂μ) * δ m z ∂μ := by
          refine lintegral_congr fun z => ?_
          simp_rw [rieszKernel_sub_comm _ z]
          exact lintegral_mul_const _ (hkm z)
      _ ≤ ∫⁻ z in Ω, (K * μ Ω ^ (1 / (n : ℝ))) * δ m z ∂μ :=
          lintegral_mono fun z => mul_le_mul_left (hK z Ω) _
      _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩt))
  have hbound : ∀ m, ∫⁻ x in Ω, (L x - c * R x) ∂μ ≤ ∫⁻ x in Ω, e m x ∂μ + a m * μ Ω +
      c * (K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ) := by
    intro m
    have hem : AEMeasurable (e m) ν :=
      ((φ m).continuous.aestronglyMeasurable.sub hu.memLp.aestronglyMeasurable).enorm
    calc ∫⁻ x in Ω, (L x - c * R x) ∂μ ≤ ∫⁻ x in Ω, (e m x + a m + c * V m x) ∂μ := by
          refine setLIntegral_mono' Ω.isOpen.measurableSet fun x hx => ?_
          rw [tsub_le_iff_right]
          refine (hpt m x hx).trans (le_of_eq ?_)
          ring
      _ = ∫⁻ x in Ω, e m x ∂μ + a m * μ Ω + c * ∫⁻ x in Ω, V m x ∂μ := by
          rw [lintegral_add_left' (f := fun x => e m x + a m) (hem.add aemeasurable_const),
            lintegral_add_left' (f := e m) hem, setLIntegral_const,
            lintegral_const_mul' _ _ hc]
      _ ≤ _ := by gcongr; exact hV m
  -- passing to the limit
  have hlim : Tendsto (fun m => ∫⁻ x in Ω, e m x ∂μ + a m * μ Ω +
      c * (K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => a m * μ Ω) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul he (Or.inr (ENNReal.inv_ne_top.2 hS0))) (Or.inr hΩt)
    have h2 : Tendsto (fun m => c * (K * μ Ω ^ (1 / (n : ℝ)) * ∫⁻ z in Ω, δ m z ∂μ)) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hδ (Or.inr
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩt)))) (Or.inr hc)
    simpa using (he.add h1).add h2
  have h0 : ∫⁻ x in Ω, (L x - c * R x) ∂μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hmeas : AEMeasurable (fun x => L x - c * R x) ν :=
    ((hu.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const).enorm).sub
      ((measurable_lintegral_rieszKernel_mul hDu).const_mul c).aemeasurable
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 h0] with x hx
  exact tsub_eq_zero_iff_le.1 hx

end PDEResLib
