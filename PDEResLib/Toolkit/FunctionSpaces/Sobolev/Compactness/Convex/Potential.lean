import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The potential estimate on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ` and `F` a
real Banach space. On a convex open set `Ω` of diameter at most `D`, a `C¹` function is controlled
pointwise by the Riesz potential of order `1` of its differential (Gilbarg–Trudinger,
Lemma 7.16):
`‖ψ(x) - ψ(y)‖` integrated over `y ∈ Ω` is at most `(Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖x - z‖^{1-n} dz`.
With Young's inequality (`PDEResLib.eLpNorm_lintegral_mul_sub_le`,
`Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`) this gives `L^q` bounds for every
`q < p* = np/(n - p)`; the passage to Sobolev functions is in
`Sobolev/Compactness/Convex/RellichLq.lean`.

## Main results

* `PDEResLib.lintegral_enorm_sub_le_of_convex`: **the potential estimate**
  `∫_Ω ‖ψ(y) - ψ(x)‖ dy ≤ (Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖z - x‖^{1-n} dz`.
* `PDEResLib.enorm_le_of_contDiffOn_of_convex`: the pointwise bound
  `‖ψ(x)‖ ≤ |Ω|⁻¹ ∫_Ω ‖ψ‖ + |Ω|⁻¹ (Dⁿ/n) (k_D * 1_Ω‖Dψ‖)(x)`,
  `k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}`.
* `PDEResLib.eLpNorm_indicator_closedBall_enorm_rpow_lt_top`: `k_D ∈ L^r` for `(n - 1) r < n`.
* `PDEResLib.eLpNorm_le_of_contDiffOn_of_convex`: `‖ψ‖_{L^q(Ω)} ≤ |Ω|^{1/q-1/p} ‖ψ‖_{Lᵖ(Ω)} +
  |Ω|⁻¹ (Dⁿ/n) ‖k_D‖_{L^r} ‖Dψ‖_{Lᵖ(Ω)}` for `1/p + 1/r = 1 + 1/q`.

## Implementation notes

* The potential estimate is the convex case of the Riesz-potential estimate on star-shaped sets
  (`PDEResLib.setLIntegral_enorm_sub_le_riesz_of_starShaped`).
* Everything is basis-free: balls are those of the norm of `E`, and the constants involve the
  Haar measure of the unit ball only. No extension operator and no regularity of `∂Ω` are used.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The potential estimate on convex sets -/

section Potential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Potential estimate on convex sets**: let `Ω ⊆ E` be a convex open set contained in the closed
ball `B(x, D)` around a point `x ∈ Ω`, and `ψ` a `C¹` function on `Ω`. Then
`∫_Ω ‖ψ(y) - ψ(x)‖ dy ≤ (Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖z - x‖^{1-n} dz`, `n = dim E`. -/
theorem lintegral_enorm_sub_le_of_convex [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) {x : E} (hx : x ∈ Ω) {D : ℝ}
    (hΩD : Ω ⊆ closedBall x D) :
    ∫⁻ y in Ω, ‖ψ y - ψ x‖ₑ ∂μ ≤ ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
      ∫⁻ z in Ω, ‖fderiv ℝ ψ z‖ₑ * ‖z - x‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ := by
  refine (setLIntegral_enorm_sub_le_riesz_of_starShaped hΩ hψ hΩ.measurableSet subset_rfl
    (fun y hy t ht ↦ hΩc.add_smul_sub_mem hx hy ht)
    fun y hy ↦ mem_closedBall_iff_norm.1 (hΩD hy)).trans_eq ?_
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [div_eq_mul_inv, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    Nat.cast_sub finrank_pos, Nat.cast_one, neg_sub]

/-! ### `L^q` bounds for `C¹` functions -/

variable (μ) in
/-- The truncated Riesz kernel `1_{B̄(0,D)}(w) ‖w‖^{1-n}`, `n = dim E`, lies in `L^r` for
`(n - 1) r < n`. -/
theorem eLpNorm_indicator_closedBall_enorm_rpow_lt_top (D : ℝ) {r : ℝ} (hr : 0 < r)
    (hrn : ((finrank ℝ E : ℝ) - 1) * r < finrank ℝ E) :
    eLpNorm ((closedBall (0 : E) D).indicator fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)))
      (ENNReal.ofReal r) μ < ⊤ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      (((measurable_eNorm.pow_const _).indicator measurableSet_closedBall).aestronglyMeasurable),
    ENNReal.toReal_ofReal hr.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  calc ∫⁻ w, ‖(closedBall (0 : E) D).indicator
        (fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ))) w‖ₑ ^ r ∂μ
      = ∫⁻ w in closedBall (0 : E) D, ‖w‖ₑ ^ ((1 - (finrank ℝ E : ℝ)) * r) ∂μ := by
        rw [← lintegral_indicator measurableSet_closedBall]
        congr 1
        funext w
        by_cases hw : w ∈ closedBall (0 : E) D
        · simp [hw, ← ENNReal.rpow_mul]
        · simp [hw, ENNReal.zero_rpow_of_pos hr]
    _ ≤ ∫⁻ w in ball (0 : E) (D + 1), ‖w‖ₑ ^ ((1 - (finrank ℝ E : ℝ)) * r) ∂μ :=
        lintegral_mono_set (closedBall_subset_ball (by linarith))
    _ < ⊤ := lintegral_ball_norm_rpow_lt_top μ (by nlinarith)

/-- The `Lᵖ` norm of `1_Ω ‖f‖` is that of `f` on `Ω`. -/
theorem eLpNorm_indicator_enorm {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] {Ω : Set α} (hΩ : MeasurableSet Ω) {f : α → F}
    (hf : AEStronglyMeasurable f (ν.restrict Ω)) (p : ℝ≥0∞) :
    eLpNorm (Ω.indicator fun z ↦ ‖f z‖ₑ) p ν = eLpNorm f p (ν.restrict Ω) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, eLpNorm_eNorm _ hf]

/-- The mean `|Ω|⁻¹ ∫_Ω ‖ψ‖` is at most `|Ω|^{-1/p} ‖ψ‖_{Lᵖ(Ω)}`, `1 ≤ p < ∞`. -/
theorem inv_measure_mul_setLIntegral_enorm_le {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] {Ω : Set α} (hΩ0 : ν Ω ≠ 0) (hΩt : ν Ω ≠ ∞) {ψ : α → F}
    (hψ : AEStronglyMeasurable ψ (ν.restrict Ω)) {p : ℝ} (hp : 1 ≤ p) :
    (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν ≤
      (ν Ω ^ (1 / p))⁻¹ * eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
    (by simpa using hp) hψ
  rw [eLpNorm_one_eq_lintegral_eNorm hψ, Measure.restrict_apply_univ,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one, div_one] at h
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [mul_left_comm, mul_comm, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_add _ _ hΩ0 hΩt]
  congr 2
  ring

/-- **From a pointwise to an `L^q` bound**: if `‖ψ‖ ≤ |Ω|⁻¹ ∫_Ω ‖ψ‖ + c Y` on `Ω`, then
`‖ψ‖_{L^q(Ω)} ≤ |Ω|^{1/q - 1/p} ‖ψ‖_{Lᵖ(Ω)} + c ‖Y‖_{L^q}`, `1 ≤ p, q < ∞`. -/
theorem eLpNorm_restrict_le_of_enorm_le_average_add {α F : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup F] {Ω : Set α} (hΩ : MeasurableSet Ω) (hΩ0 : ν Ω ≠ 0)
    (hΩt : ν Ω ≠ ∞) {ψ : α → F} (hψ : AEStronglyMeasurable ψ (ν.restrict Ω)) {Y : α → ℝ≥0∞}
    (hY : AEMeasurable Y ν) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ x ∈ Ω, ‖ψ x‖ₑ ≤ (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν + c * Y x) {p q : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) :
    eLpNorm ψ (ENNReal.ofReal q) (ν.restrict Ω) ≤
      ν Ω ^ (1 / q - 1 / p) * eLpNorm ψ (ENNReal.ofReal p) (ν.restrict Ω) +
        c * eLpNorm Y (ENNReal.ofReal q) ν := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  calc eLpNorm ψ (ENNReal.ofReal q) (ν.restrict Ω)
      ≤ eLpNorm ((fun _ ↦ (ν Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂ν) + fun x ↦ c * Y x) (ENNReal.ofReal q)
          (ν.restrict Ω) := by
        refine eLpNorm_mono_eNorm_ae hψ ?_
        filter_upwards [ae_restrict_mem hΩ] with x hx
        simpa using h x hx
    _ ≤ _ := (eLpNorm_add_le (by simpa using hq)).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_const _ hq0 (by rwa [Ne, Measure.restrict_eq_zero]), Measure.restrict_apply_univ,
      eNorm_eq_self, ENNReal.toReal_ofReal (by linarith)]
    refine (mul_le_mul_left (inv_measure_mul_setLIntegral_enorm_le hΩ0 hΩt hψ hp) _).trans_eq ?_
    rw [mul_right_comm, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hΩ0 hΩt, neg_add_eq_sub]
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
      (eLpNorm_const_mul_ennreal hc hY hq0 ENNReal.ofReal_ne_top)

/-- **Pointwise potential bound for `C¹` functions on bounded convex sets**: let `Ω` be a convex
open set of diameter at most `D` and of positive measure and `ψ` a `C¹` function on `Ω`. For
`x ∈ Ω`, `‖ψ(x)‖ ≤ |Ω|⁻¹ ∫_Ω ‖ψ‖ + |Ω|⁻¹ (Dⁿ/n) ∫ k_D(t) G(x - t) dt`, where
`G = 1_Ω ‖Dψ‖`, `k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}` and `n = dim E`. -/
theorem enorm_le_of_contDiffOn_of_convex [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {D : ℝ} (hΩD : ∀ x ∈ Ω, Ω ⊆ closedBall x D)
    (hΩ0 : μ Ω ≠ 0) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) {x : E} (hx : x ∈ Ω) :
    ‖ψ x‖ₑ ≤ (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂μ + (μ Ω)⁻¹ *
      ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) * ∫⁻ t,
        (closedBall (0 : E) D).indicator (fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ))) t *
          Ω.indicator (fun z ↦ ‖fderiv ℝ ψ z‖ₑ) (x - t) ∂μ := by
  have hΩt : μ Ω ≠ ⊤ := ((measure_mono (hΩD x hx)).trans_lt measure_closedBall_lt_top).ne
  have hψm : AEStronglyMeasurable ψ (μ.restrict Ω) :=
    hψ.continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hI : ∫⁻ z in Ω, ‖fderiv ℝ ψ z‖ₑ * ‖z - x‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ ≤
      ∫⁻ t, (closedBall (0 : E) D).indicator (fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ))) t *
        Ω.indicator (fun z ↦ ‖fderiv ℝ ψ z‖ₑ) (x - t) ∂μ := by
    rw [← lintegral_indicator hΩ.measurableSet]
    refine (lintegral_mono fun z ↦ ?_).trans_eq (lintegral_sub_left_eq_self _ x)
    by_cases hz : z ∈ Ω
    · have hxz : ‖x - z‖ ≤ D := by rw [← dist_eq_norm, dist_comm]; exact hΩD x hx hz
      simp [hz, hxz, eNorm_sub_rev z x, mul_comm]
    · simp [hz]
  rw [mul_assoc, ← mul_add, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl hΩ0) (.inl hΩt)]
  calc ‖ψ x‖ₑ * μ Ω = ∫⁻ _ in Ω, ‖ψ x‖ₑ ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Ω, (‖ψ y‖ₑ + ‖ψ y - ψ x‖ₑ) ∂μ := lintegral_mono fun y ↦ by
        simpa using eNorm_sub_le (a := ψ y) (b := ψ y - ψ x)
    _ = ∫⁻ y in Ω, ‖ψ y‖ₑ ∂μ + ∫⁻ y in Ω, ‖ψ y - ψ x‖ₑ ∂μ := lintegral_add_left' hψm.eNorm _
    _ ≤ _ := by
        gcongr
        exact (lintegral_enorm_sub_le_of_convex hΩ hΩc hψ hx (hΩD x hx)).trans (by gcongr)

/-- **`L^q` bound for `C¹` functions on bounded convex sets**: let `Ω` be a convex open set of
diameter at most `D` and of positive measure, `ψ` a `C¹` function on `Ω`, and `1 ≤ p ≤ q`,
`1 ≤ r` with `1/p + 1/r = 1 + 1/q`. Then
`‖ψ‖_{L^q(Ω)} ≤ |Ω|^{1/q - 1/p} ‖ψ‖_{Lᵖ(Ω)} + |Ω|⁻¹ (Dⁿ/n) ‖k_D‖_{L^r} ‖Dψ‖_{Lᵖ(Ω)}`, where
`k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}` is the truncated Riesz kernel and `n = dim E`. -/
theorem eLpNorm_le_of_contDiffOn_of_convex [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {D : ℝ} (hΩD : ∀ x ∈ Ω, Ω ⊆ closedBall x D)
    (hΩ0 : μ Ω ≠ 0) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) {p q r : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpq : p ≤ q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm ψ (ENNReal.ofReal q) (μ.restrict Ω) ≤
      μ Ω ^ (1 / q - 1 / p) * eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) +
      (μ Ω)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        eLpNorm ((closedBall (0 : E) D).indicator fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)))
          (ENNReal.ofReal r) μ * eLpNorm (fderiv ℝ ψ) (ENNReal.ofReal p) (μ.restrict Ω) := by
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := nonempty_of_measure_ne_zero hΩ0
  have hkm : Measurable ((closedBall (0 : E) D).indicator
      fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ))) :=
    (measurable_id.eNorm.pow_const _).indicator measurableSet_closedBall
  have hGm : Measurable (Ω.indicator fun z ↦ ‖fderiv ℝ ψ z‖ₑ) :=
    (measurable_fderiv ℝ ψ).eNorm.indicator hΩ.measurableSet
  refine (eLpNorm_restrict_le_of_enorm_le_average_add hΩ.measurableSet hΩ0
    ((measure_mono (hΩD x₀ hx₀)).trans_lt measure_closedBall_lt_top).ne
    (hψ.continuousOn.aestronglyMeasurable hΩ.measurableSet)
    ((hkm.comp measurable_snd).mul
      (hGm.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'.aemeasurable
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hΩ0) ENNReal.ofReal_ne_top)
    (fun x hx ↦ enorm_le_of_contDiffOn_of_convex hΩ hΩc hΩD hΩ0 hψ hx) hp
    (hp.trans hpq)).trans ?_
  -- the potential term, by Young's inequality
  rw [mul_assoc _ (eLpNorm _ _ μ), ← eLpNorm_indicator_enorm hΩ.measurableSet
    ((hψ.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable hΩ.measurableSet)]
  gcongr
  exact eLpNorm_lintegral_mul_sub_le hkm.aemeasurable hGm.aemeasurable hp hr (by linarith) hpqr

end Potential

end PDEResLib
