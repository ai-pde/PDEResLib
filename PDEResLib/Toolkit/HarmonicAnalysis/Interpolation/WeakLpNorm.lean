import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# The weak `L^p` quasinorm in sup form

For a function `F` on a measure space `(α, μ)` and `0 < p < ∞`, the **distribution function** is
`V_F(λ) = μ{x : ‖F(x)‖ > λ}` and the **weak `L^p` quasinorm** is

  `‖F‖_{WL^p} = sup_{λ > 0} λ · V_F(λ)^{1/p}`

(`WeakLp.wnorm`, valued in `ℝ≥0∞`). This is the classical sup-form definition used in the
Marcinkiewicz interpolation theorem; `WeakLp.le_wnorm` and `WeakLp.wnorm_le_iff` unfold it into the
distribution-function bounds `λ μ{‖F‖ > λ}^{1/p} ≤ ‖F‖_{WL^p}`, and `WeakLp.wnorm_le_eLpNorm`
(Chebyshev) shows `‖F‖_{WL^p} ≤ ‖F‖_{L^p}`.

For `1 < p` the quasinorm is comparable to the norm `sup_E |E|^{1/p − 1} ∫_E |g|`:
`WeakLp.setLIntegral_enorm_le_wnorm` (layer cake) bounds the integrals over sets of finite measure
by the quasinorm, and `WeakLp.wnorm_le_of_setLIntegral_le` is the converse.
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal

namespace WeakLp

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- The weak `L^p` quasinorm `‖F‖_{WL^p} = sup_{λ>0} λ · μ{‖F‖ > λ}^{1/p}` (in `ℝ≥0∞`). -/
noncomputable def wnorm (F : α → E) (p : ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ (l : ℝ) (_ : 0 < l), ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p)

/-- `λ · μ{‖F‖ > λ}^{1/p} ≤ ‖F‖_{WL^p}` for every `λ > 0`. -/
theorem le_wnorm (F : α → E) (p : ℝ) (μ : Measure α) {l : ℝ} (hl : 0 < l) :
    ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p) ≤ wnorm F p μ :=
  le_iSup₂ (f := fun (l : ℝ) (_ : 0 < l) ↦ ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p)) l hl

/-- `‖F‖_{WL^p} ≤ B` iff `λ · μ{‖F‖ > λ}^{1/p} ≤ B` for every `λ > 0`. -/
theorem wnorm_le_iff {F : α → E} {p : ℝ} {μ : Measure α} {B : ℝ≥0∞} :
    wnorm F p μ ≤ B ↔ ∀ l : ℝ, 0 < l → ENNReal.ofReal l * μ {x | l < ‖F x‖} ^ (1 / p) ≤ B :=
  iSup₂_le_iff

/-- The weak norm only depends on the a.e.-class of `F`. -/
theorem wnorm_congr_ae {F G : α → E} {p : ℝ} {μ : Measure α} (h : F =ᵐ[μ] G) :
    wnorm F p μ = wnorm G p μ := by
  unfold wnorm
  refine iSup_congr fun l ↦ iSup_congr fun _ ↦ ?_
  congr 2
  refine measure_congr ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **Chebyshev**: `‖F‖_{WL^p} ≤ ‖F‖_{L^p}` for `0 < p < ∞`. -/
theorem wnorm_le_eLpNorm {F : α → E} {p : ℝ} {μ : Measure α} (hp : 0 < p) :
    wnorm F p μ ≤ eLpNorm F (ENNReal.ofReal p) μ := by
  refine wnorm_le_iff.mpr fun l hl ↦ ?_
  have h := mul_meas_ge_le_pow_eLpNorm' μ (f := F) (by simpa using hp : ENNReal.ofReal p ≠ 0)
    ENNReal.ofReal_ne_top (ENNReal.ofReal l)
  rw [ENNReal.toReal_ofReal hp.le] at h
  rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine le_trans ?_ h
  gcongr _ * μ ?_
  exact fun x (hx : l < ‖F x‖) ↦ (ENNReal.ofReal_le_ofReal hx.le).trans_eq (ofReal_norm _)

/-! ### Integrals over sets of finite measure -/

section SetLIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The weak quasinorm is invariant under a measure-preserving change of variables. -/
theorem wnorm_comp_measurePreserving {g : X → ℝ} (hg : Measurable g) {φ : X → X}
    (hφ : MeasurePreserving φ μ μ) (p : ℝ) :
    wnorm (fun x ↦ g (φ x)) p μ = wnorm g p μ := by
  refine iSup_congr fun l ↦ iSup_congr fun _ ↦ ?_
  rw [← hφ.measure_preimage (measurableSet_lt measurable_const hg.norm).nullMeasurableSet]
  rfl

/-- The real identity behind the layer-cake bound: with `s₀ = w a^{−1/p}`,
`a s₀ + w^p s₀^{1−p}/(p−1) = (p/(p−1)) w a^{1−1/p}`. -/
theorem layer_cake_identity {p w a : ℝ} (hp : 1 < p) (hw : 0 < w) (ha : 0 < a) :
    a * (w * a ^ (-1 / p)) + w ^ p * (-(w * a ^ (-1 / p)) ^ (-p + 1) / (-p + 1)) =
      p / (p - 1) * w * a ^ (1 - 1 / p) := by
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ b ^ p = a :=
    ⟨a ^ p⁻¹, by positivity, Real.rpow_inv_rpow ha.le (by linarith)⟩
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp1' : -p + 1 ≠ 0 := by linarith
  have hb1 : (b ^ p) ^ (-1 / p) = b⁻¹ := by
    rw [← Real.rpow_mul hb.le, mul_div_cancel₀ _ (by linarith), Real.rpow_neg_one]
  have hb2 : (b ^ p) ^ (1 - 1 / p) = b ^ p / b := by
    rw [← Real.rpow_mul hb.le, mul_sub, mul_one_div_cancel (by linarith), mul_one,
      Real.rpow_sub_one hb.ne']
  rw [hb1, hb2, Real.rpow_add_one (by positivity), Real.rpow_neg (by positivity),
    Real.mul_rpow hw.le (by positivity), Real.inv_rpow hb.le]
  field_simp
  ring

/-- `λ m^{1/p} ≤ B` if and only if `m ≤ (B/λ)^p`. -/
private theorem ofReal_mul_rpow_one_div_le_iff {l p : ℝ} (hl : 0 < l) (hp : 0 < p) {m B : ℝ≥0∞} :
    ENNReal.ofReal l * m ^ (1 / p) ≤ B ↔ m ≤ (B / ENNReal.ofReal l) ^ p := by
  rw [one_div, ← ENNReal.rpow_inv_le_iff hp, mul_comm,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hl).ne') (.inl ENNReal.ofReal_ne_top)]

/-- The **layer-cake bound**: on a set `E` of finite measure,
`∫_E |g| ≤ (p/(p−1)) ‖g‖_{L^{p,weak}} |E|^{1 − 1/p}` for `1 < p`. -/
theorem setLIntegral_enorm_le_wnorm {g : X → ℝ} (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p)
    {E : Set X} (hEfin : μ E ≠ ⊤) :
    ∫⁻ x in E, ‖g x‖ₑ ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) * wnorm g p μ * μ E ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  set W := wnorm g p μ
  rcases eq_or_ne (μ E) 0 with hE0 | hE0
  · simp [Measure.restrict_eq_zero.2 hE0]
  rcases eq_or_ne W ⊤ with hWt | hWt
  · rw [hWt, ENNReal.mul_top (by simpa using div_pos hp0 (sub_pos.2 hp)),
      ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEfin).ne']
    exact le_top
  have hdist (t : ℝ) (ht : 0 < t) : (μ.restrict E) {x | t < ‖g x‖} ≤ (W / ENNReal.ofReal t) ^ p :=
    (Measure.restrict_apply_le _ _).trans
      ((ofReal_mul_rpow_one_div_le_iff ht hp0).1 (le_wnorm g p μ ht))
  simp_rw [← ofReal_norm]
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun x ↦ norm_nonneg _) hg.norm.restrict]
  rcases eq_or_ne W 0 with hW0 | hW0
  · exact (setLIntegral_mono' measurableSet_Ioi hdist).trans (by simp [hW0, hp0])
  have hw := ENNReal.toReal_pos hW0 hWt
  have ha := ENNReal.toReal_pos hE0 hEfin
  have hs : 0 < W.toReal * (μ E).toReal ^ (-1 / p) := by positivity
  have h0 : 0 ≤ -(W.toReal * (μ E).toReal ^ (-1 / p)) ^ (-p + 1) / (-p + 1) :=
    div_nonneg_of_nonpos (neg_nonpos.2 (by positivity)) (by linarith)
  calc _ ≤ (∫⁻ _ in Ioc 0 (W.toReal * (μ E).toReal ^ (-1 / p)), μ E) +
        ∫⁻ t in Ioi (W.toReal * (μ E).toReal ^ (-1 / p)),
          ENNReal.ofReal (W.toReal ^ p) * ENNReal.ofReal (t ^ (-p)) := by
        rw [← Ioc_union_Ioi_eq_Ioi hs.le]
        refine (lintegral_union_le _ _ _).trans (add_le_add (lintegral_mono fun t ↦
          (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ E))
          (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ (hdist t (hs.trans ht)).trans_eq ?_))
        have ht0 : 0 < t := hs.trans ht
        rw [← ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_div_of_pos ht0,
          ENNReal.toReal_ofReal hw.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          Real.div_rpow hw.le ht0.le,
          Real.rpow_neg ht0.le, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (p / (p - 1) * W.toReal * (μ E).toReal ^ (1 - 1 / p)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← layer_cake_identity hp hw ha,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_rpow (by linarith) hs,
          ← neg_div, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha.le,
          ENNReal.ofReal_mul hw.le,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hEfin]
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul' hw.le,
          ENNReal.ofReal_toReal hWt, ← ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_toReal hEfin]

/-- **Weak `L^p` from integrals over sets of finite measure**: if
`∫_E |h| ≤ A |E|^{1 − 1/p}` for every measurable `E` of finite measure, then
`‖h‖_{L^{p,weak}} ≤ A` (`1 < p`, `μ` σ-finite). -/
theorem wnorm_le_of_setLIntegral_le [SigmaFinite μ] {h : X → ℝ} (hh : Measurable h) {p : ℝ}
    (hp : 1 < p) {A : ℝ≥0∞}
    (hA : ∀ E, MeasurableSet E → μ E ≠ ⊤ → ∫⁻ x in E, ‖h x‖ₑ ∂μ ≤ A * μ E ^ (1 - 1 / p)) :
    wnorm h p μ ≤ A := by
  have hp0 : 0 < p := by linarith
  refine wnorm_le_iff.2 fun l hl ↦ (ofReal_mul_rpow_one_div_le_iff hl hp0).2 ?_
  by_contra! hlt
  obtain ⟨E, hE, hES, hlt, hEt⟩ :=
    Measure.exists_subset_measure_lt_top (measurableSet_lt measurable_const hh.norm) hlt
  refine hlt.not_ge ((ofReal_mul_rpow_one_div_le_iff hl hp0).1 ?_)
  have hE0 : μ E ≠ 0 := (bot_le.trans_lt hlt).ne'
  have hc : μ E ^ (1 - 1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hE0) hEt.ne).ne'
  have hct : μ E ^ (1 - 1 / p) ≠ ⊤ := by finiteness
  rw [← ENNReal.mul_le_mul_iff_left hc hct, mul_assoc, ← ENNReal.rpow_add _ _ hE0 hEt.ne,
    add_sub_cancel, ENNReal.rpow_one, ← setLIntegral_const]
  refine (setLIntegral_mono' hE fun x hx ↦ ?_).trans (hA E hE hEt.ne)
  exact (ENNReal.ofReal_le_ofReal (hES hx).le).trans_eq (ofReal_norm _)

end SetLIntegral

end WeakLp
