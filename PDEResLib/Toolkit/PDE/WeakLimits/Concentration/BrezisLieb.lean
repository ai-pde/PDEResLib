import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Brezis–Lieb lemma

If `fₙ → f` almost everywhere and `fₙ` is bounded in `Lᵖ`, `0 < p < ∞`, then
`‖fₙ‖ᵖ - ‖fₙ - f‖ᵖ → ‖f‖ᵖ` in `L¹`. Thus the loss of `Lᵖ` norm in the limit is the norm of `fₙ - f`.

## Main results

* `PDEResLib.exists_abs_rpow_norm_add_sub_le`: the elementary inequality.
* `PDEResLib.tendsto_lintegral_brezisLieb`: the **Brezis–Lieb lemma**.
* `PDEResLib.tendsto_lintegral_sub_of_tendsto`: the statement for the norms.
* `PDEResLib.tendsto_lintegral_sub_of_tendsto_lintegral`: convergence of the norms implies strong
  convergence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F]

/-- For `p > 0` and `ε > 0`: `|‖a + b‖ᵖ - ‖a‖ᵖ| ≤ ε ‖a‖ᵖ + C ‖b‖ᵖ`. -/
theorem exists_abs_rpow_norm_add_sub_le {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : F, |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p := by
  -- near `1` the power `p` is close to `1`
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 1 := Real.continuousAt_rpow_const _ _ (.inr hp.le)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc ε hε
  simp only [Real.one_rpow, Real.dist_eq] at hδ'
  set η := δ / 2
  have hη : 0 < η := by positivity
  refine ⟨(1 / η + 1) ^ p + (1 / η) ^ p, by positivity, fun a b ↦ ?_⟩
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
    have := norm_sub_le (a + b) b
    rw [add_sub_cancel_right] at this
    linarith
  rcases le_or_gt (η * ‖a‖) ‖b‖ with h | h
  · -- `b` is not small compared with `a`
    have ha : ‖a‖ ≤ 1 / η * ‖b‖ := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hη]
      exact h
    have h3 : ‖a‖ ^ p ≤ (1 / η) ^ p * ‖b‖ ^ p := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg b)]
      exact Real.rpow_le_rpow (norm_nonneg a) ha hp.le
    have h4 : ‖a + b‖ ^ p ≤ (1 / η + 1) ^ p * ‖b‖ ^ p := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg b)]
      exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp.le
    have h5 : 0 ≤ ‖a + b‖ ^ p := by positivity
    have h6 : 0 ≤ ‖a‖ ^ p := by positivity
    have h7 : 0 ≤ ε * ‖a‖ ^ p := by positivity
    rw [abs_le, add_mul]
    constructor <;> nlinarith
  · -- `b` is small compared with `a`
    have ha : 0 < ‖a‖ := by
      by_contra hcon
      have : ‖a‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg a)
      rw [this, mul_zero] at h
      exact (norm_nonneg b).not_gt h
    have h3 : |‖a + b‖ / ‖a‖ - 1| < δ := by
      rw [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_lt_iff₀ ha]
      have : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := abs_le.2 ⟨by linarith, by linarith⟩
      refine this.trans_lt (h.trans ?_)
      exact mul_lt_mul_of_pos_right (half_lt_self hδ) ha
    have h4 := (hδ' h3).le
    rw [Real.div_rpow (norm_nonneg _) ha.le] at h4
    have hap : 0 < ‖a‖ ^ p := Real.rpow_pos_of_pos ha p
    rw [div_sub_one hap.ne', abs_div, abs_of_pos hap, div_le_iff₀ hap] at h4
    exact h4.trans (le_add_of_nonneg_right (by positivity))

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → F} {f₀ : α → F} {p : ℝ}

/-- The `p`-th power of the norm as an extended real. -/
theorem ofReal_rpow_norm (hp : 0 < p) (a : F) : ENNReal.ofReal (‖a‖ ^ p) = ‖a‖ₑ ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg a) hp.le, ofReal_norm]

/-- Fatou's lemma for the `p`-th powers. -/
private theorem lintegral_rpow_limit_le (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x))) {C : ℝ≥0∞}
    (hC : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ ≤ C) : ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ ≤ C := by
  calc ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ = ∫⁻ x, liminf (fun n ↦ ‖f n x‖ₑ ^ p) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with x hx
        exact (((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto _).comp
          hx).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hf n).eNorm.pow_const p
    _ ≤ C := (liminf_le_liminf (.of_forall hC)).trans (by simp)

/-- The **Brezis–Lieb lemma**: if `fₙ → f₀` almost everywhere and `∫ ‖fₙ‖ᵖ ≤ C < ∞` with
`0 < p < ∞`, then `∫ |‖fₙ‖ᵖ - ‖fₙ - f₀‖ᵖ - ‖f₀‖ᵖ| → 0`. -/
theorem tendsto_lintegral_brezisLieb (hp : 0 < p) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x))) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ ≤ C) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal |‖f n x‖ ^ p - ‖f n x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p| ∂μ)
      atTop (𝓝 0) := by
  have hf₀ : AEStronglyMeasurable f₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hb₀ := lintegral_rpow_limit_le hf hlim hb
  set D : ℝ≥0∞ := 2 ^ p * (C + C)
  have hD : D ≠ ⊤ := by finiteness
  -- `fₙ - f₀` is bounded in `Lᵖ`
  have hd (n : ℕ) : ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ ≤ D := by
    calc ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ
        ≤ ∫⁻ x, 2 ^ p * (‖f n x‖ₑ ^ p + ‖f₀ x‖ₑ ^ p) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          have h1 : ‖f n x - f₀ x‖ₑ ≤ 2 * max ‖f n x‖ₑ ‖f₀ x‖ₑ := by
            rw [two_mul]
            exact (eNorm_sub_le).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
          refine (ENNReal.rpow_le_rpow h1 hp.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          gcongr
          rcases le_total ‖f n x‖ₑ ‖f₀ x‖ₑ with h | h
          · rw [max_eq_right h]
            exact le_add_self
          · rw [max_eq_left h]
            exact le_self_add
      _ = 2 ^ p * (∫⁻ x, ‖f n x‖ₑ ^ p ∂μ + ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ) := by
          rw [lintegral_const_mul' _ _ (by finiteness),
            lintegral_add_left' ((hf n).eNorm.pow_const p)]
      _ ≤ D := mul_le_mul_right (add_le_add (hb n) hb₀) _
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose the small constant in the elementary inequality
  obtain ⟨η, hη, hηD⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * D ≤ ε / 2 := by
    have h1 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal η * D) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun η : ℝ ↦ ENNReal.ofReal η * D) (𝓝 0) (𝓝 (ENNReal.ofReal 0 * D)) :=
        ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (.inr hD)
      rw [ENNReal.ofReal_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨η, h2, h3⟩ := (((tendsto_order.1 h1).2 _ (ENNReal.half_pos hε.ne')).and
      self_mem_nhdsWithin).exists
    exact ⟨η, h3, h2.le⟩
  obtain ⟨K, hK0, hK⟩ := exists_abs_rpow_norm_add_sub_le (F := F) hp hη
  set T : ℕ → α → ℝ := fun n x ↦ |‖f n x‖ ^ p - ‖f n x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p|
  set W : ℕ → α → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (T n x - η * ‖f n x - f₀ x‖ ^ p)
  have hTb (n : ℕ) (x : α) : T n x ≤ η * ‖f n x - f₀ x‖ ^ p + (K + 1) * ‖f₀ x‖ ^ p := by
    have h1 := hK (f n x - f₀ x) (f₀ x)
    rw [sub_add_cancel] at h1
    have h2 : 0 ≤ ‖f₀ x‖ ^ p := by positivity
    calc T n x ≤ |‖f n x‖ ^ p - ‖f n x - f₀ x‖ ^ p| + |‖f₀ x‖ ^ p| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg h2]
        linarith
  have hnp {w : α → F} (hw : AEStronglyMeasurable w μ) : AEMeasurable (fun x ↦ ‖w x‖ ^ p) μ :=
    hw.norm.aemeasurable.pow_const p
  have hTm (n : ℕ) : AEMeasurable (T n) μ :=
    continuous_abs.measurable.comp_aemeasurable
      (((hnp (hf n)).sub (hnp ((hf n).sub hf₀))).sub (hnp hf₀))
  have hW : Tendsto (fun n ↦ ∫⁻ x, W n x ∂μ) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence' (μ := μ) (F := W) (f := fun _ ↦ 0)
      (fun x ↦ ENNReal.ofReal ((K + 1) * ‖f₀ x‖ ^ p))
      (fun n ↦ ((hTm n).sub ((hnp ((hf n).sub hf₀)).const_mul η)).ennreal_ofReal)
      (fun n ↦ .of_forall fun x ↦ ENNReal.ofReal_le_ofReal (by linarith [hTb n x])) ?_ ?_
    · simpa using h1
    · simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ K + 1), ofReal_rpow_norm hp]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hC hb₀)
    · filter_upwards [hlim] with x hx
      have hr {w : ℕ → F} {w₀ : F} (hw : Tendsto w atTop (𝓝 w₀)) :
          Tendsto (fun n ↦ ‖w n‖ ^ p) atTop (𝓝 (‖w₀‖ ^ p)) :=
        hw.norm.rpow_const (.inr hp.le)
      have h2 : Tendsto (fun n ↦ f n x - f₀ x) atTop (𝓝 0) := by
        simpa using hx.sub_const (f₀ x)
      have h3 := hr h2
      rw [norm_zero, Real.zero_rpow hp.ne'] at h3
      have h4 : Tendsto (fun n ↦ T n x - η * ‖f n x - f₀ x‖ ^ p) atTop (𝓝 0) := by
        have := (((hr hx).sub h3).sub_const (‖f₀ x‖ ^ p)).abs.sub (h3.const_mul η)
        simpa using this
      simpa using ENNReal.tendsto_ofReal h4
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hW) (ε / 2) (ENNReal.half_pos hε.ne')] with n hn
  calc ∫⁻ x, ENNReal.ofReal (T n x) ∂μ
      ≤ ∫⁻ x, (W n x + ENNReal.ofReal η * ‖f n x - f₀ x‖ₑ ^ p) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_rpow_norm hp, ← ENNReal.ofReal_mul hη.le]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        linarith
    _ = ∫⁻ x, W n x ∂μ + ENNReal.ofReal η * ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ := by
        have h1 : AEMeasurable (fun x ↦ ENNReal.ofReal η * ‖f n x - f₀ x‖ₑ ^ p) μ :=
          (((hf n).sub hf₀).eNorm.pow_const p).const_mul _
        rw [lintegral_add_right' _ h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add hn (le_trans ?_ hηD)
        gcongr
        exact hd n
    _ = ε := ENNReal.add_halves ε

/-- **Brezis–Lieb lemma, convergence of the norms**: if `fₙ → f₀` almost everywhere and
`∫ ‖fₙ‖ᵖ → L < ∞`, then `∫ ‖fₙ - f₀‖ᵖ → L - ∫ ‖f₀‖ᵖ`. -/
theorem tendsto_lintegral_sub_of_tendsto (hp : 0 < p) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x))) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ) atTop (𝓝 (L - ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ)) := by
  have hf₀ : AEStronglyMeasurable f₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (L + 1)
    (ENNReal.lt_add_right hL one_ne_zero))
  rw [← tendsto_add_atTop_iff_nat N]
  have h' := (tendsto_add_atTop_iff_nat N).2 h
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f (n + N) x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [hlim] with x hx using (tendsto_add_atTop_iff_nat N).2 hx
  have hb (n : ℕ) : ∫⁻ x, ‖f (n + N) x‖ₑ ^ p ∂μ ≤ L + 1 := (hN _ (Nat.le_add_left _ _)).le
  have h1 := tendsto_lintegral_brezisLieb hp (fun n ↦ hf (n + N)) hlim' (by finiteness) hb
  have hfin : ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (lintegral_rpow_limit_le (fun n ↦ hf (n + N)) hlim' hb)
  set I := ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ
  set R : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ x, ENNReal.ofReal |‖f (n + N) x‖ ^ p - ‖f (n + N) x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p| ∂μ
  have hdm (n : ℕ) : AEMeasurable (fun x ↦ ‖f (n + N) x - f₀ x‖ₑ ^ p) μ :=
    ((hf _).sub hf₀).eNorm.pow_const p
  -- `∫ ‖fₙ - f₀‖ᵖ + ∫ ‖f₀‖ᵖ` and `∫ ‖fₙ‖ᵖ` differ by at most `R n`
  have h2 (n : ℕ) : ∫⁻ x, ‖f (n + N) x - f₀ x‖ₑ ^ p ∂μ ≤
      (∫⁻ x, ‖f (n + N) x‖ₑ ^ p ∂μ + R n) - I := by
    refine ENNReal.le_sub_of_add_le_right hfin ?_
    rw [← lintegral_add_right' _ (hf₀.eNorm.pow_const p),
      ← lintegral_add_left' ((hf _).eNorm.pow_const p)]
    refine lintegral_mono fun x ↦ ?_
    simp only [← ofReal_rpow_norm hp]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [neg_abs_le (‖f (n + N) x‖ ^ p - ‖f (n + N) x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p)]
  have h3 (n : ℕ) : ∫⁻ x, ‖f (n + N) x‖ₑ ^ p ∂μ - (I + R n) ≤
      ∫⁻ x, ‖f (n + N) x - f₀ x‖ₑ ^ p ∂μ := by
    refine tsub_le_iff_right.2 ?_
    rw [← lintegral_add_left' (hf₀.eNorm.pow_const p), ← lintegral_add_left' (hdm n)]
    refine lintegral_mono fun x ↦ ?_
    simp only [← ofReal_rpow_norm hp]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [le_abs_self (‖f (n + N) x‖ ^ p - ‖f (n + N) x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ h3 h2
  · simpa using ENNReal.Tendsto.sub h' (tendsto_const_nhds.add h1) (.inl hL)
  · simpa using ENNReal.Tendsto.sub (h'.add h1) (tendsto_const_nhds (x := I)) (.inr hfin)

/-- If `fₙ → f₀` almost everywhere and `∫ ‖fₙ‖ᵖ → ∫ ‖f₀‖ᵖ < ∞`, then `∫ ‖fₙ - f₀‖ᵖ → 0`. -/
theorem tendsto_lintegral_sub_of_tendsto_lintegral (hp : 0 < p)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)))
    (hfin : ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ ≠ ⊤)
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ) atTop (𝓝 (∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ))) :
    Tendsto (fun n ↦ ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_lintegral_sub_of_tendsto hp hf hlim hfin h

end PDEResLib
