import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Brezis–Lieb lemma

If `fₙ → f` almost everywhere and `fₙ` is bounded in `Lᵖ`, `0 < p < ∞`, then
`‖fₙ‖ᵖ - ‖fₙ - f‖ᵖ → ‖f‖ᵖ` in `L¹`. Thus the loss of `Lᵖ` norm in the limit is the norm of `fₙ - f`.

## Main results

* `PDEResLib.exists_abs_rpow_norm_add_sub_le`: the elementary inequality.
* `PDEResLib.tendsto_lintegral_abs_sub`: the **Brezis–Lieb lemma**.
* `PDEResLib.tendsto_lintegral_sub_of_tendsto`: the statement for the norms.
* `PDEResLib.tendsto_lintegral_sub_of_tendsto_lintegral`: convergence of the norms implies strong
  convergence.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {F : Type*} [NormedAddCommGroup F]

/-- For `p ≥ 0` and `ε > 0`: `|‖a + b‖ᵖ - ‖a‖ᵖ| ≤ ε ‖a‖ᵖ + C ‖b‖ᵖ`. -/
theorem exists_abs_rpow_norm_add_sub_le {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : F, |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p := by
  -- near `1` the power `p` is close to `1`
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ p) 1 := Real.continuousAt_rpow_const _ _ (.inr hp)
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
      exact Real.rpow_le_rpow (norm_nonneg a) ha hp
    have h4 : ‖a + b‖ ^ p ≤ (1 / η + 1) ^ p * ‖b‖ ^ p := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg b)]
      exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp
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
theorem ofReal_rpow_norm (hp : 0 ≤ p) (a : F) : ENNReal.ofReal (‖a‖ ^ p) = ‖a‖ₑ ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg a) hp, ofReal_norm]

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
theorem tendsto_lintegral_abs_sub (hp : 0 < p) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x))) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ ≤ C) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal |‖f n x‖ ^ p - ‖f n x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p| ∂μ)
      atTop (𝓝 0) := by
  have hf₀ : AEStronglyMeasurable f₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hb₀ := lintegral_rpow_limit_le hf hlim hb
  have hm {w : α → F} (hw : AEStronglyMeasurable w μ) : AEMeasurable (fun x ↦ ‖w x‖ₑ ^ p) μ :=
    hw.eNorm.pow_const p
  -- `fₙ - f₀` is bounded in `Lᵖ`
  obtain ⟨D, hD, hd⟩ : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ n, ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ ≤ D := by
    obtain ⟨K, hK0, hK⟩ := exists_abs_rpow_norm_add_sub_le (F := F) hp.le one_pos
    refine ⟨2 * C + ENNReal.ofReal K * C, by finiteness, fun n ↦ ?_⟩
    calc ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ
        ≤ ∫⁻ x, (2 * ‖f n x‖ₑ ^ p + ENNReal.ofReal K * ‖f₀ x‖ₑ ^ p) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          have h1 := (abs_le.1 (hK (f n x) (-f₀ x))).2
          rw [← sub_eq_add_neg, norm_neg] at h1
          simp only [← ofReal_rpow_norm hp.le]
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 * ∫⁻ x, ‖f n x‖ₑ ^ p ∂μ + ENNReal.ofReal K * ∫⁻ x, ‖f₀ x‖ₑ ^ p ∂μ := by
          rw [lintegral_add_left' ((hm (hf n)).const_mul _), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by gcongr; exact hb n
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- the small constant in the elementary inequality
  obtain ⟨η, hη, hηD⟩ := ENNReal.exists_nnreal_pos_mul_lt hD (ENNReal.half_pos hε.ne').ne'
  obtain ⟨K, hK0, hK⟩ := exists_abs_rpow_norm_add_sub_le (F := F) hp.le (NNReal.coe_pos.2 hη)
  set T : ℕ → α → ℝ := fun n x ↦ |‖f n x‖ ^ p - ‖f n x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p|
  set W : ℕ → α → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (T n x - η * ‖f n x - f₀ x‖ ^ p)
  have hTb (n : ℕ) (x : α) : T n x - η * ‖f n x - f₀ x‖ ^ p ≤ (K + 1) * ‖f₀ x‖ ^ p := by
    have h1 := hK (f n x - f₀ x) (f₀ x)
    rw [sub_add_cancel] at h1
    have h2 := abs_sub (‖f n x‖ ^ p - ‖f n x - f₀ x‖ ^ p) (‖f₀ x‖ ^ p)
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖f₀ x‖ ^ p)] at h2
    linarith
  have hnp {w : α → F} (hw : AEStronglyMeasurable w μ) : AEMeasurable (fun x ↦ ‖w x‖ ^ p) μ :=
    hw.norm.aemeasurable.pow_const p
  have hW : Tendsto (fun n ↦ ∫⁻ x, W n x ∂μ) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence' (μ := μ) (F := W) (f := fun _ ↦ 0)
      (fun x ↦ ENNReal.ofReal ((K + 1) * ‖f₀ x‖ ^ p))
      (fun n ↦ ((continuous_abs.measurable.comp_aemeasurable (((hnp (hf n)).sub
        (hnp ((hf n).sub hf₀))).sub (hnp hf₀))).sub
          ((hnp ((hf n).sub hf₀)).const_mul _)).ennreal_ofReal)
      (fun n ↦ .of_forall fun x ↦ ENNReal.ofReal_le_ofReal (hTb n x)) ?_ ?_
    · simpa using h1
    · simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ K + 1), ofReal_rpow_norm hp.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hC hb₀)
    · filter_upwards [hlim] with x hx
      have h3 := (hx.sub_const (f₀ x)).norm.rpow_const (.inr hp.le) (p := p)
      rw [sub_self, norm_zero, Real.zero_rpow hp.ne'] at h3
      simpa using ENNReal.tendsto_ofReal ((((hx.norm.rpow_const (.inr hp.le)).sub h3).sub_const
        (‖f₀ x‖ ^ p)).abs.sub (h3.const_mul (η : ℝ)))
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hW) (ε / 2) (ENNReal.half_pos hε.ne')] with n hn
  calc ∫⁻ x, ENNReal.ofReal (T n x) ∂μ ≤ ∫⁻ x, (W n x + η * ‖f n x - f₀ x‖ₑ ^ p) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_rpow_norm hp.le, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by simp)]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    _ = ∫⁻ x, W n x ∂μ + η * ∫⁻ x, ‖f n x - f₀ x‖ₑ ^ p ∂μ := by
        have h1 : AEMeasurable (fun x ↦ ‖f n x - f₀ x‖ₑ ^ p) μ := hm ((hf n).sub hf₀)
        rw [lintegral_add_right' _ (h1.const_mul _),
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ ε / 2 + ε / 2 := add_le_add hn ((by gcongr; exact hd n : _ ≤ η * D).trans hηD.le)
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
  have h1 := tendsto_lintegral_abs_sub hp (fun n ↦ hf (n + N)) hlim' (by finiteness) hb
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
    simp only [← ofReal_rpow_norm hp.le]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [neg_abs_le (‖f (n + N) x‖ ^ p - ‖f (n + N) x - f₀ x‖ ^ p - ‖f₀ x‖ ^ p)]
  have h3 (n : ℕ) : ∫⁻ x, ‖f (n + N) x‖ₑ ^ p ∂μ - (I + R n) ≤
      ∫⁻ x, ‖f (n + N) x - f₀ x‖ₑ ^ p ∂μ := by
    refine tsub_le_iff_right.2 ?_
    rw [← lintegral_add_left' (hf₀.eNorm.pow_const p), ← lintegral_add_left' (hdm n)]
    refine lintegral_mono fun x ↦ ?_
    simp only [← ofReal_rpow_norm hp.le]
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
