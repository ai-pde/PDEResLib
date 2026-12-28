import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Convex.RellichLq
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.Trichotomy

/-!
# Lions's vanishing lemma

Let `1 ≤ p < ∞` and let `(uₙ)` be bounded in `W^{1,p}(E; F)`, `n = dim E`. If the mass of `|uₙ|ᵖ`
in balls of a fixed radius tends to zero uniformly in the centre, then `uₙ → 0` in `Lʳ(E)` for
every `r > p` with `1/p - 1/n < 1/r` (every `r < p* = np/(n - p)` if `p < n`, every `r < ∞` if
`p ≥ n`). So the second alternative of the concentration–compactness trichotomy is excluded as soon
as a subcritical norm stays away from zero.

## Main results

* `PDEResLib.lintegral_le_of_forall_ball`: an estimate `∫_{B(y,R)} f ≤ ∫_{B(y,R)} g` for all balls
  of a fixed radius gives `∫ f ≤ ∫ g`.
* `PDEResLib.exists_eLpNorm_le_of_subcritical`: `W^{1,p}(E) ⊆ Lʳ(E)` for `p ≤ r`,
  `1/p - 1/n < 1/r`, also when `p ≥ n`.
* `PDEResLib.exists_lintegral_rpow_le_of_ball_le`: the quantitative form of the vanishing lemma.
* `PDEResLib.tendsto_eLpNorm_zero_of_ball`: **the vanishing lemma**.
* `PDEResLib.tendsto_eLpNorm_zero_of_isVanishing`: the same for `PDEResLib.IsVanishing`.

## Implementation notes

The local estimates are not summed over a covering of `E` by balls, but integrated over the centre:
`∫_E ∫_{B(y,R)} f dx dy = |B(0,R)| ∫_E f`, so no bound on the overlap of the balls is needed.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integration over the centre: `∫_E ∫_{B(y,R)} f dx dy = |B(0,R)| ∫_E f`. -/
theorem lintegral_setLIntegral_ball {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) (R : ℝ) :
    ∫⁻ y, ∫⁻ x in ball y R, f x ∂μ ∂μ = μ (ball 0 R) * ∫⁻ x, f x ∂μ := by
  have hm : MeasurableSet {z : E × E | dist z.2 z.1 < R} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have e1 (y : E) : ∫⁻ x in ball y R, f x ∂μ =
      ∫⁻ x, {z : E × E | dist z.2 z.1 < R}.indicator (fun z ↦ f z.2) (y, x) ∂μ := by
    rw [← lintegral_indicator measurableSet_ball]
    rfl
  simp only [e1]
  have hF : AEMeasurable (Function.uncurry fun y x ↦
      {z : E × E | dist z.2 z.1 < R}.indicator (fun z ↦ f z.2) (y, x)) (μ.prod μ) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator hm
  rw [lintegral_lintegral_swap hF]
  have e2 (x : E) : ∫⁻ y, {z : E × E | dist z.2 z.1 < R}.indicator (fun z ↦ f z.2) (y, x) ∂μ =
      f x * μ (ball 0 R) := by
    have : (fun y ↦ {z : E × E | dist z.2 z.1 < R}.indicator (fun z ↦ f z.2) (y, x)) =
        (ball x R).indicator fun _ ↦ f x := by
      ext y
      simp only [indicator, mem_ofPred_eq, mem_ball, dist_comm x y]
    rw [this, lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball_center]
  simp only [e2]
  rw [lintegral_mul_const'' _ hf, mul_comm]

/-- An estimate on all balls of a fixed radius gives the estimate on the whole space. -/
theorem lintegral_le_of_forall_ball {f g : E → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {R : ℝ} (hR : 0 < R)
    (h : ∀ y, ∫⁻ x in ball y R, f x ∂μ ≤ ∫⁻ x in ball y R, g x ∂μ) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ := by
  have h1 := lintegral_mono (μ := μ) h
  rw [lintegral_setLIntegral_ball hf, lintegral_setLIntegral_ball hg] at h1
  exact (ENNReal.mul_le_mul_iff_right (measure_ball_pos μ 0 hR).ne' measure_ball_lt_top.ne).1 h1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0}

/-- The `p`-th power of the `Lᵖ` norm. -/
private theorem eLpNorm_rpow_eq {X G : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup G] {r : ℝ≥0} (hr : r ≠ 0) {f : X → G} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f r ν ^ (r : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (r : ℝ) ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr) ENNReal.coe_ne_top hf,
    ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hr),
    ENNReal.rpow_one]

/-- The local embedding, raised to the power `p`: `‖u‖ᵖ_{Lʳ(B)} ≤ C ∫_B |u|ᵖ + |Du|ᵖ`, with `C`
independent of the centre of `B`. -/
private theorem exists_eLpNorm_ball_rpow_le (hp : 1 ≤ p) {r : ℝ≥0} (hpr : p ≤ r)
    (hr : (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ < (r : ℝ)⁻¹) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E → F, MemWkp μ ⊤ p 1 u → ∀ y,
      eLpNorm u r (μ.restrict (ball y R)) ^ (p : ℝ) ≤
        ∫⁻ x in ball y R, C * (‖u x‖ₑ ^ (p : ℝ) + ‖weakFDeriv μ ⊤ u x‖ₑ ^ (p : ℝ)) ∂μ := by
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_le_ball (μ := μ) (F := F) (p := p) (q := r)
    (by exact_mod_cast hp) (by exact_mod_cast hpr) ENNReal.coe_ne_top (by simpa using hr) hR
  refine ⟨C ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1), by finiteness, fun u hu y ↦ ?_⟩
  have hB := h y u (hu.mono_set le_top)
  have hum : AEStronglyMeasurable u μ := by
    have := hu.aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hDm : AEStronglyMeasurable (weakFDeriv μ ⊤ u) μ := by
    have := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have e1 : eLpNorm (weakIteratedFDeriv μ ⟨ball y R, isOpen_ball⟩ 1 u) p (μ.restrict (ball y R)) =
      eLpNorm (weakFDeriv μ ⊤ u) p (μ.restrict (ball y R)) := by
    rw [← eLpNorm_weakFDeriv]
    exact eLpNorm_congr_ae
      ((hu.hasWeakFDeriv_weakFDeriv le_rfl).mono (Ω' := ⟨ball y R, isOpen_ball⟩)
        le_top).weakFDeriv_ae_eq
  rw [e1] at hB
  calc eLpNorm u r (μ.restrict (ball y R)) ^ (p : ℝ)
      ≤ (C * (eLpNorm u p (μ.restrict (ball y R)) +
          eLpNorm (weakFDeriv μ ⊤ u) p (μ.restrict (ball y R)))) ^ (p : ℝ) := by gcongr
    _ ≤ C ^ (p : ℝ) * (2 ^ ((p : ℝ) - 1) * (eLpNorm u p (μ.restrict (ball y R)) ^ (p : ℝ) +
          eLpNorm (weakFDeriv μ ⊤ u) p (μ.restrict (ball y R)) ^ (p : ℝ))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg]
        gcongr
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1
    _ = _ := by
        rw [eLpNorm_rpow_eq hp0 hum.restrict, eLpNorm_rpow_eq hp0 hDm.restrict,
          ← lintegral_add_left' (hum.restrict.eNorm.pow_const _), ← mul_assoc]
        exact (lintegral_const_mul'' _ ((hum.restrict.eNorm.pow_const _).add
          (hDm.restrict.eNorm.pow_const _))).symm

/-- **The subcritical Sobolev embedding on the whole space**, for every `1 ≤ p < ∞`:
if `p ≤ r` and `1/p - 1/n < 1/r`, then `‖u‖_{Lʳ} ≤ C` whenever `∫ |u|ᵖ + |Du|ᵖ ≤ M`, with `C`
depending only on `M`, `p`, `r` and the spaces. -/
theorem exists_eLpNorm_le_of_subcritical (hp : 1 ≤ p) {r : ℝ≥0} (hpr : p ≤ r)
    (hr : (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ < (r : ℝ)⁻¹) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E → F, MemWkp μ ⊤ p 1 u →
      ∫⁻ x, (‖u x‖ₑ ^ (p : ℝ) + ‖weakFDeriv μ ⊤ u x‖ₑ ^ (p : ℝ)) ∂μ ≤ M → eLpNorm u r μ ≤ C := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hr0 : 0 < r := hp0.trans_le hpr
  have hp0' : (0 : ℝ) < p := hp0
  have hr0' : (0 : ℝ) < r := hr0
  have hprR : (p : ℝ) ≤ r := hpr
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_ball_rpow_le (μ := μ) (F := F) hp hpr hr one_pos
  have hs : 0 ≤ (r : ℝ) / p - 1 := by rw [sub_nonneg, one_le_div hp0']; exact hprR
  refine ⟨((C * M) ^ ((r : ℝ) / p - 1) * (C * M)) ^ (1 / (r : ℝ)), by finiteness,
    fun u hu huM ↦ ?_⟩
  have hum : AEStronglyMeasurable u μ := by
    have := hu.aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hDm : AEStronglyMeasurable (weakFDeriv μ ⊤ u) μ := by
    have := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  set g : E → ℝ≥0∞ := fun x ↦ ‖u x‖ₑ ^ (p : ℝ) + ‖weakFDeriv μ ⊤ u x‖ₑ ^ (p : ℝ) with hg
  have hgm : AEMeasurable g μ := (hum.eNorm.pow_const _).add (hDm.eNorm.pow_const _)
  have hball (y : E) : ∫⁻ x in ball y 1, ‖u x‖ₑ ^ (r : ℝ) ∂μ ≤
      ∫⁻ x in ball y 1, (C * M) ^ ((r : ℝ) / p - 1) * (C * g x) ∂μ := by
    set A := eLpNorm u r (μ.restrict (ball y 1)) ^ (p : ℝ) with hA
    have h1 : A ≤ ∫⁻ x in ball y 1, C * g x ∂μ := h u hu y
    have h2 : A ≤ C * M := h1.trans ((setLIntegral_le_lintegral _ _).trans (by
      rw [lintegral_const_mul'' _ hgm]; gcongr))
    rw [← eLpNorm_rpow_eq hr0.ne' hum.restrict, lintegral_const_mul'' _ (hgm.restrict.const_mul _)]
    calc eLpNorm u r (μ.restrict (ball y 1)) ^ (r : ℝ) = A ^ ((r : ℝ) / p - 1) * A := by
          nth_rewrite 2 [← ENNReal.rpow_one A]
          rw [← ENNReal.rpow_add_of_nonneg _ _ hs zero_le_one, sub_add_cancel, hA,
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0'.ne']
      _ ≤ _ := by gcongr
  have key := lintegral_le_of_forall_ball (hum.eNorm.pow_const _)
    ((hgm.const_mul _).const_mul _) one_pos hball
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr0.ne') ENNReal.coe_ne_top hum,
    ENNReal.coe_toReal]
  gcongr
  refine key.trans ?_
  rw [lintegral_const_mul'' _ (hgm.const_mul _), lintegral_const_mul'' _ hgm]
  gcongr

/-- **The vanishing lemma, quantitative form**: let `p < t`, `1/p - 1/n < 1/t` and
`s = p (2 - p/t)`, so that `p < s < t`. If `‖u‖_{Lᵖ(B(y,R))} ≤ ε` for every `y`, then
`∫ |u|ˢ ≤ C ε^{s-p} ∫ |u|ᵖ + |Du|ᵖ`. -/
theorem exists_lintegral_rpow_le_of_ball_le (hp : 1 ≤ p) {s t : ℝ≥0} (hpt : p < t)
    (ht : (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ < (t : ℝ)⁻¹) (hs : (s : ℝ) = p * (2 - p / t)) {R : ℝ}
    (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : E → F) (ε : ℝ≥0∞), MemWkp μ ⊤ p 1 u →
      (∀ y, eLpNorm u p (μ.restrict (ball y R)) ≤ ε) →
      ∫⁻ x, ‖u x‖ₑ ^ (s : ℝ) ∂μ ≤ ε ^ ((s : ℝ) - p) *
        (C * ∫⁻ x, (‖u x‖ₑ ^ (p : ℝ) + ‖weakFDeriv μ ⊤ u x‖ₑ ^ (p : ℝ)) ∂μ) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp0' : (0 : ℝ) < p := hp0
  have ht0' : (0 : ℝ) < t := hp0.trans hpt
  have hptR : (p : ℝ) < t := hpt
  have hlt : (p : ℝ) / t < 1 := (div_lt_one ht0').2 hptR
  have hps : (p : ℝ) < s := by rw [hs]; nlinarith
  have hs0' : (0 : ℝ) < s := hp0'.trans hps
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs0'
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_ball_rpow_le (μ := μ) (F := F) hp hpt.le ht hR
  refine ⟨C, hC, fun u ε hu hε ↦ ?_⟩
  have hum : AEStronglyMeasurable u μ := by
    have := hu.aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hDm : AEStronglyMeasurable (weakFDeriv μ ⊤ u) μ := by
    have := (hu.memLp_weakFDeriv le_rfl).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  set g : E → ℝ≥0∞ := fun x ↦ ‖u x‖ₑ ^ (p : ℝ) + ‖weakFDeriv μ ⊤ u x‖ₑ ^ (p : ℝ) with hg
  have hgm : AEMeasurable g μ := (hum.eNorm.pow_const _).add (hDm.eNorm.pow_const _)
  have ha0 : 0 ≤ 1 - (p : ℝ) / s := by rw [sub_nonneg, div_le_one hs0']; exact hps.le
  have hrel : ((s : ℝ≥0) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - (p : ℝ) / s) * (p : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (1 - (1 - (p : ℝ) / s)) * (t : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := p),
      ← ENNReal.ofReal_coe_nnreal (p := t), ← ENNReal.ofReal_inv_of_pos hs0',
      ← ENNReal.ofReal_inv_of_pos hp0', ← ENNReal.ofReal_inv_of_pos ht0',
      ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (by rw [sub_sub_cancel]; positivity),
      ← ENNReal.ofReal_add (by positivity) (by rw [sub_sub_cancel]; positivity)]
    congr 1
    have hs' : (s : ℝ) * t = p * (2 * t - p) := by rw [hs]; field_simp
    field_simp
    linear_combination -hs'
  have hball (y : E) : ∫⁻ x in ball y R, ‖u x‖ₑ ^ (s : ℝ) ∂μ ≤
      ∫⁻ x in ball y R, ε ^ ((s : ℝ) - p) * (C * g x) ∂μ := by
    have h1 := Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
      (hum.restrict (s := ball y R)) (p := p) (q := t) (r := s) (by exact_mod_cast hp0.ne')
      (by exact_mod_cast (hp0.trans hpt).ne') ha0 (sub_le_self _ (by positivity)) hrel
    rw [← eLpNorm_rpow_eq hs0 hum.restrict, lintegral_const_mul'' _ (hgm.restrict.const_mul _)]
    calc eLpNorm u s (μ.restrict (ball y R)) ^ (s : ℝ)
        ≤ (eLpNorm u p (μ.restrict (ball y R)) ^ (1 - (p : ℝ) / s) *
            eLpNorm u t (μ.restrict (ball y R)) ^ (1 - (1 - (p : ℝ) / s))) ^ (s : ℝ) := by gcongr
      _ = eLpNorm u p (μ.restrict (ball y R)) ^ ((s : ℝ) - p) *
            eLpNorm u t (μ.restrict (ball y R)) ^ (p : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp
          ring
      _ ≤ _ := by
          gcongr
          · exact hε y
          · exact h u hu y
  refine (lintegral_le_of_forall_ball (hum.eNorm.pow_const _)
    ((hgm.const_mul _).const_mul _) hR hball).trans ?_
  rw [lintegral_const_mul'' _ (hgm.const_mul _), lintegral_const_mul'' _ hgm]

/-- **Lions's vanishing lemma**: let `1 ≤ p < ∞` and let `(uₙ)` be bounded in `W^{1,p}(E; F)`. If,
for some `R > 0`, `sup_y ‖uₙ‖_{Lᵖ(B(y,R))} → 0`, then `uₙ → 0` in `Lʳ(E; F)` for every `r > p` with
`1/p - 1/n < 1/r`. -/
theorem tendsto_eLpNorm_zero_of_ball (hp : 1 ≤ p) {r : ℝ≥0} (hpr : p < r)
    (hr : (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ < (r : ℝ)⁻¹) {u : ℕ → E → F}
    (hu : ∀ n, MemWkp μ ⊤ p 1 (u n)) {M : ℝ≥0∞} (hM : M ≠ ⊤) (huM : ∀ n, eLpNorm (u n) p μ ≤ M)
    (hDM : ∀ n, eLpNorm (weakFDeriv μ ⊤ (u n)) p μ ≤ M) {R : ℝ} (hR : 0 < R)
    (h : Tendsto (fun n ↦ ⨆ y, eLpNorm (u n) p (μ.restrict (ball y R))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (u n) r μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp0' : (0 : ℝ) < p := hp0
  have hr0' : (0 : ℝ) < r := hp0.trans hpr
  have hprR : (p : ℝ) < r := hpr
  have hum (n : ℕ) : AEStronglyMeasurable (u n) μ := by
    have := (hu n).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hDm (n : ℕ) : AEStronglyMeasurable (weakFDeriv μ ⊤ (u n)) μ := by
    have := ((hu n).memLp_weakFDeriv le_rfl).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hbd (n : ℕ) : ∫⁻ x, (‖u n x‖ₑ ^ (p : ℝ) + ‖weakFDeriv μ ⊤ (u n) x‖ₑ ^ (p : ℝ)) ∂μ ≤
      M ^ (p : ℝ) + M ^ (p : ℝ) := by
    rw [lintegral_add_left' ((hum n).eNorm.pow_const _), ← eLpNorm_rpow_eq hp0.ne' (hum n),
      ← eLpNorm_rpow_eq hp0.ne' (hDm n)]
    gcongr
    · exact huM n
    · exact hDM n
  -- an exponent `t > r` which is still subcritical
  obtain ⟨t, hrt, ht⟩ : ∃ t : ℝ≥0, r < t ∧ (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ < (t : ℝ)⁻¹ := by
    obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt hr (inv_pos.2 hr0'))
    have ha0 : 0 < a := (le_max_right _ _).trans_lt ha1
    have hc : (a⁻¹.toNNReal : ℝ) = a⁻¹ := Real.coe_toNNReal _ (inv_pos.2 ha0).le
    refine ⟨a⁻¹.toNNReal, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, hc]
      exact (lt_inv_comm₀ ha0 hr0').1 ha2
    · rw [hc, inv_inv]
      exact (le_max_left _ _).trans_lt ha1
  have hrtR : (r : ℝ) < t := hrt
  have hpt : p < t := hpr.trans hrt
  have ht0' : (0 : ℝ) < t := hr0'.trans hrtR
  have hlt : (p : ℝ) / t < 1 := (div_lt_one ht0').2 (hprR.trans hrtR)
  set s : ℝ≥0 := ⟨p * (2 - p / t), mul_nonneg hp0'.le (by linarith)⟩
  have hs : (s : ℝ) = p * (2 - p / t) := rfl
  have hps : (p : ℝ) < s := by rw [hs]; nlinarith
  have hs0' : (0 : ℝ) < s := hp0'.trans hps
  have hst : (s : ℝ) < t := by
    have : (t : ℝ) - s = (t - p) ^ 2 / t := by rw [hs]; field_simp; ring
    have h2 : 0 < ((t : ℝ) - p) ^ 2 / t := div_pos (pow_pos (by linarith) 2) ht0'
    linarith
  -- convergence in `Lˢ`
  obtain ⟨C, hC, hCu⟩ := exists_lintegral_rpow_le_of_ball_le (μ := μ) (F := F) hp hpt ht hs hR
  have hlims : Tendsto (fun n ↦ eLpNorm (u n) s μ) atTop (𝓝 0) := by
    have hfin : C * (M ^ (p : ℝ) + M ^ (p : ℝ)) ≠ ⊤ := by finiteness
    have h1 : Tendsto (fun n ↦ ((⨆ y, eLpNorm (u n) p (μ.restrict (ball y R))) ^ ((s : ℝ) - p) *
        (C * (M ^ (p : ℝ) + M ^ (p : ℝ)))) ^ (1 / (s : ℝ))) atTop (𝓝 0) := by
      have h2 := (ENNReal.continuous_rpow_const (y := (s : ℝ) - p)).tendsto 0 |>.comp h
      rw [ENNReal.zero_rpow_of_pos (by linarith)] at h2
      have h3 := ENNReal.Tendsto.mul_const h2 (.inr hfin)
      rw [zero_mul] at h3
      have h4 := (ENNReal.continuous_rpow_const (y := 1 / (s : ℝ))).tendsto 0 |>.comp h3
      rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (NNReal.coe_pos.1 hs0').ne')
      ENNReal.coe_ne_top (hum n), ENNReal.coe_toReal]
    refine ENNReal.rpow_le_rpow ((hCu (u n) _ (hu n) fun y ↦
      le_iSup (fun y ↦ eLpNorm (u n) p (μ.restrict (ball y R))) y).trans ?_) (by positivity)
    gcongr
    exact hbd n
  -- interpolation
  obtain ⟨C', hC', hCt⟩ := exists_eLpNorm_le_of_subcritical (μ := μ) (F := F) hp hpt.le ht
    (M := M ^ (p : ℝ) + M ^ (p : ℝ)) (by finiteness)
  have interp (q : ℝ≥0) (hq0 : 0 < (q : ℝ)) (B : ℝ≥0∞) (hB : B ≠ ⊤)
      (hbound : ∀ n, eLpNorm (u n) q μ ≤ B) (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1)
      (hrel : (r : ℝ)⁻¹ = a * (s : ℝ)⁻¹ + (1 - a) * (q : ℝ)⁻¹) :
      Tendsto (fun n ↦ eLpNorm (u n) r μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_interpolate hum (p := s) (q := q)
      (by exact_mod_cast (NNReal.coe_pos.1 hs0').ne') (by exact_mod_cast (NNReal.coe_pos.1 hq0).ne')
      ha0 ha1 ?_ hB hbound hlims
    rw [← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := r),
      ← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_inv_of_pos hs0',
      ← ENNReal.ofReal_inv_of_pos hr0', ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by positivity)), hrel]
  have hinv {a b : ℝ} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ :=
    (inv_lt_inv₀ (ha.trans hab) ha).2 hab
  rcases le_or_gt (r : ℝ) s with hrs | hrs
  · have h1 := hinv hp0' hps
    have h2 := hinv hp0' hprR
    have h3 : (s : ℝ)⁻¹ ≤ (r : ℝ)⁻¹ := (inv_le_inv₀ hs0' hr0').2 hrs
    refine interp p hp0' M hM huM (((p : ℝ)⁻¹ - (r : ℝ)⁻¹) / ((p : ℝ)⁻¹ - (s : ℝ)⁻¹))
      (div_pos (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)) ?_
    have h4 : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ ≠ 0 := by linarith
    generalize (p : ℝ)⁻¹ = P at *
    generalize (s : ℝ)⁻¹ = Q at *
    generalize (r : ℝ)⁻¹ = W at *
    field_simp
    ring
  · have h1 := hinv hs0' hst
    have h2 := hinv hr0' hrtR
    have h3 := hinv hs0' hrs
    refine interp t ht0' C' hC' (fun n ↦ hCt (u n) (hu n) (hbd n))
      (((r : ℝ)⁻¹ - (t : ℝ)⁻¹) / ((s : ℝ)⁻¹ - (t : ℝ)⁻¹))
      (div_pos (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)) ?_
    have h4 : (s : ℝ)⁻¹ - (t : ℝ)⁻¹ ≠ 0 := by linarith
    generalize (t : ℝ)⁻¹ = P at *
    generalize (s : ℝ)⁻¹ = Q at *
    generalize (r : ℝ)⁻¹ = W at *
    field_simp
    ring

/-- **Lions's vanishing lemma**, in the terms of the concentration–compactness trichotomy: if
`(uₙ)` is bounded in `W^{1,p}(E; F)` and the measures `|uₙ|ᵖ dx` vanish, then `uₙ → 0` in
`Lʳ(E; F)` for every `r > p` with `1/p - 1/n < 1/r`. -/
theorem tendsto_eLpNorm_zero_of_isVanishing (hp : 1 ≤ p) {r : ℝ≥0} (hpr : p < r)
    (hr : (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ < (r : ℝ)⁻¹) {u : ℕ → E → F}
    (hu : ∀ n, MemWkp μ ⊤ p 1 (u n)) {M : ℝ≥0∞} (hM : M ≠ ⊤) (huM : ∀ n, eLpNorm (u n) p μ ≤ M)
    (hDM : ∀ n, eLpNorm (weakFDeriv μ ⊤ (u n)) p μ ≤ M)
    (h : IsVanishing fun n ↦ μ.withDensity fun x ↦ ‖u n x‖ₑ ^ (p : ℝ)) :
    Tendsto (fun n ↦ eLpNorm (u n) r μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp0' : (0 : ℝ) < p := hp0
  refine tendsto_eLpNorm_zero_of_ball hp hpr hr hu hM huM hDM one_pos ?_
  have h1 := (ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).tendsto 0 |>.comp (h 1)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ iSup_le fun y ↦ ?_
  have hum : AEStronglyMeasurable (u n) μ := by
    have := (hu n).aestronglyMeasurable
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hp0.ne') ENNReal.coe_ne_top
    hum.restrict, ENNReal.coe_toReal]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← withDensity_apply _ measurableSet_ball]
  exact measure_ball_le_concentrationFun _ y 1

end PDEResLib
