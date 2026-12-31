import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.PDE.WeakLimits.Concentration.CriticalSpace

/-!
# Normalisation of the concentration of a measure

The norms in the critical Sobolev inequality are invariant under translations and under the
dilations `u ↦ r^{n/q} u(r ·)`. They can be used to normalise a function so that no unit ball
carries more than a given part of the mass of `|u|^q`, while the unit ball at the origin carries at
least this part.

## Main results

* `PDEResLib.exists_closedBall_le_measure`: for a finite measure without atoms and `0 < c < ρ(E)`,
  there are `y` and `r > 0` with `ρ(closedBall y r) ≥ c` and `ρ(ball z r) ≤ c` for all `z`.
* `PDEResLib.MemD1.exists_rescale`: the invariance of the norms.
* `PDEResLib.MemD1.exists_normalized`: the normalised function.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Module
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The concentration radius**: for a finite measure `ρ` without atoms and `0 < c < ρ(E)` there
are a centre `y` and a radius `r > 0` such that the closed ball of radius `r` about `y` has mass at
least `c`, while no open ball of radius `r` has mass larger than `c`. -/
theorem exists_closedBall_le_measure {ρ : Measure E} [IsFiniteMeasure ρ]
    (hρ : ∀ x, ρ {x} = 0) {c : ℝ≥0∞} (hc0 : 0 < c) (hc : c < ρ univ) :
    ∃ (y : E) (r : ℝ), 0 < r ∧ c ≤ ρ (closedBall y r) ∧ ∀ z, ρ (ball z r) ≤ c := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  set A : Set ℝ := {r | 0 < r ∧ ∃ y, c < ρ (ball y r)} with hA
  have hmono : Monotone fun k : ℕ ↦ ball (0 : E) k := fun i j hij ↦
    ball_subset_ball (by exact_mod_cast hij)
  have hAne : A.Nonempty := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ρ) hmono
    rw [iUnion_ball_nat] at h1
    obtain ⟨k, hk, hk0⟩ := ((h1.eventually (lt_mem_nhds hc)).and (eventually_gt_atTop 0)).exists
    exact ⟨k, by exact_mod_cast hk0, 0, hk⟩
  have hAb : BddBelow A := ⟨0, fun r hr ↦ hr.1.le⟩
  set r := sInf A with hr
  have hr0 : 0 ≤ r := le_csInf hAne fun s hs ↦ hs.1.le
  -- a closed ball with at least the mass `c`
  obtain ⟨y, hy⟩ : ∃ y, c ≤ ρ (closedBall y r) := by
    obtain ⟨s, -, hs, hsA⟩ := exists_seq_tendsto_sInf hAne hAb
    choose hs0 y hy using hsA
    -- the centres are bounded
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ρ (ball (0 : E) k)ᶜ < c := by
      have h1 := tendsto_measure_iInter_atTop (μ := ρ) (s := fun k : ℕ ↦ (ball (0 : E) k)ᶜ)
        (fun k ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun i j hij ↦ compl_subset_compl.2 (hmono hij)) ⟨0, measure_ne_top _ _⟩
      rw [← compl_iUnion, iUnion_ball_nat, compl_univ, measure_empty] at h1
      exact (h1.eventually (gt_mem_nhds hc0)).exists
    obtain ⟨R, hR⟩ := hs.bddAbove_range
    have hyb (n : ℕ) : y n ∈ closedBall (0 : E) (k + R) := by
      have h1 : ¬ ball (y n) (s n) ⊆ (ball (0 : E) k)ᶜ := fun h ↦
        ((hy n).trans_le (measure_mono h)).not_gt hk
      obtain ⟨x, hx, hx'⟩ := not_subset.1 h1
      rw [mem_compl_iff, not_not, mem_ball_zero_iff] at hx'
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_closedBall_zero_iff]
      have h2 : s n ≤ R := hR ⟨n, rfl⟩
      have h3 : ‖y n‖ ≤ ‖x‖ + ‖x - y n‖ := by
        have := norm_sub_le x (x - y n)
        rwa [sub_sub_cancel] at this
      linarith
    obtain ⟨y₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) (k + R)).tendsto_subseq hyb
    refine ⟨y₀, ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact (μ := ρ)
      (isCompact_closedBall y₀ r)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [cthickening_closedBall hδ.le hr0]
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hlim (δ / 2) (by positivity)).and
      ((hs.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (by linarith : r < r + δ / 2)))).exists
    refine (hy (φ n)).le.trans (measure_mono fun x hx ↦ ?_)
    rw [mem_ball] at hx
    rw [mem_closedBall]
    simp only [Function.comp_apply] at hn1 hn2
    linarith [dist_triangle x (y (φ n)) y₀]
  refine ⟨y, r, hr0.lt_of_ne fun h ↦ ?_, hy, fun z ↦ ?_⟩
  · rw [← h, closedBall_zero, hρ] at hy
    exact hc0.not_ge hy
  · by_contra! h
    obtain ⟨K, hKs, hK, hKc⟩ := isOpen_ball.exists_lt_isCompact h
    obtain ⟨t, htr, hKt⟩ := exists_lt_subset_ball hK.isClosed hKs
    have ht0 : 0 < t := by
      by_contra! ht0
      rw [ball_eq_empty.2 ht0, subset_empty_iff] at hKt
      rw [hKt, measure_empty] at hKc
      exact not_lt_zero hKc
    exact htr.not_ge (csInf_le hAb ⟨ht0, z, hKc.trans_le (measure_mono hKt)⟩)

variable {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {p q : ℝ≥0}

/-- Integrals under `x ↦ r x + y`, for arbitrary functions with values in `[0, ∞]`. -/
theorem lintegral_comp_smul_add (h : E → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (y : E) :
    ∫⁻ x, h (r • x + y) ∂μ = ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) * ∫⁻ x, h x ∂μ := by
  have h1 := lintegral_map_equiv (μ := μ) (fun x ↦ h (x + y))
    (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have h2 : Measure.map (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv μ =
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • μ := by
    have h3 := Measure.map_addHaar_smul μ hr.ne'
    rw [abs_of_pos (by positivity)] at h3
    exact h3
  rw [h2, lintegral_smul_measure, lintegral_add_right_eq_self] at h1
  exact h1.symm

/-- **Invariance of the norms under scaling**: if `1/q = 1/p - 1/n`, then for `r > 0` and `y ∈ E`
the function `v(x) = r^{n/q} u(r x + y)` has the same norms `‖v‖_{L^q}` and `‖Dv‖_{Lᵖ}` as `u`, and
the measures `|v|^q dx` and `|u|^q dx` correspond under `x ↦ r x + y`. -/
theorem MemD1.exists_rescale (hp : 1 ≤ p) (hq0 : 0 < q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {u : E → F} (hu : MemD1 μ p q u) (y : E) {r : ℝ}
    (hr : 0 < r) : ∃ v : E → F, MemD1 μ p q v ∧ eLpNorm v q μ = eLpNorm u q μ ∧
      eLpNorm (weakFDeriv μ ⊤ v) p μ = eLpNorm (weakFDeriv μ ⊤ u) p μ ∧
      ∀ A, MeasurableSet A → ∫⁻ x in (fun x ↦ r • x + y) ⁻¹' A, ‖v x‖ₑ ^ (q : ℝ) ∂μ =
        ∫⁻ x in A, ‖u x‖ₑ ^ (q : ℝ) ∂μ := by
  have hp0 : (0 : ℝ) < p := one_pos.trans_le hp
  have hq0' : (0 : ℝ) < q := hq0
  have hp0' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hp).ne'
  have hq0'' : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq0.ne'
  set n : ℕ := finrank ℝ E
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := r ^ ((n : ℝ) / q) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hr _
  set v : E → F := a • fun x ↦ u (r • x + y)
  set Dv : E → E →L[ℝ] F := a • fun x ↦ r • weakFDeriv μ ⊤ u (r • x + y)
  have hvD : HasWeakFDeriv μ ⊤ v Dv :=
    ((hu.hasWeakFDeriv.comp_add_right y).comp_smul hr.ne').const_smul a
  -- measurability
  have hTm : Measurable fun x : E ↦ r • x + y := (measurable_const_smul r).add_const y
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ r • x + y) μ μ := by
    refine (measurePreserving_add_right μ y).quasiMeasurePreserving.comp
      ⟨(measurable_const_smul r).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul μ hr.ne']
    exact Measure.smul_absolutelyContinuous
  have hvm : AEStronglyMeasurable v μ :=
    (hu.memLp.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul a
  have hDvm : AEStronglyMeasurable Dv μ :=
    ((hu.memLp_weakFDeriv.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul
      r).const_smul a
  -- the integrals
  have hc1 : ENNReal.ofReal a ^ (q : ℝ) * ENNReal.ofReal ((r ^ n)⁻¹) = 1 := by
    rw [ENNReal.ofReal_rpow_of_nonneg ha0.le hq0'.le, ← ENNReal.ofReal_mul (by positivity), ha,
      ← Real.rpow_mul hr.le, div_mul_cancel₀ _ hq0'.ne', Real.rpow_natCast,
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hc2 : ENNReal.ofReal (a * r) ^ (p : ℝ) * ENNReal.ofReal ((r ^ n)⁻¹) = 1 := by
    have h1 : ((n : ℝ) / q + 1) * p = n := by
      rw [div_eq_mul_inv, hq]
      push_cast
      field_simp
      ring
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← ENNReal.ofReal_mul (by positivity),
      ha, ← Real.rpow_add_one hr.ne', ← Real.rpow_mul hr.le, h1, Real.rpow_natCast,
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hint (A : Set E) (hA : MeasurableSet A) :
      ∫⁻ x in (fun x ↦ r • x + y) ⁻¹' A, ‖v x‖ₑ ^ (q : ℝ) ∂μ = ∫⁻ x in A, ‖u x‖ₑ ^ (q : ℝ) ∂μ := by
    have hpre : MeasurableSet ((fun x ↦ r • x + y) ⁻¹' A) := hTm hA
    have e (x : E) : ((fun x ↦ r • x + y) ⁻¹' A).indicator (fun x ↦ ‖v x‖ₑ ^ (q : ℝ)) x =
        ENNReal.ofReal a ^ (q : ℝ) * A.indicator (fun x ↦ ‖u x‖ₑ ^ (q : ℝ)) (r • x + y) := by
      by_cases hx : r • x + y ∈ A
      · rw [indicator_of_mem (by exact hx), indicator_of_mem hx]
        change ‖a • u (r • x + y)‖ₑ ^ (q : ℝ) = _
        rw [eNorm_smul, Real.eNorm_eq_ofReal ha0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0'.le]
      · rw [indicator_of_notMem (by exact hx), indicator_of_notMem hx, mul_zero]
    rw [← lintegral_indicator hpre, ← lintegral_indicator hA, lintegral_congr e,
      lintegral_const_mul' _ _ (by finiteness), lintegral_comp_smul_add _ hr y, ← mul_assoc, hc1,
      one_mul]
  have hvq : eLpNorm v q μ = eLpNorm u q μ := by
    have h1 := hint univ .univ
    rw [preimage_univ, Measure.restrict_univ] at h1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0'' ENNReal.coe_ne_top hvm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0'' ENNReal.coe_ne_top
        hu.memLp.aestronglyMeasurable, ENNReal.coe_toReal, h1]
  have hDvp : eLpNorm Dv p μ = eLpNorm (weakFDeriv μ ⊤ u) p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' ENNReal.coe_ne_top hDvm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' ENNReal.coe_ne_top
        hu.memLp_weakFDeriv.aestronglyMeasurable, ENNReal.coe_toReal]
    congr 1
    have e (x : E) : ‖Dv x‖ₑ ^ (p : ℝ) = ENNReal.ofReal (a * r) ^ (p : ℝ) *
        ‖weakFDeriv μ ⊤ u (r • x + y)‖ₑ ^ (p : ℝ) := by
      change ‖a • r • weakFDeriv μ ⊤ u (r • x + y)‖ₑ ^ (p : ℝ) = _
      rw [smul_smul, eNorm_smul, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_congr e, lintegral_const_mul' _ _ (by finiteness),
      lintegral_comp_smul_add (fun x ↦ ‖weakFDeriv μ ⊤ u x‖ₑ ^ (p : ℝ)) hr y, ← mul_assoc, hc2,
      one_mul]
  refine ⟨v, ⟨(memLp_iff_eLpNorm_of_ne_zero hq0'').2 ?_, Dv, hvD,
    (memLp_iff_eLpNorm_of_ne_zero hp0').2 ?_⟩, hvq, ?_, hint⟩
  · rw [hvq]
    exact hu.memLp.eLpNorm_lt_top
  · rw [hDvp]
    exact hu.memLp_weakFDeriv.eLpNorm_lt_top
  · have h1 := hvD.weakFDeriv_ae_eq
    rw [Opens.coe_top, Measure.restrict_univ] at h1
    rw [eLpNorm_congr_ae h1, hDvp]

/-- **Normalisation**: every `u ∈ D^{1,p}` with `∫ |u|^q > c > 0` can be rescaled to a function `v`
with the same norms such that `∫_{|x| ≤ 1} |v|^q ≥ c` and `∫_{B(z,1)} |v|^q ≤ c` for all `z`. -/
theorem MemD1.exists_normalized (hp : 1 ≤ p) (hq0 : 0 < q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {u : E → F} (hu : MemD1 μ p q u) {c : ℝ≥0∞}
    (hc0 : 0 < c) (hc : c < ∫⁻ x, ‖u x‖ₑ ^ (q : ℝ) ∂μ) :
    ∃ v : E → F, MemD1 μ p q v ∧ eLpNorm v q μ = eLpNorm u q μ ∧
      eLpNorm (weakFDeriv μ ⊤ v) p μ = eLpNorm (weakFDeriv μ ⊤ u) p μ ∧
      c ≤ ∫⁻ x in closedBall 0 1, ‖v x‖ₑ ^ (q : ℝ) ∂μ ∧
      ∀ z, ∫⁻ x in ball z 1, ‖v x‖ₑ ^ (q : ℝ) ∂μ ≤ c := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  have hq0' : (0 : ℝ) < q := hq0
  set ρ := μ.withDensity fun x ↦ ‖u x‖ₑ ^ (q : ℝ)
  have hfin : ∫⁻ x, ‖u x‖ₑ ^ (q : ℝ) ∂μ ≠ ⊤ := by
    have h1 := hu.memLp.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hq0.ne') ENNReal.coe_ne_top
      hu.memLp.aestronglyMeasurable, ENNReal.coe_toReal] at h1
    exact fun h ↦ h1 (by rw [h, ENNReal.top_rpow_of_pos (by positivity)])
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hfin
  obtain ⟨y, r, hr, hy, hz⟩ := exists_closedBall_le_measure (ρ := ρ)
    (fun x ↦ withDensity_absolutelyContinuous μ _ (measure_singleton x)) hc0
    (by rwa [withDensity_apply _ .univ, Measure.restrict_univ])
  obtain ⟨v, hv, h1, h2, h3⟩ := hu.exists_rescale hp hq0 hn hq y hr
  refine ⟨v, hv, h1, h2, ?_, fun z ↦ ?_⟩
  · have e : closedBall (0 : E) 1 = (fun x ↦ r • x + y) ⁻¹' closedBall y r := by
      ext x
      rw [mem_closedBall_zero_iff, mem_preimage, mem_closedBall, dist_eq_norm,
        add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le, mul_le_iff_le_one_right hr]
    rw [e, h3 _ measurableSet_closedBall, ← withDensity_apply _ measurableSet_closedBall]
    exact hy
  · have e : ball z 1 = (fun x ↦ r • x + y) ⁻¹' ball (r • z + y) r := by
      ext x
      rw [mem_preimage, mem_ball, mem_ball, dist_add_right, dist_smul₀, Real.norm_of_nonneg hr.le,
        mul_lt_iff_lt_one_right hr]
    rw [e, h3 _ measurableSet_ball, ← withDensity_apply _ measurableSet_ball]
    exact hz _

end PDEResLib
