import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# De Giorgi's isoperimetric inequality

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`. For a ball
`B = B(x₀, r)`, `u ∈ W^{1,q}(B)` real-valued, `q ≥ 1`, and levels `k < h` with
`μ({u ≤ k} ∩ B) > 0` (Ladyzhenskaya–Ural'tseva, Ch. II, Lemma 3.5; De Giorgi):

`(h - k) μ({u ≥ h} ∩ B) μ({u ≤ k} ∩ B)^{1 - 1/n} ≤ C rⁿ ∫_{B ∩ {k < u < h}} |Du|`,

with `C = C(E, μ)`.

## Main results

* `PDEResLib.exists_isoperimetric`: the inequality on balls.
* `PDEResLib.exists_isoperimetric_of_subset`: the same for `u ∈ W^{1,q}(Ω)` on a ball contained in
  `Ω`, with the weak differential on `Ω`.

Proof: Poincaré for functions vanishing on a set of positive measure
(`PDEResLib.exists_eLpNorm_le_of_ae_eq_zero`, `p = 1`) applied to the double truncation
`w = min((u - k)⁺, h - k)` (`MemWkp.min_max_sub_const_of_measure_ne_top`), which vanishes on
`{u ≤ k}`, equals `h - k` on `{u ≥ h}` and has gradient `1_{k < u < h} Du`
(`MemWkp.weakFDeriv_min_max_sub_const`). The level sets are those of an a.e.-equal measurable
representative (`PDEResLib.exists_isoperimetric_of_measurable`).
-/

open MeasureTheory Set Metric Module Filter TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- De Giorgi's isoperimetric inequality for a measurable `u`. -/
theorem exists_isoperimetric_of_measurable (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ u : E → ℝ,
      Measurable u → MemWkp μ ⟨ball x₀ r, isOpen_ball⟩ q 1 u → ∀ k h : ℝ, k < h →
      μ {y | y ∈ ball x₀ r ∧ u y ≤ k} ≠ 0 →
        ENNReal.ofReal (h - k) * μ {y | y ∈ ball x₀ r ∧ h ≤ u y} *
            μ {y | y ∈ ball x₀ r ∧ u y ≤ k} ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (C * r ^ finrank ℝ E) *
            ∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h},
              ‖weakFDeriv μ ⟨ball x₀ r, isOpen_ball⟩ u y‖ₑ ∂μ := by
  set n := finrank ℝ E
  obtain ⟨C₀, hC₀, hP⟩ := exists_eLpNorm_le_of_ae_eq_zero μ ℝ hn
  refine ⟨C₀ * 2 ^ n, by positivity, fun x₀ r hr q hq u hum hu k h hkh hZ => ?_⟩
  set B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hBm : MeasurableSet (B : Set E) := measurableSet_ball
  have hBt : μ B ≠ ∞ := measure_ball_lt_top.ne
  have hu1 : MemWkp μ B 1 1 u := hu.mono_exponent hq hBt
  set w : E → ℝ := fun x => min (max (u x - k) 0) (h - k)
  have hw : MemWkp μ B 1 1 w := hu1.min_max_sub_const_of_measure_ne_top hBt k h
  set Z := {y | y ∈ ball x₀ r ∧ u y ≤ k}
  have hZm : MeasurableSet Z := measurableSet_ball.inter (measurableSet_le hum measurable_const)
  have hZB : Z ⊆ B := fun y hy => hy.1
  have hZt : μ Z ≠ ∞ := ne_top_of_le_ne_top hBt (measure_mono hZB)
  have hw0 : ∀ᵐ x ∂μ.restrict Z, w x = 0 := ae_restrict_of_forall_mem hZm fun x hx => by
    simp only [w, max_eq_right (sub_nonpos.2 hx.2)]
    exact min_eq_left (sub_nonneg.2 hkh.le)
  have hdiam : ∀ x ∈ (B : Set E), ∀ y ∈ (B : Set E), ‖x - y‖ ≤ 2 * r := fun x hx y hy => by
    have hx' : ‖x - x₀‖ < r := by rw [← dist_eq_norm]; exact hx
    have hy' : ‖y - x₀‖ < r := by rw [← dist_eq_norm]; exact hy
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hPw := hP B (convex_ball x₀ r) (2 * r) hdiam Z hZB hZ 1 le_rfl w hw hw0
  -- lower bound for `‖w‖_{L¹(B)}`
  have hlow : ENNReal.ofReal (h - k) * μ {y | y ∈ ball x₀ r ∧ h ≤ u y} ≤
      eLpNorm w 1 (μ.restrict B) := by
    set A' := {y | h ≤ u y}
    have hA'm : MeasurableSet A' := measurableSet_le measurable_const hum
    rw [eLpNorm_one_eq_lintegral_eNorm hw.aestronglyMeasurable]
    calc ENNReal.ofReal (h - k) * μ {y | y ∈ ball x₀ r ∧ h ≤ u y}
        = ∫⁻ x in B, A'.indicator (fun _ => ENNReal.ofReal (h - k)) x ∂μ := by
          rw [lintegral_indicator_const hA'm, Measure.restrict_apply hA'm]
          congr 2
          ext y; simp only [mem_setOf_eq, mem_inter_iff, A']; exact and_comm
      _ ≤ ∫⁻ x in B, ‖w x‖ₑ ∂μ := lintegral_mono fun x => by
          by_cases hx : x ∈ A'
          · rw [indicator_of_mem hx]
            have hx' : h ≤ u x := hx
            have : w x = h - k := by
              simp only [w, max_eq_left (by linarith : (0 : ℝ) ≤ u x - k)]
              exact min_eq_right (by linarith)
            rw [this, Real.enorm_of_nonneg (by linarith)]
          · rw [indicator_of_notMem hx]; exact bot_le
  -- the gradient of `w`
  have hDw : eLpNorm (weakFDeriv μ B w) 1 (μ.restrict B) =
      ∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h}, ‖weakFDeriv μ B u y‖ₑ ∂μ := by
    have hTm : MeasurableSet {y | k < u y ∧ u y < h} :=
      (measurableSet_lt measurable_const hum).inter (measurableSet_lt hum measurable_const)
    rw [eLpNorm_one_eq_lintegral_eNorm (hw.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
      lintegral_congr_ae ((MemWkp.weakFDeriv_min_max_sub_const hu1 k h).mono fun x hx =>
        (show ‖weakFDeriv μ B w x‖ₑ = {y | k < u y ∧ u y < h}.indicator
          (fun y => ‖weakFDeriv μ B u y‖ₑ) x by
          rw [hx]; by_cases hy : x ∈ {y | k < u y ∧ u y < h} <;>
            simp [indicator, hy, ← ofReal_norm])),
      lintegral_indicator hTm, Measure.restrict_restrict hTm, inter_comm]
    rfl
  rw [hDw] at hPw
  -- combining
  have hZ1 : μ Z ^ (-(1 - 1 / (n : ℝ))) * μ Z ^ (1 - 1 / (n : ℝ)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hZ hZt, neg_add_cancel, ENNReal.rpow_zero]
  calc ENNReal.ofReal (h - k) * μ {y | y ∈ ball x₀ r ∧ h ≤ u y} * μ Z ^ (1 - 1 / (n : ℝ))
      ≤ ENNReal.ofReal (C₀ * (2 * r) ^ n) * μ Z ^ (-(1 - 1 / (n : ℝ))) *
          (∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h}, ‖weakFDeriv μ B u y‖ₑ ∂μ) *
          μ Z ^ (1 - 1 / (n : ℝ)) := mul_le_mul_left (hlow.trans hPw) _
    _ = ENNReal.ofReal (C₀ * (2 * r) ^ n) *
          (μ Z ^ (-(1 - 1 / (n : ℝ))) * μ Z ^ (1 - 1 / (n : ℝ))) *
          ∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h}, ‖weakFDeriv μ B u y‖ₑ ∂μ := by ring
    _ = _ := by rw [hZ1, mul_one, mul_pow]; congr 2; ring

/-- **De Giorgi's isoperimetric inequality** (Ladyzhenskaya–Ural'tseva, Ch. II, Lemma 3.5): there
is `C = C(E, μ) > 0` such that for every ball `B = B(x₀, r)`, `q ≥ 1`, `u ∈ W^{1,q}(B)` and `k < h`
with `μ({u ≤ k} ∩ B) > 0`,
`(h - k) μ({u ≥ h} ∩ B) μ({u ≤ k} ∩ B)^{1 - 1/n} ≤ C rⁿ ∫_{B ∩ {k < u < h}} |Du|`. -/
theorem exists_isoperimetric (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ u : E → ℝ,
      MemWkp μ ⟨ball x₀ r, isOpen_ball⟩ q 1 u → ∀ k h : ℝ, k < h →
      μ {y | y ∈ ball x₀ r ∧ u y ≤ k} ≠ 0 →
        ENNReal.ofReal (h - k) * μ {y | y ∈ ball x₀ r ∧ h ≤ u y} *
            μ {y | y ∈ ball x₀ r ∧ u y ≤ k} ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (C * r ^ finrank ℝ E) *
            ∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h},
              ‖weakFDeriv μ ⟨ball x₀ r, isOpen_ball⟩ u y‖ₑ ∂μ := by
  obtain ⟨C, hC, hI⟩ := exists_isoperimetric_of_measurable μ hn
  refine ⟨C, hC, fun x₀ r hr q hq u hu k h hkh hZ => ?_⟩
  set B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  -- a measurable representative `v` of `u` on `B`
  set v := hu.memLp.aestronglyMeasurable.mk u
  have hv : Measurable v := hu.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[μ.restrict B] v := hu.memLp.aestronglyMeasurable.ae_eq_mk
  have huv' : ∀ᵐ y ∂μ, y ∈ ball x₀ r → u y = v y := (ae_restrict_iff' measurableSet_ball).1 huv
  have hset : ∀ P : ℝ → Prop, ({y | y ∈ ball x₀ r ∧ P (u y)} : Set E) =ᵐ[μ]
      ({y | y ∈ ball x₀ r ∧ P (v y)} : Set E) := fun P => huv'.mono fun y hy => by
    change (y ∈ ball x₀ r ∧ P (u y)) ↔ (y ∈ ball x₀ r ∧ P (v y))
    by_cases hyB : y ∈ ball x₀ r
    · rw [hy hyB]
    · simp [hyB]
  have hset' : (ball x₀ r ∩ {y | k < u y ∧ u y < h} : Set E) =ᵐ[μ]
      (ball x₀ r ∩ {y | k < v y ∧ v y < h} : Set E) := hset fun t => k < t ∧ t < h
  have hD : weakFDeriv μ B u =ᵐ[μ.restrict B] weakFDeriv μ B v := weakFDeriv_congr_ae huv
  have hI' := hI x₀ r hr q hq v hv (hu.congr_ae huv) k h hkh (by
    rwa [← measure_congr (hset fun t => t ≤ k)])
  rw [← measure_congr (hset fun t => t ≤ k), ← measure_congr (hset fun t => h ≤ t),
    Measure.restrict_congr_set hset'.symm] at hI'
  refine hI'.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
  exact hD.mono fun y hy => by simp only; rw [← hy]

/-- **De Giorgi's isoperimetric inequality on a ball inside `Ω`**: the same inequality for
`u ∈ W^{1,q}(Ω)` and every ball `B(x₀, r) ⊆ Ω`, with the weak differential of `u` on `Ω`. -/
theorem exists_isoperimetric_of_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ (Ω : Opens E), ball x₀ r ⊆ Ω →
      ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ u : E → ℝ, MemWkp μ Ω q 1 u → ∀ k h : ℝ, k < h →
      μ (ball x₀ r ∩ {y | u y ≤ k}) ≠ 0 →
        ENNReal.ofReal (h - k) * μ (ball x₀ r ∩ {y | h ≤ u y}) *
            μ (ball x₀ r ∩ {y | u y ≤ k}) ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
          ENNReal.ofReal (C * r ^ finrank ℝ E) *
            ∫⁻ y in ball x₀ r ∩ {y | k < u y ∧ u y < h}, ‖weakFDeriv μ Ω u y‖ₑ ∂μ := by
  obtain ⟨C, hC, hI⟩ := exists_isoperimetric μ hn
  refine ⟨C, hC, fun x₀ r hr Ω hBΩ q hq u hu k h hkh hZ => ?_⟩
  set B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have hBΩ' : B ≤ Ω := hBΩ
  have hI' := hI x₀ r hr q hq u (hu.mono_set hBΩ') k h hkh hZ
  refine hI'.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
  have h1 := hu.weakIteratedFDeriv_mono_set_ae_eq hBΩ' le_rfl (j := 1)
  exact h1.mono fun y hy => by simp only [weakFDeriv]; rw [hy]

end PDEResLib
