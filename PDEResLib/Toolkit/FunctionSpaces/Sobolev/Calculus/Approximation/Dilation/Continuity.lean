import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResLib.Toolkit.MeasureTheory.Lp.ENNRealEstimates
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Continuity of dilations in `Lᵖ(E)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `G` a real
normed space and `1 ≤ p < ∞`. For `F ∈ Lᵖ(E; G)` the dilations `F (λ ·)` converge to `F` in
`Lᵖ(E)` as `λ → 1`. This is the whole-space counterpart of
`PDEResLib.tendsto_eLpNorm_comp_homothety_sub` (`Sobolev/Calculus/Approximation/StarShaped.lean`,
on star-shaped open sets and `λ → 1⁻`), and the input of approximation by dilation.

## Main results

* `PDEResLib.tendsto_eLpNorm_comp_smul_sub_of_continuous`: the case of a continuous compactly
  supported function (dominated convergence, supports in a fixed ball).
* `PDEResLib.tendsto_eLpNorm_comp_smul_sub`: **continuity of dilations in `Lᵖ(E)`**,
  `‖F (λ ·) - F‖_{Lᵖ} → 0` as `λ → 1`, by approximation with continuous compactly supported
  functions and the scaling `‖H (λ ·)‖_{Lᵖ} = |λ|^{-n/p} ‖H‖_{Lᵖ}`.
-/

open MeasureTheory Filter Set Metric Module
open scoped Topology ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ G] [μ.IsAddHaarMeasure] in
/-- **Continuity of dilations for continuous compactly supported functions**:
`‖g (λ ·) - g‖_{Lᵖ} → 0` as `λ → 1`, `p < ∞`. -/
theorem tendsto_eLpNorm_comp_smul_sub_of_continuous [IsFiniteMeasureOnCompacts μ]
    (hp' : p ≠ ⊤) {g : E → G}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun l : ℝ ↦ eLpNorm (fun x ↦ g (l • x) - g x) p μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  -- only `1 / 2 ≤ λ` matters, and then `g (λ ·)` vanishes outside the ball of radius `2 R`
  have h0 (l : ℝ) (hl : 1 / 2 ≤ l) (x : E) (hx : x ∉ closedBall (0 : E) (2 * R)) :
      g (l • x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx <| by
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    exact mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg x])
  have hlim : Tendsto (fun l : ℝ ↦ eLpNorm (fun x ↦ g (max l (1 / 2) • x) - g x) p μ) (𝓝 1)
      (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hp' (fun l ↦ ((hg.comp
      (continuous_const_smul _)).sub hg).aestronglyMeasurable) (memLp_indicator_const p
        (measurableSet_closedBall (x := (0 : E)) (ε := 2 * R)).nullMeasurableSet (C + C)
          (Or.inr measure_closedBall_lt_top.ne)) (fun l ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ closedBall (0 : E) (2 * R)
      · simpa [hx] using (norm_sub_le _ _).trans (add_le_add (hC (max l (1 / 2) • x)) (hC x))
      · have h1 : g x = 0 := by simpa using h0 1 (by norm_num) x hx
        rw [h0 _ (le_max_right l _) x hx, h1]
        simp [hx]
    · have h : Continuous fun l : ℝ ↦ g (max l (1 / 2) • x) - g x := by fun_prop
      simpa [show max (1 : ℝ) 2⁻¹ = 1 by norm_num] using h.tendsto 1
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with l hl
  rw [max_eq_left (mem_Ioi.1 hl).le]

/-- **Continuity of dilations in `Lᵖ(E)`**: for `F ∈ Lᵖ(E; G)`, `1 ≤ p < ∞`,
`‖F (λ ·) - F‖_{Lᵖ} → 0` as `λ → 1`. -/
theorem tendsto_eLpNorm_comp_smul_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) {F : E → G}
    (hF : MemLp F p μ) :
    Tendsto (fun l : ℝ ↦ eLpNorm (fun x ↦ F (l • x) - F x) p μ) (𝓝 1) (𝓝 0) := by
  -- the scaling constant for `λ ≥ 1/2`
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ finrank ℝ E) ^ (1 / p.toReal)
  have hK : K + 1 ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hscale (l : ℝ) (hl : 1 / 2 < l) (H : E → G) (hH : AEStronglyMeasurable H μ) :
      eLpNorm (fun x ↦ H (l • x)) p μ ≤ K * eLpNorm H p μ := by
    have h := eLpNorm_comp_add_smul_le (μ := μ) 0 (by linarith) (zero_lt_one.trans_le hp).ne' hp'
      MeasurableSet.univ MeasurableSet.univ (fun x _ ↦ mem_univ _) hH.restrict
    simp only [zero_add, Measure.restrict_univ] at h
    rw [abs_of_pos (by positivity), ← inv_pow] at h
    refine h.trans ?_
    simp only [K]
    gcongr
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη, hηK⟩ := ENNReal.exists_pos_mul_lt hK hε2.ne'
  obtain ⟨f, hfc, hgf, hf, -⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le hp' hη.ne'
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_comp_smul_sub_of_continuous (μ := μ) hp' hf hfc) _ hε2,
    Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with l hl hl2
  calc eLpNorm (fun x ↦ F (l • x) - F x) p μ
      ≤ eLpNorm (fun x ↦ (F - f) (l • x)) p μ + (eLpNorm (fun x ↦ f (l • x) - f x) p μ +
          eLpNorm (fun x ↦ f x - F x) p μ) :=
        (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ (fun x ↦ f (l • x)) _).trans
          (add_le_add_right (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ f _) _)
    _ ≤ K * η + (ε / 2 + η) := by
        gcongr
        · exact (hscale l hl2 _ (hF.aestronglyMeasurable.sub hf.aestronglyMeasurable)).trans
            (by gcongr)
        · exact (eLpNorm_sub_comm f F p μ).trans_le hgf
    _ = η * (K + 1) + ε / 2 := by ring
    _ ≤ ε := (add_le_add_left hηK.le _).trans_eq (ENNReal.add_halves ε)

end PDEResLib
