import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Continuity of dilations in `Lᵖ(E)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `G` a real
normed space and `1 ≤ p < ∞`. For `F ∈ Lᵖ(E; G)` the dilations `F (λ ·)` converge to `F` in
`Lᵖ(E)` as `λ → 1`. This is the whole-space counterpart of
`PDEResLib.tendsto_eLpNorm_comp_homothety_sub` (`Sobolev/Calculus/Approximation/StarShaped.lean`,
on bounded star-shaped sets and `λ → 1⁻`), and the input of approximation by dilation.

## Main results

* `PDEResLib.tendsto_eLpNorm_comp_smul_sub_of_continuous`: the case of a continuous compactly
  supported function (uniform continuity, supports in a fixed ball).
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

omit [NormedSpace ℝ G] in
/-- **Continuity of dilations for continuous compactly supported functions**:
`‖g (λ ·) - g‖_{Lᵖ} → 0` as `λ → 1`, `p < ∞`. -/
theorem tendsto_eLpNorm_comp_smul_sub_of_continuous (hp' : p ≠ ⊤) {g : E → G}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun l : ℝ => eLpNorm (fun x => g (l • x) - g x) p μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hsuppR : tsupport g ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (by simp only [R]; linarith [le_max_left R₀ 0]))
  set S : Set E := closedBall 0 (2 * R)
  set A : ℝ≥0∞ := μ S ^ (1 / p.toReal)
  have hA : A ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal δ * A) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hA)
  obtain ⟨δ, hδε, hδ⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg)
    δ hδ
  have hη' : 0 < η / (2 * R) := by positivity
  filter_upwards [ball_mem_nhds (1 : ℝ) (lt_min hη' one_half_pos)] with l hl
  rw [mem_ball, Real.dist_eq] at hl
  have hl1 : |l - 1| < 1 / 2 := hl.trans_le (min_le_right _ _)
  have hl2 : 1 / 2 ≤ l := by linarith [neg_abs_le (l - 1)]
  have hsupp : ∀ {x}, g x ≠ 0 → x ∈ S := fun {x} hx => by
    have := mem_closedBall_zero_iff.1 (hsuppR (subset_tsupport g hx))
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hsupp' : ∀ {x}, g (l • x) ≠ 0 → x ∈ S := fun {x} hx => by
    have h1 := mem_closedBall_zero_iff.1 (hsuppR (subset_tsupport g hx))
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    refine mem_closedBall_zero_iff.2 ?_
    nlinarith [norm_nonneg x]
  refine (eLpNorm_sub_le_of_dist_bdd μ hp' isClosed_closedBall.measurableSet.nullMeasurableSet hδ.le
    (f := fun x => g (l • x)) (((hg.comp (continuous_const_smul l)).sub hg).aestronglyMeasurable) (fun x => ?_) (fun x hx => hsupp' hx) (fun x hx => hsupp hx)).trans
    hδε.le
  by_cases hx : x ∈ S
  · refine (hgη ?_).le
    rw [dist_eq_norm, show l • x - x = (l - 1) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    have hxS := mem_closedBall_zero_iff.1 hx
    calc |l - 1| * ‖x‖ ≤ |l - 1| * (2 * R) := by gcongr
      _ < η / (2 * R) * (2 * R) := by gcongr; exact hl.trans_le (min_le_left _ _)
      _ = η := by field_simp
  · have h1 : g (l • x) = 0 := by_contra fun h => hx (hsupp' h)
    have h2 : g x = 0 := by_contra fun h => hx (hsupp h)
    rw [h1, h2, dist_self]
    exact hδ.le

/-- **Continuity of dilations in `Lᵖ(E)`**: for `F ∈ Lᵖ(E; G)`, `1 ≤ p < ∞`,
`‖F (λ ·) - F‖_{Lᵖ} → 0` as `λ → 1`. -/
theorem tendsto_eLpNorm_comp_smul_sub (hp : 1 ≤ p) (hp' : p ≠ ⊤) {F : E → G}
    (hF : MemLp F p μ) :
    Tendsto (fun l : ℝ => eLpNorm (fun x => F (l • x) - F x) p μ) (𝓝 1) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- the scaling constant for `λ ≥ 1/2`
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ finrank ℝ E) ^ (1 / p.toReal)
  have hK1 : 1 ≤ K := ENNReal.one_le_rpow (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ one_le_two))
    (one_div_pos.2 (ENNReal.toReal_pos hp0 hp'))
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK1).ne'
  have hscale : ∀ l : ℝ, 1 / 2 ≤ l → ∀ H : E → G, AEStronglyMeasurable H μ → eLpNorm (fun x => H (l • x)) p μ ≤
      K * eLpNorm H p μ := fun l hl H hm => by
    have hl0 : l ≠ 0 := by linarith
    have h := eLpNorm_comp_add_smul_le (μ := μ) 0 hl0 hp0 hp' MeasurableSet.univ
      MeasurableSet.univ (fun x _ => mem_univ _) H
    simp only [zero_add, Measure.restrict_univ] at h
    have hcomp : AEStronglyMeasurable (fun x => H (l • x)) μ :=
      hm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul μ hl0)
    rw [eLpNormWithoutMeasurability_eq hcomp, eLpNormWithoutMeasurability_eq hm] at h
    refine h.trans (mul_le_mul_left ?_ _)
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    rw [abs_of_pos (by positivity), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [inv_le_comm₀ (by positivity) two_pos]; linarith) _
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  have hεK : ε / 3 / K ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne', hKt]
  obtain ⟨f, hfc, hgf, hf, -⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le hp' hεK
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_comp_smul_sub_of_continuous (μ := μ) hp' hf hfc) (ε / 3)
    (pos_iff_ne_zero.2 hε3), ball_mem_nhds (1 : ℝ) one_half_pos] with l hl hl'
  rw [mem_ball, Real.dist_eq] at hl'
  have hl2 : 1 / 2 ≤ l := by linarith [neg_abs_le (l - 1)]
  have hl0 : l ≠ 0 := by linarith
  have hgf' : AEStronglyMeasurable (F - f) μ := hF.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have h1 : eLpNorm (fun x => F (l • x) - f (l • x)) p μ ≤ ε / 3 := by
    refine (hscale l hl2 (F - f) hgf').trans ?_
    calc K * eLpNorm (F - f) p μ ≤ K * (ε / 3 / K) := by gcongr
      _ = ε / 3 := ENNReal.mul_div_cancel hK0 hKt
  have h3 : eLpNorm (fun x => f x - F x) p μ ≤ ε / 3 := by
    rw [show (fun x => f x - F x) = f - F from rfl, eLpNorm_sub_comm]
    exact hgf.trans (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le hK1))
  have hsplit : (fun x => F (l • x) - F x) = (fun x => F (l • x) - f (l • x)) +
      (fun x => f (l • x) - f x) + fun x => f x - F x := by
    funext x; simp only [Pi.add_apply]; abel
  rw [hsplit]
  calc
    _ ≤ eLpNorm ((fun x => F (l • x) - f (l • x)) + fun x => f (l • x) - f x) p μ
        + eLpNorm (fun x => f x - F x) p μ := eLpNorm_add_le hp
    _ ≤ (ε / 3 + ε / 3) + ε / 3 :=
      add_le_add ((eLpNorm_add_le hp).trans (add_le_add h1 hl)) h3
    _ = ε := ENNReal.add_thirds ε

end PDEResLib
