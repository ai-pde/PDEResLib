import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Simultaneous approximation in two weighted Lebesgue norms
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace PDEResLib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- **Approximation in several weighted norms**: an `L²` function `F` which vanishes outside a
compact set has approximations by test functions `G` such that `w₁ (F - G)` is small in `L¹` and
`w₂ (F - G)` is small in `L²`, for continuous weights `w₁`, `w₂`. Both bounds come from
`w (F - χ g) = (w χ) (F - g)` for a cutoff `χ` and Hölder's inequality. -/
private theorem exists_schwartz_eLpNorm_mul_sub_lt {w₁ w₂ F : E → ℝ} (hw₁ : Continuous w₁)
    (hw₂ : Continuous w₂) (hF : MemLp F 2 μ) {B : Set E} (hB : IsCompact B)
    (hFB : ∀ x ∉ B, F x = 0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ G : 𝓢(E, ℝ), HasCompactSupport G ∧ eLpNorm (fun x ↦ w₁ x * (F x - G x)) 1 μ < η ∧
      eLpNorm (fun x ↦ w₂ x * (F x - G x)) 2 μ < η := by
  obtain ⟨χ, hc, hcc, -, hc1, -⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hB isOpen_univ (subset_univ B)
  have hm {w : E → ℝ} (hw : Continuous w) (q : ℝ≥0∞) : MemLp (w * χ) q μ :=
    (hw.mul hc.continuous).memLp_of_hasCompactSupport hcc.mul_left
  have hlim {w : E → ℝ} (hw : Continuous w) (q : ℝ≥0∞) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, eLpNorm (w * χ) q μ * ENNReal.ofReal δ < η := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
      (.inr (hm hw q).eLpNorm_ne_top)
    rw [ENNReal.ofReal_zero, mul_zero] at h
    exact (h.eventually_lt_const hη).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := (((hlim hw₁ 2).and (hlim hw₂ ⊤)).and self_mem_nhdsWithin).exists
  obtain ⟨g, -, hg, hgF⟩ := hF.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
  have key {w : E → ℝ} (hw : Continuous w) (p q : ℝ≥0∞) [q.HolderTriple 2 p] :
      eLpNorm (fun x ↦ w x * (F x - χ x * g x)) p μ ≤
        eLpNorm (w * χ) q μ * ENNReal.ofReal δ := by
    have he : (fun x ↦ w x * (F x - χ x * g x)) = (w * χ) • (F - g) := by
      funext x
      have : χ x * F x = F x := by
        by_cases hx : x ∈ B
        · rw [hc1 hx, Pi.one_apply, one_mul]
        · rw [hFB x hx, mul_zero]
      simp only [Pi.smul_apply', Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination -(w x * this)
    rw [he]
    refine (eLpNorm_smul_le_mul_eLpNorm (p := q) (q := 2) (r := p)
      (hm hw q).aestronglyMeasurable
      (hF.aestronglyMeasurable.sub hg.continuous.aestronglyMeasurable)).trans ?_
    gcongr
  exact ⟨(hcc.mul_right (f' := g)).toSchwartzMap (hc.mul hg), hcc.mul_right,
    (key hw₁ 1 2).trans_lt h1, (key hw₂ 2 ⊤).trans_lt h2⟩

/-- A real function with a weighted L¹ and a weighted L² norm can be approximated by the
same smooth compactly supported function in both norms. The weights are continuous,
and the L² weight is everywhere positive. -/
theorem exists_schwartz_weighted_one_two_sub_lt
    (w₁ w₂ : E → ℝ) (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₂pos : ∀ x, 0 < w₂ x)
    (f : E → ℝ) (hf : AEStronglyMeasurable f μ)
    (h₁ : MemLp (fun x ↦ w₁ x * f x) 1 μ) (h₂ : MemLp (fun x ↦ w₂ x * f x) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E, ℝ), HasCompactSupport g ∧
      eLpNorm (fun x ↦ w₁ x * (f x - g x)) 1 μ < ENNReal.ofReal ε ∧
      eLpNorm (fun x ↦ w₂ x * (f x - g x)) 2 μ < ENNReal.ofReal ε := by
  have hη : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn₁, hn₂⟩ :=
    (((tendsto_eLpNorm_indicator_le_norm h₁ (by norm_num)).eventually_lt_const hη).and
      ((tendsto_eLpNorm_indicator_le_norm h₂ (by norm_num)).eventually_lt_const hη)).exists
  set B := closedBall (0 : E) ((n : ℝ) + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn
    (hw₂.inv₀ fun x ↦ (hw₂pos x).ne').continuousOn
  have hF : MemLp (B.indicator f) 2 μ := by
    refine (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).2
      ((h₂.restrict B).of_le_mul hf.restrict (c := M)
        (ae_restrict_of_forall_mem hB.measurableSet fun x hx ↦ ?_))
    calc ‖f x‖ = ‖(w₂ x)⁻¹‖ * ‖w₂ x * f x‖ := by
          rw [← norm_mul, inv_mul_cancel_left₀ (hw₂pos x).ne']
      _ ≤ _ := by gcongr; exact hM x hx
  obtain ⟨G, hG, hG₁, hG₂⟩ := exists_schwartz_eLpNorm_mul_sub_lt hw₁ hw₂ hF hB
    (fun x hx ↦ indicator_of_notMem hx f) hη
  have key {w : E → ℝ} {p : ℝ≥0∞} (hw : Continuous w) (hp : 1 ≤ p)
      (ht : eLpNorm ({x : E | (n : ℝ) + 1 ≤ ‖x‖}.indicator fun x ↦ w x * f x) p μ <
        ENNReal.ofReal (ε / 2))
      (hl : eLpNorm (fun x ↦ w x * (B.indicator f x - G x)) p μ < ENNReal.ofReal (ε / 2)) :
      eLpNorm (fun x ↦ w x * (f x - G x)) p μ < ENNReal.ofReal ε := by
    have he : (fun x ↦ w x * (f x - G x)) =
        (fun x ↦ w x * (f x - B.indicator f x)) + fun x ↦ w x * (B.indicator f x - G x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [he, ← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (eLpNorm_add_le hp).trans_lt (ENNReal.add_lt_add
      ((eLpNorm_mono (hw.aestronglyMeasurable.mul (hf.sub hF.aestronglyMeasurable))
        fun x ↦ ?_).trans_lt ht) hl)
    change ‖w x * (f x - B.indicator f x)‖ ≤ _
    by_cases hx : x ∈ B
    · simp [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, sub_zero, indicator_of_mem]
      exact (not_le.1 fun h ↦ hx (mem_closedBall_zero_iff.2 h)).le
  exact ⟨G, hG, key hw₁ le_rfl hn₁ hG₁, key hw₂ one_le_two hn₂ hG₂⟩

end

end PDEResLib
