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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- A bounded multiplier supported on a set of finite measure controls the $L^p$ error by the
$L^2$ error with the corresponding measure factor. -/
private theorem eLpNorm_indicator_mul_sub_le {p : ℝ≥0∞} (hp₂ : p ≤ 2)
    {S : Set E} (hS : MeasurableSet S) (w χ f g : E → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ x ∈ S, ‖w x‖ ≤ M) (hc : ∀ x, ‖χ x‖ ≤ 1)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNormWithoutMeasurability (S.indicator (fun x => w x * (χ x * (f x - g x)))) p μ ≤
      (ENNReal.ofReal M * (μ S ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal))) *
        eLpNormWithoutMeasurability (f - g) 2 μ := by
  let u := S.indicator (fun x => w x * (χ x * (f x - g x)))
  have hs : u.support ⊆ S := by
    intro x hx
    by_contra hxS
    exact (Function.mem_support.1 hx) (indicator_of_notMem hxS _)
  have hbound : eLpNormWithoutMeasurability u p μ ≤
      ENNReal.ofReal M * eLpNormWithoutMeasurability (f - g) p (μ.restrict S) := by
    rw [← eLpNormWithoutMeasurability_restrict_eq_of_support_subset hs]
    refine eLpNormWithoutMeasurability_le_mul_of_ae_le_mul ((ae_restrict_mem (μ := μ) hS).mono
      fun x hx => ?_)
    rw [show u x = w x * (χ x * (f x - g x)) from indicator_of_mem hx _, Pi.sub_apply, norm_mul,
      norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _)).trans
        (by simpa only [mul_one] using hw x hx)) (norm_nonneg _)
  refine hbound.trans ?_
  rw [eLpNormWithoutMeasurability_eq (hf.sub hg).restrict, eLpNormWithoutMeasurability_eq (hf.sub hg),
    mul_assoc, mul_comm (μ S ^ _)]
  apply mul_le_mul_right
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp₂ (hf.sub hg).restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _

/-- A real function with a weighted L¹ and a weighted L² norm can be approximated by the
same smooth compactly supported function in both norms. The weights are continuous,
and the L² weight is everywhere positive. -/
theorem exists_schwartz_weighted_one_two_sub_lt
    (w₁ w₂ : E → ℝ) (hw₁ : Continuous w₁) (hw₂ : Continuous w₂) (hw₂pos : ∀ x, 0 < w₂ x)
    (f : E → ℝ) (hf : AEStronglyMeasurable f μ)
    (h₁ : MemLp (fun x => w₁ x * f x) 1 μ) (h₂ : MemLp (fun x => w₂ x * f x) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E, ℝ), HasCompactSupport g ∧
      eLpNorm (fun x => w₁ x * (f x - g x)) 1 μ < ENNReal.ofReal ε ∧
      eLpNorm (fun x => w₂ x * (f x - g x)) 2 μ < ENNReal.ofReal ε := by
  let η := ENNReal.ofReal (ε / 2)
  have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
  have ht₁ := (tendsto_eLpNorm_indicator_le_norm h₁ (by norm_num)).eventually_lt_const hη
  have ht₂ := (tendsto_eLpNorm_indicator_le_norm h₂ (by norm_num)).eventually_lt_const hη
  obtain ⟨n, hn₁, hn₂⟩ := (ht₁.and ht₂).exists
  let R : ℝ := (n : ℝ) + 1
  let B := closedBall (0 : E) R
  let S := closedBall (0 : E) (R + 1)
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hBs : MeasurableSet B := hBc.measurableSet
  let F := B.indicator f
  obtain ⟨χ, hc, hcc, hcs, hc1, hcn⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hBc
      (isOpen_ball (x := (0 : E)) (ε := R + 1)) (closedBall_subset_ball (by linarith))
  have hχ (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hcn x).1]
    exact (hcn x).2
  have hχzero (x : E) (hx : x ∉ S) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport <| fun ht => hx (ball_subset_closedBall (hcs ht))
  have hχF (x : E) : χ x * F x = F x := by
    by_cases hx : x ∈ B
    · rw [hc1 hx]; simp
    · simp [F, indicator_of_notMem hx]
  have hFm : AEStronglyMeasurable F μ := hf.indicator hBs
  obtain ⟨M₀, hM₀⟩ := hBc.exists_bound_of_continuousOn
    (hw₂.inv₀ fun x => (hw₂pos x).ne').continuousOn
  have hF : MemLp F 2 μ := by
    refine (h₂.const_mul (max M₀ 0)).mono hFm (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B
    · have hm : ‖(w₂ x)⁻¹‖ ≤ max M₀ 0 := (hM₀ x hx).trans (le_max_left _ _)
      change ‖B.indicator f x‖ ≤ ‖max M₀ 0 * (w₂ x * f x)‖
      rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg (le_max_right M₀ 0)]
      calc
        ‖f x‖ = ‖(w₂ x)⁻¹‖ * ‖w₂ x * f x‖ := by
          rw [← norm_mul, ← mul_assoc, inv_mul_cancel₀ (hw₂pos x).ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    · simpa only [F, indicator_of_notMem hx, norm_zero] using
        (norm_nonneg (max M₀ 0 * (w₂ x * f x)))
  obtain ⟨N₁, hn₁'⟩ := hSc.exists_bound_of_continuousOn hw₁.continuousOn
  obtain ⟨N₂, hn₂'⟩ := hSc.exists_bound_of_continuousOn hw₂.continuousOn
  let M₁ := max N₁ 0
  let M₂ := max N₂ 0
  let A : ℝ≥0∞ := ENNReal.ofReal M₁ * (μ S ^ (1 / 2 : ℝ)) + ENNReal.ofReal M₂ + 1
  have hA : A ≠ ⊤ := by
    have hm : μ S ≠ ⊤ := hSc.measure_lt_top.ne
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm), ENNReal.ofReal_ne_top⟩, by simp⟩
  have hAp : A ≠ 0 := ne_of_gt (zero_lt_one.trans_le le_add_self)
  have hne : η / A ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hAp
  have hd : 0 < (η / A).toReal :=
    ENNReal.toReal_pos (ne_of_gt (ENNReal.div_pos (ne_of_gt hη) hA)) hne
  obtain ⟨g, hgc, hg, hdist⟩ := hF.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hd
  have hGc : HasCompactSupport (χ * g) := hcc.mul_right
  let G : 𝓢(E, ℝ) := hGc.toSchwartzMap (hc.mul hg)
  have hG (x : E) : G x = χ x * g x := rfl
  have hloc (w : E → ℝ) {p : ℝ≥0∞} {M : ℝ} (hp₂ : p ≤ 2) (hM₀ : 0 ≤ M)
      (hwc : Continuous w) (hw : ∀ x ∈ S, ‖w x‖ ≤ M)
      (hM : ENNReal.ofReal M * μ S ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal) ≤ A) :
      eLpNorm (fun x => w x * (F x - G x)) p μ ≤ η := by
    have he : (fun x => w x * (F x - G x)) =
        S.indicator (fun x => w x * (χ x * (F x - g x))) := by
      funext x
      rw [hG]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, mul_sub (χ x), hχF x]
      · rw [indicator_of_notMem hx, hχzero x hx, zero_mul, sub_zero]
        have hz := hχF x
        rw [hχzero x hx, zero_mul] at hz
        rw [← hz, mul_zero]
    rw [he]
    have hm : AEStronglyMeasurable (S.indicator (fun x => w x * (χ x * (F x - g x)))) μ :=
      (hwc.aestronglyMeasurable.mul (hc.continuous.aestronglyMeasurable.mul
        (hFm.sub hg.continuous.aestronglyMeasurable))).indicator hSc.measurableSet
    have hb := eLpNorm_indicator_mul_sub_le hp₂ hSc.measurableSet w χ F g hM₀ hw hχ hFm
      hg.continuous.aestronglyMeasurable
    rw [eLpNormWithoutMeasurability_eq hm,
      eLpNormWithoutMeasurability_eq (hFm.sub hg.continuous.aestronglyMeasurable)] at hb
    refine hb.trans ?_
    rw [ENNReal.ofReal_toReal hne] at hdist
    exact (mul_le_mul' hM hdist).trans_eq (ENNReal.mul_div_cancel hAp hA)
  have htail (w : E → ℝ) {p : ℝ≥0∞} (hw : Continuous w)
      (ht : eLpNorm ({x : E | R ≤ ‖x‖}.indicator (fun x => w x * f x)) p μ < η) :
      eLpNorm (fun x => w x * (f x - F x)) p μ < η := by
    refine (eLpNorm_mono (hw.aestronglyMeasurable.mul (hf.sub hFm)) fun x => ?_).trans_lt ht
    by_cases hx : x ∈ B
    · simp [F, indicator_of_mem hx]
    · have hle : R ≤ ‖x‖ := le_of_lt (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))
      rw [indicator_of_mem (show x ∈ {y : E | R ≤ ‖y‖} from hle)]
      simp [F, indicator_of_notMem hx]
  have hfinish (w : E → ℝ) {p : ℝ≥0∞} (hw : Continuous w) (hp : 1 ≤ p)
      (ht : eLpNorm (fun x => w x * (f x - F x)) p μ < η)
      (hl : eLpNorm (fun x => w x * (F x - G x)) p μ ≤ η) :
      eLpNorm (fun x => w x * (f x - G x)) p μ < ENNReal.ofReal ε := by
    have he : (fun x => w x * (f x - G x)) =
        (fun x => w x * (f x - F x)) + (fun x => w x * (F x - G x)) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [he]
    refine (eLpNorm_add_le hp).trans_lt ?_
    have hadd : η + η = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [← hadd]
    exact ENNReal.add_lt_add_of_lt_of_le (hl.trans_lt ENNReal.ofReal_lt_top).ne ht hl
  refine ⟨G, hGc, ?_, ?_⟩
  · refine hfinish w₁ hw₁ le_rfl (htail w₁ hw₁ hn₁)
      (hloc w₁ (by norm_num) (le_max_right _ _) hw₁ (fun x hx => (hn₁' x hx).trans
        (le_max_left _ _)) ?_)
    have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
    rw [he]
    dsimp only [A]
    exact le_self_add.trans le_self_add
  · refine hfinish w₂ hw₂ (by norm_num) (htail w₂ hw₂ hn₂)
      (hloc w₂ le_rfl (le_max_right _ _) hw₂ (fun x hx => (hn₂' x hx).trans
        (le_max_left _ _)) ?_)
    simp only [sub_self, ENNReal.rpow_zero, mul_one]
    exact le_add_self.trans le_self_add

end

end PDEResLib
