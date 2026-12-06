import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# Caffarelli–Vasseur, Appendix A: De Giorgi's isoperimetric lemma

For `ω ∈ H¹(Ω)`, `A = {ω ≤ 0}`, `B = {ω ≥ 1}`, `C = {0 < ω < 1}` (in `Ω`):

  `|A| |B| ≤ C D^{n+1} ‖∇ω‖_{L²(Ω)} |C|^{1/2}`,

for every bounded **convex** open `Ω` of diameter `≤ D` in a finite-dimensional real normed space
`E` of dimension `n ≥ 1` with an additive Haar measure, `C = C(E, μ)`. The paper states it for
the cube `[−1, 1]^{N+1}` and uses it on the boxes `B*₁ = [−1, 1]^N × (0, 1)` of the extension
(Lemma 8). On a Euclidean space `‖Dω‖` is the Euclidean length of the gradient.

## Proof

The truncation `w = min(ω₊, 1) ∈ W^{1,1}(Ω)` (`MemWkp.min_max_sub_const_of_measure_ne_top`)
vanishes on `A`, equals `1` on `B` and has differential `1_C Dω`
(`MemWkp.weakFDeriv_min_max_sub_const`). Zero-set Poincaré on convex sets
(`exists_eLpNorm_le_of_ae_eq_zero`, `p = 1`) gives
`|B| ≤ ‖w‖₁ ≲ Dⁿ |A|^{−(1−1/n)} ∫_C |Dω|`; then Cauchy–Schwarz on `C` and
`|A|^{1/n} ≤ |Ω|^{1/n} ≤ |B̄(0, 1)|^{1/n} D`.
-/

open MeasureTheory Module Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

/-- Hölder on a sublevel set: `∫_{Ω ∩ S} |g| ≤ ‖g‖_{L²(Ω)} |Ω ∩ S|^{1/2}`. -/
theorem AppA_eLpNorm_one_restrict_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {Ω S : Set α} (hS : MeasurableSet S) {g : α → F}
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    eLpNorm g 1 ((μ.restrict Ω).restrict S) ≤
      eLpNorm g 2 (μ.restrict Ω) * μ (Ω ∩ S) ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (μ.restrict Ω).restrict S)
    (p := 1) (q := 2) (by norm_num) hg.restrict
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.restrict_apply hS, Set.inter_comm] at h
  refine h.trans ?_
  norm_num
  exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Appendix A**: De Giorgi's isoperimetric lemma on bounded convex domains. -/
theorem appendixA (μ : Measure E) [μ.IsAddHaarMeasure] (hn : 0 < finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : TopologicalSpace.Opens E), Convex ℝ (Ω : Set E) → ∀ D : ℝ,
      (∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), dist x y ≤ D) → ∀ ω : E → ℝ, MemWkp μ Ω 2 1 ω →
      μ {y | y ∈ Ω ∧ ω y ≤ 0} * μ {y | y ∈ Ω ∧ 1 ≤ ω y} ≤
        ENNReal.ofReal (C * D ^ (finrank ℝ E + 1)) *
          eLpNorm (weakFDeriv μ Ω ω) 2 (μ.restrict Ω) *
          μ {y | y ∈ Ω ∧ 0 < ω y ∧ ω y < 1} ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hP⟩ := exists_eLpNorm_le_of_ae_eq_zero μ ℝ hn
  set n := finrank ℝ E
  set β := μ (closedBall (0 : E) 1) ^ (1 / (n : ℝ))
  have hβt : β ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  refine ⟨C * β.toReal + 1, by positivity, fun Ω hconv D hD ω hω => ?_⟩
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  set A := {y | y ∈ Ω ∧ ω y ≤ 0}
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩ0 | ⟨x₀, hx₀⟩
  · have hA0 : A = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
      have h := hy.1
      rw [← SetLike.mem_coe, hΩ0] at h
      exact h
    simp [hA0]
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD x₀ hx₀ x₀ hx₀)
  have hΩsub : (Ω : Set E) ⊆ closedBall x₀ D := fun y hy => by
    rw [mem_closedBall]; exact hD y hy x₀ hx₀
  have hvolΩ : μ Ω ≤ ENNReal.ofReal (D ^ n) * μ (closedBall (0 : E) 1) := by
    refine (measure_mono hΩsub).trans_eq ?_
    rw [Measure.addHaar_closedBall μ x₀ hD0, Measure.addHaar_closedBall μ 0 zero_le_one,
      one_pow, ENNReal.ofReal_one, one_mul]
  have hΩt : μ Ω ≠ ⊤ :=
    (hvolΩ.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)).ne
  have hfm : AEMeasurable ω (μ.restrict Ω) := hω.aestronglyMeasurable.aemeasurable
  -- a measurable representative on `Ω`
  set f : E → ℝ := hfm.mk ω
  have hf : Measurable f := hfm.measurable_mk
  have hωf : ω =ᵐ[μ.restrict Ω] f := hfm.ae_eq_mk
  have hωf' : ∀ᵐ y ∂μ, y ∈ (Ω : Set E) → ω y = f y := (ae_restrict_iff' hΩm).1 hωf
  have hset : ∀ P : ℝ → Prop, μ {y | y ∈ Ω ∧ P (ω y)} = μ {y | y ∈ Ω ∧ P (f y)} := fun P =>
    measure_congr (hωf'.mono fun y hy => propext ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← hy h1]⟩,
      fun ⟨h1, h2⟩ => ⟨h1, by rwa [hy h1]⟩⟩)
  have hAm : MeasurableSet {y | y ∈ Ω ∧ f y ≤ 0} := hΩm.inter (measurableSet_le hf measurable_const)
  have hAΩ : {y | y ∈ Ω ∧ f y ≤ 0} ⊆ Ω := fun y hy => hy.1
  rw [hset (· ≤ 0), hset (1 ≤ ·), hset (fun s => 0 < s ∧ s < 1)]
  set A' := {y | y ∈ Ω ∧ f y ≤ 0}
  rcases eq_or_ne (μ A') 0 with hA | hA
  · rw [hA, zero_mul]; exact zero_le
  have hAt : μ A' ≠ ⊤ := ((measure_mono hAΩ).trans_lt hΩt.lt_top).ne
  -- the truncation `w = min(ω₊, 1) ∈ W^{1,1}(Ω)`
  have hω1 : MemWkp μ Ω 1 1 ω := hω.mono_exponent (by norm_num) hΩt
  set w : E → ℝ := fun x => min (max (ω x - 0) 0) (1 - 0)
  have hw : MemWkp μ Ω 1 1 w := hω1.min_max_sub_const_of_measure_ne_top hΩt 0 1
  have hDw := hω1.weakFDeriv_min_max_sub_const 0 1
  have hw0 : ∀ᵐ y ∂μ.restrict A', w y = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAΩ hωf, ae_restrict_mem hAm]
      with y h1 h2
    simp only [w, sub_zero, h1, max_eq_right h2.2, min_eq_left zero_le_one]
  have hPw := hP Ω hconv D (fun x hx y hy => (dist_eq_norm x y).symm.le.trans (hD x hx y hy)) A'
    hAΩ hA 1 le_rfl w hw hw0
  -- `|B| ≤ ‖w‖_{L¹(Ω)}`
  have hlow : μ {y | y ∈ Ω ∧ 1 ≤ f y} ≤ eLpNorm w 1 (μ.restrict Ω) := by
    have hEm : MeasurableSet {y | 1 ≤ f y} := measurableSet_le measurable_const hf
    have hE : μ {y | y ∈ Ω ∧ 1 ≤ f y} = μ.restrict Ω {y | 1 ≤ f y} := by
      rw [Measure.restrict_apply hEm, Set.inter_comm]; rfl
    rw [eLpNorm_one_eq_lintegral_enorm, hE, ← lintegral_indicator_one hEm]
    refine lintegral_mono_ae ?_
    filter_upwards [hωf] with y hy
    by_cases hyE : 1 ≤ f y
    · rw [Set.indicator_of_mem (by exact hyE)]
      simp only [w, sub_zero, hy, max_eq_left (by linarith : (0 : ℝ) ≤ f y), min_eq_right hyE]
      simp
    · rw [Set.indicator_of_notMem (by exact hyE)]; exact zero_le
  -- `‖Dw‖_{L¹(Ω)} ≤ ‖Dω‖_{L²(Ω)} |C|^{1/2}`
  have hSm : MeasurableSet {y | 0 < f y ∧ f y < 1} :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hup : eLpNorm (weakFDeriv μ Ω w) 1 (μ.restrict Ω) ≤
      eLpNorm (weakFDeriv μ Ω ω) 2 (μ.restrict Ω) *
        μ {y | y ∈ Ω ∧ 0 < f y ∧ f y < 1} ^ (1 / 2 : ℝ) := by
    have hind : {x | 0 < ω x ∧ ω x < 1}.indicator (weakFDeriv μ Ω ω) =ᵐ[μ.restrict Ω]
        {x | 0 < f x ∧ f x < 1}.indicator (weakFDeriv μ Ω ω) := by
      filter_upwards [hωf] with y hy
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hy]
    have hCset : (Ω : Set E) ∩ {y | 0 < f y ∧ f y < 1} = {y | y ∈ Ω ∧ 0 < f y ∧ f y < 1} :=
      Set.ext fun y => Iff.rfl
    have hH := AppA_eLpNorm_one_restrict_le hSm (hω.memLp_weakFDeriv le_rfl).1
    rw [hCset, ← eLpNorm_indicator_eq_eLpNorm_restrict hSm] at hH
    rw [eLpNorm_congr_ae (hDw.trans hind)]
    exact hH
  -- `|A| |A|^{−(1−1/n)} = |A|^{1/n} ≤ |Ω|^{1/n} ≤ D β`
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : μ A' * μ A' ^ (-(1 - 1 / (n : ℝ))) ≤ ENNReal.ofReal D * β := by
    have e : μ A' ^ (1 / (n : ℝ)) = μ A' * μ A' ^ (-(1 - 1 / (n : ℝ))) := by
      conv_lhs => rw [show 1 / (n : ℝ) = 1 + -(1 - 1 / (n : ℝ)) by ring]
      rw [ENNReal.rpow_add _ _ hA hAt, ENNReal.rpow_one]
    rw [← e]
    calc μ A' ^ (1 / (n : ℝ))
        ≤ (ENNReal.ofReal (D ^ n) * μ (closedBall (0 : E) 1)) ^ (1 / (n : ℝ)) :=
          ENNReal.rpow_le_rpow ((measure_mono hAΩ).trans hvolΩ) (by positivity)
      _ = ENNReal.ofReal D * β := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hD0, mul_one_div_cancel hn'.ne', Real.rpow_one]
  have hβ : β = ENNReal.ofReal β.toReal := (ENNReal.ofReal_toReal hβt).symm
  calc μ A' * μ {y | y ∈ Ω ∧ 1 ≤ f y}
      ≤ μ A' * (ENNReal.ofReal (C * D ^ n) * μ A' ^ (-(1 - 1 / (n : ℝ))) *
          (eLpNorm (weakFDeriv μ Ω ω) 2 (μ.restrict Ω) *
            μ {y | y ∈ Ω ∧ 0 < f y ∧ f y < 1} ^ (1 / 2 : ℝ))) := by
        gcongr
        exact hlow.trans (hPw.trans (by gcongr))
    _ = ENNReal.ofReal (C * D ^ n) * (μ A' * μ A' ^ (-(1 - 1 / (n : ℝ)))) *
          eLpNorm (weakFDeriv μ Ω ω) 2 (μ.restrict Ω) *
            μ {y | y ∈ Ω ∧ 0 < f y ∧ f y < 1} ^ (1 / 2 : ℝ) := by ring
    _ ≤ ENNReal.ofReal (C * D ^ n) * (ENNReal.ofReal D * ENNReal.ofReal β.toReal) *
          eLpNorm (weakFDeriv μ Ω ω) 2 (μ.restrict Ω) *
            μ {y | y ∈ Ω ∧ 0 < f y ∧ f y < 1} ^ (1 / 2 : ℝ) := by
        rw [← hβ]; gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity)]
        gcongr ?_ * _ * _
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_succ]
        have h1 : 0 ≤ D ^ n * D := mul_nonneg (pow_nonneg hD0 n) hD0
        nlinarith [mul_nonneg (mul_nonneg hC.le (ENNReal.toReal_nonneg (a := β))) h1]

end CaffarelliVasseur2010
