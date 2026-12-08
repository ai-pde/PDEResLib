import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ComponentNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.VelocityTruncation
/-! # Multiplication and cutoff on the hard-potential collision graph -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
/-- Bounded Lipschitz multiplication on the phase graph. Proposition 2.2
controls the weighted remainder, including in the hard range. -/
theorem exists_componentNorm_mul_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {q : Phase → ℝ} (hq : Measurable q) {A B : ℝ≥0}
    (hA : ∀ z, |q z| ≤ A)
    (hB : ∀ x, LipschitzWith B (fun v : Vel 3 => q (x, v))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      phaseComponentNorm K (q * f) ≤ C * phaseComponentNorm K f := by
  obtain ⟨C, hC, hD⟩ := hK.exists_sliceDissipation_mul_le_weighted
  obtain ⟨E, hE, hW⟩ := exists_phaseWeightedSq_le_sliceDissipation hK
  let M := max ((B : ℝ) ^ 2) ((2 * (A : ℝ)) ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left (sq_nonneg _)
  let Q := 2 * (ENNReal.ofReal ((A : ℝ) ^ 2) + ENNReal.ofReal M * (C * E))
  have hQ : Q ≠ ⊤ := by dsimp [Q]; finiteness
  refine ⟨(A : ℝ≥0∞) + Q ^ (1 / 2 : ℝ), ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) hQ⟩
  intro f hf
  let N := phaseComponentNorm K f
  have hL : eLpNorm (q * f) 2 volume ≤ (A : ℝ≥0∞) * N := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (g := f) (c := A) ?_ 2).trans ?_
    · filter_upwards with z
      rw [Pi.mul_apply, enorm_mul]
      have h : ‖q z‖ₑ ≤ (A : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hA z)
      gcongr
    · exact mul_le_mul_right (show eLpNorm f 2 volume ≤ N from le_self_add) _
  have hDD : sliceDissipation K (q * f) ≤ Q * N ^ 2 := by
    refine (hD (q := q) (f := f) (A := (A : ℝ) ^ 2) (B := M)
      hq hf (sq_nonneg _) hM ?_ (sq_velocityDifference_le hA hB)).trans ?_
    · intro z
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA z) 2
    · calc
        _ ≤ Q * sliceDissipation K f := by
          simp only [Q, add_mul, mul_assoc]
          gcongr
          exact hW hf
        _ ≤ Q * N ^ 2 := by
          rw [sliceDissipation_eq_eLpNorm_sq K hf]
          exact mul_le_mul_right (pow_le_pow_left' (show _ ≤ N from le_add_self) 2) _
  have hD' : eLpNorm (phaseCollisionVector (q * f)) 2 (phaseCollisionMeasure K) ≤
      Q ^ (1 / 2 : ℝ) * N := by
    rw [sliceDissipation_eq_eLpNorm_sq K (hq.mul hf)] at hDD
    have h := ENNReal.rpow_le_rpow hDD (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h
  rw [phaseComponentNorm, add_mul]
  exact add_le_add hL hD'
/-- Multiplication by uniformly bounded velocity-Lipschitz fields preserves
finite component energy and converges strongly if the multipliers vanish pointwise. -/
theorem componentNorm_mul_of_tendsto_zero
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {f : Phase → ℝ} (hf : Measurable f) (hfin : phaseComponentNorm K f ≠ ⊤)
    {q : ℕ → Phase → ℝ} (hm : ∀ n, Measurable (q n)) {A B : ℝ≥0}
    (hq : ∀ n z, |q n z| ≤ A)
    (hLip : ∀ n x, LipschitzWith B (fun v : Vel 3 => q n (x, v)))
    (ht : ∀ z, Tendsto (fun n => q n z) atTop (𝓝 0)) :
    (∀ n, phaseComponentNorm K (q n * f) ≠ ⊤) ∧
      Tendsto (fun n => phaseComponentNorm K (q n * f)) atTop (𝓝 0) := by
  obtain ⟨hf₂, hfD⟩ := (phaseComponentNorm_ne_top hf).mp hfin
  let M := max ((B : ℝ) ^ 2) ((2 * (A : ℝ)) ^ 2)
  have hM : 0 ≤ M := le_max_of_le_left (sq_nonneg _)
  have hq₂ (n : ℕ) (z : Phase) : q n z ^ 2 ≤ (A : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq n z) 2
  have hdiff n := sq_velocityDifference_le (hq n) (hLip n)
  have hqm n : Measurable (q n * f) := (hm n).mul hf
  obtain ⟨C, hC, hW⟩ := exists_phaseWeightedSq_le_sliceDissipation hK
  have hw := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hfD) (hW hf)
  have hD := tendsto_sliceDissipation_mul_of_tendsto_zero_weighted hK hf hw hfD hm
    (sq_nonneg (A : ℝ)) hM hq₂ hdiff ht
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨C, hC, hBound⟩ := exists_componentNorm_mul_le hK (hm n) (hq n) (hLip n)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hfin) (hBound hf)
  · refine (tendsto_phaseComponentNorm_zero_iff hqm).mpr ⟨?_, hD⟩
    refine tendsto_eLpNorm_zero_of_dominated (by norm_num)
      (fun n => (hqm n).aestronglyMeasurable) (hf₂.norm.const_mul (A : ℝ))
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hq n z) (norm_nonneg _)
    · simpa only [Pi.mul_apply, zero_mul] using (ht z).mul_const (f z)
end KineticTheory.Boltzmann.AMUXY.AA
