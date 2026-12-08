import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticleCoercivity

/-!
# Compact velocity remainders in weighted particle coercivity

The weighted coercivity (4.9) of Proposition 4.8 has the remainder `C ‖W^ℓ g‖²_{L²_{γ/2}}`, that is
`C ∫ ⟨v⟩^{γ+2ℓ} g²`. The non-isotropic norm controls the larger weight `∫ ⟨v⟩^{γ+2s+2ℓ} g²`
(Proposition 2.2), so the gap `2s` between the two exponents lets one replace the remainder by a
small multiple of the dissipation plus an ordinary `L²` norm on a bounded velocity ball.

## Main results

* `exists_weightedVelocityEnergy_le_compact`: for `a < b` and `δ > 0` there are `R, C` with
  `∫ ⟨v⟩^a g² ≤ δ ∫ ⟨v⟩^b g² + C ∫_{B_R} g²`.
* `IsPowerLawNonCutoff.exists_weightedParticleForm_coercive_compact`: the weighted diagonal estimate
  `(1/20) |||⟨v⟩^ℓ g|||² − C ‖g‖²_{L²(B_R)} ≤ (W^ℓ L₁ g, W^ℓ g)`.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3

/-- Split the lower-order velocity weight into a small multiple of the
dissipative weight and an ordinary square on a bounded velocity ball. -/
private theorem AMUXY.JFA.exists_weightedVelocityEnergy_le_compact (a b : ℝ) (hab : a < b)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy a g ≤
        ENNReal.ofReal δ * weightedVelocityEnergy b g +
          ENNReal.ofReal B * ∫⁻ v in closedBall (0 : V) R, ENNReal.ofReal (g v ^ 2) := by
  let R := δ ^ (1 / (a - b))
  let T := Real.sqrt (1 + R ^ 2)
  let B := T ^ max a 0
  have hR : 0 < R := Real.rpow_pos_of_pos hδ _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.rpow_nonneg hT _
  refine ⟨R, B, hR, hB, fun {g} hg => ?_⟩
  let S := closedBall (0 : V) R
  let F (v : V) := ENNReal.ofReal (bracket v ^ b * g v ^ 2)
  let G (v : V) := ENNReal.ofReal (g v ^ 2)
  have hF : Measurable F := ((continuous_bracket_rpow _).measurable.mul (hg.pow_const
    2)).ennreal_ofReal
  have hG : Measurable G := (hg.pow_const 2).ennreal_ofReal
  change (∫⁻ v, ENNReal.ofReal (bracket v ^ a * g v ^ 2)) ≤
    ENNReal.ofReal δ * (∫⁻ v, F v) + ENNReal.ofReal B * ∫⁻ v in S, G v
  rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul _ hF,
    ← lintegral_const_mul _ (hG.indicator measurableSet_closedBall),
    ← lintegral_add_left (hF.const_mul _)]
  apply lintegral_mono
  intro v
  change ENNReal.ofReal (bracket v ^ a * g v ^ 2) ≤
    ENNReal.ofReal δ * F v + ENNReal.ofReal B * S.indicator G v
  by_cases hv : v ∈ S
  · rw [Set.indicator_of_mem hv]
    refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    have hv' : ‖v‖ ≤ R := by simpa only [S, mem_closedBall, dist_zero_right] using hv
    have hTv : bracket v ≤ T := by
      unfold bracket T
      exact Real.sqrt_le_sqrt (by gcongr)
    have hp : bracket v ^ a ≤ B :=
      (bracket_rpow_mono (le_max_left a 0)).trans
        (Real.rpow_le_rpow (bracket_pos v).le hTv (le_max_right a 0))
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  · rw [Set.indicator_of_notMem hv, mul_zero, add_zero, ← ENNReal.ofReal_mul hδ.le]
    apply ENNReal.ofReal_le_ofReal
    have hv' : R ≤ ‖v‖ := by
      apply le_of_not_ge
      simpa only [S, mem_closedBall, dist_zero_right] using hv
    have hB' := bracket_rpow_le_rpow_of_le_norm hR (sub_nonpos.mpr hab.le) hv'
    have he : R ^ (a - b) = δ := by
      unfold R
      rw [← Real.rpow_mul hδ.le, one_div, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne), Real.rpow_one]
    rw [he] at hB'
    calc
      _ = (bracket v ^ (a - b)) * (bracket v ^ b * g v ^ 2) := by
        rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hB'
        (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))

/-- A velocity field with finite weighted energy `∫ ⟨v⟩^b g²` has finite ordinary square integral on
every closed ball `B_R`, because the weight `⟨v⟩^b` is bounded below there. -/
private theorem AMUXY.JFA.lintegral_closedBall_sq_ne_top {b R : ℝ} {g : V → ℝ}
    (hR : 0 < R) (h : weightedVelocityEnergy b g ≠ ⊤) :
    (∫⁻ v in closedBall (0 : V) R, ENNReal.ofReal (g v ^ 2)) ≠ ⊤ := by
  let U := Real.sqrt (1 + R ^ 2) ^ max (-b) 0
  have hU : 0 ≤ U := by unfold U; positivity
  have hle : (∫⁻ v in closedBall (0 : V) R, ENNReal.ofReal (g v ^ 2)) ≤
      ENNReal.ofReal U * weightedVelocityEnergy b g := by
    unfold weightedVelocityEnergy
    rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro v
    by_cases hv : v ∈ closedBall (0 : V) R
    · simp only [Set.indicator_of_mem hv]
      rw [← ENNReal.ofReal_mul hU]
      apply ENNReal.ofReal_le_ofReal
      have hv' : ‖v‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hv
      have hTv : bracket v ≤ Real.sqrt (1 + R ^ 2) := Real.sqrt_le_sqrt (by gcongr)
      have hp : bracket v ^ (-b) ≤ U :=
        (bracket_rpow_mono (le_max_left (-b) 0)).trans
          (Real.rpow_le_rpow (bracket_pos v).le hTv (le_max_right (-b) 0))
      calc
        _ = bracket v ^ (-b) * (bracket v ^ b * g v ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), neg_add_cancel,
            Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp
          (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
    · exact (Set.indicator_of_notMem hv _).le.trans bot_le
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) hle

/-- The weighted diagonal estimate with an ordinary local L² remainder.
The positive gap of (2s) between the two velocity exponents absorbs the tail. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedParticleForm_coercive_compact
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) :
    ∃ R B : ℝ, 0 < R ∧ 0 ≤ B ∧ ∀ {g : V → ℝ}, Measurable g →
      nonIsotropicEnergy K (fun v => bracket v ^ ℓ * g v) ≠ ⊤ →
      (1 / 20 : ℝ) * (nonIsotropicEnergy K (fun v => bracket v ^ ℓ * g v)).toReal -
        B * (∫⁻ v in closedBall (0 : V) R, ENNReal.ofReal (g v ^ 2)).toReal ≤
          weightedParticleForm K ℓ g := by
  obtain ⟨C, hC, hP⟩ := hK.exists_weightedParticleForm_coercive ℓ
  obtain ⟨A, hA, hW⟩ := hK.exists_weightedVelocityEnergy_le
  let δ := (20 * (C + 1) * (A.toReal + 1))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hab : γ + 2 * ℓ < γ + 2 * s + 2 * ℓ := by linarith [hK.s_pos]
  obtain ⟨R, B, hR, hB, hcut⟩ := exists_weightedVelocityEnergy_le_compact _ _ hab δ hδ
  refine ⟨R, C * B, hR, mul_nonneg hC hB, fun {g} hg hgD => ?_⟩
  let D := nonIsotropicEnergy K (fun v => bracket v ^ ℓ * g v)
  have hWg : weightedVelocityEnergy (γ + 2 * s + 2 * ℓ) g ≤ A * D := by
    rw [← weightedVelocityEnergy_weight]
    exact hW ((continuous_bracket_rpow ℓ).measurable.mul hg)
  have hWfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hgD) hWg
  have hLoc := lintegral_closedBall_sq_ne_top hR hWfin
  have hcomp := (hcut hg).trans (add_le_add_left (mul_le_mul_right hWg _) _)
  have hfin : ENNReal.ofReal δ * (A * D) +
      ENNReal.ofReal B * ∫⁻ v in closedBall (0 : V) R, ENNReal.ofReal (g v ^ 2) ≠ ⊤ := by
    finiteness
  have hcomp' := ENNReal.toReal_mono hfin hcomp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hcomp'
  have hδ' : C * δ * A.toReal ≤ 1 / 20 := by
    unfold δ
    rw [← div_eq_mul_inv, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hC, ENNReal.toReal_nonneg (a := A)]
  have hcomp'' := mul_le_mul_of_nonneg_left hcomp' hC
  have habsorb := mul_le_mul_of_nonneg_right hδ' (ENNReal.toReal_nonneg (a := D))
  have hdiag := hP hg hgD (ne_top_of_le_ne_top hfin hcomp)
  linarith only [hcomp'', habsorb, hdiag]

end KineticTheory.Boltzmann
