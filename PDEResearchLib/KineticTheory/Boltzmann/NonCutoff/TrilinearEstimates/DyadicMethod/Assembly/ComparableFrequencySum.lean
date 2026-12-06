import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.ComparableBlocks
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.SchwartzFrequencyNorm

/-!
# The comparable-frequency part of the unweighted collision estimate

The finite windows in the second input and test are summed with their
Sobolev square profiles, uniformly over the frequency truncation.
-/

open MeasureTheory Besov.Cutoff
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The comparable-frequency interaction in (2.3) is absolutely summable
with the \(H^a\) and \(H^b\) norms when \(a+b=2s\). The result is uniform in
the choices of finite subwindows. -/
theorem exists_tsum_enorm_comparable_collision_sq_le
    (χ : Besov.Cutoff (Vel 3)) (a b : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {K : CollisionKernel 3} {φ : ℝ → ℝ} {s : ℝ} {B q : ℝ≥0∞} [Fact (1 ≤ q)],
        a + b = 2 * s → HasLowHighAndComparableBlockBound K φ s B q χ →
        ∀ (S U : ℕ → Finset ℕ), (∀ j, S j ⊆ Finset.Icc (j - 4) (j + 4)) →
        (∀ j, U j ⊆ Finset.Icc (j - 10) (j + 10)) →
        ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (f v).im = 0) →
        (∑' j,
          let G := χ.schwartzBlockOp j g
          let H := ∑ k ∈ S j, χ.schwartzBlockOp k h
          let T := ∑ k ∈ U j, χ.schwartzBlockOp k f
          ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ) ^ 2 ≤
          C * (B * eLpNorm g q volume) ^ 2 *
            (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
              ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
                PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨A, hA, hAb⟩ := χ.exists_tsum_weight_mul_eLpNorm_sum_fourierBlock_sq_le a 4
  obtain ⟨D, hD, hDb⟩ := χ.exists_tsum_weight_mul_eLpNorm_sum_fourierBlock_sq_le b 10
  refine ⟨χ.blockConst ^ 2 * A * D,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top χ.blockConst_ne_top) hA) hD, ?_⟩
  intro K φ s B q hq hab hblock S U hS hU g h f hf
  let G (j : ℕ) := χ.schwartzBlockOp j g
  let H (j : ℕ) := ∑ k ∈ S j, χ.schwartzBlockOp k h
  let T (j : ℕ) := ∑ k ∈ U j, χ.schwartzBlockOp k f
  let X (j : ℕ) := weight a j * eLpNorm (H j : Vel 3 → ℂ) 2 volume
  let Y (j : ℕ) := weight b j * eLpNorm (T j : Vel 3 → ℂ) 2 volume
  let M := B * (χ.blockConst * eLpNorm g q volume)
  have hr (j : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * s)) = weight a j * weight b j := by
    rw [← weight_add, hab, weight, mul_comm (2 * s),
      Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have hterm (j : ℕ) :
      ‖signedWeakCollision K φ (fun v => (G j v).re) (fun v => (H j v).re) (T j)‖ₑ ≤
        M * (X j * Y j) := by
    have hS' (k : ℕ) (hk : k ∈ S j) : k < j + 5 ∧ j < k + 5 := by
      have hh := Finset.mem_Icc.1 (hS j hk)
      omega
    have hU' (k : ℕ) (hk : k ∈ U j) : k ≤ j + 10 ∧ j ≤ k + 10 := by
      have hh := Finset.mem_Icc.1 (hU j hk)
      omega
    have hh := hblock.2 j (S j) (U j) hS' hU' g h f hf
    dsimp only at hh
    rw [fourierMultiplier_block_sum, fourierMultiplier_block_sum, hr] at hh
    refine hh.trans ?_
    unfold M X Y
    refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_
    unfold H T
    ac_rfl
  calc
    _ ≤ (∑' j, M * (X j * Y j)) ^ 2 :=
      ENNReal.pow_le_pow_left (ENNReal.tsum_le_tsum hterm)
    _ = M ^ 2 * (∑' j, X j * Y j) ^ 2 := by rw [ENNReal.tsum_mul_left, mul_pow]
    _ ≤ M ^ 2 * (A * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
        PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          (D * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2)) :=
      mul_le_mul_right ((ENNReal.tsum_mul_sq_le X Y).trans
        (mul_le_mul' (hAb S hS h) (hDb U hU f))) _
    _ = _ := by
      unfold M
      simp only [mul_pow]
      ring

/-- The low–high interaction in (2.3) is absolutely summable at the
Sobolev split \(a+b=2s\). The low input cutoff may vary with the high
frequency index. -/
theorem exists_tsum_enorm_lowHigh_collision_sq_le
    (χ : Besov.Cutoff (Vel 3)) (a b : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {K : CollisionKernel 3} {φ : ℝ → ℝ} {s : ℝ} {B q : ℝ≥0∞} [Fact (1 ≤ q)],
        a + b = 2 * s → HasLowHighAndComparableBlockBound K φ s B q χ →
        ∀ (J : ℕ → ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (f v).im = 0) →
        (∑' j, if J j + 5 ≤ j then
          let G := χ.schwartzLowOp (J j) g
          let H := χ.schwartzBlockOp j h
          let T := separatedOutputOp χ j f
          ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
          else 0) ^ 2 ≤
          C * (B * eLpNorm g q volume) ^ 2 *
            (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
              PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
              ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
                PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨A, hA, hAb⟩ := χ.exists_tsum_weight_mul_eLpNorm_fourierBlock_sq_le a
  obtain ⟨D, hD, hDb⟩ := χ.exists_tsum_weight_mul_eLpNorm_sum_fourierBlock_sq_le b 4
  refine ⟨(χ.lowConst 1) ^ 2 * A ^ 2 * D, by finiteness [χ.lowConst_ne_top 1], ?_⟩
  intro K φ s B q hq hab hblock J g h f hf
  let U (j : ℕ) := Finset.Ico (j - 4 + 1) (j + 3)
  have hU (j : ℕ) : U j ⊆ Finset.Icc (j - 4) (j + 4) := by
    intro k hk
    have hm : j - 4 + 1 ≤ k ∧ k < j + 3 := Finset.mem_Ico.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let G (j : ℕ) := χ.schwartzLowOp (J j) g
  let H (j : ℕ) := χ.schwartzBlockOp j h
  let T (j : ℕ) := separatedOutputOp χ j f
  let X (j : ℕ) := weight a j * eLpNorm (H j : Vel 3 → ℂ) 2 volume
  let Y (j : ℕ) := weight b j * eLpNorm (T j : Vel 3 → ℂ) 2 volume
  let M := B * (χ.lowConst 1 * eLpNorm g q volume)
  have hY (j : ℕ) :
      T j = ∑ k ∈ U j, χ.schwartzBlockOp k f := by
    dsimp only [T, U]
    rw [separatedOutputOp, χ.lowSchwartz_sub_eq_sum_blockSchwartz (by omega : j - 4 ≤ j + 2)]
    exact χ.fourierMultiplier_block_sum _ f
  have hr (j : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * s)) = weight a j * weight b j := by
    rw [← weight_add, hab, weight, mul_comm (2 * s),
      Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have hterm (j : ℕ) : (if J j + 5 ≤ j then
        ‖signedWeakCollision K φ (fun v => (G j v).re) (fun v => (H j v).re) (T j)‖ₑ
        else 0) ≤ M * (X j * Y j) := by
    split_ifs with hgap
    · have hh := hblock.1 hgap g h f hf
      dsimp only at hh
      rw [hr] at hh
      refine hh.trans ?_
      unfold M X Y
      refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul'
        (χ.eLpNorm_schwartz_fourierLow_le (J j) g) le_rfl) le_rfl)).trans_eq ?_
      unfold H T
      ring
    · exact zero_le
  have hX := hAb h
  have hhY : ∑' j, Y j ^ 2 ≤ D * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
      PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2 := by
    simpa only [Y, hY] using hDb U hU f
  calc
    _ ≤ (∑' j, M * (X j * Y j)) ^ 2 :=
      ENNReal.pow_le_pow_left (ENNReal.tsum_le_tsum hterm)
    _ = M ^ 2 * (∑' j, X j * Y j) ^ 2 := by rw [ENNReal.tsum_mul_left, mul_pow]
    _ ≤ M ^ 2 * ((A * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
        PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ) ^ 2 *
          (D * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2)) :=
      mul_le_mul_right ((ENNReal.tsum_mul_sq_le X Y).trans (mul_le_mul' hX hhY)) _
    _ = _ := by
      unfold M
      simp only [mul_pow]
      ring

end KineticTheory.Boltzmann.NonCutoff
