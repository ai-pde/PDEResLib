import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.WindowSums
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicProfile

/-!
# Weighted Sobolev bounds for windows of velocity blocks
-/

open Besov.Cutoff
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The weighted Sobolev profile extends to finite subwindows of fixed radius.
The constant is uniform over the selection of the subwindows. -/
theorem exists_tsum_weight_mul_enorm_ofSchwartz_sum_window_sq_le
    (χ : Besov.Cutoff E) (m w : ℝ) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : ℕ → Finset ℕ)
      (_ : ∀ j, S j ⊆ Finset.Icc (j - r) (j + r)) (f : 𝓢(E, F)),
      ∑' j, (weight w j * ‖(BesselPotentialSpace.ofSchwartz
          (∑ k ∈ S j, SchwartzMap.smulLeftCLM F (χ.blockSchwartz k : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2 ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz f :
          WeightedBesselPotentialSpace E F m w 2)‖ₑ ^ 2 := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_blockSchwartz_sq_le χ (F := F) m w
  let A := ENNReal.ofReal ((2 : ℝ) ^ (|w| * r)) * ((2 * r + 1 : ℕ) : ℝ≥0∞)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  refine ⟨A ^ 2 * K, ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) hK, fun S hS f => ?_⟩
  let B (k : ℕ) := SchwartzMap.smulLeftCLM F (χ.blockSchwartz k : E → ℂ) f
  let L := BesselPotentialSpace.ofSchwartzCLM E F m 2
  let n (k : ℕ) := ‖L (B k)‖ₑ
  have hn (j : ℕ) : ‖L (∑ k ∈ S j, B k)‖ₑ ≤ ∑ k ∈ S j, n k := by
    rw [map_sum]
    exact enorm_sum_le _ _
  simp_rw [← BesselPotentialSpace.ofSchwartzCLM_apply]
  change ∑' j, (weight w j * ‖L (∑ k ∈ S j, B k)‖ₑ) ^ 2 ≤ _
  have h := (ENNReal.tsum_le_tsum fun j =>
    ENNReal.pow_le_pow_left (mul_le_mul_right (hn j) (weight w j))).trans
      (tsum_weight_mul_sum_window_sq_le r w S hS n)
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (by
    simpa only [n, L, B, BesselPotentialSpace.ofSchwartzCLM_apply] using hbound f) _

end PDEResLib

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The low velocity cutoff estimate (2.16) on Schwartz inputs. -/
theorem exists_enorm_ofSchwartz_smulLeftCLM_lowSchwartz_le
    (χ : Besov.Cutoff E) (m w : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (f : 𝓢(E, F)),
      ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F (χ.lowSchwartz N : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ ≤
        C * weight (max (-w) 0) N *
          ‖(WeightedBesselPotentialSpace.ofSchwartz f :
            WeightedBesselPotentialSpace E F m w 2)‖ₑ := by
  obtain ⟨C, hC, hb⟩ := WeightedBesselPotentialSpace.exists_norm_sum_dyadicBlock_le
    χ (F := F) m w
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun N f => ?_⟩
  have he : (∑ j ∈ Finset.range (N + 1),
      SchwartzMap.smulLeftCLM F (χ.blockSchwartz j : E → ℂ) f) =
      SchwartzMap.smulLeftCLM F (χ.lowSchwartz N : E → ℂ) f := by
    ext v
    simp only [sum_apply, SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.hasTemperateGrowth _), ← Finset.sum_smul]
    simp only [Besov.Cutoff.blockSchwartz_apply, Besov.Cutoff.lowSchwartz_apply,
      ← Complex.ofReal_sum, χ.sum_range_block]
  have h := hb N (WeightedBesselPotentialSpace.ofSchwartz f)
  simp_rw [WeightedBesselPotentialSpace.dyadicBlock_ofSchwartz] at h
  simp_rw [← BesselPotentialSpace.ofSchwartzCLM_apply] at h
  rw [← map_sum, he] at h
  rw [← BesselPotentialSpace.ofSchwartzCLM_apply, ← ofReal_norm, ← ofReal_norm, weight,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- The fixed annular velocity cutoff in the two separated regimes of (2.1)
has the weighted square-sum bound. -/
theorem exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_annulus_sq_le
    (χ : Besov.Cutoff E) (m w : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : 𝓢(E, F)),
      ∑' j, (weight w j * ‖(BesselPotentialSpace.ofSchwartz
          (SchwartzMap.smulLeftCLM F
            ((χ.lowSchwartz (j + 2) - χ.lowSchwartz (j - 4) : 𝓢(E, ℂ)) : E → ℂ) f) :
          BesselPotentialSpace E F m 2)‖ₑ) ^ 2 ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz f :
          WeightedBesselPotentialSpace E F m w 2)‖ₑ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_tsum_weight_mul_enorm_ofSchwartz_sum_window_sq_le
    χ (F := F) m w 4
  let S (j : ℕ) := Finset.Icc (j - 4 + 1) (j + 2)
  have hS (j : ℕ) : S j ⊆ Finset.Icc (j - 4) (j + 4) := by
    intro k hk
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨C, hC, fun f => ?_⟩
  have he (j : ℕ) : (∑ k ∈ S j, SchwartzMap.smulLeftCLM F
      (χ.blockSchwartz k : E → ℂ) f) = SchwartzMap.smulLeftCLM F
      ((χ.lowSchwartz (j + 2) - χ.lowSchwartz (j - 4) : 𝓢(E, ℂ)) : E → ℂ) f := by
    ext v
    simp only [sum_apply, SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.hasTemperateGrowth _), ← Finset.sum_smul, sub_apply,
      Besov.Cutoff.blockSchwartz_apply, Besov.Cutoff.lowSchwartz_apply, ← Complex.ofReal_sum,
      ← Complex.ofReal_sub]
    congr 2
    rw [← χ.sum_range_block (j + 2), ← χ.sum_range_block (j - 4)]
    have hd : (Finset.range (j + 3)) \ Finset.range (j - 4 + 1) = S j := by
      ext k
      simp only [S, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← hd]
    exact Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))
  simpa only [he] using hb S hS f

end PDEResLib
