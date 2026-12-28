import PDEResLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.WindowSums
import PDEResLib.Toolkit.FunctionSpaces.Besov.Space.Sobolev
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicProfile

/-!
# Frequency block norms of Schwartz functions

These are function-level interfaces to the Besov norm equivalence and the
boundedness of Fourier cutoffs on \(L^p\).
-/

open MeasureTheory Filter SchwartzMap
open scoped ENNReal FourierTransform Topology

noncomputable section

namespace Besov.Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (χ : Besov.Cutoff V)

/-- `distLpNorm p (f.toTemperedDistributionCLM V ℂ volume)` equals the $L^{p}$ seminorm of `f` for
`volume`. -/
private theorem distLpNorm_toTemperedDistribution_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : 𝓢(V, ℂ)) :
    distLpNorm p (f.toTemperedDistributionCLM V ℂ volume) = eLpNorm f p volume := by
  rw [← Lp.toTemperedDistribution_toLp_eq (p := p), distLpNorm_coe, Lp.enorm_def]
  exact eLpNorm_congr_ae (f.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume)

/-- If `m.HasTemperateGrowth`, then `distLpNorm p (TemperedDistribution.fourierMultiplierCLM ℂ m
(f.toTemperedDistributionCLM V ℂ volume))` equals the $L^{p}$ seminorm of `(fourierMultiplierCLM ℂ
m f : V → ℂ)` for `volume`. -/
private theorem distLpNorm_fourierMultiplier_schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : V → ℂ} (hm : m.HasTemperateGrowth) (f : 𝓢(V, ℂ)) :
    distLpNorm p (TemperedDistribution.fourierMultiplierCLM ℂ m
      (f.toTemperedDistributionCLM V ℂ volume)) =
      eLpNorm (fourierMultiplierCLM ℂ m f : V → ℂ) p volume := by
  rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm f]
  exact distLpNorm_toTemperedDistribution_schwartz _

/-- Weighted square summability of the Fourier blocks, with the Bessel
potential norm on Schwartz functions. -/
theorem exists_tsum_weight_mul_eLpNorm_fourierBlock_sq_le (a : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(V, ℂ),
      ∑' j, (weight a j * eLpNorm (χ.schwartzBlockOp j f : V → ℂ) 2 volume) ^ 2 ≤
        (C * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
          PDEResLib.BesselPotentialSpace V ℂ a 2)‖ₑ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := χ.exists_besovNorm_le_sobolev a
  refine ⟨C, hC, fun f ↦ ?_⟩
  let u := f.toTemperedDistributionCLM V ℂ volume
  have hsq : χ.besovNorm a 2 2 u ^ 2 =
      ∑' j, (weight a j * distLpNorm 2 (χ.blockOp j u)) ^ 2 := by
    rw [besovNorm, eLpNorm_count_eq _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, besovSeq]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hblock (j : ℕ) : distLpNorm 2 (χ.blockOp j u) =
      eLpNorm (χ.schwartzBlockOp j f : V → ℂ) 2 volume := by
    rw [blockOp, schwartzBlockOp]
    exact distLpNorm_fourierMultiplier_schwartz (χ.blockSchwartz j).hasTemperateGrowth f
  have hJ : distLpNorm 2 (TemperedDistribution.besselPotential V ℂ a u) =
      ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
        PDEResLib.BesselPotentialSpace V ℂ a 2)‖ₑ := by
    rw [PDEResLib.BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm,
      TemperedDistribution.besselPotential]
    exact distLpNorm_fourierMultiplier_schwartz (by fun_prop) f
  simp_rw [← hblock, ← hsq]
  rw [← hJ]
  exact ENNReal.pow_le_pow_left (hbound u)

/-- Uniform \(L^p\) bound for the Fourier block of a Schwartz function. -/
theorem eLpNorm_schwartz_fourierBlock_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    (f : 𝓢(V, ℂ)) :
    eLpNorm (χ.schwartzBlockOp j f : V → ℂ) p volume ≤
      χ.blockConst * eLpNorm f p volume := by
  rw [schwartzBlockOp,
    ← distLpNorm_fourierMultiplier_schwartz (χ.blockSchwartz j).hasTemperateGrowth,
    ← distLpNorm_toTemperedDistribution_schwartz]
  exact χ.distLpNorm_blockOp_le j _

/-- Uniform \(L^p\) bound for the low frequency projection of a Schwartz function. -/
theorem eLpNorm_schwartz_fourierLow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    (f : 𝓢(V, ℂ)) :
    eLpNorm (χ.schwartzLowOp j f : V → ℂ) p volume ≤
      χ.lowConst 1 * eLpNorm f p volume := by
  rw [schwartzLowOp, ← distLpNorm_fourierMultiplier_schwartz (χ.lowSchwartz j).hasTemperateGrowth,
    ← distLpNorm_toTemperedDistribution_schwartz]
  exact χ.distLpNorm_lowOp_le' j _

/-- A low Fourier projection is uniformly bounded in every Bessel
potential norm. -/
theorem enorm_besselPotential_ofSchwartz_fourierLow_le (a : ℝ) (j : ℕ) (f : 𝓢(V, ℂ)) :
    ‖(PDEResLib.BesselPotentialSpace.ofSchwartz (χ.schwartzLowOp j f) :
        PDEResLib.BesselPotentialSpace V ℂ a 2)‖ₑ ≤
      χ.lowConst 1 * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
        PDEResLib.BesselPotentialSpace V ℂ a 2)‖ₑ := by
  rw [PDEResLib.BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm,
    PDEResLib.BesselPotentialSpace.enorm_ofSchwartz_eq_eLpNorm]
  have hcomm : fourierMultiplierCLM ℂ (PDEResLib.bracketWeight a) (χ.schwartzLowOp j f) =
      χ.schwartzLowOp j (fourierMultiplierCLM ℂ (PDEResLib.bracketWeight a) f) := by
    rw [schwartzLowOp,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (χ.lowSchwartz j).hasTemperateGrowth
        (PDEResLib.hasTemperateGrowth_bracketWeight a),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (PDEResLib.hasTemperateGrowth_bracketWeight a)
        (χ.lowSchwartz j).hasTemperateGrowth, mul_comm]
  rw [hcomm]
  exact χ.eLpNorm_schwartz_fourierLow_le j _

/-- Low frequency projections converge in the Schwartz topology. -/
theorem tendsto_schwartz_fourierLow (f : 𝓢(V, ℂ)) :
    Tendsto (fun j ↦ χ.schwartzLowOp j f) atTop (𝓝 f) := by
  have hF : Tendsto (fun u : 𝓢(V, ℂ) ↦ 𝓕⁻ u) (𝓝 (𝓕 f)) (𝓝 (𝓕⁻ (𝓕 f))) :=
    (FourierTransform.fourierInvCLM ℂ 𝓢(V, ℂ)).continuous.tendsto (𝓕 f)
  have h := hF.comp (χ.tendsto_smulLeft_lowSchwartz (𝓕 f))
  change Tendsto (fun j ↦ 𝓕⁻ (smulLeftCLM ℂ (χ.lowSchwartz j : V → ℂ) (𝓕 f)))
    atTop (𝓝 (𝓕⁻ (𝓕 f))) at h
  simpa only [schwartzLowOp, fourierMultiplierCLM_apply,
    FourierTransform.fourierInv_fourier_eq] using h

/-- A finite sum of dyadic symbols acts as a sum of Fourier projections. -/
theorem fourierMultiplier_block_sum (S : Finset ℕ) (f : 𝓢(V, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ
      (⇑(∑ k ∈ S, χ.blockSchwartz k) : V → ℂ) f =
      ∑ k ∈ S, χ.schwartzBlockOp k f := by
  have hm : (⇑(∑ k ∈ S, χ.blockSchwartz k) : V → ℂ) =
      (fun x ↦ ∑ k ∈ S, χ.blockSchwartz k x) := by
    funext x
    simp only [sum_apply]
  simp only [schwartzBlockOp]
  rw [hm, SchwartzMap.fourierMultiplierCLM_sum ℂ
    (fun k _ ↦ (χ.blockSchwartz k).hasTemperateGrowth), sum_apply]

omit [MeasurableSpace V] [BorelSpace V] in
/-- A difference of two low symbols is the intervening sum of dyadic symbols. -/
theorem lowSchwartz_sub_eq_sum_blockSchwartz
    {i j : ℕ} (hij : i ≤ j) :
    χ.lowSchwartz j - χ.lowSchwartz i =
      ∑ k ∈ Finset.Ico (i + 1) (j + 1), χ.blockSchwartz k := by
  ext x
  simp only [sub_apply, Besov.Cutoff.lowSchwartz_apply, Besov.Cutoff.blockSchwartz_apply,
    sum_apply, ← Complex.ofReal_sub, ← Complex.ofReal_sum]
  rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hij), χ.sum_range_block, χ.sum_range_block]

/-- Finite frequency windows obey the same Sobolev square-sum
estimate as single frequency blocks. -/
theorem exists_tsum_weight_mul_eLpNorm_sum_fourierBlock_sq_le (a : ℝ) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : ℕ → Finset ℕ)
      (_ : ∀ j, S j ⊆ Finset.Icc (j - r) (j + r)) (f : 𝓢(V, ℂ)),
      ∑' j, (weight a j *
        eLpNorm (⇑(∑ k ∈ S j, χ.schwartzBlockOp k f)) 2 volume) ^ 2 ≤
        C * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
          PDEResLib.BesselPotentialSpace V ℂ a 2)‖ₑ ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := χ.exists_tsum_weight_mul_eLpNorm_fourierBlock_sq_le a
  let A := ENNReal.ofReal ((2 : ℝ) ^ (|a| * r)) * ((2 * r + 1 : ℕ) : ℝ≥0∞)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  refine ⟨A ^ 2 * K ^ 2, ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) (ENNReal.pow_ne_top hK),
    fun S hS f ↦ ?_⟩
  let B (k : ℕ) := χ.schwartzBlockOp k f
  let n (k : ℕ) := eLpNorm (B k : V → ℂ) 2 volume
  have hn (j : ℕ) : eLpNorm (⇑(∑ k ∈ S j, B k)) 2 volume ≤ ∑ k ∈ S j, n k := by
    rw [show (⇑(∑ k ∈ S j, B k) : V → ℂ) =
      (∑ k ∈ S j, (B k : V → ℂ)) from funext fun x ↦ by simp only [sum_apply, Finset.sum_apply]]
    exact eLpNorm_sum_le one_le_two
  have h := (ENNReal.tsum_le_tsum fun j ↦
    ENNReal.pow_le_pow_left (mul_le_mul_right (hn j) (weight a j))).trans
      (tsum_weight_mul_sum_window_sq_le r a S hS n)
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (by simpa only [mul_pow] using hbound f) _

/-- The wide projection used for separated inputs has a square-summable
Sobolev profile, uniformly in the center of the window. -/
theorem exists_tsum_weight_mul_eLpNorm_fourierLow_sub_sq_le
    (a : ℝ) (r t : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(V, ℂ),
      ∑' j, (weight a j * eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
        (⇑(χ.lowSchwartz (j + t) - χ.lowSchwartz (j - r)) : V → ℂ) f : V → ℂ)
          2 volume) ^ 2 ≤
        C * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
          PDEResLib.BesselPotentialSpace V ℂ a 2)‖ₑ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := χ.exists_tsum_weight_mul_eLpNorm_sum_fourierBlock_sq_le a (max r t)
  let S (j : ℕ) := Finset.Ico (j - r + 1) (j + t + 1)
  have hS (j : ℕ) : S j ⊆ Finset.Icc (j - max r t) (j + max r t) := by
    intro k hk
    have hmem : j - r + 1 ≤ k ∧ k < j + t + 1 := Finset.mem_Ico.mp hk
    exact Finset.mem_Icc.mpr ⟨by have := le_max_left r t; omega,
      by have := le_max_right r t; omega⟩
  refine ⟨C, hC, fun f ↦ ?_⟩
  have he (j : ℕ) : SchwartzMap.fourierMultiplierCLM ℂ
      (⇑(χ.lowSchwartz (j + t) - χ.lowSchwartz (j - r)) : V → ℂ) f =
        ∑ k ∈ S j, χ.schwartzBlockOp k f := by
    rw [χ.lowSchwartz_sub_eq_sum_blockSchwartz (by omega : j - r ≤ j + t)]
    exact χ.fourierMultiplier_block_sum _ _
  simpa only [he] using hb S hS f

end Besov.Cutoff
