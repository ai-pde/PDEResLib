import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Sobolev

/-! # Microscopic projection on the Schwartz core -/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

/-- The normalized hydrodynamic polynomials have temperate growth. -/
private theorem hasTemperateGrowth_hydroPoly_zero_one {d : ℕ} (i : HydroIdx d) :
    (hydroPoly (0 : Vel d) 1 i).HasTemperateGrowth := by
  cases i with
  | mass => exact Function.HasTemperateGrowth.const (E := Vel d) (1 : ℝ)
  | mom j =>
    have he : hydroPoly (0 : Vel d) 1 (.mom j) = EuclideanSpace.proj (𝕜 := ℝ) j := by
      funext v
      simp [hydroPoly]
    rw [he]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth
  | energy =>
    let c := (√(2 * d : ℝ))⁻¹
    have he : hydroPoly (0 : Vel d) 1 .energy =
        ((fun v : Vel d => ‖v‖ ^ 2) - fun _ => (d : ℝ)) * fun _ => c := by
      funext v
      simp [hydroPoly, c, div_eq_mul_inv]
    rw [he]
    exact ((Function.hasTemperateGrowth_norm_sq (Vel d)).sub
      (Function.HasTemperateGrowth.const (E := Vel d) (d : ℝ))).mul
      (Function.HasTemperateGrowth.const c)

/-- The normalized macroscopic basis on the Schwartz core. -/
def macroBasisSchwartz {d : ℕ} (i : HydroIdx d) : 𝓢(Vel d, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (hydroPoly (0 : Vel d) 1 i)
    (stdMaxwellianPowerRealSchwartz d (1 / 2) (by norm_num))

/-- `macroBasisSchwartz i v` equals `macroBasis 0 1 i v`. -/
@[simp]
theorem macroBasisSchwartz_apply {d : ℕ} (i : HydroIdx d) (v : Vel d) :
    macroBasisSchwartz i v = macroBasis 0 1 i v := by
  rw [macroBasisSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_hydroPoly_zero_one i)]
  simp [macroBasis, stdMaxwellian, Real.sqrt_eq_rpow,
    smul_eq_mul]

/-- The microscopic projection preserves the Schwartz class. -/
def subMacroProjSchwartz {d : ℕ} (g : 𝓢(Vel d, ℝ)) : 𝓢(Vel d, ℝ) :=
  g - ∑ i, (∫ w, g w * macroBasis 0 1 i w) • macroBasisSchwartz i

/-- `subMacroProjSchwartz g v` equals `g v - macroProj 0 1 g v`. -/
@[simp]
theorem subMacroProjSchwartz_apply {d : ℕ} (g : 𝓢(Vel d, ℝ)) (v : Vel d) :
    subMacroProjSchwartz g v = g v - macroProj 0 1 g v := by
  simp [subMacroProjSchwartz, macroProj, smul_eq_mul]

/-- Every polynomially weighted squared velocity moment is finite on
the Schwartz core. -/
theorem weightedVelocityEnergy_ne_top_ofSchwartz {d : ℕ} (p : ℝ) (g : 𝓢(Vel d, ℝ)) :
    weightedVelocityEnergy p g ≠ ⊤ := by
  let h := SchwartzMap.smulLeftCLM ℝ (fun v : Vel d => bracket v ^ (p / 2)) g
  have ht : (fun v : Vel d => bracket v ^ (p / 2)).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have hmem := h.memLp 2 two_ne_zero volume
  have hfin := hmem.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hmem.aestronglyMeasurable] at hfin
  simp only [ENNReal.toReal_ofNat, one_div] at hfin
  have he (v : Vel d) : ‖h v‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (bracket v ^ p * g v ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
    congr 1
    have heh : h v = bracket v ^ (p / 2) * g v :=
      SchwartzMap.smulLeftCLM_apply_apply ht g v
    rw [heh, mul_pow, pow_two (bracket v ^ (p / 2)),
      ← Real.rpow_add (lt_of_lt_of_le zero_lt_one (one_le_bracket _))]
    rw [show p / 2 + p / 2 = p by ring]
  simp_rw [he] at hfin
  intro heq
  rw [weightedVelocityEnergy] at heq
  exact hfin (by rw [heq, ENNReal.top_rpow_of_pos (by norm_num)])

/-- Schwartz inputs meet the weighted (L^2) premises for the B2 bound at
every polynomial velocity weight. -/
theorem memLp_bracket_rpow_mul_sub_macroProj {d : ℕ} (p : ℝ) (g : 𝓢(Vel d, ℝ)) :
    MemLp (fun v => bracket v ^ p * (g v - macroProj 0 1 g v)) 2 volume := by
  let h := SchwartzMap.smulLeftCLM ℝ (fun v : Vel d => bracket v ^ p) (subMacroProjSchwartz g)
  have ht : (fun v : Vel d => bracket v ^ p).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have he (v : Vel d) : h v = bracket v ^ p * (g v - macroProj 0 1 g v) := by
    rw [show h v = _ from SchwartzMap.smulLeftCLM_apply_apply ht _ v]
    simp [smul_eq_mul]
  rw [← funext he]
  exact h.memLp 2 two_ne_zero volume

end KineticTheory.Boltzmann
