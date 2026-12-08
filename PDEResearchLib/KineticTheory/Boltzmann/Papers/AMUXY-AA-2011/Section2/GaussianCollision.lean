import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.SharpUpperBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
/-! # The Gaussian-input Q term in AA 2011, Proposition 2.4 -/
open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open NonCutoff
local notation "V" => Vel 3
local notation "R" => 𝓢(V, ℝ)
local notation "cS" => fun f : R => SchwartzMap.postcompCLM Complex.ofRealCLM f
/-- A fixed Schwartz multiplier supplies the weighted first moment
and an unweighted square norm for the first collision input. -/
private theorem exists_gaussianInput_le (p : ℝ) (m : R) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : R,
      eLpNorm (fun v => bracket v ^ p * (m v * f v)) 1 volume +
        eLpNorm (fun v => m v * f v) 2 volume ≤ B * eLpNorm (f : V → ℝ) 2 volume := by
  let w (v : V) := bracket v ^ p
  let M := SchwartzMap.smulLeftCLM ℝ w m
  have hw : w.HasTemperateGrowth := by
    simp only [w, bracket_rpow_eq]
    fun_prop
  have hM : (M : V → ℝ) = fun v => w v * m v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul]
  have hfin₁ := (M.memLp 2 volume).eLpNorm_ne_top
  have hfin₂ := (m.memLp ⊤ volume).eLpNorm_ne_top
  refine ⟨eLpNorm (M : V → ℝ) 2 volume + eLpNorm (m : V → ℝ) ⊤ volume,
    ENNReal.add_ne_top.2 ⟨hfin₁, hfin₂⟩, fun f => ?_⟩
  have h₁ := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := 2) (q := 2) (r := 1)
    f.continuous.aestronglyMeasurable M.continuous.aestronglyMeasurable
  have h₂ := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := volume) 2
    f.continuous.aestronglyMeasurable (m : V → ℝ)
  have hEq : (fun v => bracket v ^ p * (m v * f v)) = (M : V → ℝ) • (f : V → ℝ) := by
    funext v
    change w v * (m v * f v) = M v * f v
    rw [congrFun hM v, mul_assoc]
  rw [hEq, add_mul]
  exact add_le_add h₁ h₂
/-- The first term of the splitting in Proposition 2.4 is controlled
by He's estimate for the exact kinetic power. -/
theorem exists_backgroundWeakCollision_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (m : R) :
    let w := s + γ / 2
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g u : R,
      ‖weakCollision K (fun v => m v * f v) g (cS u)‖ₑ ≤
        B * eLpNorm (f : V → ℝ) 2 volume *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ (2 * s) w 2)‖ₑ *
            ‖(WeightedBesselPotentialSpace.ofSchwartz (cS u) :
              WeightedBesselPotentialSpace V ℂ 0 w 2)‖ₑ) := by
  intro w
  obtain ⟨J, hJ, _, hk, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C₀, htail⟩ := hJ.exists_angular_tail_bound
  have hβ : 0 < γ + 2 * s := hhard
  have hw : 0 ≤ w := hhard.weight_pos.le
  obtain ⟨D, hD, h⟩ :=
    htail.exists_enorm_weakCollision_power_weighted_le (a := 2 * s) (b := 0)
      hJ.forward_supported hJ.s_pos hJ.s_lt_one (by linarith) (by linarith [hJ.s_pos]) le_rfl
      (by ring) hk (w₁ := w) (w₂ := w) (δ := 1) (by norm_num) (by dsimp [w]; ring)
  have hp : 0 ≤ γ + 2 * s := hβ.le
  obtain ⟨E, hE, hGaussian⟩ := exists_gaussianInput_le (γ + 2 * s) m
  refine ⟨D * E, ENNReal.mul_ne_top hD hE, fun f g u => ?_⟩
  let F := cS (SchwartzMap.smulLeftCLM ℝ (m : V → ℝ) f)
  have hF (v : V) : F v = ((m v * f v : ℝ) : ℂ) := by
    simp only [F, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
    rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul]
  have hReal (z : R) (v : V) : (cS z v).im = 0 := by simp [SchwartzMap.postcompCLM_apply]
  have hb := h F (cS g) (cS u) (by simp [hF]) (hReal g) (hReal u)
  simp only [max_eq_right (neg_nonpos.mpr hw), add_zero, if_pos hβ, max_eq_left hp,
    max_eq_right (neg_nonpos.mpr hp), Real.rpow_zero, one_mul,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hb
  have hFreal : (fun v => (F v).re) = fun v => m v * f v := by
    funext v
    simp [hF]
  rw [← hFreal]
  have he : weakCollision K (fun v => (F v).re) g (cS u) =
      weakCollision J (fun v => (F v).re) g (cS u) := by
    rw [weakCollision_eq_signedWeakCollision K, weakCollision_eq_signedWeakCollision_of_ang_eq hAng]
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [(volume : Measure V).ae_ne v] with vs hvs
    have hr : 0 < ‖v - vs‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvs.symm)
    rw [hK.kinetic_power _ hr, hk _ hr.le]
  rw [he, hFreal]
  simp only [hF, Complex.ofReal_re] at hb
  let H := ‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
    WeightedBesselPotentialSpace V ℂ (2 * s) w 2)‖ₑ *
    ‖(WeightedBesselPotentialSpace.ofSchwartz (cS u) :
      WeightedBesselPotentialSpace V ℂ 0 w 2)‖ₑ
  calc
    _ ≤ D * (eLpNorm (fun v => bracket v ^ (γ + 2 * s) * (m v * f v)) 1 volume +
        eLpNorm (fun v => m v * f v) 2 volume) * H := hb
    _ ≤ D * (E * eLpNorm (f : V → ℝ) 2 volume) * H :=
      mul_le_mul' (mul_le_mul' le_rfl (hGaussian f)) le_rfl
    _ = (D * E) * eLpNorm (f : V → ℝ) 2 volume * H := by rw [mul_assoc D E]
/-- The Gaussian input in Proposition 2.4 specializes the bound to the
half-power Maxwellian. -/
theorem exists_gaussianWeakCollision_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    let w := s + γ / 2
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g u : R,
      ‖weakCollision K (fun v => stdMaxwellian 3 v ^ (1 / 2 : ℝ) * f v) g (cS u)‖ₑ ≤
        B * eLpNorm (f : V → ℝ) 2 volume *
          (‖(WeightedBesselPotentialSpace.ofSchwartz (cS g) :
            WeightedBesselPotentialSpace V ℂ (2 * s) w 2)‖ₑ *
            ‖(WeightedBesselPotentialSpace.ofSchwartz (cS u) :
              WeightedBesselPotentialSpace V ℂ 0 w 2)‖ₑ) := by
  intro w
  obtain ⟨B, hB, h⟩ := exists_backgroundWeakCollision_le hK hhard
    (stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num))
  exact ⟨B, hB, fun f g u => by simpa only [stdMaxwellianPowerRealSchwartz_apply] using h f g u⟩
end KineticTheory.Boltzmann.AMUXY.AA
