import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.WeightedFrozenEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.GraphSignTest

/-! # Integrating the sign-part collision estimates in position -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff
open TransportEnergySpace

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3

/-- Transport potential of the spatial weight, including the Gaussian damping. -/
def spatialPositivityPotential (α κ : ℝ) (z : Phase) : ℝ :=
  transportDeriv (spatialEnergyWeight α) z / spatialEnergyWeight α z -
    κ * (1 + ‖z.2‖ ^ 2)

theorem continuous_spatialPositivityPotential (α κ : ℝ) :
    Continuous (spatialPositivityPotential α κ) :=
  (continuous_transportDeriv_div (contDiff_spatialEnergyWeight α)
    (fun z => Real.rpow_pos_of_pos (bracket_pos z.1) _)).sub (by fun_prop)

theorem spatialPositivityPotential_le (α κ : ℝ) (z : Phase) :
    spatialPositivityPotential α κ z ≤
      (3 * ‖α‖) * bracket z.2 - κ * bracket z.2 ^ 2 := by
  have hPos : 0 < spatialEnergyWeight α z := Real.rpow_pos_of_pos (bracket_pos z.1) _
  have h := norm_transportWeight_spatialEnergyWeight_le α z
  rw [← transportDeriv_eq_transportWeight ((contDiff_spatialEnergyWeight α).differentiable
    (by simp))] at h
  have hTr : transportDeriv (spatialEnergyWeight α) z / spatialEnergyWeight α z ≤
      (3 * ‖α‖) * bracket z.2 :=
    (div_le_iff₀ hPos).mpr ((le_abs_self _).trans (h.trans_eq (mul_assoc _ _ _).symm))
  rw [spatialPositivityPotential, bracket_sq]
  exact sub_le_sub_right hTr _

theorem abs_spatialPositivityPotential_le {κ : ℝ} (hκ : 0 ≤ κ) (α : ℝ) (z : Phase) :
    |spatialPositivityPotential α κ z| ≤ (3 * ‖α‖ + κ) * bracket z.2 ^ 2 := by
  have hPos : 0 < spatialEnergyWeight α z := Real.rpow_pos_of_pos (bracket_pos z.1) _
  have h := norm_transportWeight_spatialEnergyWeight_le α z
  rw [← transportDeriv_eq_transportWeight ((contDiff_spatialEnergyWeight α).differentiable
    (by simp))] at h
  have hTr : |transportDeriv (spatialEnergyWeight α) z / spatialEnergyWeight α z| ≤
      (3 * ‖α‖) * bracket z.2 := by
    rw [abs_div, abs_of_pos hPos]
    exact (div_le_iff₀ hPos).mpr (h.trans_eq (mul_assoc _ _ _).symm)
  have hb : bracket z.2 ≤ bracket z.2 ^ 2 := by
    have := one_le_bracket z.2
    nlinarith [mul_nonneg (bracket_pos z.2).le (sub_nonneg.mpr this)]
  unfold spatialPositivityPotential
  rw [← bracket_sq]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (mul_nonneg hκ (sq_nonneg _)), add_mul]
    exact add_le_add (hTr.trans (mul_le_mul_of_nonneg_left hb (by positivity))) le_rfl)

/-- Soft-potential velocity moments and the transport error are absorbed by
the Gaussian damping. -/
theorem exists_soft_negativeWork_moment_le {p κ A Ct : ℝ} (hp : p < 2) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hCt : 0 ≤ Ct) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : V → ℝ}, Measurable g → weightedVelocityEnergy 2 g ≠ ⊤ →
      A * (weightedVelocityEnergy p g).toReal ≤
        C * (weightedVelocityEnergy 0 g).toReal + κ * (weightedVelocityEnergy 2 g).toReal -
          Ct * (weightedVelocityEnergy 1 g).toReal := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_velocityEnergy_toReal_le_damping hp (half_pos hκ) hA
  obtain ⟨C₂, hC₂, h₂⟩ := exists_velocityEnergy_toReal_le_damping one_lt_two (half_pos hκ) hCt
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {g} hg hf => ?_⟩
  linarith only [h₁ hg hf, h₂ hg hf]

/-- In the hard branch the collision form absorbs the transport error. -/
theorem exists_hard_negativeWork_moment_le {K : CollisionKernel 3} {s γ Ct : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hp : 2 ≤ γ + 2 * s) (hCt : 0 ≤ Ct) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : V → ℝ}, Measurable g → nonIsotropicEnergy K g ≠ ⊤ →
      Ct * (weightedVelocityEnergy 1 g).toReal ≤
        C * (weightedVelocityEnergy 0 g).toReal + (1 / 40 : ℝ) *
          (nonIsotropicEnergy K g).toReal := by
  obtain ⟨B, hB, hEnergy⟩ := hK.exists_weightedVelocityEnergy_le
  let ε := 1 / (40 * (B.toReal + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C, hC, hInterp⟩ := exists_velocityEnergy_toReal_le_damping one_lt_two hε hCt
  refine ⟨C, hC, fun {g} hg hE => ?_⟩
  have hm := (velocityEnergy_mono hp g).trans (hEnergy hg)
  have hfin : B * nonIsotropicEnergy K g ≠ ⊤ := by finiteness
  have hR := ENNReal.toReal_mono hfin hm
  rw [ENNReal.toReal_mul] at hR
  have hεB : ε * B.toReal ≤ 1 / 40 := by
    dsimp only [ε]
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
  refine (hInterp hg (ne_top_of_le_ne_top hfin hm)).trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_left hR hε.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hεB ENNReal.toReal_nonneg)

private theorem integrable_weightedPhase_sq {f : Phase → ℝ} (hf : MemLp f 2 volume)
    (hm : MemLp (fun z => bracket z.2 * f z) 2 volume) {p : ℝ} (hp : p ≤ 2) :
    Integrable (fun z : Phase => bracket z.2 ^ p * f z ^ 2) volume := by
  have hW : Continuous (fun z : Phase => bracket z.2 ^ p) :=
    (continuous_bracket_rpow p).comp continuous_snd
  refine hm.integrable_sq.mono' (hW.aestronglyMeasurable.mul (hf.1.pow 2))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)), mul_pow]
  exact mul_le_mul_of_nonneg_right ((bracket_rpow_mono (ξ := z.2) hp).trans_eq
    (Real.rpow_two _)) (sq_nonneg _)

/-- Integrate a velocity-slice bound with the transport and damping potentials. -/
theorem spatial_negativeWork_le {α κ C : ℝ} (hκ : 0 ≤ κ) {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hm : MemLp (fun z => bracket z.2 * f z) 2 volume)
    {B : V → ℝ} (hB : Integrable B volume)
    (h : ∀ᵐ x : V, let E (p : ℝ) := (weightedVelocityEnergy p (fun v => f (x, v))).toReal
      B x ≤ C * E 0 + κ * E 2 - (3 * ‖α‖) * E 1) :
    (∫ x, B x) + (∫ z, spatialPositivityPotential α κ z * f z ^ 2) ≤
      C * (∫ z, f z ^ 2) := by
  have hI₀ := integrable_weightedPhase_sq hf₂ hm (by norm_num : (0 : ℝ) ≤ 2)
  have hI₁ := integrable_weightedPhase_sq hf₂ hm (by norm_num : (1 : ℝ) ≤ 2)
  have hI₂ := integrable_weightedPhase_sq hf₂ hm (le_rfl : (2 : ℝ) ≤ 2)
  obtain ⟨hE₀, hEq₀⟩ := integrable_spatial_velocityEnergy 0 hf hI₀
  obtain ⟨hE₁, hEq₁⟩ := integrable_spatial_velocityEnergy 1 hf hI₁
  obtain ⟨hE₂, hEq₂⟩ := integrable_spatial_velocityEnergy 2 hf hI₂
  have hInt := integral_mono_ae hB (((hE₀.const_mul C).add (hE₂.const_mul κ)).sub
    (hE₁.const_mul (3 * ‖α‖))) h
  have he := integral_sub ((hE₀.const_mul C).add (hE₂.const_mul κ)) (hE₁.const_mul (3 * ‖α‖))
  simp only [Pi.add_apply] at he
  simp only [Pi.sub_apply, Pi.add_apply] at hInt
  rw [he, integral_add (hE₀.const_mul C) (hE₂.const_mul κ), integral_const_mul, integral_const_mul,
    integral_const_mul, hEq₀, hEq₁, hEq₂] at hInt
  have hPot : Integrable (fun z => spatialPositivityPotential α κ z * f z ^ 2) volume := by
    have hmeas : Measurable (fun z => spatialPositivityPotential α κ z * f z ^ 2) :=
      (continuous_spatialPositivityPotential α κ).measurable.mul (hf.pow_const 2)
    refine (hI₂.const_mul (3 * ‖α‖ + κ)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs (spatialPositivityPotential α κ z),
      Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_spatialPositivityPotential_le hκ α z) (sq_nonneg _)
  have hb := integral_mono_ae hPot
    ((hI₁.const_mul (3 * ‖α‖)).sub (hI₂.const_mul κ))
    (ae_of_all _ fun z =>
      (mul_le_mul_of_nonneg_right (spatialPositivityPotential_le α κ z) (sq_nonneg (f z))).trans_eq
        (by simp only [Pi.sub_apply, Real.rpow_one, Real.rpow_two]; ring))
  simp only [Pi.sub_apply] at hb
  have he' := integral_sub (hI₁.const_mul (3 * ‖α‖)) (hI₂.const_mul κ)
  rw [he', integral_const_mul, integral_const_mul] at hb
  simp only [Real.rpow_zero, one_mul] at hInt
  linarith only [hInt, hb]

end KineticTheory.Boltzmann.AMUXY.ARMA
