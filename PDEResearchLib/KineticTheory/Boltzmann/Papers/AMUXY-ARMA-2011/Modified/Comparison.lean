import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.DifferenceEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.KineticFactor

/-! # Comparison of the modified and raw collision pairings -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- At cutoff the difference of the modified and raw forms is a single
gain integral with the Gaussian increment on the collision partner. -/
theorem modifiedCutoffWeakCollision_sub_raw_eq
    {K : CollisionKernel 3} {s γ ε ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hε : 0 < ε) (ht : 0 ≤ ρ - κ * t) (f g h : S) :
    let J := K.angularTruncation ε
    let m := muKappa ρ κ t
    modifiedCutoffWeakCollision J ρ κ t f g h -
      Cutoff.weakCollision J (fun u => m u * f u) g h =
      ∫ v : V, ∫ u : V, ∫ σ : sphere (0 : V) 1, J.B (v - u) σ * f u * g v *
        ((m (postVelStar v u σ) - m u) * h (postVel v u σ)) ∂sphereMeasure 3 := by
  intro J m
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  let J' := R.angularTruncation ε
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  let A (x : Z) := J'.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1
  have him : Integrable A ν := by
    obtain ⟨B, hB⟩ := hR.exists_angular_tail_bound
    apply (R.isGradCutoff_angularTruncation
      (hB.hasFiniteMomentumTransfer (by decide) hR.s_lt_one) hε).integrable_B_mul_mul
      (R.measurable_angularTruncation_ang hR.measurable_angular ε)
      (hk.comp measurable_norm).aemeasurable.aestronglyMeasurable
      f.continuous.measurable.aemeasurable.aestronglyMeasurable
      g.continuous.measurable.aemeasurable.aestronglyMeasurable
    change Integrable (fun x : V × V => f x.2 * g x.1 * R.kin ‖x.1 - x.2‖) _
    simpa only [hkin _ (norm_nonneg _)] using
      integrable_schwartz_mul_schwartz_relative_rpow f g
        (by simpa using hR.neg_three_lt_gamma)
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let L (x : Z) := A x * (m (u' x) * h (v' x) - m x.1.2 * h x.1.1)
  let Q (x : Z) := A x * (m x.1.2 * (h (v' x) - h x.1.1))
  let D (x : Z) := A x * ((m (u' x) - m x.1.2) * h (v' x))
  let H := SchwartzMap.seminorm ℝ 0 0 h
  have hm : Continuous m := by unfold m muKappa; fun_prop
  have hm₁ (v : V) : ‖m v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (muKappa_pos ρ κ t v).le]
    exact Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (mul_nonneg ht (by positivity)))
  have hh (v : V) : ‖h v‖ ≤ H := SchwartzMap.norm_le_seminorm ℝ h v
  have hv' : Continuous v' := by unfold v' postVel; fun_prop
  have hu' : Continuous u' := by unfold u' postVelStar; fun_prop
  have hmul (v u : V) : ‖m u * h v‖ ≤ H := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hm₁ u) (hh v) (norm_nonneg _) zero_le_one
  have hiL : Integrable L ν := by
    have hcont : Continuous fun x : Z => m (u' x) * h (v' x) - m x.1.2 * h x.1.1 := by
      fun_prop
    refine him.mul_bdd (c := H + H) hcont.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (norm_sub_le _ _).trans (add_le_add (hmul _ _) (hmul _ _))
  have hiQ : Integrable Q ν := by
    have hcont : Continuous fun x : Z => m x.1.2 * (h (v' x) - h x.1.1) := by
      fun_prop
    refine him.mul_bdd (c := H + H) hcont.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [mul_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hmul _ _) (hmul _ _))
  have hD (x : Z) : L x - Q x = D x := by dsimp only [L, Q, D]; ring
  have hiD : Integrable D ν := (hiL.sub hiQ).congr (ae_of_all _ hD)
  have hcongr (v u : V) (hu : u ≠ v) (σ : sphere (0 : V) 1) :
      J.B (v - u) σ = J'.B (v - u) σ := by
    have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    simp only [J, J', CollisionKernel.B, CollisionKernel.angularTruncation,
      hAng, hK.kinetic_power _ hz, hkin _ hz.le]
  rw [modifiedCutoffWeakCollision_eq_gain_loss]
  have hL : (∫ v : V, ∫ u : V, ∫ σ : sphere (0 : V) 1,
      J.B (v - u) σ * f u * g v * (m (postVelStar v u σ) * h (postVel v u σ) -
        m u * h v) ∂sphereMeasure 3) = ∫ x, L x ∂ν := by
    rw [← integral_integral_integral_eq_integral_prod hiL]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    exact integral_congr_ae (ae_of_all _ fun σ => by
      dsimp only [L, A, v', u']; rw [hcongr v u hu σ])
  have hQ : Cutoff.weakCollision J (fun u => m u * f u) g h = ∫ x, Q x ∂ν := by
    rw [← integral_integral_integral_eq_integral_prod hiQ]
    unfold Cutoff.weakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    exact integral_congr_ae (ae_of_all _ fun σ => by
      dsimp only [Q, A, v']; rw [hcongr v u hu σ, smul_eq_mul]; ring)
  rw [hL, hQ, ← integral_sub hiL hiQ]
  simp_rw [hD]
  rw [← integral_integral_integral_eq_integral_prod hiD]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
  filter_upwards [Measure.ae_ne volume v] with u hu
  exact integral_congr_ae (ae_of_all _ fun σ => by
    dsimp only [D, A, v', u']; rw [hcongr v u hu σ])

/-- Lemma 2.12 with the time-dependent Gaussian used in §4.1. The bound
is uniform on intervals with positive lower bound for the Gaussian exponent. -/
theorem exists_modified_background_differenceEnergy_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ≤ T, ∀ f h : S,
      collisionDifferenceEnergyWith K (fun v => muKappa ρ κ t v * |f v|) h ≤
        C * eLpNorm f 2 volume * nonIsotropicEnergy K h := by
  let a := ρ - κ * T
  let B := Real.exp (-a) / ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (2 * a)
  obtain ⟨A, hA, hb⟩ := exists_differenceEnergy_maxwellian_abs_le hK hβ
    (show 0 < 2 * a by dsimp only [a]; positivity) 0
  refine ⟨ENNReal.ofReal B * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA,
    fun t ht f h => ?_⟩
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hμ (v : V) : muKappa ρ κ t v ≤ muKappa ρ κ T v := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left ht hκ
    have h₁ : 0 ≤ 1 + ‖v‖ ^ 2 := by positivity
    exact neg_le_neg (mul_le_mul_of_nonneg_right (sub_le_sub_left h ρ) h₁)
  let m (v : V) := stdMaxwellian 3 v ^ (2 * a) * |f v|
  have hm (v : V) : muKappa ρ κ T v * |f v| = B * m v := by
    rw [muKappa_eq_maxwellianPower]
    exact mul_assoc _ _ _
  calc
    _ ≤ collisionDifferenceEnergyWith K (fun v => muKappa ρ κ T v * |f v|) h := by
      unfold collisionDifferenceEnergyWith
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hμ x.1.2) (abs_nonneg _)) (sq_nonneg _)
    _ = ENNReal.ofReal B * collisionDifferenceEnergyWith K m h := by
      rw [show (fun v => muKappa ρ κ T v * |f v|) = fun v => B * m v from funext hm,
        collisionDifferenceEnergyWith_mul_const_background K hB]
    _ ≤ ENNReal.ofReal B * (A * eLpNorm f 2 (volume : Measure V) *
        nonIsotropicEnergy K h) := by
      refine mul_le_mul_right ?_ _
      have hh := hb f h
      simpa only [Real.rpow_zero, one_mul, m] using hh
    _ = _ := by ac_rfl

end KineticTheory.Boltzmann.AMUXY.ARMA
