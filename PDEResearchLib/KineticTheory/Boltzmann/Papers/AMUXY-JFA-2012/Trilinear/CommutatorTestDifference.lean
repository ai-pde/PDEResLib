import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.CommutatorMoment

/-! # The regular-velocity commutator term with a difference on the test -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- Local notation for `(V × V) × (V × V)`. -/
local notation "P" => (V × V) × (V × V)
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- AMUXY JFA 2012, Proposition 3.13, term A. Splitting the outgoing
Maxwellian lets pre/post reversal put the test's squared increment in the
usual collision difference energy. -/
theorem JFAKernel.exists_lintegral_regularized_commutator_testDifference_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := (weightedVelocityEnergy b f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (f g h : S),
      (∫⁻ x : Z, ‖(M (postVelStar x.1.1 x.1.2 x.2)) ^ (1 / 2 : ℝ) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
        f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)‖ₑ
        ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (if 0 ≤ β then L β f * L (a + β) g
          else min (L 0 f * L (a + β) g) (L β f * L a g)) *
          (nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
  intro β a L
  let R := K.regularizedPower γ
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hinput⟩ := exists_lintegral_regularized_gaussian_weightIncrement_sq_mul_le
    hC hK.forward_supported hK.s_pos.le hK.s_lt_one γ ℓ hℓ (ρ := 1 / 2) (by norm_num)
  obtain ⟨J, hJ, _, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨b, hb, ha⟩ := hJ.grazing_asymptotic
  obtain ⟨B, hB, htest⟩ :=
    exists_collisionDifferenceEnergyWith_regularized_maxwellian_rpow_le_nonIsotropicEnergy
      J hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported hJ.measurable_angular
      hJ.angular_mass_finite hkin ha (ρ := 1 / 2) (by norm_num)
  let p : ℝ := 1 / 2
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨A ^ p * B ^ p, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp hA)
    (ENNReal.rpow_ne_top_of_nonneg hp hB), fun f g h => ?_⟩
  let q (v : V) := M v ^ (1 / 4 : ℝ)
  let W (v : V) := bracket v ^ ℓ
  let X (x : P) := q x.2.2 * (W x.2.1 - W x.1.1) * f x.1.2 * g x.1.1
  let Y (x : P) := q x.2.2 * (h x.2.1 - h x.1.1)
  let m := R.collisionMeasure
  have hq : Continuous q := continuous_maxwellian.rpow_const
    (fun v => Or.inl (stdMaxwellian_pos v).ne')
  have hW : Continuous W := continuous_bracket_rpow _
  have hf := f.continuous
  have hg := g.continuous
  have hh := h.continuous
  have hX : Continuous X := by unfold X; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have hq₂ (v : V) : q v ^ 2 = M v ^ (1 / 2 : ℝ) := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos v).le]
    norm_num
  have hEq (x : Z) : X (collisionPair x) * Y (collisionPair x) =
      M (postVelStar x.1.1 x.1.2 x.2) ^ (1 / 2 : ℝ) *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ) *
      f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) := by
    simp only [X, Y, W, collisionPair, ← hq₂]
    ring
  simp_rw [← hEq, enorm_mul]
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    (f := fun x : Z => ‖X (collisionPair x)‖ₑ) (g := fun x => ‖Y (collisionPair x)‖ₑ)
    (hX.comp continuous_collisionPair).measurable.enorm.aemeasurable
    (hY.comp continuous_collisionPair).measurable.enorm.aemeasurable
  refine hc.trans ?_
  let I := if 0 ≤ β then weightedVelocityEnergy β f * weightedVelocityEnergy (a + β) g
    else min (weightedVelocityEnergy 0 f * weightedVelocityEnergy (a + β) g)
      (weightedVelocityEnergy β f * weightedVelocityEnergy a g)
  have hx : (∫⁻ x : Z, ‖X (collisionPair x)‖ₑ ^ (2 : ℝ) ∂m) ≤ A * I := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (hinput true f.continuous.measurable g.continuous.measurable)
    rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    simp only [X, W, collisionPair, mul_pow, hq₂, if_true]
    congr 1
    ring
  have hy : (∫⁻ x : Z, ‖Y (collisionPair x)‖ₑ ^ (2 : ℝ) ∂m) ≤ B * nonIsotropicEnergy K h := by
    change (∫⁻ x : Z, ‖Y (collisionPair x)‖ₑ ^ (2 : ℝ) ∂(R.collisionMeasure)) ≤ _
    have heq : (∫⁻ x : Z, ‖Y (collisionPair x)‖ₑ ^ (2 : ℝ) ∂(R.collisionMeasure)) =
        collisionDifferenceEnergyWith R (fun v => M v ^ (1 / 2 : ℝ)) h := by
      rw [← lintegral_map (hY.measurable.enorm.pow_const _)
        (continuous_collisionPair (d := 3)).measurable,
        map_collisionPair_eq R hRm hK.measurable_angular,
        lintegral_map (hY.measurable.enorm.pow_const _)
          (continuous_swap.comp continuous_collisionPair).measurable]
      apply lintegral_congr
      intro x
      rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      simp only [Y, Function.comp_apply, collisionPair, Prod.fst_swap, Prod.snd_swap, mul_pow, hq₂]
      rw [← neg_sub (h (postVel x.1.1 x.1.2 x.2)), neg_sq]
      norm_num
    rw [heq]
    have heR : J.regularizedPower γ = R := by
      unfold R CollisionKernel.regularizedPower
      simp only [hAng]
    simpa only [heR, nonIsotropicEnergy, he] using htest h
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hx hp) (ENNReal.rpow_le_rpow hy hp)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp]
  have heI : I ^ p = if 0 ≤ β then L β f * L (a + β) g
      else min (L 0 f * L (a + β) g) (L β f * L a g) := by
    have hm {u v : ℝ≥0∞} : (min u v) ^ p = min (u ^ p) (v ^ p) :=
      Monotone.map_min (fun _ _ h => ENNReal.rpow_le_rpow h hp)
    unfold I L
    split_ifs <;> simp only [hm, ENNReal.mul_rpow_of_nonneg _ _ hp, p]
  rw [heI]
  ac_rfl

end KineticTheory.Boltzmann.AMUXY.JFA
