import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.GaussianRedistribution
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation

/-! # Test energy after redistributing the Maxwellian in AMUXY §3 -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Local notation for `V × V`. -/
local notation "P" => V × V
/-- Local notation for `P × sphere (0 : V) 1`. -/
local notation "Z" => P × sphere (0 : V) 1
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3
/-- The fourth root of the standard Maxwellian. -/
local notation "q₄" => fun v : V => Real.sqrt (Real.sqrt (M v))

/-- A measurable representative that keeps the angular factor, including
its values at the endpoints. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_kinetic_representative_eq_ang
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ J : CollisionKernel 3, IsPowerLawNonCutoff J s γ ∧ Measurable J.kin ∧
      (∀ r ≥ 0, J.kin r = r ^ γ) ∧ K.collisionMeasure = J.collisionMeasure ∧ J.ang = K.ang := by
  let J : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ, kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hk (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ γ := by simp only [J, abs_of_nonneg hr]
  refine ⟨J, {hK with kinetic_power := fun r hr => hk r hr.le},
    continuous_abs.measurable.pow_const _, hk, ?_, rfl⟩
  exact collisionMeasure_congr_kin_of_pos
    (fun r hr => (hK.kinetic_power r hr).trans (hk r hr.le).symm) rfl

/-- The test-side algebra of (3.1), before estimating the two increments. -/
theorem AMUXY.JFA.gaussianWeightedTestEnergy_one_le (K : CollisionKernel 3) (hk : Measurable K.kin)
    (hb : Measurable K.ang) {h : V → ℝ} (hh : Measurable h) :
    gaussianWeightedTestEnergy K 1 h ≤
      2 * collisionDifferenceEnergyWith K (fun v => Real.sqrt (M v)) h +
        3 * ∫⁻ x : Z, ENNReal.ofReal (h x.1.2 ^ 2 *
          (q₄ (postVel x.1.1 x.1.2 x.2) - q₄ x.1.1) ^ 2) ∂K.collisionMeasure := by
  let F (p : P × P) := ENNReal.ofReal (quarterMaxwellianTestDifference h p ^ 2 +
    quarterMaxwellianDifferenceMul h p ^ 2)
  let A (p : P × P) := ENNReal.ofReal (Real.sqrt (M p.2.2) * (h p.2.1 - h p.1.1) ^ 2)
  let B (p : P × P) := ENNReal.ofReal (h p.1.1 ^ 2 * (q₄ p.2.2 - q₄ p.1.2) ^ 2)
  have hA : Measurable A := by simp only [A, stdMaxwellian_def]; fun_prop
  have hB : Measurable B := by simp only [B, stdMaxwellian_def]; fun_prop
  have hpoint (p : P × P) : F p ≤ 2 * A p + 3 * B p := by
    let u := q₄ p.2.2 * (h p.1.1 - h p.2.1)
    let v := (q₄ p.1.2 - q₄ p.2.2) * h p.1.1
    have he : quarterMaxwellianTestDifference h p = u + v := by
      unfold quarterMaxwellianTestDifference u v
      ring
    have hA' : A p = ENNReal.ofReal (u ^ 2) := by
      simp only [A, u, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      congr 2
      ring
    have hB' : B p = ENNReal.ofReal (v ^ 2) := by
      simp only [B, v, mul_pow]
      congr 1
      ring
    unfold F
    rw [he, hA', hB', ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 3),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    change ENNReal.ofReal ((u + v) ^ 2 + v ^ 2) ≤ _
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u - v)])
  dsimp only
  unfold gaussianWeightedTestEnergy
  simp only [Pi.one_apply, inv_one, one_mul]
  refine (lintegral_mono fun x => hpoint (collisionPair x)).trans_eq ?_
  have hAc : Measurable fun x : Z => A (collisionPair x) :=
    hA.comp continuous_collisionPair.measurable
  have hBc : Measurable fun x : Z => B (collisionPair x) :=
    hB.comp continuous_collisionPair.measurable
  have h2A : Measurable fun x : Z => 2 * A (collisionPair x) := measurable_const.mul hAc
  rw [lintegral_add_left h2A, lintegral_const_mul _ hAc, lintegral_const_mul _ hBc]
  have hAswap :
      (∫⁻ x : Z, A (collisionPair x) ∂K.collisionMeasure) =
        ∫⁻ x : Z, A (collisionPair x).swap ∂K.collisionMeasure := by
    change _ = ∫⁻ x : Z, A ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure
    rw [← lintegral_map hA (measurable_swap.comp continuous_collisionPair.measurable),
      ← map_collisionPair_eq K hk hb, lintegral_map hA continuous_collisionPair.measurable]
  rw [hAswap, lintegral_collisionPair_swap_labels K hk hb hB]
  refine congrArg₂ (fun a b : ℝ≥0∞ => 2 * a + 3 * b) ?_ rfl
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (Real.sqrt (M x.1.2) *
    (h x.1.1 - h (postVel x.1.1 x.1.2 x.2)) ^ 2) = _
  rw [← neg_sub (h (postVel x.1.1 x.1.2 x.2)), neg_sq]

/-- Changing the background from the standard Maxwellian to any positive
power of it preserves the first collision-energy bound on the form domain. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    {K : CollisionKernel 3} {s γ ρ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : V → ℝ}, Measurable g → nonIsotropicEnergy K g ≠ ⊤ →
      collisionDifferenceEnergyWith K (fun v => M v ^ ρ) g ≤ D * nonIsotropicEnergy K g := by
  obtain ⟨J, hJ, hk, hkin, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hb'⟩ := hJ.grazing_asymptotic
  let R := J.regularizedPower γ
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hR (r : ℝ) (hr : 0 < r) : R.kin r = r ^ (0 : ℝ) * bracket r ^ γ := by
    simp only [R, CollisionKernel.regularizedPower, Real.rpow_zero, one_mul,
      bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
  obtain ⟨ε, hε, c, C, hc, hC, hang⟩ := hJ.exists_angular_power_bounds
  obtain ⟨A, hA, hcmp⟩ :=
    exists_collisionDifferenceEnergyWith_gaussian_add_weighted_comparable_of_local_bounds
      J R (ρ := ρ / 2) (by positivity) hJ.s_pos hJ.neg_three_lt_gamma
      (by norm_num : -3 < (0 : ℝ)) (by simpa only [add_zero] using hJ.neg_three_lt_gamma)
      (by ring : γ + 0 = 0 + γ) hε hc hC hk hRm hJ.measurable_angular hJ.forward_supported rfl
      (fun r hr => by simp only [Real.rpow_zero, mul_one, hJ.kinetic_power r hr])
      hR hang (hJ.angular_mass_finite _ hε.1)
  obtain ⟨B, hB, hreg⟩ :=
    exists_collisionDifferenceEnergyWith_regularized_maxwellian_rpow_le_nonIsotropicEnergy
      J hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported
      hJ.measurable_angular hJ.angular_mass_finite hkin hb' hρ
  obtain ⟨E, hE, hW⟩ := hJ.exists_weightedVelocityEnergy_le
  let c₀ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  let Q : ℝ := c₀ ^ ρ / c₀
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hG : (fun v : V => M v ^ ρ) = fun v => Q * collisionGaussian 3 (ρ / 2) v := by
    funext v
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul,
      collisionGaussian, Nat.cast_ofNat]
    change c₀ ^ ρ * Real.exp _ = Q * (c₀ * Real.exp _)
    rw [← mul_assoc, div_mul_cancel₀ _ hc₀.ne']
    congr 2
    ring
  let D := A * (B + ENNReal.ofReal Q * E)
  have hD : D ≠ ⊤ := by dsimp only [D]; finiteness
  have hCore (g : 𝓢(V, ℝ)) :
      collisionDifferenceEnergyWith J (fun v => M v ^ ρ) g ≤ D * nonIsotropicEnergy J g := by
    have h :=
      mul_le_mul_right ((le_self_add : _ ≤ _ +
        weightedVelocityEnergy (γ + 2 * s) g).trans (by
          simpa only [add_zero, weightedVelocityEnergy] using (hcmp g g.continuous.measurable).1))
        (ENNReal.ofReal Q)
    simp_rw [hG] at hreg ⊢
    rw [collisionDifferenceEnergyWith_mul_const_background J hQ]
    refine h.trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal Q) A, mul_assoc, mul_add]
    have hR' := hreg g
    rw [collisionDifferenceEnergyWith_mul_const_background R hQ] at hR'
    refine (mul_le_mul_right (add_le_add hR'
      (mul_le_mul_right (hW g.continuous.measurable) _)) A).trans_eq ?_
    simp only [D, add_mul, mul_assoc]
  refine ⟨D, hD, fun {g} hg hgE => ?_⟩
  have hEg : nonIsotropicEnergy J g ≠ ⊤ := by
    simpa only [nonIsotropicEnergy, ← he] using hgE
  obtain ⟨F, hF, hlim, hpt⟩ := hJ.exists_velocityFormCore hg hEg
  have hFm (n : ℕ) : Measurable (F n : V → ℝ) := (F n).continuous.measurable
  have h := collisionDifferenceEnergyWith_le_liminf J
    ((show Measurable M from continuous_maxwellian.measurable).pow_const ρ) hFm hpt
  have ht := ENNReal.Tendsto.const_mul (a := D)
    (tendsto_nonIsotropicEnergy_of_formCore J hFm hg hF hEg hlim) (Or.inr hD)
  have hbound : collisionDifferenceEnergyWith J (fun v => M v ^ ρ) g ≤
      D * nonIsotropicEnergy J g := by
    rw [← ht.liminf_eq]
    exact h.trans (liminf_le_liminf (Eventually.of_forall fun n => hCore (F n))
      (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
      (isCoboundedUnder_ge_of_le atTop (fun _ => le_top)))
  simpa only [collisionDifferenceEnergyWith, nonIsotropicEnergy, ← he] using hbound

end KineticTheory.Boltzmann
