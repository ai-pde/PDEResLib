import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement

/-! # Dissipation of the sum of the two splitting trajectories -/

open MeasureTheory Set PDEResLib
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Addition preserves almost-everywhere equality of component velocity distributions. -/
private theorem sum_velocity_distribution
    {s k l : ℝ} {m₀ : ℝ≥0}
    (u v : WeightedJet s m₀ l) (f g : WeightedJet 0 m₀ k) (a : SpatialDerivative)
    (hu : ∀ᵐ x : Position ∂volume,
      (u.component a x).toDistribution = (f.component a x).toDistribution)
    (hv : ∀ᵐ x : Position ∂volume,
      (v.component a x).toDistribution = (g.component a x).toDistribution) :
    ∀ᵐ x : Position ∂volume,
      ((u + v).component a x).toDistribution = ((f + g).component a x).toDistribution := by
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (u.component a) (v.component a),
    Lp.coeFn_add (f.component a) (g.component a), hu, hv] with x h₁ h₂ h₃ h₄
  change ((u.component a + v.component a) x).toDistribution =
    ((f.component a + g.component a) x).toDistribution
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply,
    WeightedBesselPotentialSpace.toDistribution_add,
    WeightedBesselPotentialSpace.toDistribution_add,
    h₃, h₄]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dissipation budget for the reconstructed polynomial solution is
bounded by twice the sum of the budgets of the two summands. -/
theorem HasVelocityDissipation.add_splitting {s γ T k A B : ℝ} {m₀ : ℝ≥0}
    {f g : ℝ → WeightedJet 0 m₀ k}
    (hf : HasVelocityDissipation s γ T f A) (hg : HasVelocityDissipation s γ T g B) :
    HasVelocityDissipation s γ T (fun t => f t + g t) (2 * (A + B)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  obtain ⟨u, hu, hU, hA⟩ := hf
  obtain ⟨v, hv, hV, hB⟩ := hg
  refine ⟨fun t => u t + v t, hu.add hv, ?_, ?_⟩
  · filter_upwards [hU, hV] with t ht ht' a
    exact sum_velocity_distribution (u t) (v t) (f t) (g t) a (ht a) (ht' a)
  · have hNu := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
    have hNv := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
    have hM := hu.add hv
    have hNm := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
    have hb : (∫ t, ‖u t + v t‖ ^ 2 ∂ν) ≤ ∫ t, 2 * (‖u t‖ ^ 2 + ‖v t‖ ^ 2) ∂ν := by
      refine integral_mono hNm ((hNu.add hNv).const_mul 2) fun t => ?_
      have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u t) (v t)) 2
      exact ht.trans (by nlinarith only [sq_nonneg (‖u t‖ - ‖v t‖)])
    rw [integral_const_mul, integral_add hNu hNv] at hb
    exact hb.trans_lt (mul_lt_mul_of_pos_left (add_lt_add hA hB) (by norm_num))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Removing the forward time weight from (E1) or (E2) produces the
unweighted dissipation budget in the local solution class. -/
theorem hasVelocityDissipation_of_time_weighted_lift {s γ T k lam A : ℝ} {m₀ : ℝ≥0}
    (hlam : 0 ≤ lam) (f : ℝ → WeightedJet 0 m₀ k)
    (z : ℝ → WeightedJet s m₀ (k + γ / 2)) :
    let ν := volume.restrict (Ioo 0 T)
    MemLp z 2 ν →
    (∀ᵐ t ∂ν, ∀ a : SpatialDerivative, ∀ᵐ x : Position ∂volume,
      ((z t).component a x).toDistribution =
        (((Real.exp (lam * t) : ℂ) • f t).component a x).toDistribution) →
    (∫ t, ‖z t‖ ^ 2 ∂ν) < A → HasVelocityDissipation s γ T f A := by
  intro ν hz he hA
  let c (t : ℝ) : ℂ := Real.exp (-(lam * t))
  let d (t : ℝ) : ℂ := Real.exp (lam * t)
  let u (t : ℝ) := c t • z t
  have hNorm : ∀ᵐ t ∂ν, ‖c t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    change ‖(Real.exp (-(lam * t)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam ht.1.le))
  have hc : Continuous c := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
  have hcLp : MemLp c ⊤ ν := memLp_top_of_bound hc.aestronglyMeasurable 1 hNorm
  have hu : MemLp u 2 ν :=
    (ContinuousLinearMap.lsmul ℂ ℂ).memLp_of_bilin 2 hcLp hz
  refine ⟨u, hu, ?_, ?_⟩
  · filter_upwards [he] with t ht a
    have hscale : c t * d t = 1 := by
      rw [show c t * d t = (↑(Real.exp (-(lam * t)) * Real.exp (lam * t)) : ℂ) from
        (Complex.ofReal_mul _ _).symm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one]
    have hu' : (u t).component a = c t • (z t).component a := map_smul _ _ _
    have hf' : (d t • f t).component a = d t • (f t).component a := map_smul _ _ _
    have ht' : ∀ᵐ x : Position ∂volume, ((z t).component a x).toDistribution =
        ((d t • f t).component a x).toDistribution := ht a
    rw [hf'] at ht'
    rw [hu']
    filter_upwards [ht', Lp.coeFn_smul (c t) ((z t).component a),
      Lp.coeFn_smul (d t) ((f t).component a)] with x hx hx' hx''
    rw [hx', Pi.smul_apply, WeightedBesselPotentialSpace.toDistribution_smul, hx, hx'',
      Pi.smul_apply, WeightedBesselPotentialSpace.toDistribution_smul, smul_smul, hscale, one_smul]
  · have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
    have hi' := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).1 hz
    refine (integral_mono_ae hi hi' ?_).trans_lt hA
    filter_upwards [hNorm] with t ht
    have h := mul_le_mul_of_nonneg_right ht (norm_nonneg (z t))
    rw [one_mul] at h
    change ‖u t‖ ^ 2 ≤ ‖z t‖ ^ 2
    rw [show ‖u t‖ = ‖c t‖ * ‖z t‖ from norm_smul _ _]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2

end KineticTheory.Boltzmann.AMSY
