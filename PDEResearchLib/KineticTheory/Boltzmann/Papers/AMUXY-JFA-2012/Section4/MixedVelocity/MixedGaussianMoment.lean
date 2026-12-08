import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.EvenCrossBackground
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestAbsolute
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRadial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalSegmentMoment
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection

/-! # Bilinear Gaussian moments for the differentiated mixed linear term

The even remainder of the mixed pairing in Proposition 4.5 of [AMUXY12] is bounded by integrals of
the form `∫ a(|v' - v|) G_ρ(v') G_ρ(v_*) |f(v_*)| |g(v')| dμ_K`, with a displacement factor `a` and
Gaussians at the two perturbation velocities. This file bounds such bilinear moments by
Cauchy–Schwarz and pre/post reversal, each factor reducing to a one-particle moment
`∫∫ B a(|v' - v|) G_ρ(v') dv dσ ≤ D ⟨w⟩^β` at fixed partner `w`.

## Main definitions

* `AMUXY.JFA.mixedGaussianWeight ρ a`: the weight `a(|v' - v|) G_ρ(v') G_ρ(v_*)`.
* `AMUXY.JFA.mixedDampedWeight ρ g`: the damped field `G_{ρ/2} g`.

## Main results

* `AMUXY.JFA.lintegral_mixedGaussianWeight_mul_le`: the abstract Cauchy–Schwarz bound.
* `IsPowerLawNonCutoff.exists_lintegral_mixedGaussianWeight_min_le`: with `a(d) = min(d², 1)`,
  the bound by `‖G_{1/160} f‖_{L²_{(γ+2s)/2}} ‖G_{1/160} g‖_{L²_{(γ+2s)/2}}`, uniformly in the
  angular singularity.
* `IsPowerLawNonCutoff.exists_lintegral_mixedGaussianWeight_cutoff_le`: with `a = 1` at a positive
  cutoff.
* `AMUXY.JFA.mixedDampedWeight_weightedEnergy_ne_top`: finiteness of the damped moments.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "P" => (V × V) × (V × V)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "G" => backgroundGaussian

/-- An even displacement factor with Gaussian decay at the two perturbation
velocities in the mixed collision: `a(|v' - v|) G_ρ(v') G_ρ(v_*)` on a pre/post pair. -/
def AMUXY.JFA.mixedGaussianWeight (ρ : ℝ) (a : ℝ → ℝ) (p : P) : ℝ≥0∞ :=
  ENNReal.ofReal (a ‖p.2.1 - p.1.1‖ * G ρ p.2.1 * G ρ p.1.2)

/-- Gaussian damping retained on the input after integrating the partner: `G_{ρ/2}(v) g(v)`. -/
def AMUXY.JFA.mixedDampedWeight (ρ : ℝ) (g : V → ℝ) (v : V) : ℝ := G (ρ / 2) v * g v

/-- The one-sided square moment: if `∫∫ B a(|v' - v|) G_ρ(v') dv dσ ≤ D ⟨w⟩^β` for every partner
`w`, then `∫ mixedGaussianWeight ρ a |g(v_*)|² dμ_K ≤ D ‖G_{ρ/2} g‖²_{L²_{β/2}}`. -/
private theorem AMUXY.JFA.mixedGaussianWeight_sq_le {K : CollisionKernel 3} (hk : Measurable K.kin)
    (hb : Measurable K.ang) {ρ β : ℝ} {a : ℝ → ℝ} (ha : Measurable a)
    (han : ∀ r ≥ 0, 0 ≤ a r) {D : ℝ≥0∞}
    (hD : ∀ w : V, (∫⁻ v : V, ∫⁻ σ : sphere (0 : V) 1,
      ENNReal.ofReal (K.B (v - w) σ * (a ‖postVel v w σ - v‖ * G ρ (postVel v w σ)))
        ∂sphereMeasure 3) ≤ D * ENNReal.ofReal (bracket w ^ β))
    {g : V → ℝ} (hg : Measurable g) :
    (∫⁻ x : Z, mixedGaussianWeight ρ a (collisionPair x) * ‖g x.1.2‖ₑ ^ 2
        ∂K.collisionMeasure) ≤ D * weightedVelocityEnergy β (mixedDampedWeight ρ g) := by
  let b (x : Z) := a ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ * G ρ (postVel x.1.1 x.1.2 x.2)
  have hb' : Measurable b := by
    unfold b
    exact (ha.comp (by fun_prop)).mul (by unfold backgroundGaussian; fun_prop)
  have hbn (x : Z) : 0 ≤ b x := mul_nonneg (han _ (norm_nonneg _)) (Real.exp_nonneg _)
  have hg' : Measurable (mixedDampedWeight ρ g) := by
    unfold mixedDampedWeight backgroundGaussian
    fun_prop
  refine (lintegral_congr fun x => ?_).le.trans
    (lintegral_mul_partner_sq_le_of_slice_le K hk hb hb' hbn hD hg')
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
    mixedGaussianWeight]
  have hnon : 0 ≤ a ‖(collisionPair x).2.1 - (collisionPair x).1.1‖ *
      G ρ (collisionPair x).2.1 * G ρ (collisionPair x).1.2 :=
    mul_nonneg (mul_nonneg (han _ (norm_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  rw [← ENNReal.ofReal_mul hnon]
  congr 1
  have he (w : V) : G (ρ / 2) w ^ 2 = G ρ w := by
    unfold backgroundGaussian
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [b, mixedDampedWeight, collisionPair, mul_pow, he]
  ring

/-- Cauchy–Schwarz and the pre/post label reversal. The same one-particle
Gaussian moment controls both slots of the mixed form:
`∫ mixedGaussianWeight ρ a |f(v_*)| |g(v')| dμ_K` is at most
`D ‖G_{ρ/2} f‖_{L²_{β/2}} ‖G_{ρ/2} g‖_{L²_{β/2}}`. -/
theorem AMUXY.JFA.lintegral_mixedGaussianWeight_mul_le
    {K : CollisionKernel 3} (hk : Measurable K.kin)
    (hb : Measurable K.ang) {ρ β : ℝ} {a : ℝ → ℝ} (ha : Measurable a)
    (han : ∀ r ≥ 0, 0 ≤ a r) {D : ℝ≥0∞}
    (hD : ∀ w : V, (∫⁻ v : V, ∫⁻ σ : sphere (0 : V) 1,
      ENNReal.ofReal (K.B (v - w) σ * (a ‖postVel v w σ - v‖ * G ρ (postVel v w σ)))
        ∂sphereMeasure 3) ≤ D * ENNReal.ofReal (bracket w ^ β))
    {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : Z, mixedGaussianWeight ρ a (collisionPair x) * ‖f x.1.2‖ₑ *
      ‖g (postVel x.1.1 x.1.2 x.2)‖ₑ ∂K.collisionMeasure) ≤
        D * (weightedVelocityEnergy β (mixedDampedWeight ρ f)) ^ (1 / 2 : ℝ) *
          (weightedVelocityEnergy β (mixedDampedWeight ρ g)) ^ (1 / 2 : ℝ) := by
  let W := mixedGaussianWeight ρ a
  have hW : Measurable W := by
    unfold W mixedGaussianWeight
    exact (((ha.comp (by fun_prop)).mul (by unfold backgroundGaussian; fun_prop)).mul
      (by unfold backgroundGaussian; fun_prop)).ennreal_ofReal
  have hS : Measurable (fun p : P => W p * ‖g p.1.2‖ₑ ^ 2) :=
    hW.mul ((hg.enorm.comp measurable_fst.snd).pow_const (2 : ℕ))
  have hflip := lintegral_collisionPair_reverse_eq K hk hb hS
  have he (x : Z) : W ((collisionPair x).2.swap, (collisionPair x).1.swap) =
      W (collisionPair x) := by
    unfold W mixedGaussianWeight
    have hd : x.1.2 - postVelStar x.1.1 x.1.2 x.2 = postVel x.1.1 x.1.2 x.2 - x.1.1 := by
      rw [← neg_sub, postVelStar_sub_self, neg_neg]
    simp only [collisionPair, Prod.snd_swap, Prod.fst_swap, hd]
    congr 1
    ring
  simp only [he, Prod.snd_swap] at hflip
  have hP := lintegral_weighted_product_le (m := K.collisionMeasure) (hW.comp
    continuous_collisionPair.measurable)
    (hf.enorm.comp measurable_fst.snd)
    (hg.enorm.comp (show Measurable (fun x : Z => (collisionPair x).2.1) by fun_prop))
  simp only [Function.comp_apply] at hP
  refine hP.trans ?_
  rw [hflip]
  have hf' := mixedGaussianWeight_sq_le hk hb ha han hD hf
  have hg' := mixedGaussianWeight_sq_le hk hb ha han hD hg
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hf' (by norm_num))
    (ENNReal.rpow_le_rpow hg' (by norm_num))).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  rw [show ∀ (a b c d : ℝ≥0∞), (a * b) * (c * d) = (a * c) * b * d by intros; ac_rfl,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one]

/-- The angular second moment bounds the absolute even part with Gaussian
damping on each input. The constant does not depend on an angular cutoff, since
`min(|v' - v|², 1)` is integrable against the angular kernel. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_mixedGaussianWeight_min_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, mixedGaussianWeight (1 / 80) (fun d => min (d ^ 2) 1) (collisionPair x) *
        ‖f x.1.2‖ₑ * ‖g (postVel x.1.1 x.1.2 x.2)‖ₑ ∂K.collisionMeasure) ≤
          D * (weightedVelocityEnergy (γ + 2 * s) (mixedDampedWeight (1 / 80) f)) ^ (1 / 2 : ℝ) *
            (weightedVelocityEnergy (γ + 2 * s) (mixedDampedWeight (1 / 80) g)) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  have hγ : -(3 : ℝ) < γ + 2 * s := by linarith [hK.neg_three_lt_gamma, hK.s_pos]
  obtain ⟨D, hD, h⟩ := hA.exists_lintegral_min_mul_postGaussian_le
    hK.forward_supported (by decide) hK.s_pos.le hK.s_lt_one
    (by simpa only [Nat.cast_ofNat] using hγ) hkin (ρ := 1 / 80) (by norm_num)
  refine ⟨D, hD, fun hf hg => ?_⟩
  exact lintegral_mixedGaussianWeight_mul_le hk hK.measurable_angular (by fun_prop)
    (fun r _ => le_min (sq_nonneg _) zero_le_one)
    (fun w => by simpa only [mul_assoc, backgroundGaussian] using h w) hf hg

/-- At positive cutoff the same bilinear Gaussian moment bound holds with
no displacement factor. Only finiteness of its constant is needed; it depends on `ε`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_mixedGaussianWeight_cutoff_le
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε) :
    let J := K.angularTruncation ε
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, mixedGaussianWeight (1 / 80) (fun _ => 1) (collisionPair x) *
        ‖f x.1.2‖ₑ * ‖g (postVel x.1.1 x.1.2 x.2)‖ₑ ∂J.collisionMeasure) ≤
          D * (weightedVelocityEnergy γ (mixedDampedWeight (1 / 80) f)) ^ (1 / 2 : ℝ) *
            (weightedVelocityEnergy γ (mixedDampedWeight (1 / 80) g)) ^ (1 / 2 : ℝ) := by
  intro J
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hmass : (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (3 - 2 : ℕ) * K.ang (Real.cos θ))) ≠ ⊤ := by
    simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hK.angular_mass_finite ε hε
  obtain ⟨A, hA⟩ := exists_hasAngularTailBound_zero_angularTruncation K
    hK.measurable_angular hmass
  have hzero : J.ang 1 = 0 := by
    simp [J, CollisionKernel.angularTruncation, angularTruncation, hε.not_gt]
  have hkinJ (r : ℝ) (hr : 0 < r) : J.kin r = r ^ γ * bracket r ^ (0 : ℝ) := by
    change K.kin r = _
    rw [hkin r hr.le, Real.rpow_zero, mul_one]
  obtain ⟨C, hC, h⟩ := exists_lintegral_finiteAngularMass_gaussian_le (by decide : 2 ≤ 3)
    hA (hK.forward_supported.angularTruncation ε) hzero
    (by simpa only [Nat.cast_ofNat] using hK.neg_three_lt_gamma)
    (ρ := 1 / 80) (by norm_num) hkinJ
  refine ⟨C, hC, fun hf hg => ?_⟩
  exact lintegral_mixedGaussianWeight_mul_le (K := J) hk hb measurable_const
    (fun _ _ => zero_le_one) (fun w => by
      simpa only [one_mul, AffineMap.lineMap_apply_one, add_zero, backgroundGaussian] using
        h w 1 ⟨by norm_num, le_rfl⟩) hf hg

/-- Finiteness of a test's ordinary polynomial velocity moment gives
finiteness of its Gaussian-damped moment, since `G_{ρ/2} ≤ 1` for `ρ ≥ 0`. -/
theorem AMUXY.JFA.mixedDampedWeight_weightedEnergy_ne_top {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    {f : V → ℝ} (hf : weightedVelocityEnergy γ f ≠ ⊤) :
    weightedVelocityEnergy γ (mixedDampedWeight ρ f) ≠ ⊤ := by
  apply ne_top_of_le_ne_top hf
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h₁ : G (ρ / 2) v ≤ 1 := by
    unfold backgroundGaussian
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (sq_nonneg _)))
  unfold mixedDampedWeight
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (bracket_rpow_nonneg _ _)
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (Real.exp_nonneg _) h₁)

end KineticTheory.Boltzmann
