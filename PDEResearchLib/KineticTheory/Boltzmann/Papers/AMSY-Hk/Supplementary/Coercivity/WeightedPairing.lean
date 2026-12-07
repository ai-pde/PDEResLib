import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

open scoped SchwartzMap

/-! # The cutoff limit of the polynomially weighted diagonal pairing -/

open MeasureTheory Metric Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- At a positive cutoff the weighted diagonal pairing splits into the signed
moment, the cosine square, and the two cancelled commutator terms. -/
theorem cutoff_weighted_self_eq_cancelled_terms {K : CollisionKernel 3}
    {s γ k ε : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    (hk₀ : 0 ≤ k) (hp : 0 ≤ 2 * k - 3 - γ) (hε : 0 < ε) {F f : V → ℝ}
    (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hf : Measurable f)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|)) :
    let u (v : V) := bracket v ^ k * f v
    let a := commutatorCosine k
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    let G (v : V) := bracket v ^ (-2 : ℝ) * u v
    let W (x : Z) := a (t x) * ⟪x.1.2, p x - x.1.1⟫ * u (p x) * F x.1.2
    let J := K.angularTruncation ε
    Integrable (fun v => bracket v ^ γ * u v ^ 2) →
    Integrable (regularCosineCommutatorIntegrand k F f u) K.collisionMeasure →
    (Integrable (fun x => W x * G x.1.1) J.collisionMeasure ∧
      Integrable (fun x => W x * G (p x)) J.collisionMeasure) →
    Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
      (-(angularCosineLoss J (2 * k - 3 - γ) / 2) *
        (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) -
        (∫ x, cosineCollisionSquare k F u x ∂J.collisionMeasure) / 2 +
        (∫ x, regularCosineCommutatorIntegrand k F f u x ∂J.collisionMeasure) +
        k * (∫ x, oddCommutatorIntegrandOnFunctions a F u u x ∂J.collisionMeasure)) := by
  intro u a p t G W J hui hR hraw
  let M := ∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2
  let R := regularCosineCommutatorIntegrand k F f u
  let O (x : Z) := W x * G x.1.1
  let E (x : Z) := F x.1.2 * f x.1.1 * u (p x) *
    (bracket (p x) ^ k - bracket x.1.1 ^ k * a (t x))
  have he (x : Z) : E x = R x + k * O x := by
    have hcos : 0 ≤ Real.cos (Real.arccos (t x) / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.arccos_nonneg (t x), Real.pi_pos],
        by linarith [Real.arccos_le_pi (t x)]⟩
    have hG : G x.1.1 = bracket x.1.1 ^ (k - 2) * f x.1.1 := by
      dsimp [G, u]
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), sub_eq_add_neg, add_comm]
    simp only [E, R, O, W, hG, a, commutatorCosine, p, t,
      regularCosineCommutatorIntegrand, regularCommutatorIntegrand]
    rw [Real.mul_rpow (bracket_pos _).le hcos]
    ring
  have hRε := hR.mono_measure (collisionMeasure_angularTruncation_le K ε)
  have hOε := hraw.1
  have hEε : Integrable E J.collisionMeasure :=
    (hRε.add (hOε.const_mul k)).congr (ae_of_all _ fun x => (he x).symm)
  have hEI : (∫ x, E x ∂J.collisionMeasure) =
      (∫ x, R x ∂J.collisionMeasure) + k * ∫ x, O x ∂J.collisionMeasure := by
    simp_rw [he]
    rw [integral_add hRε (hOε.const_mul k), integral_const_mul]
  have hcut := cutoff_weighted_self_eq_moment_sub_add_of_integrable hK hfwd hk hkin hγ
    hk₀ hp hε hF hF₀ hf hFi hui (Or.inr hEε)
  change Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
    -(angularCosineLoss J (2 * k - 3 - γ) / 2) * M -
    (∫ x, cosineCollisionSquare k F u x ∂J.collisionMeasure) / 2 +
    ∫ x, E x ∂J.collisionMeasure at hcut
  rw [hcut, hEI]
  have hcancel := integral_collision_displacement_eq_integral_difference (J := J) hk
    (K.measurable_angularTruncation_ang hK.measurable_ang ε)
    (fun _ t => a t) F G u (hraw.1) (hraw.2)
  change (∫ x, O x ∂J.collisionMeasure) =
    ∫ x, W x * (G x.1.1 - G (p x)) ∂J.collisionMeasure at hcancel
  rw [hcancel]
  have hEO : (∫ x, W x * (G x.1.1 - G (p x)) ∂J.collisionMeasure) =
      ∫ x, oddCommutatorIntegrandOnFunctions a F u u x ∂J.collisionMeasure := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp [W, G, p, t, oddCommutatorIntegrandOnFunctions]
      ring
  rw [hEO]
  ring

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- For a Maxwellian plus perturbation, the cutoff limit uses the Lebesgue
moments in (3.14) and the intrinsic finite collision-energy domain of the test. -/
theorem tendsto_cutoff_weighted_self_maxwellian_add_of_energy {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) {g f : V → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (hgm : N[3 + γ + 2 * s,1,g] ≠ ⊤)
    (hgn : N[k + γ / 2,2,g] ≠ ⊤) (hfn : N[k + γ / 2,2,f] ≠ ⊤) :
    let F (v : V) := stdMaxwellian 3 v + g v
    let u (v : V) := bracket v ^ k * f v
    (∀ v, 0 ≤ F v) →
    collisionDifferenceEnergyWith K F u ≠ ⊤ →
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F f
      (fun v => bracket v ^ k * u v)) (𝓝[>] 0) (𝓝 (weightedSelfCollision K γ k F f)) := by
  intro F u hF₀ hE
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hM (v : V) : M v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hFm (w : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hG : N[w,p,g] ≠ ⊤) : N[w,p,F] ≠ ⊤ := by
    let A (v : V) := bracket v ^ w * M v
    let B (v : V) := bracket v ^ w * g v
    have hA : Measurable A := (continuous_bracket_rpow _).measurable.mul M.continuous.measurable
    have hB : Measurable B := (continuous_bracket_rpow _).measurable.mul hg
    have he : (fun v => bracket v ^ w * F v) = A + B := by
      funext v
      change bracket v ^ w * (stdMaxwellian 3 v + g v) =
        bracket v ^ w * M v + bracket v ^ w * g v
      rw [hM, mul_add]
    rw [he]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨weightedSchwartz_eLpNorm_ne_top _ _ _, hG⟩)
      (eLpNorm_add_le hA.aestronglyMeasurable hB.aestronglyMeasurable hp)
  refine tendsto_cutoff_weighted_self_of_energy hK hfwd hk hkin hγ hγ₁ hs hk₁
    (continuous_maxwellian.measurable.add hg) hF₀ hf ?_ ?_ ?_ hfn hE
  · exact hFm _ le_rfl (ne_top_of_le_ne_top hgm (weightedNorm_mono (by linarith) 1 g))
  · intro h
    exact hFm _ le_rfl (ne_top_of_le_ne_top hgm (weightedNorm_mono (by linarith) 1 g))
  · exact hFm _ (by norm_num) hgn

/-- The difference square is integrable at each positive angular cutoff
under the partner and test moments of the diagonal pairing. -/
theorem integrable_collisionDifference_sq_angularTruncation_of_moments
    {K : CollisionKernel 3} {s γ ε : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) (hε : 0 < ε)
    {F u : V → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v) (hu : Measurable u)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|))
    (hui : Integrable (fun v => bracket v ^ γ * u v ^ 2)) :
    let J := K.angularTruncation ε
    Integrable (fun x : Z => F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2)
      J.collisionMeasure := by
  intro J
  let p (x : Z) := postVel x.1.1 x.1.2 x.2
  let D (x : Z) := F x.1.2 * (u (p x) - u x.1.1) ^ 2
  have hD₀ (x : Z) : 0 ≤ D x := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hp : Measurable p := by unfold p; fun_prop
  have hD : Measurable D := by unfold D; fun_prop
  have hi := integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ
    hε hF hu hFi hui
  have ho := integrable_outgoing_sq_angularTruncation hK hfwd hk hkin hγ hε hF hu hFi hui
  exact ((ho.add hi).const_mul 2).mono'
    hD.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hD₀ x)]
      have hn : (u (p x) - u x.1.1) ^ 2 ≤ 2 * (u (p x) ^ 2 + u x.1.1 ^ 2) := by
        nlinarith only [sq_nonneg (u (p x) + u x.1.1)]
      refine (mul_le_mul_of_nonneg_left hn (hF₀ _)).trans_eq ?_
      dsimp only [p, Pi.add_apply]
      ring)

/-- The cutoff energy diverges when the full energy is infinite, even though the
weighted (L¹) and (L²) assumptions give a finite energy at every positive cutoff. -/
theorem tendsto_cutoff_collisionDifferenceEnergyWith_toReal_atTop_of_moments
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    {F u : V → ℝ} (hF : Measurable F) (hF₀ : ∀ v, 0 ≤ F v) (hu : Measurable u)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|))
    (hui : Integrable (fun v => bracket v ^ γ * u v ^ 2))
    (hE : collisionDifferenceEnergyWith K F u = ⊤) :
    Tendsto (fun ε => (collisionDifferenceEnergyWith (K.angularTruncation ε) F u).toReal)
      (𝓝[>] 0) atTop := by
  refine tendsto_cutoff_collisionDifferenceEnergyWith_toReal_atTop K hk hK.measurable_ang
    hF hu ?_ hE
  intro ε hε
  have hDi := integrable_collisionDifference_sq_angularTruncation_of_moments
    hK hfwd hk hkin hγ hε hF hF₀ hu hFi hui
  have hD₀ (x : Z) : 0 ≤ F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2 :=
    mul_nonneg (hF₀ _) (sq_nonneg _)
  unfold collisionDifferenceEnergyWith
  rw [← ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ hD₀)]
  exact ENNReal.ofReal_ne_top

end KineticTheory.Boltzmann.AMSY
