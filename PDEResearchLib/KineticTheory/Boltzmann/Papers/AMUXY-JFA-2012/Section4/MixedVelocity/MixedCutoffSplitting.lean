import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedVelocity.MixedEvenEstimate
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundWeightCommutator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing

/-! # The even remainder and the scalar cancellation at positive cutoff

This file decomposes the cutoff mixed pairing of Proposition 4.5 in [AMUXY12],
`(T_ε(f, m₁, m₂), g)` with Maxwellian derivatives `m₁ = ∂^{E₁} μ^{1/2}`, `m₂ = ∂^{E₂} μ^{1/2}`.
After
collision reversal it is `∫ f_* m₁ (m₂'_* g' - m₂_* g) dμ`, which is split, following the
decomposition `μ_{1*} μ'_2 - μ'_{1*} μ_2` used in the paper, into

* an even remainder `evenCrossBackground m₁ m₂ v' v_* (v - v') f_* g'`, gaining a second moment
  in the displacement;
* an odd part, which integrates to zero by the symmetry `d ↦ -d` of the displacement at fixed
  partner and outgoing velocity;
* a reference term minus the loss term, which by the cancellation lemma equals
  `∫_w m₂ f ∫_v m₁ g S_ε(|v - w|)`.

## Main definitions

* `mixedReferenceIntegrand m₁ m₂ f g`: the reference gain term with both Gaussian factors at the
  perturbation velocities.

## Main results

* `mixedGaussianNorm_ne_top_schwartz`: finiteness of `‖μ^{1/103} g‖_{L²}` for Schwartz `g`.
* `IsPowerLawNonCutoff.testedMixedCollision_cutoff_eq`: the pairing equals the even remainder
  plus the scalar cancellation term.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "Y" => V × (V × Ω)
local notation "S" => 𝓢(V, ℝ)
local notation "G" => backgroundGaussian
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)

/-- The Gaussian reference term in the cancellation decomposition.
Both Gaussian factors are at the perturbation velocities: `(m₁ g)(v') (m₂ f)(v_*)`. -/
def mixedReferenceIntegrand (m₁ m₂ f g : V → ℝ) (x : Z) : ℝ :=
  let u := postVel x.1.1 x.1.2 x.2
  (m₁ u * g u) * (m₂ x.1.2 * f x.1.2)

/-- The reference integrand is integrable at positive cutoff for Schwartz `f, g`. -/
private theorem integrable_mixedReference_cutoff {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (E₁ E₂ : List V) (f g : S) :
    Integrable (mixedReferenceIntegrand (maxwellianDerivative E₁) (maxwellianDerivative E₂) f g)
      (K.angularTruncation ε).collisionMeasure := by
  obtain ⟨C, hC, hMom⟩ := hK.exists_lintegral_mixedGaussianWeight_cutoff_le hk hkin hε
  obtain ⟨A, hA, ha, _⟩ := exists_maxwellianDerivative_bounds E₁
  obtain ⟨B, hB, hb, _⟩ := exists_maxwellianDerivative_bounds E₂
  let J := K.angularTruncation ε
  let W := mixedGaussianWeight (1 / 80) (fun _ => 1)
  let L (x : Z) := mixedReferenceIntegrand (maxwellianDerivative E₁) (maxwellianDerivative E₂) f g x
  have hL : Measurable L := by unfold L mixedReferenceIntegrand; fun_prop
  have hAmp (u : V) : G (3 / 16) u ≤ G (1 / 80) u := by
    unfold backgroundGaussian
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg ‖u‖]
  have hpt (x : Z) : ‖L x‖ₑ ≤ ENNReal.ofReal (A * B) *
      (W (collisionPair x) * ‖f x.1.2‖ₑ * ‖g (postVel x.1.1 x.1.2 x.2)‖ₑ) := by
    let u := postVel x.1.1 x.1.2 x.2
    let w := x.1.2
    have h₁ := ENNReal.ofReal_le_ofReal
      ((ha u).trans (mul_le_mul_of_nonneg_left (hAmp u) hA))
    have h₂ := ENNReal.ofReal_le_ofReal
      ((hb w).trans (mul_le_mul_of_nonneg_left (hAmp w) hB))
    unfold L mixedReferenceIntegrand
    simp only [enorm_mul]
    rw [ofReal_norm, ENNReal.ofReal_mul hA] at h₁
    rw [ofReal_norm, ENNReal.ofReal_mul hB] at h₂
    refine (mul_le_mul' (mul_le_mul_left h₁ _) (mul_le_mul_left h₂ _)).trans_eq ?_
    unfold W mixedGaussianWeight
    simp only [collisionPair, one_mul, ENNReal.ofReal_mul hA]
    rw [ENNReal.ofReal_mul (show 0 ≤ G (1 / 80) (postVel x.1.1 x.1.2 x.2) from Real.exp_nonneg _)]
    change (ENNReal.ofReal A * ENNReal.ofReal (G (1 / 80) u) * ‖g u‖ₑ) *
      (ENNReal.ofReal B * ENNReal.ofReal (G (1 / 80) w) * ‖f w‖ₑ) = _
    dsimp only [u, w]
    ac_rfl
  refine ⟨hL.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
  change (∫⁻ x, ‖L x‖ₑ ∂J.collisionMeasure) < ⊤
  have hb' := lintegral_mono (μ := J.collisionMeasure) hpt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb'
  have hf := mixedDampedWeight_weightedEnergy_ne_top (ρ := 1 / 80) (by norm_num)
    (weightedVelocityEnergy_ne_top_ofSchwartz γ f)
  have hg := mixedDampedWeight_weightedEnergy_ne_top (ρ := 1 / 80) (by norm_num)
    (weightedVelocityEnergy_ne_top_ofSchwartz γ g)
  exact (hb'.trans (mul_le_mul_right (hMom f.continuous.measurable g.continuous.measurable)
    _)).trans_lt
    (by finiteness)

/-- Fubini with the partner velocity `w = v_*` outermost: an integrable function of the collision
variables is integrable on almost every partner slice, and its integral is the iterated one. -/
private theorem collisionMeasure_integral_partner_slices {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {F : Z → ℝ}
    (hF : Integrable F J.collisionMeasure) :
    let D (w : V) (y : V × Ω) := J.B (y.1 - w) y.2 * F ((y.1, w), y.2)
    (∀ᵐ w ∂(volume : Measure V), Integrable (D w) ν) ∧
      (∫ x : Z, F x ∂J.collisionMeasure) = ∫ w : V, ∫ y : V × Ω, D w y ∂ν := by
  intro D
  let H (x : Z) := J.B (x.1.1 - x.1.2) x.2 * F x
  have hH := (integrable_collisionMeasure_iff J hk hb).1 hF
  have hD : Integrable (Function.uncurry D) (volume.prod ν) := by
    change Integrable (H ∘ collisionPartnerFirst.symm) _
    exact measurePreserving_collisionPartnerFirst.symm.integrable_comp_of_integrable hH
  refine ⟨hD.prod_right_ae, ?_⟩
  rw [integral_collisionMeasure J hk hb]
  change (∫ x, H x ∂((volume.prod volume).prod (sphereMeasure 3))) = _
  rw [← measurePreserving_collisionPartnerFirst.symm.integral_comp' H]
  exact integral_prod _ hD

/-- The part of the mixed gain odd in the common displacement integrates
to zero at fixed incoming partner and outgoing first velocity. -/
private theorem integral_mixedOdd_eq_zero {J : CollisionKernel 3} (hk : Measurable J.kin)
    (hb : Measurable J.ang) (m₁ m₂ f g : V → ℝ) :
    let O (x : Z) :=
      let u := postVel x.1.1 x.1.2 x.2
      let d := x.1.1 - u
      ((m₁ (u + d) * m₂ (x.1.2 + d) - m₁ (u - d) * m₂ (x.1.2 - d)) / 2) *
        f x.1.2 * g u
    Integrable O J.collisionMeasure → (∫ x, O x ∂J.collisionMeasure) = 0 := by
  intro O hi
  obtain ⟨hs, he⟩ := collisionMeasure_integral_partner_slices hk hb hi
  rw [he]
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with w hw
  let F (v : V) (r t : ℝ) (d : V) := J.kin r * J.ang t *
    (((m₁ (v + d) * m₂ (w + d) - m₁ (v - d) * m₂ (w - d)) / 2) * f w * g v)
  have hodd (v : V) (r t : ℝ) (d : V) : F v r t (-d) = -F v r t d := by
    simp only [F, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  exact integral_prod_eq_zero_of_odd w hodd hw

/-- The cancellation lemma: the reference term minus the loss term is the scalar integral
against the cancellation kernel `S_ε(|v - w|)`. -/
private theorem mixedReference_sub_loss_eq_cancellation {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (m₁ m₂ f g : V → ℝ) (hp : Measurable (fun v => m₁ v * g v)) :
    let J := K.angularTruncation ε
    let L (x : Z) := (m₁ x.1.1 * g x.1.1) * (m₂ x.1.2 * f x.1.2)
    Integrable (mixedReferenceIntegrand m₁ m₂ f g) J.collisionMeasure →
    Integrable L J.collisionMeasure →
      (∫ x, mixedReferenceIntegrand m₁ m₂ f g x - L x ∂J.collisionMeasure) =
        ∫ w : V, (m₂ w * f w) * ∫ v : V, (m₁ v * g v) *
          cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖ := by
  intro J L hRef hLoss
  let R := mixedReferenceIntegrand m₁ m₂ f g
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  obtain ⟨hR, _⟩ := collisionMeasure_integral_partner_slices (J := J) hk hb hRef
  obtain ⟨hL, _⟩ := collisionMeasure_integral_partner_slices (J := J) hk hb hLoss
  obtain ⟨_, he⟩ := collisionMeasure_integral_partner_slices (J := J) hk hb (hRef.sub hLoss)
  change (∫ x, (R - L) x ∂J.collisionMeasure) = _
  rw [he]
  apply integral_congr_ae
  filter_upwards [hR, hL] with w hRw hLw
  let P (v : V) := m₁ v * g v
  let D (y : V × Ω) := ‖y.1 - w‖ ^ γ *
    J.ang (⟪y.1 - w, (y.2 : V)⟫ / ‖y.1 - w‖)
  let a := m₂ w * f w
  have hdef (y : V × Ω) : J.B (y.1 - w) y.2 = D y := by
    simp only [D, CollisionKernel.B, J, CollisionKernel.angularTruncation, hkin _ (norm_nonneg _)]
  simp_rw [hdef] at hRw hLw ⊢
  change (∫ y : V × Ω, D y * (P (postVel y.1 w y.2) * a - P y.1 * a) ∂ν) = _
  by_cases ha : a = 0
  · simp [a, ha]
  have hiG : Integrable (fun y : V × Ω => D y * P (postVel y.1 w y.2)) ν := by
    refine (hRw.const_mul a⁻¹).congr (ae_of_all _ fun y => ?_)
    change a⁻¹ * (D y * (P (postVel y.1 w y.2) * a)) = _
    field_simp
  have hiL : Integrable (fun y : V × Ω => D y * P y.1) ν := by
    refine (hLw.const_mul a⁻¹).congr (ae_of_all _ fun y => ?_)
    change a⁻¹ * (D y * (P y.1 * a)) = _
    field_simp
  simp_rw [← sub_mul, ← mul_assoc, integral_mul_const]
  rw [mul_comm, integral_prod _ ((hiG.sub hiL).congr (ae_of_all _ fun y => by simp [mul_sub]))]
  exact congrArg (a * ·) (integral_cutoff_productDifference_eq_cancellationKernel
    (by decide) hK.forward_supported hK.measurable_angular hε.le (fun u => u ^ γ)
    (by fun_prop) w hp hiG hiL)

/-- The Gaussian norm used by the continuous mixed form is finite on the
velocity core: `‖μ^{1/103} g‖_{L²} < ∞` for Schwartz `g`. -/
theorem mixedGaussianNorm_ne_top_schwartz (g : S) : mixedGaussianNorm g ≠ ⊤ := by
  let Q := stdMaxwellianPowerRealSchwartz 3 (1 / 103) (by norm_num)
  let G₀ := SchwartzMap.smulLeftCLM ℝ (Q : V → ℝ) g
  have he : (G₀ : V → ℝ) = fun v => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v := by
    funext v
    rw [SchwartzMap.smulLeftCLM_apply_apply Q.hasTemperateGrowth, smul_eq_mul,
      stdMaxwellianPowerRealSchwartz_apply]
  rw [mixedGaussianNorm, ← he]
  exact (G₀.memLp 2 volume).eLpNorm_ne_top

/-- The positive-cutoff mixed pairing is the even remainder together with
the scalar cancellation term. The odd part is zero by collision symmetry. Explicitly
`(T_ε(f, m₁, m₂), g) = ∫ mixedEvenIntegrand m₁ m₂ f g dμ_ε + ∫_w m₂ f ∫_v m₁ g S_ε(|v - w|)`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.testedMixedCollision_cutoff_eq
    {K : CollisionKernel 3} {s γ ε : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (E₁ E₂ : List V) (f g : S) :
    let J := K.angularTruncation ε
    let m₁ := maxwellianDerivative E₁
    let m₂ := maxwellianDerivative E₂
    testedCollisionT J f m₁ m₂ g =
      (∫ x : Z, mixedEvenIntegrand m₁ m₂ f g x ∂J.collisionMeasure) +
        ∫ w : V, (m₂ w * f w) * ∫ v : V, (m₁ v * g v) *
          cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖ := by
  intro J m₁ m₂
  let R := mixedReferenceIntegrand m₁ m₂ f g
  let E := mixedEvenIntegrand m₁ m₂ f g
  let L (x : Z) := (m₁ x.1.1 * g x.1.1) * (m₂ x.1.2 * f x.1.2)
  let A (x : Z) := f x.1.2 * m₁ x.1.1 * (m₂ (collisionPair x).2.2 * g (collisionPair x).2.1)
  let O (x : Z) :=
    let u := postVel x.1.1 x.1.2 x.2
    let d := x.1.1 - u
    ((m₁ (u + d) * m₂ (x.1.2 + d) - m₁ (u - d) * m₂ (x.1.2 - d)) / 2) *
      f x.1.2 * g u
  obtain ⟨_, hT, hiA, hiL₀⟩ := testedCollisionT_cutoff_eq_incoming hK hk hkin hε m₂ f m₁ g
  have hiL : Integrable L J.collisionMeasure := hiL₀.congr (ae_of_all _ fun x => by unfold L; ring)
  have hiR : Integrable R J.collisionMeasure := integrable_mixedReference_cutoff hK hk hkin hε E₁
    E₂ f g
  obtain ⟨C, hC, hbound⟩ := hK.exists_lintegral_mixedEvenIntegrand_le hk hkin E₁ E₂
  have hiE : Integrable E J.collisionMeasure := by
    have hm : Measurable E := by unfold E mixedEvenIntegrand evenCrossBackground; fun_prop
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
    have hf := mixedGaussianNorm_ne_top_schwartz f
    have hg := mixedGaussianNorm_ne_top_schwartz g
    exact ((lintegral_mono' (collisionMeasure_angularTruncation_le K ε) le_rfl).trans
      (hbound f.continuous.measurable g.continuous.measurable)).trans_lt (by finiteness)
  have he (x : Z) : A x - R x - E x = O x := by
    have hpost : postVelStar x.1.1 x.1.2 x.2 =
        x.1.2 + (x.1.1 - postVel x.1.1 x.1.2 x.2) := by
      rw [show postVelStar x.1.1 x.1.2 x.2 =
        (postVelStar x.1.1 x.1.2 x.2 - x.1.2) + x.1.2 by abel,
        postVelStar_sub_self, neg_sub, add_comm]
    simp only [A, R, E, O, mixedReferenceIntegrand, mixedEvenIntegrand, evenCrossBackground,
      collisionPair, hpost, add_sub_cancel]
    ring
  have hiO : Integrable O J.collisionMeasure := ((hiA.sub hiR).sub hiE).congr
    (ae_of_all _ fun x => he x)
  have hO := integral_mixedOdd_eq_zero (J := J) hk (K.measurable_angularTruncation_ang
    hK.measurable_angular ε) m₁ m₂ f g hiO
  have hmain (x : Z) : f x.1.2 * m₁ x.1.1 *
      (m₂ (collisionPair x).2.2 * g (collisionPair x).2.1 - m₂ x.1.2 * g x.1.1) =
        ((R x - L x) + E x) + O x := by
    rw [← he]
    unfold A L
    ring
  rw [hT]
  simp_rw [hmain]
  change (∫ x, ((R - L + E) + O) x ∂J.collisionMeasure) = _
  rw [integral_add' ((hiR.sub hiL).add hiE) hiO, hO, add_zero, integral_add' (hiR.sub hiL) hiE]
  rw [add_comm]
  exact congrArg ((∫ x, E x ∂J.collisionMeasure) + ·)
    (mixedReference_sub_loss_eq_cancellation hK hk hkin hε m₁ m₂ f g
      (m₁.continuous.measurable.mul g.continuous.measurable) hiR hiL)

end KineticTheory.Boltzmann.AMUXY.JFA
