import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.AngularDensity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalizedSchwartz
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRemainder
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestFrozen

/-! # AMUXY JFA 2012 local gain commutator in partner-first coordinates -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω
local notation "Y" => V × (V × Ω)
local notation "S" => 𝓢(V, ℝ)
local notation "ν" => Measure.prod (volume : Measure V) (sphereMeasure 3)
local notation "μ" => Measure.prod (volume : Measure V) ν
local notation "M" => stdMaxwellian 3
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)

/-- Collision configurations whose relative speed is at most one. -/
def AMUXY.JFA.nearCommutatorVelocities : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}

private theorem AMUXY.JFA.near_measurable : MeasurableSet nearCommutatorVelocities :=
  measurableSet_le (by fun_prop) measurable_const

/-- A localized gain integrand in partner-first coordinates. -/
def AMUXY.JFA.localGainWith
    (R : V → V → ℝ) (J : CollisionKernel 3) (γ ℓ : ℝ) (f g h : S) (x : Y) : ℝ :=
  let v := x.2.1
  let u := x.1
  let σ := x.2.2
  let w := postVel v u σ
  localAngularDensity J γ u x.2 * (bracket w ^ ℓ - bracket v ^ ℓ) *
    f u * g v * h w * R w (postVelStar v u σ)

private theorem AMUXY.JFA.localGainWith_comp_collisionPartnerFirst {J : CollisionKernel 3} {γ : ℝ}
    (hkin : ∀ r ≥ 0, J.kin r = r ^ γ) (ℓ : ℝ) (f g h : S) {R : V → V → ℝ}
    {m : V → ℝ} (hFactor : ∀ (v u : V) (σ : Ω),
      let w := postVel v u σ
      let y := postVelStar v u σ
      m y = M u ^ (1 / 40 : ℝ) * M v ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) * R w y)
    (x : Z) :
    localGainWith R J γ ℓ (U f) (U g) (U h) (collisionPartnerFirst x) =
      J.B (x.1.1 - x.1.2) x.2 *
        nearCommutatorVelocities.indicator (fun x =>
          f x.1.2 * g x.1.1 * m (collisionPair x).2.2 * h (collisionPair x).2.1 *
            (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)) x := by
  rcases x with ⟨⟨v, u⟩, σ⟩
  let w := postVel v u σ
  let y := postVelStar v u σ
  have hGauss := hFactor v u σ
  change m y = _ at hGauss
  have he : U f u * U g v * U h w * R w y = f u * g v * h w * m y := by
    simp only [gaussianLocalized_apply, hGauss]
    ring
  change localGainWith R J γ ℓ (U f) (U g) (U h) (u, v, σ) = _
  by_cases hr : ‖v - u‖ ≤ 1
  · rw [indicator_of_mem (show ((v, u), σ) ∈ nearCommutatorVelocities from hr)]
    rcases (norm_nonneg (v - u)).eq_or_lt with hz | hz
    · have hv : v = u := sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
      have hp : postVel u u σ = u := by
        simp only [postVel, sub_self, norm_zero, zero_div, zero_smul, add_zero]
        module
      simp [hv, localGainWith, localAngularDensity, collisionPair, hp]
    · simp only [localGainWith, localAngularDensity, if_pos (show ‖v - u‖ ∈ Ioc 0 1 from ⟨hz, hr⟩),
        CollisionKernel.B, hkin _ hz.le, collisionPair]
      calc
        _ = (‖v - u‖ ^ γ * J.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
            (bracket w ^ ℓ - bracket v ^ ℓ)) *
            (U f u * U g v * U h w * R w y) := by ring
        _ = _ := by rw [he]; ring
  · rw [indicator_of_notMem (show ((v, u), σ) ∉ nearCommutatorVelocities from hr)]
    simp [localGainWith, localAngularDensity, show ‖v - u‖ ∉ Ioc (0 : ℝ) 1 from fun hx => hr hx.2]

/-- Change variables once to the partner-first coordinates for a
localized gain with Gaussian weights assigned to the three fields. -/
theorem AMUXY.JFA.localGainWith_integral_eq {J : CollisionKernel 3} {γ ℓ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r ≥ 0, J.kin r = r ^ γ)
    (f g h : S) {R : V → V → ℝ} {m : V → ℝ}
    (hFactor : ∀ (v u : V) (σ : Ω),
      let w := postVel v u σ
      let y := postVelStar v u σ
      m y = M u ^ (1 / 40 : ℝ) * M v ^ (1 / 40 : ℝ) * M w ^ (1 / 40 : ℝ) * R w y)
    (hi : Integrable (fun x : Z =>
      f x.1.2 * g x.1.1 * m (collisionPair x).2.2 * h (collisionPair x).2.1 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)) J.collisionMeasure) :
    Integrable (localGainWith R J γ ℓ (U f) (U g) (U h)) μ ∧
    (∫ x : Z in nearCommutatorVelocities,
      f x.1.2 * g x.1.1 * m (collisionPair x).2.2 * h (collisionPair x).2.1 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure) =
      ∫ x, localGainWith R J γ ℓ (U f) (U g) (U h) x ∂μ := by
  let A (x : Z) := f x.1.2 * g x.1.1 * m (collisionPair x).2.2 * h (collisionPair x).2.1 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
  let B (x : Z) := J.B (x.1.1 - x.1.2) x.2 • nearCommutatorVelocities.indicator A x
  have hAB : B = localGainWith R J γ ℓ (U f) (U g) (U h) ∘ collisionPartnerFirst :=
    funext fun x => (localGainWith_comp_collisionPartnerFirst hkin ℓ f g h hFactor x).symm
  have hiB : Integrable B ((volume.prod volume).prod (sphereMeasure 3)) :=
    (integrable_collisionMeasure_iff J hk hb).mp (hi.indicator near_measurable)
  have hp := measurePreserving_collisionPartnerFirst
  have hiG := (hp.integrable_comp_emb collisionPartnerFirst.measurableEmbedding).1 (hAB ▸ hiB)
  refine ⟨hiG, ?_⟩
  change (∫ x in nearCommutatorVelocities, A x ∂J.collisionMeasure) = _
  rw [← integral_indicator near_measurable, integral_collisionMeasure J hk hb]
  change (∫ x, B x ∂_) = _
  rw [hAB]
  exact hp.integral_comp' _

/-- The near-velocity gain with its residual Maxwellian multiplier. -/
abbrev AMUXY.JFA.localGain := localGainWith localCommutatorGaussian

/-- Change variables in the near-velocity gain after Gaussian localization. -/
theorem AMUXY.JFA.localGain_integral_eq {J : CollisionKernel 3} {γ ℓ : ℝ}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (hkin : ∀ r ≥ 0, J.kin r = r ^ γ)
    (f g h : S)
    (hi : Integrable (fun x : Z => f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)) J.collisionMeasure) :
    Integrable (localGain J γ ℓ (U f) (U g) (U h)) μ ∧
    (∫ x : Z in nearCommutatorVelocities,
      f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
      (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure) =
      ∫ x, localGain J γ ℓ (U f) (U g) (U h) x ∂μ := by
  simpa only [localGain, perturbationTest, Real.sqrt_eq_rpow, mul_assoc] using
    localGainWith_integral_eq hk hb hkin f g h (R := localCommutatorGaussian)
      (m := fun v => M v ^ (1 / 2 : ℝ)) localCommutatorGaussian_factorization
      (by simpa only [perturbationTest, Real.sqrt_eq_rpow, mul_assoc] using hi)

private theorem AMUXY.JFA.localGain_eq_testRemainder_add_frozen (J : CollisionKernel 3) (γ ℓ : ℝ)
    (f g h : S) (x : Y) :
    localGain J γ ℓ f g h x =
      localAngularDensity J γ x.1 x.2 * localTestRemainder ℓ f g h x +
        localIncomingFrozen J γ ℓ f g h x := by
  simp only [localGain, localGainWith, localTestRemainder, localIncomingFrozen]
  ring

/-- The sharp near-velocity contribution to Proposition 3.13. Gaussian
localization leaves the first input in (L^1cap L^2), the second in
(L^2), and the test in (H^s). -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_near_cutoff_weightCommutator_le_sharp
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (f g h : S),
      ‖∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
          (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
          ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        D * (eLpNorm (U f : V → ℝ) 1 volume + eLpNorm (U f : V → ℝ) 2 volume) *
          eLpNorm (U g : V → ℝ) 2 volume *
            ‖(BesselPotentialSpace.ofSchwartz ((U h).postcompCLM Complex.ofRealCLM) :
              BesselPotentialSpace V ℂ s 2)‖ₑ := by
  obtain ⟨R, hR, hk, hkin, _, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC⟩ := hR.exists_angular_tail_bound
  obtain ⟨A, hA, hRem⟩ := hR.exists_lintegral_localTestRemainder_le hk hβ ℓ hℓ
  obtain ⟨B, hB, hFro⟩ := exists_enorm_integral_localIncomingFrozen_le hC
    hR.forward_supported hR.s_pos hR.s_lt_one hR.neg_three_lt_gamma hβ ℓ
  refine ⟨A + B, by finiteness, fun {ε} hε f g h => ?_⟩
  let J := R.angularTruncation ε
  let Q := K.angularTruncation ε
  have hJQ : J.collisionMeasure = Q.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hkin r hr.le).trans (hK.kinetic_power r hr).symm)
      (by simp only [J, Q, CollisionKernel.angularTruncation, hAng])
  have hi := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1
  rw [← hJQ] at hi ⊢
  have hb : Measurable J.ang := R.measurable_angularTruncation_ang hR.measurable_angular ε
  obtain ⟨hiG, hG⟩ := localGain_integral_eq (J := J) hk hb hkin f g h hi
  change ‖∫ x : Z in nearCommutatorVelocities,
      f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure‖ₑ ≤ _
  rw [hG]
  let F := U f
  let G := U g
  let H := U h
  let X (x : Y) := localAngularDensity J γ x.1 x.2 * localTestRemainder ℓ F G H x
  let T := localIncomingFrozen J γ ℓ F G H
  let P := (eLpNorm F 1 volume + eLpNorm F 2 volume) * eLpNorm G 2 volume *
    ‖(BesselPotentialSpace.ofSchwartz (H.postcompCLM Complex.ofRealCLM) :
      BesselPotentialSpace V ℂ s 2)‖ₑ
  have hXm : Measurable X := by
    have hz : Measurable (fun x : Y => x.2.1 - x.1) := by fun_prop
    have hm : Measurable (fun x : Y => localAngularDensity J γ x.1 x.2) := by
      unfold localAngularDensity
      exact (Measurable.ite (hz.norm measurableSet_Ioc) (hz.norm.pow_const _) measurable_const).mul
        (hb.comp ((hz.inner (by fun_prop)).div hz.norm))
    unfold X
    refine hm.mul ?_
    unfold localTestRemainder localCommutatorGaussian postVel postVelStar
    simp only [stdMaxwellian_def, bracket_rpow_eq]
    fun_prop
  have hXbound : (∫⁻ x, ‖X x‖ₑ ∂μ) ≤ A * P := by
    have he (x : Y) : ‖X x‖ₑ = localDensity J γ x * ‖localTestRemainder ℓ F G H x‖ₑ := by
      rcases x with ⟨u, v, σ⟩
      dsimp only [X]
      rw [enorm_mul, Real.enorm_of_nonneg (localAngularDensity_nonneg J γ _ _),
        ofReal_localAngularDensity]
    simp_rw [he]
    simpa only [P, mul_assoc] using hRem ε F G H
  have hP : P ≠ ⊤ := by
    have hf := (F.memLp 1 volume).eLpNorm_ne_top
    have hf₂ := (F.memLp 2 volume).eLpNorm_ne_top
    have hg := (G.memLp 2 volume).eLpNorm_ne_top
    unfold P
    finiteness
  have hXi : Integrable X μ := ⟨hXm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
    (hXbound.trans_lt (ENNReal.mul_lt_top hA.lt_top hP.lt_top))⟩
  have he (x : Y) : localGain J γ ℓ F G H x = X x + T x :=
    localGain_eq_testRemainder_add_frozen J γ ℓ F G H x
  have hTi : Integrable T μ := (hiG.sub hXi).congr (ae_of_all _ fun x => by
    simp only [Pi.sub_apply, F, G, H] at he ⊢
    rw [he, add_sub_cancel_left])
  change ‖∫ x, localGain J γ ℓ F G H x ∂μ‖ₑ ≤ _
  simp_rw [he]
  rw [integral_add hXi hTi]
  have hTbound : ‖∫ x, T x ∂μ‖ₑ ≤ B * P := by
    refine (hFro hε F G H hTi).trans ?_
    unfold P
    simp only [← mul_assoc]
    gcongr
    exact le_add_left le_rfl
  exact (enorm_add_le _ _).trans ((add_le_add
    ((enorm_integral_le_lintegral_enorm _).trans hXbound) hTbound).trans_eq (by
      dsimp only [P, F, G, H]
      ring))

end KineticTheory.Boltzmann
