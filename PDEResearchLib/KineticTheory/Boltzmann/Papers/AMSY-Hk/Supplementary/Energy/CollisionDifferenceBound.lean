import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Uniform angular truncation bounds for the collision difference square -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
/-- Local notation for `‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) :
WeightedBesselPotentialSpace V ℂ s w 2)‖ₑ`. -/
local notation "Hnorm[" s "," w "," f "]" =>
  ‖(WeightedBesselPotentialSpace.ofSchwartz (cS f) :
    WeightedBesselPotentialSpace V ℂ s w 2)‖ₑ

/-- Bound the full collision difference square by the scalar cancellation
and the hard-potential trilinear estimate. The same bound controls every
angular truncation, since the energy has a nonnegative integrand. -/
theorem exists_collisionDifferenceEnergyWith_schwartz_and_truncation_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ F G : S, (∀ v, 0 ≤ F v) →
      let R := A * (∫⁻ w, ENNReal.ofReal (bracket w ^ γ * F w)) *
          (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * G v ^ 2)) +
        B * (eLpNorm (fun v => bracket v ^ (γ + 2 * s) * F v) 1 volume +
          eLpNorm F 2 volume) * Hnorm[s,γ / 2 + 2 * s,G] * Hnorm[s,γ / 2,G]
      collisionDifferenceEnergyWith K F G ≤ R ∧
        ∀ ε, collisionDifferenceEnergyWith (K.angularTruncation ε) F G ≤ R := by
  obtain ⟨A, hA, henergy⟩ :=
    exists_collisionDifferenceEnergyWith_le_cancellation_add_weak hK hfwd hs hk hkin hγ.le
  obtain ⟨B, hB, hupper⟩ := hK.exists_enorm_weakCollision_power_weighted_le
    (a := s) (b := s) (w₁ := γ / 2 + 2 * s) (w₂ := γ / 2) hfwd hs₀ hs
    (by linarith) hs₀.le hs₀.le (by ring) hkin zero_lt_one (by ring)
  refine ⟨A, 2 * B, hA, by finiteness, fun F G hF => ?_⟩
  have hφ (q : ℝ) (f : S) : Integrable (fun v => bracket v ^ q * |f v|) := by
    simpa only [weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
      using ((weightedSchwartzCLM q f).integrable (μ := volume)).abs
  have hG : Integrable (fun v => bracket v ^ γ * G v ^ 2) := by
    have hi := ((weightedSchwartzCLM (γ / 2) G).memLp 2 volume).integrable_norm_pow two_ne_zero
    convert hi using 1
    funext v
    have hw : (bracket v ^ (γ / 2)) ^ (2 : ℕ) = bracket v ^ γ := by
      rw [← Real.rpow_two, ← Real.rpow_mul (bracket_pos v).le, div_mul_cancel₀ _ two_ne_zero]
    rw [Real.norm_eq_abs, sq_abs, weightedSchwartzCLM_apply, mul_pow, hw]
  have hpair := hupper (cS F) (cS G) (cS G) (by intro v; rfl) (by intro v; rfl)
    (by intro v; rfl)
  have hC : weakCollision K F G (cS G) = ((weakCollision K F G G : ℝ) : ℂ) :=
    weakCollision_ofReal_schwartz_test K F G G G.differentiable
  simp only [show 0 < γ + 2 * s by linarith, if_pos, max_eq_right (by linarith :
      -(γ / 2 + 2 * s) ≤ 0), max_eq_right (by linarith : -(γ / 2) ≤ 0),
      max_eq_right (by linarith : -(γ + 2 * s) ≤ 0), add_zero,
      max_eq_left (by linarith : 0 ≤ γ + 2 * s), Real.rpow_zero, one_mul,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hpair
  rw [hC] at hpair
  have hn (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
  rw [hn] at hpair
  have hfull := henergy F.continuous.measurable G.continuous.measurable hF (hφ γ F) hG
    (tendsto_cutoff_pairing_schwartz hK hs₀.le hs hγ hk hkin F G G)
  dsimp only
  have hb := hfull.trans (add_le_add_right (mul_le_mul_right hpair 2) _)
  simp only [← mul_assoc] at hb
  exact ⟨hb, fun ε => (collisionDifferenceEnergyWith_angularTruncation_le K hk
    hK.measurable_ang F.continuous.measurable hF G.continuous.measurable ε).trans hb⟩

/-- At every positive angular cutoff the unweighted diagonal pairing is
controlled by the full difference energy and the scalar cancellation bound.
The inputs can be measurable representatives on the corresponding form domain. -/
theorem exists_enorm_twice_cutoff_weakCollision_self_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {F G : V → ℝ}, Measurable F → Measurable G →
      (∀ v, 0 ≤ F v) → Integrable (fun w => bracket w ^ γ * |F w|) →
      Integrable (fun v => bracket v ^ γ * G v ^ 2) → ∀ ε > 0,
      ‖2 * Cutoff.weakCollision (K.angularTruncation ε) F G G‖ₑ ≤
        A * (∫⁻ w, ENNReal.ofReal (bracket w ^ γ * F w)) *
          (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * G v ^ 2)) +
        collisionDifferenceEnergyWith K F G := by
  obtain ⟨A, hA, hbound⟩ := exists_enorm_integral_cancellation_sq_le hK hs hγ
  refine ⟨A, hA, fun {F G} hF hG hF₀ hFi hGi ε hε => ?_⟩
  let J := K.angularTruncation ε
  let Z := (V × V) × Metric.sphere (0 : V) 1
  let R (x : Z) := F x.1.2 * (G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2
  have hR₀ (x : Z) : 0 ≤ R x := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hR : Integrable R J.collisionMeasure :=
    integrable_collisionDifference_sq_angularTruncation_of_moments
      hK hfwd hk hkin hγ hε hF hF₀ hG hFi hGi
  have hN := integrable_incoming_sq_angularTruncation
    hK (by norm_num) hk hkin hγ hε hF hG hFi hGi
  have hY := integrable_outgoing_sq_angularTruncation hK hfwd hk hkin hγ hε hF hG hFi hGi
  have he := twice_cutoff_weakCollision_self (by norm_num) hfwd hK.measurable_ang
    hk hε.le hG hY hN hR
  have hker (r : ℝ) (hr : 0 ≤ r) :
      cancellationKernel 3 (fun u t => K.kin u * K.ang t) ε r =
        cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε r := by
    unfold cancellationKernel
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    have hcos : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    simp only [cancellationIntegrand, hkin r hr, hkin _ (div_nonneg hr hcos)]
  have hE :
      ‖(∫ x, R x ∂J.collisionMeasure)‖ₑ ≤ collisionDifferenceEnergyWith K F G := by
    rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg hR₀),
      ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ hR₀)]
    exact collisionDifferenceEnergyWith_angularTruncation_le K hk hK.measurable_ang hF hF₀ hG ε
  rw [he]
  simp_rw [hker _ (norm_nonneg _)]
  refine enorm_sub_le.trans (add_le_add ?_ hE)
  simpa only [abs_of_nonneg (hF₀ _)] using hbound ε hε.le hF hG

end KineticTheory.Boltzmann.AMSY
