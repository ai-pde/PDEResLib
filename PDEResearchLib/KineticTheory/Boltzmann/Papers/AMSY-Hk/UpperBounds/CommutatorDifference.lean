import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorAngularOrder
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorPartnerWeight
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionEnergyDomain

/-! # The difference square in AMSY (3.10) -/

open MeasureTheory PDEResLib Filter Metric Set
open scoped ENNReal NNReal SchwartzMap Topology RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Local notation for `V × V`. -/
local notation "P" => V × V
/-- Local notation for `P × sphere (0 : V) 1`. -/
local notation "Z" => P × sphere (0 : V) 1

/-- The scalar cancellation bound and the limiting diagonal weak pairing
control the nonnegative difference square in (3.10). The energy conclusion
uses the convergence of the weak pairing and does not presuppose finiteness of
the non-cutoff energy. -/
theorem exists_collisionDifferenceEnergyWith_le_cancellation_add_weak
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {F G : V → ℝ},
      Measurable F → Measurable G → (∀ v, 0 ≤ F v) →
      Integrable (fun w => bracket w ^ γ * |F w|) →
      Integrable (fun v => bracket v ^ γ * G v ^ 2) →
      Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F G G)
        (𝓝[>] 0) (𝓝 (weakCollision K F G G)) →
      collisionDifferenceEnergyWith K F G ≤
        A * (∫⁻ w, ENNReal.ofReal (bracket w ^ γ * F w)) *
          (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * G v ^ 2)) + 2 * ‖weakCollision K F G G‖ₑ := by
  obtain ⟨A, hA, hbound⟩ := exists_enorm_integral_cancellation_sq_le hK hs hγ
  refine ⟨A, hA, fun {F G} hF hG hF₀ hFi hGi hlim => ?_⟩
  let I := A * (∫⁻ w, ENNReal.ofReal (bracket w ^ γ * F w)) *
    (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * G v ^ 2))
  have hlim' : Tendsto (fun ε => I + ‖2 * Cutoff.weakCollision (K.angularTruncation ε) F G G‖ₑ)
      (𝓝[>] 0) (𝓝 (I + ‖2 * weakCollision K F G G‖ₑ)) :=
    ((hlim.const_mul 2).enorm).const_add I
  have htwo : ‖2 * weakCollision K F G G‖ₑ = 2 * ‖weakCollision K F G G‖ₑ := by
    rw [enorm_mul, show ‖(2 : ℝ)‖ₑ = (2 : ℝ≥0∞) by
      rw [← ofReal_norm, Real.norm_eq_abs]; norm_num]
  rw [← htwo]
  apply collisionDifferenceEnergyWith_le_of_tendsto_angularTruncation K hk
    hK.measurable_ang hF hG hlim'
  refine eventually_nhdsWithin_of_forall fun ε hε => ?_
  change 0 < ε at hε
  let J := K.angularTruncation ε
  let R (x : Z) := F x.1.2 * (G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2
  let N (x : Z) := F x.1.2 * G x.1.1 ^ 2
  let Y (x : Z) := F x.1.2 * G (postVel x.1.1 x.1.2 x.2) ^ 2
  have hN : Integrable N J.collisionMeasure :=
    integrable_incoming_sq_angularTruncation hK (by norm_num) hk hkin hγ hε hF hG hFi hGi
  have hY : Integrable Y J.collisionMeasure :=
    integrable_outgoing_sq_angularTruncation hK hfwd hk hkin hγ hε hF hG hFi hGi
  have hR₀ (x : Z) : 0 ≤ R x := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hR : Integrable R J.collisionMeasure := by
    refine ((hY.add hN).const_mul 2).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((hF.comp (by fun_prop)).mul
        (((hG.comp (by fun_prop)).sub (hG.comp (by fun_prop))).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hR₀ _)]
      change R x ≤ 2 * (Y x + N x)
      unfold R Y N
      rw [← mul_add, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hF₀ _)
      nlinarith [sq_nonneg (G (postVel x.1.1 x.1.2 x.2) + G x.1.1)]
  let W := ∫ w, F w * ∫ v, G v ^ 2 *
    cancellationKernel 3 (fun r t => K.kin r * K.ang t) ε ‖v - w‖
  have he := twice_cutoff_weakCollision_self (by norm_num) hfwd hK.measurable_ang
    hk hε.le hG hY hN hR
  have he' : (∫ x, R x ∂J.collisionMeasure) = W - 2 * Cutoff.weakCollision J F G G := by
    change 2 * Cutoff.weakCollision J F G G = W - ∫ x, R x ∂J.collisionMeasure at he
    linarith
  have hWeq (r : ℝ) (hr : 0 ≤ r) :
      cancellationKernel 3 (fun u t => K.kin u * K.ang t) ε r =
        cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε r := by
    unfold cancellationKernel
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    have hcos : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos, hε], by linarith [hθ.2, Real.pi_pos]⟩
    simp only [cancellationIntegrand, hkin r hr, hkin _ (div_nonneg hr hcos)]
  have hW : ‖W‖ₑ ≤ I := by
    simp only [W, hWeq _ (norm_nonneg _), I]
    simpa only [abs_of_nonneg (hF₀ _)] using hbound ε hε.le hF hG
  change (∫⁻ x, ENNReal.ofReal (R x) ∂J.collisionMeasure) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ hR₀), he']
  exact ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
    (by rw [← Real.norm_eq_abs, ofReal_norm])).trans (enorm_sub_le.trans (add_le_add hW le_rfl))

/-- Angular cutoff convergence of a hard-potential pairing on real Schwartz
functions. Used with the weight on either input of the commutator. -/
theorem tendsto_cutoff_pairing_schwartz
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (F G H : 𝓢(V, ℝ)) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F G H) (𝓝[>] 0)
      (𝓝 (weakCollision K F G H)) := by
  let D := SchwartzMap.fderivCLM ℝ V ℝ H
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℝ) D
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D₂, apply_nonneg _ _⟩
  have hLip : LipschitzWith L (fderiv ℝ H) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) D.differentiable fun v => ?_
    change ‖D₂ v‖₊ ≤ L
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ D₂ v
  apply hK.tendsto_weakCollision_angularTruncation (by norm_num) hs hk
    F.continuous.measurable.aemeasurable G.continuous.measurable.aemeasurable H.differentiable
    (SchwartzMap.norm_le_seminorm ℝ H) (SchwartzMap.norm_le_seminorm ℝ D) hLip
  have hint (a : ℝ) (ha : 0 ≤ a) := integrable_schwartz_mul_schwartz_relative_rpow F G
    (γ := a) (by simp only [Vel, finrank_euclideanSpace_fin, Nat.cast_ofNat]; linarith)
  refine ((hint (γ + 1) (by linarith)).add (hint (γ + 2 * s) (by linarith))).congr
    (ae_of_all _ fun p => ?_)
  let r := ‖p.1 - p.2‖
  change F p.2 * G p.1 * r ^ (γ + 1) + F p.2 * G p.1 * r ^ (γ + 2 * s) =
    F p.2 * G p.1 * (K.kin r * (r + r ^ (2 * s)))
  have hr : 0 ≤ r := norm_nonneg _
  rw [hkin r hr, Real.rpow_add' hr (by linarith : γ + 1 ≠ 0),
    Real.rpow_add' hr (by linarith : γ + 2 * s ≠ 0), Real.rpow_one]
  ring

/-- Assume `HasAngularTailBound K s C`, `0 ≤ s`, `s < 1`, `0 < γ`, `K.kin` is measurable, and `∀ r
≥ 0, K.kin r = r ^ γ`. Then the map `fun ε => Cutoff.weakCollision (K.angularTruncation ε) F G G`
converges to `weakCollision K F G G` along `𝓝[>] 0`. -/
private theorem tendsto_cutoff_diagonal_schwartz
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (F G : 𝓢(V, ℝ)) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F G G) (𝓝[>] 0)
      (𝓝 (weakCollision K F G G)) :=
  tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin F G G

/-- The difference-square bound on the real Schwartz core for the angularly
damped kernel. The weight in the two scalar moments is the kinetic power
of the modified kernel, as in the first term of (3.12). -/
theorem exists_commutator_difference_le_cancellation_add_weak {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) :
    let J := commutatorKernel K γ (1 - s)
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ F G : 𝓢(V, ℝ), (∀ v, 0 ≤ F v) →
      collisionDifferenceEnergyWith J F G ≤
        A * (∫⁻ w, ENNReal.ofReal (bracket w ^ (2 + γ) * F w)) *
          (∫⁻ v, ENNReal.ofReal (bracket v ^ (2 + γ) * G v ^ 2)) +
          2 * ‖weakCollision J F G G‖ₑ := by
  intro J
  obtain ⟨C', hJ, hfwdJ, ht₀, ht, hkin⟩ := exists_commutatorKernel_parameters (γ := γ)
    hK hfwd hs₀ hs
  have hk : Measurable J.kin := by unfold J commutatorKernel; fun_prop
  have hp : 0 < 2 + γ := by linarith
  obtain ⟨A, hA, hbound⟩ := exists_collisionDifferenceEnergyWith_le_cancellation_add_weak hJ
    hfwdJ (ht.trans hs) hk hkin hp.le
  refine ⟨A, hA, fun F G hF => ?_⟩
  let W (v : V) := bracket v ^ (2 + γ)
  have hW : W.HasTemperateGrowth := by unfold W; simp_rw [bracket_rpow_eq]; fun_prop
  have hFi : Integrable (fun v => W v * |F v|) := by
    let U := SchwartzMap.smulLeftCLM ℝ W F
    have hU (v : V) : U v = W v * F v := SchwartzMap.smulLeftCLM_apply_apply hW F v
    simp_rw [abs_of_nonneg (hF _), ← hU]
    exact U.integrable
  have hGi : Integrable (fun v => W v * G v ^ 2) := by
    let S := SchwartzMap.smulLeftCLM ℝ G G
    let U := SchwartzMap.smulLeftCLM ℝ W S
    have hS (v : V) : S v = G v ^ 2 := by
      rw [show S v = G v * G v from SchwartzMap.smulLeftCLM_apply_apply G.hasTemperateGrowth G v,
        pow_two]
    have hU (v : V) : U v = W v * G v ^ 2 :=
      (SchwartzMap.smulLeftCLM_apply_apply hW S v).trans (congrArg (W v * ·) (hS v))
    simp_rw [← hU]
    exact U.integrable
  exact hbound F.continuous.measurable G.continuous.measurable hF hFi hGi
    (tendsto_cutoff_diagonal_schwartz hJ ht₀.le (ht.trans hs) hp hk hkin F G)

end KineticTheory.Boltzmann.AMSY
