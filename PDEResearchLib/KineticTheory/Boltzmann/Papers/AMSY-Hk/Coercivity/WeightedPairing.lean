import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorEnergy

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.CollisionDifference
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CollisionEnergyDomain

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

/-- The signed weighted diagonal pairing in (3.15), using the factored
moment, dissipative square, and angularly cancelled commutator. -/
def weightedSelfCollision (K : CollisionKernel 3) (γ k : ℝ) (F f : V → ℝ) : ℝ :=
  let u (v : V) := bracket v ^ k * f v
  (-(angularCosineLoss K (2 * k - 3 - γ) / 2) *
    (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) -
    (∫ x, cosineCollisionSquare k F u x ∂K.collisionMeasure) / 2 +
    (∫ x, regularCosineCommutatorIntegrand k F f u x ∂K.collisionMeasure) +
    k * (∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F u u x ∂K.collisionMeasure))

/-- The cutoff limit on the signed-square form domain. The integrability
conditions are stated on the four individual terms used to take the limit. -/
theorem tendsto_cutoff_weighted_self_of_integrable {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ)
    (hs : s < 1) (hk₀ : 0 ≤ k) (hp : 1 ≤ 2 * k - 3 - γ) {F f : V → ℝ}
    (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hf : Measurable f)
    (hFi : Integrable (fun v => bracket v ^ γ * |F v|)) :
    let u (v : V) := bracket v ^ k * f v
    let a := commutatorCosine k
    let p (x : Z) := postVel x.1.1 x.1.2 x.2
    let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖
    let G (v : V) := bracket v ^ (-2 : ℝ) * u v
    let W (x : Z) := a (t x) * ⟪x.1.2, p x - x.1.1⟫ * u (p x) * F x.1.2
    Integrable (fun v => bracket v ^ γ * u v ^ 2) →
    Integrable (cosineCollisionSquare k F u) K.collisionMeasure →
    Integrable (regularCosineCommutatorIntegrand k F f u) K.collisionMeasure →
    Integrable (oddCommutatorIntegrandOnFunctions a F u u) K.collisionMeasure →
    (∀ ε > 0, Integrable (fun x => W x * G x.1.1) (K.angularTruncation ε).collisionMeasure ∧
      Integrable (fun x => W x * G (p x)) (K.angularTruncation ε).collisionMeasure) →
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F f
      (fun v => bracket v ^ k * u v)) (𝓝[>] 0) (𝓝 (weightedSelfCollision K γ k F f)) := by
  intro u a p t G W hui hL hR hO hraw
  let M := ∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2
  have hB := ((tendsto_angularCosineLoss_angularTruncation hK hs hp).div_const 2).neg.mul_const M
  have hLlim := (tendsto_integral_cosineCollisionSquare_cutoff hk hK.measurable_ang
    hkin hγ k F u hL).div_const 2
  have hRlim := tendsto_integral_regular_cosine_commutator_cutoff hk hK.measurable_ang
    hkin hγ k F f u hR
  have hOlim := tendsto_integral_odd_commutator_cutoff_of_integrable hk hK.measurable_ang
    a F u u hO hraw
  have hlim := ((hB.sub hLlim).add hRlim).add (hOlim.const_mul k)
  unfold weightedSelfCollision
  dsimp only
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let J := K.angularTruncation ε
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
  have hOε := (hraw ε hε').1
  have hEε : Integrable E J.collisionMeasure :=
    (hRε.add (hOε.const_mul k)).congr (ae_of_all _ fun x => (he x).symm)
  have hEI : (∫ x, E x ∂J.collisionMeasure) =
      (∫ x, R x ∂J.collisionMeasure) + k * ∫ x, O x ∂J.collisionMeasure := by
    simp_rw [he]
    rw [integral_add hRε (hOε.const_mul k), integral_const_mul]
  change -(angularCosineLoss J (2 * k - 3 - γ) / 2) * M -
    (∫ x, cosineCollisionSquare k F u x ∂J.collisionMeasure) / 2 +
    (∫ x, R x ∂J.collisionMeasure) + k * ∫ x, O x ∂J.collisionMeasure =
      Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v)
  have hcut := cutoff_weighted_self_eq_moment_sub_add_of_integrable hK hfwd hk hkin hγ.le
    hk₀ (zero_le_one.trans hp) hε' hF hF₀ hf hFi hui (Or.inr hEε)
  change Cutoff.weakCollision J F f (fun v => bracket v ^ k * u v) =
    -(angularCosineLoss J (2 * k - 3 - γ) / 2) * M -
    (∫ x, cosineCollisionSquare k F u x ∂J.collisionMeasure) / 2 +
    ∫ x, E x ∂J.collisionMeasure at hcut
  rw [hcut, hEI]
  ring

/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

set_option maxHeartbeats 1800000 in
/-- A positive-background cutoff pairing converges on the finite collision-energy
domain. The partner moment (2 + gamma) suffices in the mild regime. The
strong regime uses (4 + gamma), within (3 + gamma + 2s). -/
theorem tendsto_cutoff_weighted_self_of_energy {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs : s < 1) (hk₁ : 9 / 2 ≤ k) {F f : V → ℝ}
    (hF : Measurable F) (hF₀ : ∀ w, 0 ≤ F w) (hf : Measurable f)
    (hFM : N[2 + γ,1,F] ≠ ⊤) (hFMstrong : 1 / 2 ≤ s → N[4 + γ,1,F] ≠ ⊤)
    (hFn : N[k + γ / 2,2,F] ≠ ⊤)
    (hfn : N[k + γ / 2,2,f] ≠ ⊤) :
    let u (v : V) := bracket v ^ k * f v
    collisionDifferenceEnergyWith K F u ≠ ⊤ →
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) F f
      (fun v => bracket v ^ k * u v)) (𝓝[>] 0) (𝓝 (weightedSelfCollision K γ k F f)) := by
  intro u hE
  have hu : Measurable u := (continuous_bracket_rpow k).measurable.mul hf
  have hk₀ : 0 ≤ k := by linarith
  have hJ : commutatorAngularMoment K 2 ≠ ⊤ :=
    commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith)
  have hM {p : ℝ} (hp : p ≤ 2 + γ) : N[p,1,F] ≠ ⊤ :=
    ne_top_of_le_ne_top hFM (weightedNorm_mono hp 1 F)
  have hFn' : N[k,2,F] ≠ ⊤ :=
    ne_top_of_le_ne_top hFn (weightedNorm_mono (by linarith) 2 F)
  have hfn' : N[k,2,f] ≠ ⊤ :=
    ne_top_of_le_ne_top hfn (weightedNorm_mono (by linarith) 2 f)
  have hUe (v : V) : bracket v ^ (γ / 2) * u v = bracket v ^ (k + γ / 2) * f v := by
    dsimp [u]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm]
  have hU : N[γ / 2,2,u] ≠ ⊤ := by simpa only [hUe] using hfn
  have hU' : N[0,2,u] ≠ ⊤ := ne_top_of_le_ne_top hU (weightedNorm_mono (by linarith) 2 u)
  have hFi {p : ℝ} (hp : p ≤ 2 + γ) : Integrable (fun v => bracket v ^ p * |F v|) := by
    have h := memLp_one_iff_integrable.mp
      (show MemLp (fun v => bracket v ^ p * F v) 1 volume from
        ⟨((continuous_bracket_rpow p).measurable.mul hF).aestronglyMeasurable, (hM hp).lt_top⟩)
    simpa only [abs_of_nonneg (hF₀ _)] using h
  have hui : Integrable (fun v => bracket v ^ γ * u v ^ 2) := by
    let U (v : V) := bracket v ^ (γ / 2) * u v
    have hUm : Measurable U := (continuous_bracket_rpow _).measurable.mul hu
    refine ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mp
      ⟨hUm.aestronglyMeasurable, hU.lt_top⟩).congr (ae_of_all _ fun v => ?_)
    dsimp only [U]
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (bracket_pos v).le,
      div_mul_cancel₀ _ (by norm_num)]
  have hL := integrable_cosineCollisionSquare_of_energy hK hfwd hk hkin hγ.le hs
    (by linarith : 1 ≤ k) hF hF₀ hu (hM (by linarith)) hU hE
  have hfL (p : ℝ) (hp : 3 / 2 + p < k) : N[p,1,f] ≠ ⊤ := by
    obtain ⟨A, hA, hb⟩ := exists_eLpNorm_weighted_one_le_two hp
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hfn') (hb hf)
  obtain ⟨R, hR, hr⟩ := exists_lintegral_regular_cosine_commutator_moment_le hγ.le hγ₁ hk₁
  have hP : partnerAngularMoment K γ k ≠ ⊤ :=
    ne_top_of_le_ne_top hJ (partnerAngularMoment_le_second K (by linarith))
  have hRfin := hr hK.measurable_ang hfwd hk hkin hF hf hu
  have hR₁ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hP (hfL γ (by linarith))) hFn) hU
  have hR₂ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (hfL (1 + γ) (by linarith)) hFn') hU'
  have hR₃ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hFM
    hfn') hU'
  have hRint : Integrable (regularCosineCommutatorIntegrand k F f u) K.collisionMeasure :=
    ⟨(measurable_regularCosineCommutatorIntegrand k hF hf hu).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (hRfin.trans_lt (ENNReal.add_ne_top.mpr
        ⟨hR₁, ENNReal.mul_ne_top (ENNReal.mul_ne_top hR hJ)
          (ENNReal.add_ne_top.mpr ⟨hR₂, hR₃⟩)⟩).lt_top)⟩
  let a := commutatorCosine k
  have ha := measurable_commutatorCosine k
  have ha₁ := abs_commutatorCosine_le_one hk₀
  have hOint : Integrable (oddCommutatorIntegrandOnFunctions a F u u) K.collisionMeasure := by
    rcases lt_or_ge s (1 / 2) with h | h
    · exact integrable_mild_odd_diagonal_commutatorOnFunctions hK hfwd hk hkin hγ.le hγ₁
        h ha ha₁ hF hu hFM hU
    · have hO := lintegral_odd_diagonal_commutatorOnFunctions_le
        hK.measurable_ang hfwd hk hkin hγ.le ha₁ hF hu
        (M := fun _ => 0) (g := F) measurable_const hF hF₀ (fun _ => le_rfl)
        (fun v => by simpa using le_abs_self (F v)) (η := 1) one_pos
      have hZero : eLpNorm (fun _ : V => (0 : ℝ)) 1 volume = 0 := by simp
      have hJ' := ENNReal.mul_ne_top (a := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)))
        ENNReal.ofReal_ne_top hJ
      have hOm : Measurable (oddCommutatorIntegrandOnFunctions a F u u) := by
        have hbr : Measurable (fun v : V => bracket v) := continuous_bracket.measurable
        unfold oddCommutatorIntegrandOnFunctions
        dsimp only
        fun_prop
      refine ⟨hOm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
      simp only [hZero, mul_zero, add_zero] at hO
      exact hO.trans_lt (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top hJ' (ENNReal.pow_ne_top hU)) (hFMstrong h))⟩).lt_top
  refine tendsto_cutoff_weighted_self_of_integrable hK hfwd hk hkin hγ hs hk₀
    (by linarith) (F := F) (f := f) hF hF₀ hf (hFi (by linarith)) hui hL hRint hOint ?_
  intro ε hε
  exact integrable_cutoff_diagonal_displacement hK hfwd hk hkin hγ.le hε ha ha₁
    (F := F) (u := u) hF hu (hFi (by linarith)) hui

/-- The finite-energy extension agrees with the earlier Schwartz pairing,
by uniqueness of the angular-cutoff limit. -/
theorem weightedSelfCollision_eq_weakCollision_on_schwartz {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) (F f : 𝓢(V, ℝ))
    (hF : ∀ v, 0 ≤ F v) (hE : collisionDifferenceEnergyWith K F (weightedSchwartzCLM k f) ≠ ⊤) :
    weightedSelfCollision K γ k F f =
      weakCollision K F f (weightedSchwartzCLM k (weightedSchwartzCLM k f)) := by
  have h := tendsto_cutoff_weighted_self_of_energy hK hfwd hk hkin hγ hγ₁ hs hk₁
    F.continuous.measurable hF f.continuous.measurable
    (weightedSchwartz_eLpNorm_ne_top _ _ _) (fun _ => weightedSchwartz_eLpNorm_ne_top _ _ _)
    (weightedSchwartz_eLpNorm_ne_top _ _ _) (weightedSchwartz_eLpNorm_ne_top _ _ _)
  have hu : (weightedSchwartzCLM k f : V → ℝ) = fun v => bracket v ^ k * f v :=
    funext (weightedSchwartzCLM_apply k f)
  rw [hu] at hE
  have h' := tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin F f
    (weightedSchwartzCLM k (weightedSchwartzCLM k f))
  have ht : (weightedSchwartzCLM k (weightedSchwartzCLM k f) : V → ℝ) =
      fun v => bracket v ^ k * (bracket v ^ k * f v) := by
    funext v
    simp only [weightedSchwartzCLM_apply]
  rw [ht] at h' ⊢
  exact tendsto_nhds_unique (h hE) h'

/-- The finite pairing depends only on the Lebesgue equivalence classes of
the background and the test. -/
theorem weightedSelfCollision_congr_ae (K : CollisionKernel 3) (γ k : ℝ)
    {F F' f f' : V → ℝ} (hF : F =ᵐ[volume] F') (hf : f =ᵐ[volume] f') :
    weightedSelfCollision K γ k F f = weightedSelfCollision K γ k F' f' := by
  let u (v : V) := bracket v ^ k * f v
  let u' (v : V) := bracket v ^ k * f' v
  have hu : u =ᵐ[volume] u' := hf.mono fun v hv => by simp only [u, u', hv]
  have hMoment : (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) =
      ∫ w : V, F' w * ∫ v : V, ‖v - w‖ ^ γ * u' v ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hF] with w hw
    rw [hw]
    congr 1
    exact integral_congr_ae (hu.mono fun v hv => by simp only [hv])
  have hSquare :
      (∫ x, cosineCollisionSquare k F u x ∂K.collisionMeasure) =
        ∫ x, cosineCollisionSquare k F' u' x ∂K.collisionMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_collisionMeasure_of_ae K hF, ae_collisionMeasure_of_ae K hu] with x hFx hux
    simp only [cosineCollisionSquare, hFx.2.1, hux.1, hux.2.2.1]
  have hRegular :
      (∫ x, regularCosineCommutatorIntegrand k F f u x ∂K.collisionMeasure) =
        ∫ x, regularCosineCommutatorIntegrand k F' f' u' x ∂K.collisionMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_collisionMeasure_of_ae K hF, ae_collisionMeasure_of_ae K hf,
      ae_collisionMeasure_of_ae K hu] with x hFx hfx hux
    simp only [regularCosineCommutatorIntegrand, regularCommutatorIntegrand,
      hFx.2.1, hfx.1, hux.2.2.1]
  have hOdd :
      (∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F u u x ∂K.collisionMeasure) =
      ∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F' u' u' x
        ∂K.collisionMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_collisionMeasure_of_ae K hF, ae_collisionMeasure_of_ae K hu] with x hFx hux
    simp only [oddCommutatorIntegrandOnFunctions, hFx.2.1, hux.1, hux.2.2.1]
  change -(angularCosineLoss K (2 * k - 3 - γ) / 2) *
    (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) -
    (∫ x, cosineCollisionSquare k F u x ∂K.collisionMeasure) / 2 +
    (∫ x, regularCosineCommutatorIntegrand k F f u x ∂K.collisionMeasure) +
    k * (∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F u u x
      ∂K.collisionMeasure) = _
  rw [hMoment, hSquare, hRegular, hOdd]
  rfl

end KineticTheory.Boltzmann.AMSY
