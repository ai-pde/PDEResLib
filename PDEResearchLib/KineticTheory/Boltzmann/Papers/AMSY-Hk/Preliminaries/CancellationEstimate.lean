import
  PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.PowerCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.CancellationIdentity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-! # The cancellation contribution to AMSY Corollary B.1 -/

open MeasureTheory PDEResLib Filter Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {d : ℕ}
/-- An ordered pair of velocities. -/
local notation "VPair" => Vel d × Vel d
/-- Local notation for `VPair × sphere (0 : Vel d) 1`. -/
local notation "Z" => VPair × sphere (0 : Vel d) 1

/-- If `0 ≤ γ`, then `‖v - w‖ ^ γ` is bounded above by `(2 : ℝ) ^ γ * bracket v ^ γ * bracket w ^
γ`. -/
private theorem relativeRpow_le_mul_bracket {γ : ℝ} (hγ : 0 ≤ γ) (v w : Vel d) :
    ‖v - w‖ ^ γ ≤ (2 : ℝ) ^ γ * bracket v ^ γ * bracket w ^ γ := by
  have hv : bracket v ≤ bracket v * bracket w :=
    le_mul_of_one_le_right (bracket_pos v).le (one_le_bracket w)
  have hw : bracket w ≤ bracket v * bracket w :=
    le_mul_of_one_le_left (bracket_pos w).le (one_le_bracket v)
  have hz : ‖v - w‖ ≤ 2 * bracket v * bracket w := by
    linarith [norm_sub_le v w, norm_le_bracket v, norm_le_bracket w]
  refine (Real.rpow_le_rpow (norm_nonneg _) hz hγ).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos v).le) (bracket_pos w).le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (bracket_pos v).le]

/-- The scalar cancellation term in Corollary B.1 is uniformly bounded over
positive angular cutoffs. The background may have either sign. -/
theorem exists_enorm_integral_cancellation_sq_le
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs : s < 1) (hγ : 0 ≤ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ {F g : Vel d → ℝ}, Measurable F → Measurable g →
      ‖(∫ w : Vel d, F w * ∫ v : Vel d, g v ^ 2 *
        cancellationKernel d (fun r t => r ^ γ * K.ang t) ε ‖v - w‖)‖ₑ ≤
        D * (∫⁻ w, ENNReal.ofReal (bracket w ^ γ * |F w|)) *
          (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
  obtain ⟨A, hA, hKer⟩ := h.exists_enorm_cancellationKernel_power_le hs γ
  let B := ENNReal.ofReal ((2 : ℝ) ^ γ)
  refine ⟨A * B, by finiteness, fun ε hε {F g} hF hg => ?_⟩
  let P (w : Vel d) := ENNReal.ofReal (bracket w ^ γ * |F w|)
  let Q (v : Vel d) := ENNReal.ofReal (bracket v ^ γ * g v ^ 2)
  let S (v w : Vel d) := cancellationKernel d (fun r t => r ^ γ * K.ang t) ε ‖v - w‖
  have hP : Measurable P := ((continuous_bracket_rpow γ).measurable.mul
      (continuous_abs.measurable.comp hF)).ennreal_ofReal
  have hQ : Measurable Q :=
    ((continuous_bracket_rpow γ).measurable.mul (hg.pow_const (2 : ℕ))).ennreal_ofReal
  have hpoint (v w : Vel d) : ‖F w * (g v ^ 2 * S v w)‖ₑ ≤ (A * B * P w) * Q v := by
    rw [enorm_mul (F w) (g v ^ 2 * S v w), enorm_mul (g v ^ 2) (S v w)]
    have hpow := (hKer ε hε ‖v - w‖ (norm_nonneg _)).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (relativeRpow_le_mul_bracket hγ v w)) A)
    refine (mul_le_mul_right (mul_le_mul_right hpow _) _).trans_eq ?_
    have h₂ : 0 ≤ (2 : ℝ) ^ γ := by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg h₂ (bracket_rpow_nonneg v γ)), ENNReal.ofReal_mul h₂]
    simp only [B, P, Q, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← ofReal_norm,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g v))]
    ac_rfl
  calc
    _ = ‖(∫ w, ∫ v, F w * (g v ^ 2 * S v w))‖ₑ := by simp_rw [integral_const_mul]; rfl
    _ ≤ ∫⁻ w, ∫⁻ v, ‖F w * (g v ^ 2 * S v w)‖ₑ :=
      (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _)
    _ ≤ ∫⁻ w, ∫⁻ v, (A * B * P w) * Q v :=
      lintegral_mono fun w => lintegral_mono fun v => hpoint v w
    _ ≤ _ := by
      simp_rw [lintegral_const_mul _ hQ]
      rw [lintegral_mul_const _ (hP.const_mul _), lintegral_const_mul _ hP]

/-- The incoming factor of the quadratic pairing at positive angular cutoff is
integrable under the two moments in the scalar cancellation estimate. -/
theorem integrable_incoming_sq_angularTruncation
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) {ε : ℝ} (hε : 0 < ε) {F g : Vel d → ℝ}
    (hF : Measurable F) (hg : Measurable g)
    (hFi : Integrable (fun w => bracket w ^ γ * |F w|))
    (hgi : Integrable (fun v => bracket v ^ γ * g v ^ 2)) :
    Integrable (fun x : Z => F x.1.2 * g x.1.1 ^ 2) (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  let D (x : Z) := (J.ang (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖))
  let U (p : VPair) := ((2 : ℝ) ^ γ * (bracket p.2 ^ γ * |F p.2|)) * (bracket p.1 ^ γ * g p.1 ^ 2)
  let A := (C : ℝ≥0∞) * ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) * ε ^ (-2 * s))
  let B := ENNReal.ofReal (J.ang 0) * sphereMeasure d Set.univ
  have hJb := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hD : Measurable D := hJb.comp (by fun_prop)
  have hU : Measurable U :=
    (((continuous_bracket_rpow γ).measurable.comp measurable_snd).mul
      (continuous_abs.measurable.comp (hF.comp measurable_snd))).const_mul _ |>.mul
      (((continuous_bracket_rpow γ).measurable.comp measurable_fst).mul
        ((hg.comp measurable_fst).pow_const (2 : ℕ)))
  have hU₀ (p : VPair) : 0 ≤ U p :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)))
      (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
  have hUi : Integrable U (volume.prod volume) := by
    refine (hgi.mul_prod (hFi.const_mul ((2 : ℝ) ^ γ))).congr (ae_of_all _ fun _ => ?_)
    unfold U
    ring
  have hA (p : VPair) :
      (∫⁻ σ, ENNReal.ofReal (D (p, σ)) ∂sphereMeasure d) ≤ A + B := by
    by_cases hp : p.1 - p.2 = 0
    · simp only [D, hp, inner_zero_left, norm_zero, zero_div, lintegral_const]
      exact le_add_left le_rfl
    · have he : ‖‖p.1 - p.2‖⁻¹ • (p.1 - p.2)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hp
      refine le_trans ?_ (le_add_right le_rfl)
      simpa only [D, J, A, inner_div_norm_eq_inner_inv_smul] using
        h.lintegral_sphere_angularTruncation_le hd he hε
  rw [integrable_collisionMeasure_iff J hk hJb]
  refine ⟨?_, ?_⟩
  · exact ((J.measurable_B_comp hk hJb (by fun_prop) (by fun_prop)).smul
      ((hF.comp (measurable_snd.comp measurable_fst)).mul
        ((hg.comp (measurable_fst.comp measurable_fst)).pow_const 2))).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_norm]
    have hp (x : Z) :
        ‖J.B (x.1.1 - x.1.2) x.2 • (F x.1.2 * g x.1.1 ^ 2)‖ ≤ U x.1 * D x := by
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (J.B_nonneg _ _), norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (sq_nonneg _)]
      change J.kin ‖x.1.1 - x.1.2‖ * D x * (|F x.1.2| * g x.1.1 ^ 2) ≤ _
      rw [show J.kin ‖x.1.1 - x.1.2‖ = ‖x.1.1 - x.1.2‖ ^ γ from hkin _ (norm_nonneg _),
        mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (J.ang_nonneg _)
      refine (mul_le_mul_of_nonneg_right (relativeRpow_le_mul_bracket hγ _ _)
        (mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq ?_
      unfold U
      ring
    refine (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hp x))).trans_lt ?_
    simp_rw [ENNReal.ofReal_mul (hU₀ _)]
    have hUD : Measurable (fun x : Z => ENNReal.ofReal (U x.1) * ENNReal.ofReal (D x)) :=
      (hU.ennreal_ofReal.comp measurable_fst).mul hD.ennreal_ofReal
    rw [lintegral_prod _ hUD.aemeasurable]
    have he (p : VPair) : (∫⁻ σ, ENNReal.ofReal (U p) * ENNReal.ofReal (D (p, σ))
        ∂sphereMeasure d) = ENNReal.ofReal (U p) *
          ∫⁻ σ, ENNReal.ofReal (D (p, σ)) ∂sphereMeasure d := by
      exact lintegral_const_mul _
        (hD.ennreal_ofReal.comp (measurable_const.prodMk measurable_id))
    simp_rw [he]
    refine (lintegral_mono fun p => mul_le_mul_right (hA p) _).trans_lt ?_
    rw [lintegral_mul_const _ hU.ennreal_ofReal]
    apply ENNReal.mul_lt_top
    · have hi := hUi.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hi
      simpa only [Real.norm_of_nonneg (hU₀ _)] using hi
    · dsimp [A, B]
      finiteness

/-- An integrable incoming square and difference square control the outgoing
square, even with a signed partner velocity factor. -/
theorem integrable_outgoing_sq_of_difference {K : CollisionKernel d} {F g : Vel d → ℝ}
    (hF : Measurable F) (hg : Measurable g)
    (hN : Integrable (fun x : Z => F x.1.2 * g x.1.1 ^ 2) K.collisionMeasure)
    (hR : Integrable (fun x : Z => F x.1.2 *
      (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) K.collisionMeasure) :
    Integrable (fun x : Z => F x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2)
      K.collisionMeasure := by
  refine (((hR.norm.add hN.norm).const_mul 2).mono' ?_ (ae_of_all _ fun x => ?_))
  · exact ((hF.comp (measurable_snd.comp measurable_fst)).mul
      ((hg.comp (by fun_prop : Measurable fun x : Z =>
        postVel x.1.1 x.1.2 x.2)).pow_const 2)).aestronglyMeasurable
  · simp only [Pi.add_apply, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← mul_add, mul_left_comm]
    have hsquare := sq_nonneg (g (postVel x.1.1 x.1.2 x.2) - 2 * g x.1.1)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)

/-- Corollary B.1 on the domain where the signed difference energy is integrable
and the diagonal weak form has the finite-momentum-transfer limit. The cutoff gain
term follows from the incoming square and the difference energy. -/
theorem exists_enorm_twice_weakCollision_self_add_difference_le
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hγ : 0 ≤ γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hfwd : IsForwardSupported K) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {F g : Vel d → ℝ} {C₀ C₁ : ℝ} {L : ℝ≥0},
      Measurable F → Measurable g →
      Differentiable ℝ g → (∀ v, ‖g v‖ ≤ C₀) → (∀ v, ‖fderiv ℝ g v‖ ≤ C₁) →
      LipschitzWith L (fderiv ℝ g) →
      Integrable (fun w => bracket w ^ γ * |F w|) →
      Integrable (fun v => bracket v ^ γ * g v ^ 2) →
      Integrable (fun p : VPair => F p.2 * g p.1 *
        ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2))) →
      let R (x : Z) := F x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
      Integrable R K.collisionMeasure →
      ‖2 * weakCollision K F g g + (∫ x, R x ∂K.collisionMeasure)‖ₑ ≤
        M * (∫⁻ w, ENNReal.ofReal (bracket w ^ γ * |F w|)) *
          (∫⁻ v, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
  obtain ⟨M, hM, hc⟩ := exists_enorm_integral_cancellation_sq_le h hs hγ
  refine ⟨M, hM, ?_⟩
  intro F g C₀ C₁ L hF hg hgDiff hg₀ hg₁ hgLip hFi hgi hfg R hR
  let U (p : VPair × VPair) := F p.1.2 * (g p.2.1 - g p.1.1) ^ 2
  have hlim := tendsto_integral_collisionPair_angularTruncation K hk h.measurable_ang
    (D := U) (fun p => by simp [U]) hR
  have hQ := tendsto_weakCollision_angularTruncation (h.hasFiniteMomentumTransfer hd hs)
    hk hF.aemeasurable hg.aemeasurable hgDiff hg₀ hg₁ hgLip hfg
  have hlimit := (hQ.const_mul 2).add hlim
  apply le_of_tendsto hlimit.enorm
  refine eventually_nhdsWithin_of_forall fun ε hε => ?_
  change 0 < ε at hε
  let J := K.angularTruncation ε
  let G (x : Z) := F x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2
  let N (x : Z) := F x.1.2 * g x.1.1 ^ 2
  have hRc : Integrable R J.collisionMeasure :=
    hR.mono_measure (collisionMeasure_angularTruncation_le K ε)
  have hN := integrable_incoming_sq_angularTruncation h hd hk hkin hγ hε hF hg hFi hgi
  have hG : Integrable G J.collisionMeasure :=
    integrable_outgoing_sq_of_difference hF hg hN hRc
  have he := twice_cutoff_weakCollision_self hd hfwd h.measurable_ang hk hε.le hg hG hN hRc
  change ‖2 * Cutoff.weakCollision J F g g + (∫ x, R x ∂J.collisionMeasure)‖ₑ ≤ _
  rw [he, sub_add_cancel]
  have hc' := hc ε hε.le hF hg
  have heq (r : ℝ) (hr : 0 ≤ r) :
      cancellationKernel d (fun u t => K.kin u * K.ang t) ε r =
        cancellationKernel d (fun u t => u ^ γ * K.ang t) ε r := by
    unfold cancellationKernel
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    have hcos : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, hε, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    simp only [cancellationIntegrand, hkin r hr, hkin _ (div_nonneg hr hcos)]
  simp_rw [heq _ (norm_nonneg _)]
  exact hc'

/-- The weak form on its hard-potential domain needs no partner moment
above the order used in AMSY (B.6). -/
theorem integrable_remainderWeight_of_weighted_L1
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) {F g : Vel d → ℝ}
    (hF : Measurable F) (hg : Measurable g)
    (hFi : Integrable (fun w => bracket w ^ max 2 (2 * s + γ) * |F w|))
    (hgi : Integrable (fun v => bracket v ^ max 2 (2 * s + γ) * |g v|)) :
    Integrable (fun p : VPair => F p.2 * g p.1 *
      ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2))) := by
  let b := max 2 (2 * s + γ)
  have hb (p : VPair) {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      ‖p.1 - p.2‖ ^ a ≤ (2 : ℝ) ^ b * bracket p.1 ^ b * bracket p.2 ^ b := by
    exact (relativeRpow_le_mul_bracket ha p.1 p.2).trans
      (mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hab)
        (bracket_rpow_mono hab) (bracket_rpow_nonneg _ _)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
        (bracket_rpow_mono hab) (bracket_rpow_nonneg _ _)
        (mul_nonneg (by positivity) (bracket_rpow_nonneg _ _)))
  have h₁ : γ + 1 ≤ b := (show γ + 1 ≤ 2 by linarith).trans (le_max_left _ _)
  have h₂ : γ + 2 * s ≤ b := (add_comm γ _).le.trans (le_max_right _ _)
  have hpt (p : VPair) :
      K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)) ≤
        2 * ((2 : ℝ) ^ b * bracket p.1 ^ b * bracket p.2 ^ b) := by
    let r := ‖p.1 - p.2‖
    change K.kin r * (r + r ^ (2 * s)) ≤ _
    have hr : 0 ≤ r := norm_nonneg _
    have he : r ^ γ * r = r ^ (γ + 1) := by
      rw [Real.rpow_add' hr (by linarith : γ + 1 ≠ 0), Real.rpow_one]
    rw [hkin r hr, mul_add, he, ← Real.rpow_add' hr (by linarith : γ + 2 * s ≠ 0)]
    exact (add_le_add (hb p (by positivity) h₁) (hb p (by linarith) h₂)).trans_eq
      (two_mul _).symm
  have hin : Integrable (fun p : VPair => F p.2 * g p.1 *
      (K.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) := by
    have hm : Measurable (fun p : VPair => ‖p.1 - p.2‖) :=
      (measurable_fst.sub measurable_snd).norm
    refine ((hgi.mul_prod hFi).const_mul (2 * ((2 : ℝ) ^ b))).mono' ?_
      (ae_of_all _ fun p => ?_)
    · exact (((hF.comp measurable_snd).mul (hg.comp measurable_fst)).mul
        ((hk.comp hm).mul (hm.add (hm.pow_const (2 * s))))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (K.kin_nonneg _) (by positivity))]
      exact (mul_le_mul_of_nonneg_left (hpt p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
        (by ring)
  have hi := h.integrable_signed_remainderWeight_of_moment hd hs hk
    hF.aemeasurable hg.aemeasurable hin
  refine hi.congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [remainderWeight_eq_kin_mul K (p.1 - p.2)]
  ring

end KineticTheory.Boltzmann.AMSY
