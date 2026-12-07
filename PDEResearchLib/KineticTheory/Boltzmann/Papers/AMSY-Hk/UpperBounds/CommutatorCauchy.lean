import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry

/-! # Cauchy–Schwarz for the surviving odd term in AMSY (3.10) -/

open MeasureTheory PDEResLib Metric
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S
/-- The outgoing velocity of the first particle in the collision configuration. -/
private def outgoingVelocity (x : Z) : V := postVel x.1.1 x.1.2 x.2
/-- The angle between the incoming relative velocity and the scattering direction. -/
private def scatteringAngle (x : Z) : ℝ := deviationAngle (x.1.1 - x.1.2) x.2
/-- The outgoing velocity of the first particle. -/
local notation "out" => outgoingVelocity
/-- The scattering angle of the velocity configuration. -/
local notation "ang" => scatteringAngle

/-- The angular and radial powers in Cauchy–Schwarz for AMSY (3.10).
The first square takes the full additional kinetic power and angular power
(1-s). The outgoing square takes angular power (1+s). -/
theorem lintegral_odd_commutator_difference_le {K : CollisionKernel 3}
    {s : ℝ}
    {F G h : V → ℝ} (hF : Measurable F) (hG : Measurable G) (hh : Measurable h) :
    (∫⁻ x : Z, ENNReal.ofReal
        (|⟪x.1.2, out x - x.1.1⟫| * |F x.1.2| * |G (out x) - G x.1.1| * |h (out x)|)
        ∂K.collisionMeasure) ≤
      (∫⁻ x : Z, ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ 2 * (ang x) ^ (1 - s) *
        (bracket x.1.2 * |F x.1.2|) * (G (out x) - G x.1.1) ^ 2)
        ∂K.collisionMeasure) ^ (1 / 2 : ℝ) *
      (∫⁻ x : Z, ENNReal.ofReal ((ang x) ^ (1 + s) * (bracket x.1.2 * |F x.1.2|) *
        h (out x) ^ 2) ∂K.collisionMeasure) ^ (1 / 2 : ℝ) := by
  let θ (x : Z) := ang x
  let R (x : Z) := ‖x.1.1 - x.1.2‖
  let W (x : Z) := bracket x.1.2 * |F x.1.2|
  let D (x : Z) := G (out x) - G x.1.1
  let H (x : Z) := h (out x)
  let U (x : Z) := R x * θ x ^ ((1 - s) / 2) * |D x|
  let T (x : Z) := θ x ^ ((1 + s) / 2) * |H x|
  have hθ (x : Z) : 0 ≤ θ x := Real.arccos_nonneg _
  have hθm : Measurable θ := by unfold θ scatteringAngle deviationAngle; fun_prop
  have hW : Measurable W :=
    (continuous_bracket.measurable.comp (by fun_prop)).mul
      (continuous_abs.measurable.comp (hF.comp (by fun_prop)))
  have hout : Measurable outgoingVelocity := by unfold outgoingVelocity; fun_prop
  have hD : Measurable D := (hG.comp hout).sub (hG.comp (by fun_prop))
  have hH : Measurable H := hh.comp hout
  have hU : Measurable U :=
    ((by unfold R; fun_prop : Measurable R).mul (hθm.pow_const _)).mul
      (continuous_abs.measurable.comp hD)
  have hT : Measurable T := (hθm.pow_const _).mul (continuous_abs.measurable.comp hH)
  have hW₀ (x : Z) : 0 ≤ W x := mul_nonneg (bracket_pos _).le (abs_nonneg _)
  have hU₀ (x : Z) : 0 ≤ U x := mul_nonneg (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (hθ x) _)) (abs_nonneg _)
  have hT₀ (x : Z) : 0 ≤ T x := mul_nonneg (Real.rpow_nonneg (hθ x) _) (abs_nonneg _)
  have hp (x : Z) : |⟪x.1.2, out x - x.1.1⟫| ≤ bracket x.1.2 * R x * θ x := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    unfold outgoingVelocity
    rw [norm_postVel_sub_eq_mul_sin_half _ _ _ (norm_eq_of_mem_sphere x.2)]
    have hsin : Real.sin (θ x / 2) ≤ θ x := by
      exact (Real.sin_le (by linarith [hθ x] : 0 ≤ θ x / 2)).trans (by linarith [hθ x])
    have hθπ : θ x ≤ Real.pi := Real.arccos_le_pi _
    have hsin₀ : 0 ≤ Real.sin (θ x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ x]) (by linarith [Real.pi_pos])
    calc
      _ ≤ bracket x.1.2 * (R x * θ x) := mul_le_mul (norm_le_bracket _)
        (mul_le_mul_of_nonneg_left hsin (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) hsin₀) (bracket_pos _).le
      _ = _ := by ring
  have hleft (x : Z) : W x * (U x * T x) = bracket x.1.2 * R x * θ x *
      |F x.1.2| * |D x| * |H x| := by
    unfold W U T
    calc
      _ = bracket x.1.2 * R x * (θ x ^ ((1 - s) / 2) * θ x ^ ((1 + s) / 2)) *
          |F x.1.2| * |D x| * |H x| := by ring
      _ = _ := by
        rw [← Real.rpow_add' (hθ x) (by linarith : (1 - s) / 2 + (1 + s) / 2 ≠ 0),
          show (1 - s) / 2 + (1 + s) / 2 = 1 by ring, Real.rpow_one]
  have hsq (x : Z) (a : ℝ) :
      (θ x ^ (a / 2)) ^ (2 : ℕ) = θ x ^ a := by
    rw [← Real.rpow_natCast (θ x ^ (a / 2)) 2, ← Real.rpow_mul (hθ x)]
    congr 1
    norm_num
  have hUsq (x : Z) : W x * U x ^ 2 = R x ^ 2 * θ x ^ (1 - s) * W x * D x ^ 2 := by
    unfold U
    rw [mul_pow, mul_pow, sq_abs, hsq]
    ring
  have hTsq (x : Z) : W x * T x ^ 2 = θ x ^ (1 + s) * W x * H x ^ 2 := by
    unfold T
    rw [mul_pow, sq_abs, hsq]
    ring
  have hCS := Inequalities.lintegral_mul_mul_le (μ := K.collisionMeasure)
    hW.ennreal_ofReal.aemeasurable hU.ennreal_ofReal.aemeasurable hT.ennreal_ofReal.aemeasurable
  simp only [ENNReal.rpow_two] at hCS
  have hUs (x : Z) : ENNReal.ofReal (W x) * ENNReal.ofReal (U x) ^ 2 =
      ENNReal.ofReal (R x ^ 2 * θ x ^ (1 - s) * W x * D x ^ 2) := by
    rw [← ENNReal.ofReal_pow (hU₀ x), ← ENNReal.ofReal_mul (hW₀ x), hUsq]
  have hTs (x : Z) : ENNReal.ofReal (W x) * ENNReal.ofReal (T x) ^ 2 =
      ENNReal.ofReal (θ x ^ (1 + s) * W x * H x ^ 2) := by
    rw [← ENNReal.ofReal_pow (hT₀ x), ← ENNReal.ofReal_mul (hW₀ x), hTsq]
  simp_rw [hUs, hTs] at hCS
  refine (lintegral_mono (g := fun x => ENNReal.ofReal (W x) *
      (ENNReal.ofReal (U x) * ENNReal.ofReal (T x))) fun x => ?_).trans hCS
  dsimp only
  rw [← ENNReal.ofReal_mul (hU₀ x), ← ENNReal.ofReal_mul (hW₀ x), hleft]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hp x) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _))

/-- The outgoing square estimate with the angular power moment displayed. -/
theorem lintegral_angular_power_gain_sq_le {K : CollisionKernel 3}
    {γ a : ℝ} (hKm : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) :
    ∀ {F h : V → ℝ}, Measurable F → Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal ((ang x) ^ a * (bracket x.1.2 * |F x.1.2|) * h (out x) ^ 2)
          ∂K.collisionMeasure) ≤
        ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K a *
          (eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume) ^ 2 *
          eLpNorm (fun v => bracket v ^ (1 + γ) * F v) 1 volume := by
  intro F h hF hh
  have hm := @lintegral_angular_power_gain_le K γ a hKm hfwd hγ
  let D := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K a
  let R (x : Z) := ‖x.1.1 - x.1.2‖
  let t (x : Z) := ⟪x.1.1 - x.1.2, (x.2 : V)⟫ / R x
  let A (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let W (v : V) := ENNReal.ofReal (bracket v * |F v|)
  let U (v : V) := ENNReal.ofReal (h v ^ 2)
  let P (x : Z) := ENNReal.ofReal (R x ^ γ) * ENNReal.ofReal (K.ang (t x) * (ang x) ^ a) * U (out x)
  have hW : Measurable W := (continuous_bracket.measurable.mul
    (continuous_abs.measurable.comp hF)).ennreal_ofReal
  have hU : Measurable U := (hh.pow_const (2 : ℕ)).ennreal_ofReal
  have hA : Measurable A := (K.measurable_B_comp hk hKm
    (by fun_prop) (by fun_prop)).ennreal_ofReal
  have ht : Measurable t := by unfold t R; fun_prop
  have hθ : Measurable scatteringAngle := Real.continuous_arccos.measurable.comp ht
  have hout : Measurable outgoingVelocity := by unfold outgoingVelocity; fun_prop
  have hP : Measurable P :=
    (((by unfold R; fun_prop : Measurable fun x => ENNReal.ofReal (R x ^ γ))).mul
      (((hKm.comp ht).mul (hθ.pow_const a)).ennreal_ofReal)).mul (hU.comp hout)
  have hQ : Measurable (fun x : Z => ENNReal.ofReal ((ang x) ^ a * (bracket x.1.2 * |F x.1.2|) *
      h (out x) ^ 2)) :=
    ((hθ.pow_const a).mul ((continuous_bracket.measurable.comp (by fun_prop)).mul
      (continuous_abs.measurable.comp (hF.comp (by fun_prop)))) |>.mul
      ((hh.comp hout).pow_const (2 : ℕ))).ennreal_ofReal
  let μ : Measure Z := ((volume : Measure V).prod volume).prod (sphereMeasure 3)
  change (∫⁻ x : Z, _ ∂μ.withDensity A) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hA hQ]
  have hp (x : Z) : A x * ENNReal.ofReal ((ang x) ^ a * (bracket x.1.2 * |F x.1.2|) *
      h (out x) ^ 2) = P x * W x.1.2 := by
    have hθ₀ : 0 ≤ (ang x) ^ a := Real.rpow_nonneg (Real.arccos_nonneg _) _
    have hF₀ : 0 ≤ bracket x.1.2 * |F x.1.2| := mul_nonneg (bracket_pos _).le (abs_nonneg _)
    change ENNReal.ofReal (K.kin (R x) * K.ang (t x)) * _ = _
    rw [hkin _ (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_mul (mul_nonneg hθ₀ hF₀), ENNReal.ofReal_mul hθ₀]
    unfold P U W R
    rw [ENNReal.ofReal_mul (K.ang_nonneg _)]
    ac_rfl
  change (∫⁻ x : Z, A x * ENNReal.ofReal ((ang x) ^ a * (bracket x.1.2 * |F x.1.2|) *
      h (out x) ^ 2) ∂((volume : Measure V).prod volume).prod (sphereMeasure 3)) ≤ _
  simp_rw [hp]
  let e : Z ≃ᵐ V × (V × S) :=
    ((MeasurableEquiv.prodComm : (V × V) ≃ᵐ (V × V)).prodCongr
      (MeasurableEquiv.refl S)).trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((volume.prod volume).prod (sphereMeasure 3))
      (volume.prod (volume.prod (sphereMeasure 3))) :=
    (measurePreserving_prodAssoc volume volume (sphereMeasure 3)).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))
  have hF' : Measurable (fun x : Z => P x * W x.1.2) := hP.mul (hW.comp (by fun_prop))
  have hF'' : Measurable (fun x : V × (V × S) => P (e.symm x) * W (e.symm x).1.2) :=
    hF'.comp e.symm.measurable
  rw [← (he.symm e).lintegral_comp hF', lintegral_prod _ hF''.aemeasurable]
  have heq (w : V) : (∫⁻ x : V × S, P (e.symm (w, x)) * W (e.symm (w, x)).1.2
      ∂volume.prod (sphereMeasure 3)) =
        (∫⁻ v : V, ∫⁻ σ : S, P ((v, w), σ) ∂sphereMeasure 3) * W w := by
    change (∫⁻ x : V × S, P ((x.1, w), x.2) * W w ∂volume.prod (sphereMeasure 3)) = _
    have hpw : Measurable (fun x : V × S => P ((x.1, w), x.2)) := hP.comp (by fun_prop)
    rw [lintegral_mul_const _ hpw, lintegral_prod _ hpw.aemeasurable]
  simp_rw [heq]
  refine (hm hW hU).trans_eq ?_
  change D * (∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * U v) *
    (∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * W v) = _
  congr 1
  · congr 1
    rw [eLpNorm_two_sq]
    apply lintegral_congr
    intro v
    simp only [U, ← ofReal_norm, norm_mul,
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _), Real.norm_eq_abs]
    rw [← ENNReal.ofReal_pow (mul_nonneg (bracket_rpow_nonneg v _) (abs_nonneg _)), mul_pow,
      sq_abs, ← Real.rpow_natCast (bracket v ^ (γ / 2)) 2, ← Real.rpow_mul (bracket_pos v).le,
      show γ / 2 * ↑(2 : ℕ) = γ by norm_num, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
  · rw [eLpNorm_one_eq_lintegral_enorm]
    apply lintegral_congr
    intro v
    simp only [W, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc,
      ← Real.rpow_add_one (bracket_pos v).ne', ← ofReal_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _), add_comm γ 1]

/-- The angular-power gain integral is bounded by weighted velocity norms with the indicated gain
and partner weights. -/
private theorem lintegral_angular_power_gain_sq {K : CollisionKernel 3}
    {s γ a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 ≤ γ) (ha₀ : 0 < a) (ha : 2 * s < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {F h : V → ℝ}, Measurable F → Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal ((ang x) ^ a * (bracket x.1.2 * |F x.1.2|) * h (out x) ^ 2)
          ∂K.collisionMeasure) ≤
        D * (eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume) ^ 2 *
          eLpNorm (fun v => bracket v ^ (1 + γ) * F v) 1 volume := by
  have hm := commutatorAngularMoment_ne_top hK hfwd ha₀ ha
  exact ⟨ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K a,
    by finiteness, lintegral_angular_power_gain_sq_le hK.measurable_ang hfwd hk hkin hγ⟩

/-- Reweighting the kernel by the commutator factor expresses its difference energy as an integral
against the original collision measure. -/
private theorem collisionDifferenceEnergyWith_commutatorKernel_eq
    {K : CollisionKernel 3} {γ q : ℝ} (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ) {F G : V → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    collisionDifferenceEnergyWith (commutatorKernel K γ q) (fun v => bracket v * |F v|) G =
      ∫⁻ x : Z, ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ 2 * (ang x) ^ q *
        (bracket x.1.2 * |F x.1.2|) * (G (out x) - G x.1.1) ^ 2) ∂K.collisionMeasure := by
  let J := commutatorKernel K γ q
  let L (x : Z) := bracket x.1.2 * |F x.1.2| * (G (out x) - G x.1.1) ^ 2
  let R (x : Z) := ‖x.1.1 - x.1.2‖
  have hθ : Measurable scatteringAngle := by unfold scatteringAngle deviationAngle; fun_prop
  have hout : Measurable outgoingVelocity := by unfold outgoingVelocity; fun_prop
  have hL : Measurable L := by
    exact ((continuous_bracket.measurable.comp (by fun_prop)).mul
      (continuous_abs.measurable.comp (hF.comp (by fun_prop)))).mul
      (((hG.comp hout).sub (hG.comp (by fun_prop))).pow_const (2 : ℕ))
  have hR : Measurable R := by unfold R; fun_prop
  have hP : Measurable (fun x => ENNReal.ofReal ((R x ^ 2 * (ang x) ^ q) * L x)) :=
    (((hR.pow_const (2 : ℕ)).mul (hθ.pow_const q)).mul hL).ennreal_ofReal
  have hd (I : CollisionKernel 3) (hi : Measurable I.kin) (ha : Measurable I.ang) :
      Measurable (fun x : Z => ENNReal.ofReal (I.B (x.1.1 - x.1.2) x.2)) :=
    (I.measurable_B_comp hi ha (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hj : Measurable J.kin := by unfold J commutatorKernel; fun_prop
  have hja : Measurable J.ang := (Real.continuous_arccos.measurable.pow_const q).mul hb
  change (∫⁻ x : Z, ENNReal.ofReal (L x) ∂J.collisionMeasure) = _
  have he (x : Z) : ‖x.1.1 - x.1.2‖ ^ 2 * (ang x) ^ q * (bracket x.1.2 * |F x.1.2|) *
      (G (out x) - G x.1.1) ^ 2 = (R x ^ 2 * (ang x) ^ q) * L x := by
    unfold L R
    ring
  simp_rw [he]
  unfold CollisionKernel.collisionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (hd J hj hja) hL.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ (hd K hk hb) hP]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) * ENNReal.ofReal (L x) =
    ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) * ENNReal.ofReal (R x ^ 2 * (ang x) ^ q * L x)
  have hr : 0 ≤ R x := norm_nonneg _
  have hK := K.B_nonneg (x.1.1 - x.1.2) x.2
  rw [← ENNReal.ofReal_mul (J.B_nonneg _ _), ← ENNReal.ofReal_mul hK]
  congr 1
  unfold J CollisionKernel.B commutatorKernel
  change |R x| ^ (2 + γ) * ((ang x) ^ q * _) * _ = K.kin (R x) * _ * _
  rw [abs_of_nonneg hr, hkin _ hr, Real.rpow_add' hr (by linarith : 2 + γ ≠ 0), Real.rpow_two]
  ring

/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

/-- The absolute integral bound for the surviving odd term of AMSY (3.13).
The test needs only the weighted L² norm. The first input has the corrected
weighted L² norm, and the regularity of the second input is strictly below s. -/
theorem exists_lintegral_odd_commutator_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) :
    let t := (3 * s - 1) / 2
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g : 𝓢(V, ℂ), (∀ v, (g v).im = 0) →
      ∀ {h : V → ℝ}, Measurable h →
      let G (v : V) := bracket v ^ (-2 : ℝ) * (g v).re
      (∫⁻ x : Z, ENNReal.ofReal (|⟪x.1.2, out x - x.1.1⟫| * |(f x.1.2).re| *
          |G (out x) - G x.1.1| * |h (out x)|) ∂K.collisionMeasure) ≤
        A * (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume +
          eLpNorm (fun v => bracket v * (f v).re) 2 volume) *
          ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume := by
  intro t
  obtain ⟨B, hB, hEn⟩ := exists_collisionDifferenceEnergyWith_commutator_abs_le hK hfwd hs₀ hs hγ
  obtain ⟨D, hD, hOut⟩ := lintegral_angular_power_gain_sq hK hfwd hk hkin hγ
    (by linarith : 0 < 1 + s) (by linarith : 2 * s < 1 + s)
  let A := B ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)
  refine ⟨A, by unfold A; finiteness, ?_⟩
  intro f g hg h hh G
  have hF : Measurable (fun v => (f v).re) := Complex.continuous_re.measurable.comp
    f.continuous.measurable
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul
    (Complex.continuous_re.measurable.comp g.continuous.measurable)
  have hCS := lintegral_odd_commutator_difference_le (K := K) (s := s) hF hG hh
  have heq := collisionDifferenceEnergyWith_commutatorKernel_eq (q := 1 - s) hk hK.measurable_ang
    hkin hγ hF hG
  rw [← heq] at hCS
  let F₁ := eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume
  let F₂ := eLpNorm (fun v => bracket v * (f v).re) 2 volume
  let N := ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ
  let M := eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume
  have hlow : eLpNorm (fun v => bracket v ^ (1 + γ) * (f v).re) 1 volume ≤ F₁ + F₂ := by
    refine le_trans ?_ (le_add_right le_rfl)
    apply eLpNorm_mono
    intro v
    simp only [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith)) (norm_nonneg _)
  have h₁ := hEn f g hg
  have h₂ := (hOut hF hh).trans (mul_le_mul_right hlow (D * M ^ 2))
  refine hCS.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₁ (by norm_num))
    (ENNReal.rpow_le_rpow h₂ (by norm_num))).trans_eq ?_)
  change (B * (F₁ + F₂) * N ^ 2) ^ (1 / 2 : ℝ) *
    (D * M ^ 2 * (F₁ + F₂)) ^ (1 / 2 : ℝ) = A * (F₁ + F₂) * N * M
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsquare (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hprod : (F₁ + F₂) ^ (1 / 2 : ℝ) * (F₁ + F₂) ^ (1 / 2 : ℝ) = F₁ + F₂ := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hhalf hhalf]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hhalf, hsquare, A]
  calc
    _ = (B ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)) *
        ((F₁ + F₂) ^ (1 / 2 : ℝ) * (F₁ + F₂) ^ (1 / 2 : ℝ)) * N * M := by ac_rfl
    _ = _ := by rw [hprod]

end KineticTheory.Boltzmann.AMSY
