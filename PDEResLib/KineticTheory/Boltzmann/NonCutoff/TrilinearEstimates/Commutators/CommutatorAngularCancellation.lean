import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator

/-! # The signed angular moment of the velocity-weight increment -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- Control the radial difference in the azimuthal angular average. -/
private theorem angularWeightIncrement_radial_le
    {s : ℝ} (C : ℝ≥0) (ℓ : ℝ) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hTaylor : ∀ (v u : V) (σ : S), 0 ≤ ⟪v - u, (σ : V)⟫ →
      let w := postVel v u (σ : V)
      ‖bracket w ^ ℓ - bracket v ^ ℓ - fderiv ℝ (fun z : V => bracket z ^ ℓ) v (w - v)‖ₑ ≤
        A * ENNReal.ofReal (bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2) * ‖w - v‖ ^ 2)) :
    let J := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
    ∀ {K : CollisionKernel 3}, IsForwardSupported K → ∀ (v u : V),
      let z := v - u
      let b (σ : S) := K.ang (⟪z, (σ : V)⟫ / ‖z‖)
      let W (v : V) := bracket v ^ ℓ
      let X (σ : S) := b σ * (W (postVel v u (σ : V)) - W v)
      let μ := sphereMeasure 3
      let L := fderiv ℝ W v
      let δ (σ : S) := postVelStar z 0 (σ : V)
      let Y (σ : S) := -L (b σ • δ σ)
      (∀ σ : S, postVel v u (σ : V) - v = -δ σ) →
      (∫⁻ σ : S, ENNReal.ofReal (b σ * ‖δ σ‖ ^ 2) ∂μ) ≤ J * ENNReal.ofReal (‖z‖ ^ 2) →
      let U := bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2)
      0 ≤ U → ‖∫ σ : S, X σ - Y σ ∂μ‖ₑ ≤ A * J * ENNReal.ofReal (U * ‖z‖ ^ 2) := by
  intro J K hfwd v u z b W X μ L δ Y hδ hmoment U hU
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hx (σ : S) : ‖X σ - Y σ‖ₑ ≤ A * ENNReal.ofReal U * ENNReal.ofReal (b σ * ‖δ σ‖ ^ 2) := by
    by_cases hf : 0 ≤ ⟪z, (σ : V)⟫
    · have he : X σ - Y σ = b σ * (W (postVel v u σ) - W v - L (postVel v u σ - v)) := by
        simp only [X, Y, map_smul, smul_eq_mul, hδ, map_neg]
        ring
      rw [he, enorm_mul, Real.enorm_of_nonneg (K.ang_nonneg _)]
      refine (mul_le_mul_right (hTaylor v u σ hf) _).trans_eq ?_
      rw [hδ, norm_neg, ENNReal.ofReal_mul hU,
        ENNReal.ofReal_mul (K.ang_nonneg _)]
      ac_rfl
    · have hb : b σ = 0 := hfwd.ang_div_norm_eq_zero_of_inner_neg
        (norm_eq_of_mem_sphere σ) (lt_of_not_ge hf)
      simp only [X, Y, hb, zero_mul, zero_smul, map_zero, neg_zero, sub_self, enorm_zero]
      exact bot_le
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact (mul_le_mul_right hmoment _).trans_eq (by rw [ENNReal.ofReal_mul hU]; ac_rfl)

/-- AMUXY JFA 2012, Proposition 3.13, term C. Azimuthal cancellation
reduces the linear Taylor term to the scalar second angular moment. -/
theorem exists_enorm_integral_angular_weightIncrement_le {s : ℝ} (C : ℝ≥0) (hs : s < 1) (ℓ : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      HasAngularTailBound K s C → IsForwardSupported K → ∀ v u : V, v ≠ u →
      let z := v - u
      let b (σ : S) := K.ang (⟪z, (σ : V)⟫ / ‖z‖)
      let W (v : V) := bracket v ^ ℓ
      let X (σ : S) := b σ * (W (postVel v u σ) - W v)
      Integrable X (sphereMeasure 3) →
      Integrable (fun σ : S => b σ • postVelStar z 0 σ) (sphereMeasure 3) →
      ‖∫ σ : S, X σ ∂sphereMeasure 3‖ₑ ≤ D * ENNReal.ofReal
        (bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2) * ‖z‖ ^ 2 + bracket v ^ (ℓ - 1) * ‖z‖) := by
  obtain ⟨A, hA, hTaylor⟩ := exists_enorm_forward_bracketTaylorRemainder_le ℓ
  let J := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
  have hJ : J ≠ ⊤ := by unfold J; finiteness
  refine ⟨A * J + J * ENNReal.ofReal |ℓ|, by finiteness, ?_⟩
  intro K hK hfwd v u hv z b W X hX hV
  let μ := sphereMeasure 3
  let L := fderiv ℝ W v
  let δ (σ : S) := postVelStar z 0 σ
  let Y (σ : S) := -(L (b σ • δ σ))
  let t (σ : S) := (1 - ⟪z, (σ : V)⟫ / ‖z‖) / 2
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hY : Integrable Y μ := (L.integrable_comp hV).neg
  have hδ (σ : S) : postVel v u σ - v = -δ σ := postVel_sub_self_eq_neg v u σ
  have ht (σ : S) : ‖δ σ‖ ^ 2 = ‖z‖ ^ 2 * t σ := by
    dsimp only [δ, t]
    rw [norm_postVelStar_zero_sq_eq _ (norm_eq_of_mem_sphere σ)]
    field_simp [hz.ne']
  have ht₀ (σ : S) : 0 ≤ t σ := by
    have hle := (abs_le.mp (abs_inner_div_norm_le_one z (norm_eq_of_mem_sphere σ))).2
    dsimp only [t]
    linarith
  have hmoment : (∫⁻ σ : S, ENNReal.ofReal (b σ * ‖δ σ‖ ^ 2) ∂μ) ≤
      J * ENNReal.ofReal (‖z‖ ^ 2) := by
    simpa only [J, ENNReal.ofReal_mul (angularMomentConst_nonneg hs), mul_assoc] using
      hK.lintegral_sphere_postVelStar_sq_le (by decide) hs z
  have hmoment' : (∫⁻ σ : S, ENNReal.ofReal (b σ * t σ) ∂μ) ≤ J := by
    have he (σ : S) : ENNReal.ofReal (b σ * ‖δ σ‖ ^ 2) =
        ENNReal.ofReal (‖z‖ ^ 2) * ENNReal.ofReal (b σ * t σ) := by
      rw [ht, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    have h := hmoment
    simp_rw [he] at h
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm J] at h
    exact (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (‖z‖ ^ 2) ≠ 0)
      ENNReal.ofReal_ne_top).mp h
  let U := bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2)
  have hU : 0 ≤ U := mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
  have hr : ‖∫ σ : S, (X σ - Y σ) ∂μ‖ₑ ≤ A * J * ENNReal.ofReal (U * ‖z‖ ^ 2) := by
    exact @angularWeightIncrement_radial_le s C ℓ A hA hTaylor K hfwd v u hδ hmoment hU
  have hy : ‖∫ σ : S, Y σ ∂μ‖ₑ ≤ J * ENNReal.ofReal (|ℓ| * (bracket v ^ (ℓ - 1) * ‖z‖)) := by
    have hEq : (∫ σ : S, Y σ ∂μ) = -((∫ σ : S, b σ * t σ ∂μ) * L z) := by
      unfold Y
      rw [integral_neg, L.integral_comp_comm (φ := fun σ => b σ • δ σ) hV]
      change -(L (∫ σ : S, b σ • postVelStar z 0 σ ∂sphereMeasure 3)) = _
      rw [integral_smul_postVelStar_zero_eq z hV, map_smul]
      rfl
    rw [hEq, enorm_neg, enorm_mul]
    have h₁ : ‖∫ σ : S, b σ * t σ ∂μ‖ₑ ≤ J := by
      refine (enorm_integral_le_lintegral_enorm _).trans
        ((lintegral_congr fun σ => ?_).le.trans hmoment')
      exact Real.enorm_of_nonneg (mul_nonneg (K.ang_nonneg _) (ht₀ σ))
    have h₂ : ‖L z‖ₑ ≤ ENNReal.ofReal (|ℓ| * (bracket v ^ (ℓ - 1) * ‖z‖)) := by
      rw [← ofReal_norm, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal ((L.le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_bracketPower_le ℓ v) (norm_nonneg _)))
    exact mul_le_mul' h₁ h₂
  have he : (∫ σ : S, X σ ∂μ) = (∫ σ : S, (X σ - Y σ) ∂μ) + ∫ σ : S, Y σ ∂μ := by
    rw [integral_sub hX hY, sub_add_cancel]
  rw [he]
  refine (enorm_add_le _ _).trans ((add_le_add hr hy).trans ?_)
  change _ ≤ _ * ENNReal.ofReal (U * ‖z‖ ^ 2 + bracket v ^ (ℓ - 1) * ‖z‖)
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc J,
    ENNReal.ofReal_add (mul_nonneg hU (sq_nonneg _))
      (mul_nonneg (bracket_rpow_nonneg _ _) (norm_nonneg _))]
  calc
    _ ≤ (A * J + J * ENNReal.ofReal |ℓ|) * ENNReal.ofReal (U * ‖z‖ ^ 2) +
        (A * J + J * ENNReal.ofReal |ℓ|) * ENNReal.ofReal (bracket v ^ (ℓ - 1) * ‖z‖) :=
      add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
    _ = _ := (mul_add _ _ _).symm

/-- The far-field relative-velocity factor admits a Gaussian bound in `u` and a polynomial bound
of order $\ell+\gamma$ in `v` when $\|v-u\|\geq 1$. -/
private theorem exists_far_radial_gaussian_le (γ ℓ p a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v u : V, 1 ≤ ‖v - u‖ →
      ‖v - u‖ ^ γ * stdMaxwellian 3 u ^ ρ *
        (bracket u ^ p * bracket v ^ (ℓ - a) * ‖v - u‖ ^ a) ≤
      C * (stdMaxwellian 3 u ^ (ρ / 4) * bracket v ^ (ℓ + γ)) := by
  obtain ⟨A, hA, hrel⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 (γ + a)
    (a := ρ / 2) (by positivity)
  obtain ⟨B, hB, hpart⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 p
    (a := ρ / 4) (by positivity)
  let F := (2 : ℝ) ^ |γ + a|
  have hF : 0 ≤ F := Real.rpow_nonneg (by norm_num) _
  refine ⟨F * A * B, by positivity, fun v u hr => ?_⟩
  let z := v - u
  let m := stdMaxwellian 3 u
  have hm : 0 < m := stdMaxwellian_pos u
  have hz : 0 < ‖z‖ := zero_lt_one.trans_le hr
  have hpart' : bracket u ^ p * m ^ (ρ / 4) ≤ B := by
    simpa only [m, zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hpart 0 u
  have hrel' : ‖z‖ ^ (γ + a) * m ^ (ρ / 2) ≤ F * (A * bracket v ^ (γ + a)) := by
    refine (mul_le_mul_of_nonneg_right (norm_rpow_le_mul_bracket_of_one_le hr _)
      (Real.rpow_nonneg hm.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrel v u) hF
  change ‖z‖ ^ γ * m ^ ρ * (bracket u ^ p * bracket v ^ (ℓ - a) * ‖z‖ ^ a) ≤ _
  calc
    _ = (‖z‖ ^ (γ + a) * m ^ (ρ / 2)) * (bracket u ^ p * m ^ (ρ / 4)) *
        (m ^ (ρ / 4) * bracket v ^ (ℓ - a)) := by
      rw [Real.rpow_add hz, ← show ρ / 2 + ρ / 4 + ρ / 4 = ρ by ring,
        Real.rpow_add hm (ρ / 2 + ρ / 4) (ρ / 4), Real.rpow_add hm (ρ / 2) (ρ / 4)]
      ring
    _ ≤ (F * (A * bracket v ^ (γ + a))) * B * (m ^ (ρ / 4) * bracket v ^ (ℓ - a)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hrel' hpart' (mul_nonneg (bracket_rpow_nonneg _ _) (Real.rpow_nonneg hm.le _))
          (mul_nonneg hF (mul_nonneg hA (bracket_rpow_nonneg _ _))))
        (mul_nonneg (Real.rpow_nonneg hm.le _) (bracket_rpow_nonneg _ _))
    _ = _ := by
      have hw : bracket v ^ (ℓ + γ) = bracket v ^ (γ + a) * bracket v ^ (ℓ - a) := by
        rw [← Real.rpow_add (bracket_pos v)]
        congr 1
        ring
      change _ = F * A * B * (m ^ (ρ / 4) * bracket v ^ (ℓ + γ))
      rw [hw]
      ring

/-- AMUXY JFA 2012, Proposition 3.13, term C. On the far region the signed
angular integral times the kinetic factor is bounded by a single velocity
weight, with a Gaussian retained on the partner. -/
theorem exists_enorm_far_angular_weightIncrement_le {s : ℝ} (C : ℝ≥0) (hs : s < 1)
    (γ ℓ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      HasAngularTailBound K s C → IsForwardSupported K → ∀ v u : V, 1 ≤ ‖v - u‖ →
      let z := v - u
      let b (σ : S) := K.ang (⟪z, (σ : V)⟫ / ‖z‖)
      let X (σ : S) := b σ * (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ)
      Integrable X (sphereMeasure 3) →
      Integrable (fun σ : S => b σ • postVelStar z 0 σ) (sphereMeasure 3) →
      ENNReal.ofReal (‖z‖ ^ γ * stdMaxwellian 3 u ^ ρ) * ‖∫ σ : S, X σ ∂sphereMeasure 3‖ₑ ≤
        D * ENNReal.ofReal (stdMaxwellian 3 u ^ (ρ / 4) * bracket v ^ (ℓ + γ)) := by
  obtain ⟨D, hD, hangle⟩ := exists_enorm_integral_angular_weightIncrement_le C hs ℓ
  obtain ⟨A, hA, ha⟩ := exists_far_radial_gaussian_le γ ℓ |ℓ - 2| 2 hρ
  obtain ⟨B, hB, hb⟩ := exists_far_radial_gaussian_le γ ℓ 0 1 hρ
  refine ⟨D * ENNReal.ofReal (A + B), by finiteness, ?_⟩
  intro K hK hfwd v u hr z b X hX hV
  have hvu : v ≠ u := fun he => by
    rw [he, sub_self, norm_zero] at hr
    norm_num at hr
  have h := hangle hK hfwd v u hvu hX hV
  let F := ‖z‖ ^ γ * stdMaxwellian 3 u ^ ρ
  let G := bracket u ^ |ℓ - 2| * bracket v ^ (ℓ - 2) * ‖z‖ ^ 2
  let H := bracket v ^ (ℓ - 1) * ‖z‖
  let L := stdMaxwellian 3 u ^ (ρ / 4) * bracket v ^ (ℓ + γ)
  have hF : 0 ≤ F :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (stdMaxwellian_pos u).le _)
  have hA' : F * G ≤ A * L := by simpa only [F, G, L, Real.rpow_ofNat] using ha v u hr
  have hB' : F * H ≤ B * L := by
    simpa only [F, H, L, Real.rpow_zero, Real.rpow_one, one_mul] using hb v u hr
  change ENNReal.ofReal F * _ ≤ _ * ENNReal.ofReal L
  refine (mul_le_mul' le_rfl h).trans ?_
  change ENNReal.ofReal F * (D * ENNReal.ofReal (G + H)) ≤ _
  rw [mul_left_comm, ← ENNReal.ofReal_mul hF, mul_add, mul_assoc D,
    ← ENNReal.ofReal_mul (add_nonneg hA hB), add_mul]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (add_le_add hA' hB'))

/-- The sphere mass of an angular cutoff at a nonzero relative velocity. -/
theorem lintegral_cutoff_angularWeight_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) {ε : ℝ} (hε : 0 < ε) {z : V} (hz : z ≠ 0) :
    (∫⁻ σ : S, ENNReal.ofReal ((K.angularTruncation ε).ang (⟪z, (σ : V)⟫ / ‖z‖))
      ∂sphereMeasure 3) ≤
      C * ENNReal.ofReal (UnitSphereArea.unitSphereArea 2 * ε ^ (-2 * s)) := by
  simp_rw [inner_div_norm_eq_inner_inv_smul]
  exact hK.lintegral_sphere_angularTruncation_le (by decide) (norm_smul_inv_norm (𝕜 := ℝ) hz) hε

/-- A positive angular cutoff has finite mass on each sphere. -/
theorem integrable_cutoff_angularWeight {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) {ε : ℝ} (hε : 0 < ε) {z : V} (hz : z ≠ 0) :
    Integrable (fun σ : S => (K.angularTruncation ε).ang (⟪z, (σ : V)⟫ / ‖z‖))
      (sphereMeasure 3) := by
  simp_rw [inner_div_norm_eq_inner_inv_smul]
  let e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  let b (σ : S) := (K.angularTruncation ε).ang ⟪e, (σ : V)⟫
  change Integrable b (sphereMeasure 3)
  have hm : Measurable b :=
    (K.measurable_angularTruncation_ang hK.measurable_ang ε).comp (by fun_prop)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq := lintegral_congr (μ := sphereMeasure 3)
    fun σ : S => Real.enorm_of_nonneg ((K.angularTruncation ε).ang_nonneg ⟪e, (σ : V)⟫)
  rw [show (∫⁻ σ : S, ‖b σ‖ₑ ∂sphereMeasure 3) = _ from heq]
  exact (hK.lintegral_sphere_angularTruncation_le (by decide) he hε).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)

/-- AMUXY JFA 2012, Proposition 3.13, term C. The far angular bound holds
uniformly in the positive truncation parameter. -/
theorem exists_enorm_far_cutoff_angular_weightIncrement_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : s < 1)
    (γ ℓ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ v u : V, 1 ≤ ‖v - u‖ →
      let z := v - u
      let b (σ : S) := (K.angularTruncation ε).ang (⟪z, (σ : V)⟫ / ‖z‖)
      ENNReal.ofReal (‖z‖ ^ γ * stdMaxwellian 3 u ^ ρ) *
        ‖∫ σ : S, b σ * (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3‖ₑ ≤
          D * ENNReal.ofReal (stdMaxwellian 3 u ^ (ρ / 4) * bracket v ^ (ℓ + γ)) := by
  obtain ⟨D, hD, h⟩ := exists_enorm_far_angular_weightIncrement_le C hs γ ℓ hρ
  refine ⟨D, hD, fun {ε} hε v u hr => ?_⟩
  have hz : v - u ≠ 0 := fun he => by
    rw [he, norm_zero] at hr
    norm_num at hr
  have hB := integrable_cutoff_angularWeight hK hε hz
  let W (σ : S) := bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ
  let X (σ : S) := postVelStar (v - u) 0 σ
  have hW : Continuous W :=
    ((continuous_bracket_rpow ℓ).comp (by unfold postVel; fun_prop)).sub continuous_const
  have hX : Continuous X := by unfold X postVelStar; fun_prop
  obtain ⟨U, hU⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  obtain ⟨V₀, hV₀⟩ := isCompact_univ.exists_bound_of_continuousOn hX.continuousOn
  have hW' := hB.mul_bdd (c := U) hW.aestronglyMeasurable (ae_of_all _ fun σ => hU σ (mem_univ σ))
  have hX' := hB.smul_bdd V₀ hX.aestronglyMeasurable (ae_of_all _ fun σ => hV₀ σ (mem_univ σ))
  exact h (hK.angularTruncation ε) (hfwd.angularTruncation ε) v u hr hW' hX'

/-- The two exponents in a weighted product may be distributed between
the factors before applying the (L^2) Cauchy–Schwarz inequality. -/
private theorem lintegral_bracket_mul_enorm_le {f g : V → ℝ} (hf : Measurable f)
    (hg : Measurable g) (p q : ℝ) :
    (∫⁻ v, ENNReal.ofReal (bracket v ^ (p + q)) * ‖f v‖ₑ * ‖g v‖ₑ) ≤
      eLpNorm (fun v => bracket v ^ p * f v) 2 volume *
        eLpNorm (fun v => bracket v ^ q * g v) 2 volume := by
  let F (v : V) := bracket v ^ p * f v
  let G (v : V) := bracket v ^ q * g v
  have hF : Measurable F := (continuous_bracket_rpow p).measurable.mul hf
  have hG : Measurable G := (continuous_bracket_rpow q).measurable.mul hg
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
    Real.HolderConjugate.two_two (f := fun v => ‖F v‖ₑ) (g := fun v => ‖G v‖ₑ)
    hF.enorm.aemeasurable hG.enorm.aemeasurable
  simp only [Pi.mul_apply] at H
  change _ ≤ eLpNorm F 2 volume * eLpNorm G 2 volume
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hG.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine (lintegral_congr fun v => ?_).le.trans H
  simp only [F, G, enorm_mul, Real.enorm_of_nonneg (bracket_rpow_nonneg _ _)]
  rw [Real.rpow_add (bracket_pos v), ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
  ac_rfl

/-- AMUXY JFA 2012, Proposition 3.13, term C. The integrated far bound
allows arbitrary polynomial weight on the Gaussian-localized first input. -/
theorem exists_enorm_far_cutoff_commutator_angularTerm_le {K : CollisionKernel 3}
    {s : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : s < 1)
    (γ ℓ p a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let N (b : ℝ) (f : V → ℝ) := eLpNorm (fun v => bracket v ^ b * f v) 2 volume
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      ‖∫ v : V, ∫ u in {u : V | 1 < ‖v - u‖},
        ‖v - u‖ ^ γ * stdMaxwellian 3 u ^ ρ * f u * g v * h v *
          (∫ σ : S, (K.angularTruncation ε).ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
            (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3)‖ₑ ≤
        D * N p f * N a g * N (ℓ + γ - a) h := by
  intro N
  obtain ⟨D, hD, hbound⟩ := exists_enorm_far_cutoff_angular_weightIncrement_le hK hfwd hs γ ℓ hρ
  obtain ⟨A, hA, hgauss⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le
    3 (-p) (a := ρ / 8) (by positivity)
  let M (u : V) := stdMaxwellian 3 u ^ (ρ / 8)
  have hM : Continuous M :=
    continuous_maxwellian.rpow_const (fun u => Or.inl (stdMaxwellian_pos u).ne')
  have hMfin : N 0 M ≠ ⊤ := by
    let m := (stdMaxwellianPowerSchwartz 3 (ρ / 8) (by positivity)).postcompCLM Complex.reCLM
    have hm : (m : V → ℝ) = M := by ext u; simp [m, M]
    simpa only [N, Real.rpow_zero, one_mul, hm] using (m.memLp 2 two_ne_zero volume).eLpNorm_ne_top
  let E := D * ENNReal.ofReal A * N 0 M
  refine ⟨E, by unfold E; finiteness, fun {ε} hε {f g h} hf hg hh => ?_⟩
  let I (v u : V) := ∫ σ : S, (K.angularTruncation ε).ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
    (bracket (postVel v u σ) ^ ℓ - bracket v ^ ℓ) ∂sphereMeasure 3
  let U (v u : V) := ‖v - u‖ ^ γ * stdMaxwellian 3 u ^ ρ * f u * g v * h v * I v u
  let F (u : V) := ENNReal.ofReal (bracket u ^ (0 + p)) * ‖M u‖ₑ * ‖f u‖ₑ
  let G (v : V) := ENNReal.ofReal (bracket v ^ (a + (ℓ + γ - a))) * ‖g v‖ₑ * ‖h v‖ₑ
  have hF : Measurable F :=
    (((continuous_bracket_rpow _).measurable.ennreal_ofReal).mul hM.measurable.enorm).mul hf.enorm
  have hG : Measurable G :=
    (((continuous_bracket_rpow _).measurable.ennreal_ofReal).mul hg.enorm).mul hh.enorm
  have hpt (v u : V) (hu : 1 < ‖v - u‖) :
      ‖U v u‖ₑ ≤ (D * ENNReal.ofReal A) * F u * G v := by
    have hm (t : ℝ) := Real.rpow_nonneg (stdMaxwellian_pos u).le t
    have hsplit : stdMaxwellian 3 u ^ (ρ / 4) ≤ A * (bracket u ^ p * M u) := by
      have hA' : bracket u ^ (-p) * M u ≤ A := by
        simpa only [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hgauss 0 u
      calc
        _ = (bracket u ^ (-p) * M u) * (bracket u ^ p * M u) := by
          unfold M
          rw [← show ρ / 8 + ρ / 8 = ρ / 4 by ring, Real.rpow_add (stdMaxwellian_pos u),
            ← mul_mul_mul_comm, ← Real.rpow_add (bracket_pos u), neg_add_cancel,
            Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hA' (mul_nonneg (bracket_rpow_nonneg _ _) (hm _))
    have hb : ENNReal.ofReal (‖v - u‖ ^ γ * stdMaxwellian 3 u ^ ρ) * ‖I v u‖ₑ ≤
        D * ENNReal.ofReal (stdMaxwellian 3 u ^ (ρ / 4) * bracket v ^ (ℓ + γ)) :=
      hbound hε v u hu.le
    simp only [U, enorm_mul]
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ), Real.enorm_of_nonneg (hm ρ),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) γ)]
    calc
      _ = (_ * ‖I v u‖ₑ) * (‖f u‖ₑ * ‖g v‖ₑ * ‖h v‖ₑ) := by ac_rfl
      _ ≤ (D * ENNReal.ofReal (stdMaxwellian 3 u ^ (ρ / 4) * bracket v ^ (ℓ + γ))) *
          (‖f u‖ₑ * ‖g v‖ₑ * ‖h v‖ₑ) := mul_le_mul' hb le_rfl
      _ ≤ _ := by
        simp only [F, G, zero_add, add_sub_cancel, Real.enorm_of_nonneg (show 0 ≤ M u from hm _)]
        rw [ENNReal.ofReal_mul (hm _)]
        have ht := ENNReal.ofReal_le_ofReal hsplit
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)] at ht
        exact (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' ht le_rfl)) le_rfl).trans_eq (by ac_rfl)
  have hsep (v : V) : ‖∫ u in {u : V | 1 < ‖v - u‖}, U v u‖ₑ ≤
      (D * ENNReal.ofReal A * ∫⁻ u, F u) * G v := by
    have hs' : MeasurableSet {u : V | 1 < ‖v - u‖} :=
      measurableSet_lt measurable_const (by fun_prop)
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (setLIntegral_mono' hs' (fun u hu => hpt v u hu)).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    simp_rw [mul_right_comm (D * ENNReal.ofReal A)]
    rw [lintegral_const_mul _ hF, mul_right_comm]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hsep).trans ?_)
  rw [lintegral_const_mul _ hG]
  have hMN : (∫⁻ u, F u) ≤ N 0 M * N p f := lintegral_bracket_mul_enorm_le hM.measurable hf 0 p
  have hGN : (∫⁻ v, G v) ≤ N a g * N (ℓ + γ - a) h :=
    lintegral_bracket_mul_enorm_le hg hh a (ℓ + γ - a)
  exact (mul_le_mul' (mul_le_mul' le_rfl hMN) hGN).trans_eq (by unfold E; ac_rfl)

end KineticTheory.Boltzmann.AMUXY.JFA
