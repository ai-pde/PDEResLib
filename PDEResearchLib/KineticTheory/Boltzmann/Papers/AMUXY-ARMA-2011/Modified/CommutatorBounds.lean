import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.AngularMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Commutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ComparisonRemainders

/-! # Quantitative estimates for the modified weight commutator -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "Z" => (V × V) × S

/-- The square of the weight increment, times either Gaussian endpoint,
is bounded with the velocity weight of the kinetic factor alone. -/
theorem exists_lintegral_muKappa_weight_increment_sq_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (t : ℝ), t ≤ T → ∀ (x : V) (o : Bool) {f g : V → ℝ},
      Continuous f → Measurable g →
      let W := fun v : V => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
      (∫⁻ z : Z, ENNReal.ofReal
        (muKappa ρ κ t (if o then postVelStar z.1.1 z.1.2 z.2 else z.1.2) *
          (W (postVel z.1.1 z.1.2 z.2) - W z.1.1) ^ 2 * |f z.1.2| * g z.1.1 ^ 2)
          ∂K.collisionMeasure) ≤
        A * eLpNorm f 2 (volume : Measure V) *
          weightedVelocityEnergy γ (fun v => W v * g v) := by
  obtain ⟨R, hR, hk, _, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC, hW⟩ := exists_abs_spatialVelocityWeight_postVel_sub_le_either α ℓ hα
  obtain ⟨M, hM, hMbound⟩ := exists_bracket_rpow_mul_exp_le (2 * (α + |ℓ - 1|)) hT
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_angular_gaussian_test_le hR
    (by norm_num : 0 < (2 : ℝ)) (by linarith [hR.s_lt_one])
    (by linarith [hR.neg_three_lt_gamma]) (half_pos hT)
  let a := ρ - κ * T
  let L := C ^ 2 * M
  refine ⟨ENNReal.ofReal L * A, by finiteness, ?_⟩
  intro t ht x o f g hf hg W
  rw [he]
  let U (z : Z) := if o then postVelStar z.1.1 z.1.2 z.2 else z.1.2
  let Θ (z : Z) := deviationAngle (z.1.1 - z.1.2) z.2
  let G (v : V) := bracket v ^ (-1 : ℝ) * (W v * g v)
  have hWm : Measurable W := by
    unfold W spatialVelocityWeight spatialWeight bracket
    fun_prop
  have hG : Measurable G :=
    (continuous_bracket_rpow _).measurable.mul (hWm.mul hg)
  let F (z : Z) := ENNReal.ofReal
    (‖z.1.1 - z.1.2‖ ^ (2 : ℝ) * Θ z ^ (2 : ℝ) *
      Real.exp (-(a / 2 * ‖U z‖ ^ 2)) * |f z.1.2| * G z.1.1 ^ 2)
  have hFm : Measurable F := by
    cases o <;> simp only [F, U, Θ, deviationAngle, Bool.false_eq_true, if_false, if_true]
      <;> fun_prop
  have hbound' := hbound o hf hG
  have hEnergy : weightedVelocityEnergy (γ + 2) G =
      weightedVelocityEnergy γ (fun v => W v * g v) := by
    unfold weightedVelocityEnergy
    congr 1
    funext v
    simp only [G, mul_pow, ← Real.rpow_two (bracket v ^ (-1 : ℝ)),
      ← Real.rpow_mul (bracket_pos _).le, ← mul_assoc,
      ← Real.rpow_add (bracket_pos _)]
    congr 2
    ring
  have hμ (v : V) : muKappa ρ κ t v ≤ Real.exp (-(a * ‖v‖ ^ 2)) := by
    have h : a ≤ ρ - κ * t := sub_le_sub_left (mul_le_mul_of_nonneg_left ht hκ) ρ
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left (by linarith) hT.le).trans
      (mul_le_mul_of_nonneg_right h (by positivity))
  have hAfter : (∫⁻ z : Z, F z ∂ R.collisionMeasure) ≤
      A * eLpNorm f 2 volume * weightedVelocityEnergy γ (fun v => W v * g v) := by
    rw [← hEnergy]
    exact hbound'
  have hae : ∀ᵐ z : Z ∂ R.collisionMeasure,
      ENNReal.ofReal (muKappa ρ κ t (U z) *
        (W (postVel z.1.1 z.1.2 z.2) - W z.1.1) ^ 2 * |f z.1.2| * g z.1.1 ^ 2) ≤
          ENNReal.ofReal L * F z := by
    filter_upwards [JFA.collisionMeasure_ae_forward R hk hR.measurable_angular
      hR.forward_supported] with z hz
    rw [← ENNReal.ofReal_mul (by dsimp only [L]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    let v := z.1.1
    let r := ‖v - z.1.2‖
    let P := bracket (U z) ^ (α + |ℓ - 1|)
    let w := postVel v z.1.2 z.2
    let E := Real.exp (-(a * ‖U z‖ ^ 2))
    have hθ : 0 ≤ Θ z := Real.arccos_nonneg _
    have hθ' : Θ z ≤ Real.pi := Real.arccos_le_pi _
    have hs₀ : 0 ≤ Real.sin (Θ z / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hs : Real.sin (Θ z / 2) ≤ Θ z :=
      (Real.sin_le (by linarith)).trans (by linarith)
    have hWW := hW (norm_eq_of_mem_sphere z.2) hz o x
    change |W w - W v| ≤
      C * Real.sin (Θ z / 2) * r * P * (bracket v ^ (-1 : ℝ) * W v) at hWW
    have hW₀ : 0 ≤ W v :=
      mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
    have hr : 0 ≤ r := norm_nonneg _
    have hP₀ : 0 ≤ P := bracket_rpow_nonneg _ _
    have hb : 0 ≤ bracket v ^ (-1 : ℝ) := bracket_rpow_nonneg _ _
    have hE : 0 ≤ E := Real.exp_nonneg _
    have hsq : (W w - W v) ^ 2 ≤
        (C * Θ z * r * P * (bracket v ^ (-1 : ℝ) * W v)) ^ 2 := by
      rw [← sq_abs (W w - W v)]
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
      refine hWW.trans ?_
      gcongr
    have hP : E * P ^ 2 ≤ M * Real.exp (-(a / 2 * ‖U z‖ ^ 2)) := by
      dsimp only [E, P]
      rw [mul_comm, ← Real.rpow_two, ← Real.rpow_mul (bracket_pos _).le, mul_comm _ (2 : ℝ)]
      exact hMbound (U z)
    change muKappa ρ κ t (U z) * (W w - W v) ^ 2 * |f z.1.2| * g v ^ 2 ≤ _
    calc
      _ ≤ E * (C * Θ z * r * P * (bracket v ^ (-1 : ℝ) * W v)) ^ 2 *
          |f z.1.2| * g v ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (hμ _) hsq (sq_nonneg _) hE) (abs_nonneg _)) (sq_nonneg _)
      _ = (E * P ^ 2) * (C ^ 2 * r ^ 2 * Θ z ^ 2 * |f z.1.2| * G v ^ 2) := by
        dsimp only [G]
        ring
      _ ≤ _ := by
        simp only [L, Real.rpow_two]
        exact (mul_le_mul_of_nonneg_right hP (by positivity)).trans_eq (by ring)
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul _ hFm]
  exact (mul_le_mul_right hAfter _).trans_eq (by ac_rfl)

/-- After removal of the incoming signed term, the commutator is
controlled by the test difference energy and the two squared increments. -/
theorem exists_lintegral_modified_commutator_difference_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ x : V,
      ∀ {f g h : V → ℝ}, Continuous f → Measurable g → Measurable h →
      let W := fun v : V => spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
      let m := muKappa ρ κ t
      let D := collisionDifferenceEnergyWith K (fun v => m v * |f v|) h
      let N := eLpNorm f 2 (volume : Measure V)
      let G := weightedVelocityEnergy γ (fun v => W v * g v)
      let H := weightedVelocityEnergy (γ + 2 * s) h
      (∫⁻ z : Z, ‖f z.1.2 * g z.1.1 * (W (postVel z.1.1 z.1.2 z.2) - W z.1.1) *
        (m (postVelStar z.1.1 z.1.2 z.2) * h (postVel z.1.1 z.1.2 z.2) -
          m z.1.2 * h z.1.1)‖ₑ ∂K.collisionMeasure) ≤
        A * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ) +
          B * N * G ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hW⟩ := exists_lintegral_muKappa_weight_increment_sq_le hK hκ hT α ℓ hα
  have hp : 0 < ρ / 2 - κ / 2 * T := by linarith
  obtain ⟨B, hB, hM⟩ := exists_lintegral_muKappa_increment_sq_le
    hK hβ (div_nonneg hκ (by norm_num)) hT₀ hp
  let p : ℝ := 1 / 2
  have hp₀ : 0 ≤ p := by norm_num [p]
  refine ⟨A ^ p, 2 * (A ^ p * B ^ p), by finiteness, by finiteness, ?_⟩
  intro t ht x f g h hf hg hh W m D N G H
  let q := muKappa (ρ / 2) (κ / 2) t
  let v' (z : Z) := postVel z.1.1 z.1.2 z.2
  let u' (z : Z) := postVelStar z.1.1 z.1.2 z.2
  let a (z : Z) := Real.sqrt |f z.1.2|
  let Q (o : Bool) (z : Z) := q (if o then u' z else z.1.2)
  let U (o : Bool) (z : Z) := a z * Q o z * (W (v' z) - W z.1.1) * g z.1.1
  let V₁ (z : Z) := a z * Q false z * (h (v' z) - h z.1.1)
  let V₂ (o : Bool) (z : Z) := a z * (Q true z - Q false z) *
    h (if o then v' z else z.1.1)
  have hm (v : V) : q v ^ 2 = m v := by
    simp only [q, m, muKappa, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hQ (o : Bool) : Measurable (Q o) := by
    cases o <;> simp only [Q, q, muKappa, u', Bool.false_eq_true, if_false, if_true]
      <;> fun_prop
  have hU (o : Bool) : Measurable (U o) := by
    unfold U a W spatialVelocityWeight spatialWeight bracket v'
    fun_prop
  have hV₁ : Measurable V₁ := by unfold V₁ a v'; fun_prop
  have hV₂ (o : Bool) : Measurable (V₂ o) := by
    cases o <;> simp only [V₂, a, v', Bool.false_eq_true, if_false, if_true]
      <;> fun_prop
  have hUN (o : Bool) : (∫⁻ z, ENNReal.ofReal (U o z ^ 2) ∂K.collisionMeasure)
    ≤ A * N * G := by
    have he (z : Z) : U o z ^ 2 =
        m (if o then u' z else z.1.2) * (W (v' z) - W z.1.1) ^ 2 * |f z.1.2| * g z.1.1 ^ 2 := by
      simp only [U, Q, a, mul_pow, Real.sq_sqrt (abs_nonneg _), hm]
      ring
    simp_rw [he]
    exact hW t ht.2 x o hf hg
  have hV₁N : (∫⁻ z, ENNReal.ofReal (V₁ z ^ 2) ∂K.collisionMeasure) ≤ D := by
    unfold D collisionDifferenceEnergyWith
    refine lintegral_mono fun z => ?_
    apply ENNReal.ofReal_le_ofReal
    simp only [V₁, Q, a, Bool.false_eq_true, if_false, mul_pow, Real.sq_sqrt (abs_nonneg _)
      , hm, v']
    ring_nf
    exact le_rfl
  have hV₂N (o : Bool) : (∫⁻ z, ENNReal.ofReal (V₂ o z ^ 2) ∂K.collisionMeasure)
    ≤ B * N * H := by
    have he (z : Z) : V₂ o z ^ 2 = (q (u' z) - q z.1.2) ^ 2 * |f z.1.2| *
        h (if o then v' z else z.1.1) ^ 2 := by
      simp only [V₂, Q, a, Bool.false_eq_true, if_false, if_true, mul_pow,
        Real.sq_sqrt (abs_nonneg _)]
      ring
    simp_rw [he]
    exact hM t ht o hf hh
  have h₁ := lintegral_enorm_mul_le_of_sq (hU true) hV₁ (hUN true) hV₁N
  have h₂ := lintegral_enorm_mul_le_of_sq (hU true) (hV₂ true) (hUN true) (hV₂N true)
  have h₃ := lintegral_enorm_mul_le_of_sq (hU false) (hV₂ false) (hUN false) (hV₂N false)
  have hN (z : Z) : ‖f z.1.2 * g z.1.1 * (W (v' z) - W z.1.1) *
      (m (u' z) * h (v' z) - m z.1.2 * h z.1.1)‖ₑ =
        ‖U true z * V₁ z + U true z * V₂ true z + U false z * V₂ false z‖ₑ := by
    have he : U true z * V₁ z + U true z * V₂ true z + U false z * V₂ false z =
        |f z.1.2| * g z.1.1 * (W (v' z) - W z.1.1) *
          (m (u' z) * h (v' z) - m z.1.2 * h z.1.1) := by
      simp only [U, V₁, V₂, Q, Bool.false_eq_true, if_false, if_true, ← hm]
      rw [← Real.sq_sqrt (abs_nonneg (f z.1.2))]
      unfold a
      ring
    rw [he]
    simp only [enorm_mul, Real.enorm_abs]
  have hU₁ : Measurable (fun z => ‖U true z * V₁ z‖ₑ) := ((hU true).mul hV₁).enorm
  have hU₂ : Measurable (fun z => ‖U true z * V₂ true z‖ₑ) :=
    ((hU true).mul (hV₂ true)).enorm
  refine (lintegral_mono fun z => (hN z).le.trans ((enorm_add_le _ _).trans
    (add_le_add_left (enorm_add_le _ _) _))).trans ?_
  have hU₁₂ : Measurable (fun z => ‖U true z * V₁ z‖ₑ + ‖U true z * V₂ true
    z‖ₑ) :=
    hU₁.add hU₂
  rw [lintegral_add_left hU₁₂, lintegral_add_left hU₁]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  simp only [p, ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  have hNpow : N ^ p * N ^ p = N := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hp₀ hp₀, show p + p = 1 by norm_num [p],
      ENNReal.rpow_one]
  calc
    _ = A ^ p * D ^ p * N ^ p * G ^ p +
        ((A ^ p * B ^ p) * (N ^ p * N ^ p) * G ^ p * H ^ p +
          (A ^ p * B ^ p) * (N ^ p * N ^ p) * G ^ p * H ^ p) := by ac_rfl
    _ = _ := by rw [hNpow, ← two_mul]; simp only [mul_assoc, p]

end KineticTheory.Boltzmann.AMUXY.ARMA
