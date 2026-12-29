import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.GaussianInputEnergy

/-! # Partner-scale angular moment in AMUXY Proposition 3.4(ii) -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- Move a bracket factor out of the clipped square. -/
private theorem min_sq_le_bracket_scaled (w u : Vel d) :
    min (‖w - u‖ ^ 2) 1 ≤
      (4 * bracket w ^ 2 / bracket u ^ 2) * min (‖w - u‖ ^ 2) (bracket u ^ 2) := by
  let δ := ‖w - u‖
  let a := bracket w
  let b := bracket u
  have hb : 0 < b := bracket_pos _
  have hb₁ : 1 ≤ b := one_le_bracket _
  have ha₁ : 1 ≤ a := one_le_bracket _
  have hδ : 0 ≤ δ := norm_nonneg _
  have hab : b ≤ a + δ := by simpa only [norm_sub_rev] using bracket_le_add_norm_sub u w
  change min (δ ^ 2) 1 ≤ (4 * a ^ 2 / b ^ 2) * min (δ ^ 2) (b ^ 2)
  have hscale : 0 ≤ 4 * a ^ 2 / b ^ 2 := by positivity
  by_cases h : δ ≤ b / 2
  · have hba : b ≤ 2 * a := by linarith
    have hscale₁ : 1 ≤ 4 * a ^ 2 / b ^ 2 := (le_div_iff₀ (sq_pos_of_pos hb)).2 (by
      nlinarith [pow_le_pow_left₀ hb.le hba 2])
    rw [min_eq_left (pow_le_pow_left₀ hδ (by linarith : δ ≤ b) 2)]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left (sq_nonneg _) hscale₁)
  · refine (min_le_right _ _).trans ?_
    rw [mul_min_of_nonneg _ _ hscale]
    refine le_min ?_ (by rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hb))]; nlinarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hb)]
    have hd : b ^ 2 ≤ 4 * δ ^ 2 := by
      nlinarith [pow_le_pow_left₀ hb.le (by linarith : b ≤ 2 * δ) 2]
    calc
      _ ≤ 4 * δ ^ 2 := by simpa using hd
      _ ≤ _ := by
        have ha : 1 ≤ a ^ 2 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg δ)]

/-- Pointwise bound for the post-collisional Gaussian times the squared difference of Gaussians. -/
private theorem scaled_postMaxwellian_pointwise {K : CollisionKernel d}
    {s γ ρ a A B P Q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hdiff : ∀ x y : Vel d, (stdMaxwellian d y ^ a - stdMaxwellian d x ^ a) ^ 2 ≤
      A * min (‖y - x‖ ^ 2) 1 * (stdMaxwellian d y ^ a + stdMaxwellian d x ^ a))
    (hGauss : ∀ x : Vel d, stdMaxwellian d x ^ a ≤ B)
    (hPoly : ∀ x : Vel d, bracket x ^ 2 * stdMaxwellian d x ^ (ρ / 2) ≤ P)
    (hneg : ∀ x y z : Vel d, ‖x - y‖ ≤ ‖z‖ →
      bracket z ^ (γ + 2 * s) * stdMaxwellian d y ^ (ρ / 2) ≤ Q * bracket x ^ (γ + 2 * s))
    (v u : Vel d) (σ : sphere (0 : Vel d) 1) :
    let β := γ + 2 * s
    let z := v - u
    let b := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
    let m := min (‖postVelStar z 0 σ‖ ^ 2) (bracket u ^ 2)
    let U := 4 * A * (2 * B) * P * Q
    let T := U * bracket v ^ β * bracket z ^ (-(2 * s)) * (bracket u ^ 2)⁻¹
    ENNReal.ofReal (b * bracket z ^ γ * stdMaxwellian d (postVelStar v u σ) ^ ρ *
      (stdMaxwellian d u ^ a - stdMaxwellian d (postVelStar v u σ) ^ a) ^ 2) ≤
      ENNReal.ofReal T * ENNReal.ofReal (b * m) := by
  intro β z b m U T
  have hU : 0 ≤ U := by unfold U; positivity
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg hU (bracket_rpow_nonneg _ _))
    (bracket_rpow_nonneg _ _)) (inv_nonneg.mpr (sq_nonneg _))
  let w := postVelStar v u σ
  have hδ : ‖w - u‖ = ‖postVelStar z 0 σ‖ := by
    unfold w
    rw [postVelStar_sub_self, norm_neg, postVel_sub_self_eq_neg, norm_neg]
  have hD := hdiff w u
  have hmin := min_sq_le_bracket_scaled w u
  rw [norm_sub_rev u w, hδ] at hD
  rw [hδ] at hmin
  have hm₀ : 0 ≤ m := le_min (sq_nonneg _) (sq_nonneg _)
  have hb₀ : 0 ≤ b := K.ang_nonneg _
  have hq₀ (x : Vel d) (p : ℝ) : 0 ≤ stdMaxwellian d x ^ p :=
    Real.rpow_nonneg (stdMaxwellian_pos x).le _
  have hSq : (stdMaxwellian d u ^ a - stdMaxwellian d w ^ a) ^ 2 ≤
      A * ((4 * bracket w ^ 2 / bracket u ^ 2) * m) * (2 * B) :=
    hD.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmin hA)
      (by linarith [hGauss w, hGauss u]) (add_nonneg (hq₀ _ _) (hq₀ _ _))
      (mul_nonneg hA (mul_nonneg (by positivity) hm₀)))
  have hv : ‖v - w‖ ≤ ‖z‖ := by
    unfold w
    rw [sub_postVelStar]
    exact norm_postVel_zero_le (norm_eq_of_mem_sphere σ)
  have hF := mul_le_mul_of_nonneg_right (hneg v w z hv)
    (bracket_rpow_nonneg z (-(2 * s)))
  rw [mul_right_comm, ← Real.rpow_add (bracket_pos z)] at hF
  have hF' : bracket z ^ γ * stdMaxwellian d w ^ (ρ / 2) ≤
      Q * bracket v ^ β * bracket z ^ (-(2 * s)) := by
    simpa only [β, add_neg_cancel_right] using hF
  rw [← ENNReal.ofReal_mul hT]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ b * (bracket z ^ γ * stdMaxwellian d w ^ ρ *
        (A * ((4 * bracket w ^ 2 / bracket u ^ 2) * m) * (2 * B))) := by
      rw [mul_assoc (b * bracket z ^ γ), mul_assoc (b), ← mul_assoc (bracket z ^ γ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq
        (mul_nonneg (bracket_rpow_nonneg _ _) (hq₀ _ _))) hb₀
    _ = b * ((bracket z ^ γ * stdMaxwellian d w ^ (ρ / 2)) *
        (bracket w ^ 2 * stdMaxwellian d w ^ (ρ / 2))) *
        (4 * A * (2 * B) * (bracket u ^ 2)⁻¹ * m) := by
      rw [show stdMaxwellian d w ^ ρ = stdMaxwellian d w ^ (ρ / 2) *
          stdMaxwellian d w ^ (ρ / 2) by
        rw [← Real.rpow_add (stdMaxwellian_pos w), show ρ / 2 + ρ / 2 = ρ by ring]]
      rw [div_eq_mul_inv]
      ring
    _ ≤ b * ((Q * bracket v ^ β * bracket z ^ (-(2 * s))) * P) *
        (4 * A * (2 * B) * (bracket u ^ 2)⁻¹ * m) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hF' (hPoly w) (mul_nonneg (sq_nonneg _) (hq₀ _ _))
          (mul_nonneg (mul_nonneg hQ (bracket_rpow_nonneg _ _))
            (bracket_rpow_nonneg _ _))) hb₀)
        (mul_nonneg (by positivity) hm₀)
    _ = _ := by unfold T U; ring

/-- Rescaling the grazing split by the incoming partner weight gives a
product of weighted factors all the way down to `γ = -3s`. -/
theorem HasAngularTailBound.exists_lintegral_postMaxwellian_rpow_diff_sq_le_weighted
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {γ : ℝ} (hγ : -3 * s ≤ γ)
    {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v u : Vel d,
      (∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal
        (K.ang (⟪v - u, (σ : Vel d)⟫ / ‖v - u‖) * bracket (v - u) ^ γ *
          stdMaxwellian d (postVelStar v u σ) ^ ρ *
          (stdMaxwellian d u ^ a - stdMaxwellian d (postVelStar v u σ) ^ a) ^ 2)
          ∂sphereMeasure d) ≤ D * ENNReal.ofReal (bracket v ^ β * bracket u ^ β) := by
  let β := γ + 2 * s
  by_cases hβ : 0 ≤ β
  · obtain ⟨D, hD, hAng⟩ := h.exists_lintegral_postMaxwellian_rpow_diff_sq_le hd hs₀ hs γ hρ ha
    exact ⟨D, hD, fun v u ↦ by simpa only [ite_eq_left (show 0 ≤ γ + 2 * s from hβ)] using hAng v u⟩
  obtain ⟨A, hA, hdiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) ha
  obtain ⟨B, hB, hgauss⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d 0 ha
  obtain ⟨P, hP, hpoly⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le
    d 2 (show 0 < ρ / 2 by positivity)
  obtain ⟨Q, hQ, hneg⟩ := exists_bracket_rpow_mul_maxwellian_rpow_le_of_norm_sub_le
    d (le_of_not_ge hβ) (show 0 < ρ / 2 by positivity)
  have hGauss (x : Vel d) : stdMaxwellian d x ^ a ≤ B := by simpa using hgauss 0 x
  have hPoly (x : Vel d) : bracket x ^ 2 * stdMaxwellian d x ^ (ρ / 2) ≤ P := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    simpa only [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hpoly 0 x
  let U := 4 * A * (2 * B) * P * Q
  let J := angularMomentConst d s
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hJ : 0 ≤ J := angularMomentConst_nonneg hs
  refine ⟨C * ENNReal.ofReal (U * J), by finiteness, fun v u ↦ ?_⟩
  let z := v - u
  let S := sphere (0 : Vel d) 1
  let b (σ : S) := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
  let m (σ : S) := min (‖postVelStar z 0 σ‖ ^ 2) (bracket u ^ 2)
  let T := U * bracket v ^ β * bracket z ^ (-(2 * s)) * (bracket u ^ 2)⁻¹
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg hU (bracket_rpow_nonneg _ _))
    (bracket_rpow_nonneg _ _)) (inv_nonneg.mpr (sq_nonneg _))
  have hm : Measurable (fun σ : S ↦ ENNReal.ofReal (b σ * m σ)) :=
    ((h.measurable_ang.comp (by fun_prop)).mul (by unfold m; fun_prop)).ennreal_ofReal
  have hpt (σ : S) :
      ENNReal.ofReal (b σ * bracket z ^ γ * stdMaxwellian d (postVelStar v u σ) ^ ρ *
        (stdMaxwellian d u ^ a - stdMaxwellian d (postVelStar v u σ) ^ a) ^ 2) ≤
      ENNReal.ofReal T * ENNReal.ofReal (b σ * m σ) :=
    scaled_postMaxwellian_pointwise (K := K) hA hB hP hQ hdiff hGauss hPoly hneg v u σ
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right
    (h.lintegral_sphere_min_postVelStar_le hd hs z (bracket_pos u)) _).trans ?_
  have hz : bracket z ^ (-(2 * s)) * ‖z‖ ^ (2 * s) ≤ 1 := by
    have hn := Real.rpow_le_rpow (norm_nonneg z) (norm_le_bracket z) (by positivity : 0 ≤ 2 * s)
    refine (mul_le_mul_of_nonneg_left hn (bracket_rpow_nonneg _ _)).trans_eq ?_
    rw [← Real.rpow_add (bracket_pos z), neg_add_cancel, Real.rpow_zero]
  have hu : (bracket u ^ 2)⁻¹ * bracket u ^ (2 - 2 * s) ≤ bracket u ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (bracket_pos u).le, ← Real.rpow_add (bracket_pos u)]
    push_cast
    rw [show -(2 : ℝ) + (2 - 2 * s) = -(2 * s) by ring]
    exact bracket_rpow_mono (by dsimp only [β]; linarith)
  rw [mul_left_comm, ← ENNReal.ofReal_mul hT, mul_assoc (C : ℝ≥0∞),
    ← ENNReal.ofReal_mul (mul_nonneg hU hJ)]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = U * J * bracket v ^ β * ((bracket u ^ 2)⁻¹ * bracket u ^ (2 - 2 * s)) *
        (bracket z ^ (-(2 * s)) * ‖z‖ ^ (2 * s)) := by dsimp only [T]; ring
    _ ≤ _ := by
      have hpos : 0 ≤ U * J * bracket v ^ β * ((bracket u ^ 2)⁻¹ * bracket u ^ (2 - 2 * s)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hU hJ) (bracket_rpow_nonneg _ _))
          (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (bracket_rpow_nonneg _ _))
      refine (mul_le_of_le_one_right hpos hz).trans ?_
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hU hJ) (bracket_rpow_nonneg v β))

/-- The Gaussian commutator on the input side uses two weighted factors
in the parameter range of Proposition 3.4(ii). -/
theorem HasAngularTailBound.exists_lintegral_regularized_maxwellian_rpow_difference_le_weighted
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {γ : ℝ} (hγ : -3 * s ≤ γ)
    {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    let β := γ + 2 * s
    let L (b : ℝ) (f : Vel d → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
        ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ *
          ((stdMaxwellian d x.1.2 ^ a - stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2) ^ a) *
            f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
          ∂(K.regularizedPower γ).collisionMeasure) ≤ D * (L β f * L β g) := by
  have hAng := h.exists_lintegral_postMaxwellian_rpow_diff_sq_le_weighted hd hs₀ hs hγ hρ ha
  simpa only [ite_true] using
    h.exists_lintegral_regularized_maxwellian_rpow_difference_le_of_angular γ True (by
      simpa only [ite_true] using hAng)

end KineticTheory.Boltzmann.NonCutoff
