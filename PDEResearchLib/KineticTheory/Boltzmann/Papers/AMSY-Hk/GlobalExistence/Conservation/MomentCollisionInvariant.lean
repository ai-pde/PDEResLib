import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Conservation.MomentAngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.MaxwellianPairing

/-! # The full hydrodynamic polynomials annihilate the self-collision operator -/

open Filter MeasureTheory PDEResLib
open scoped InnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- If `φ` is differentiable, then `weakCollision K f g (fun v => c * φ v + a)` equals `c *
weakCollision K f g φ`. -/
private theorem weakCollision_const_mul_add_test (K : CollisionKernel 3)
    (f g φ : V → ℝ) (hφ : Differentiable ℝ φ) (c a : ℝ) :
    weakCollision K f g (fun v => c * φ v + a) = c * weakCollision K f g φ := by
  have hd (v : V) : fderiv ℝ (fun x => c * φ x + a) v = c • fderiv ℝ φ v := by
    rw [fderiv_add_const, fderiv_const_mul (hφ v)]
  have hA (v w : V) (σ : Metric.sphere (0 : V) 1) :
      angularRemainder K (fun x => c * φ x + a) v w σ =
        c * angularRemainder K φ v w σ := by
    simp only [angularRemainder, hd, smul_eq_mul, smul_apply]
    split_ifs <;> ring
  unfold weakCollision
  simp_rw [hA, integral_const_mul, hd, smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by ring

/-- Mass, momentum and energy annihilate the self-collision pairing when the
incoming moments needed to justify exchange of the two velocities are finite. -/
theorem weakCollision_hydroPoly_eq_zero {K : CollisionKernel 3}
    (hK : HasFiniteMomentumTransfer K) (f : V → ℝ)
    (hm : ∀ i : Fin 3, Integrable (fun p : V × V =>
      f p.2 * f p.1 * (momentumTransferCrossSection K (p.1 - p.2) *
        ⟪EuclideanSpace.single i (1 : ℝ), p.1 - p.2⟫_ℝ))
      ((volume : Measure V).prod volume))
    (he : Integrable (fun p : V × V =>
      f p.2 * f p.1 * (momentumTransferCrossSection K (p.1 - p.2) * (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)))
      ((volume : Measure V).prod volume)) (i : HydroIdx 3) :
    weakCollision K f f (fun v => (hydroPoly (0 : V) 1 i v : ℂ)) = 0 := by
  rw [weakCollision_ofReal_schwartz_test _ _ _ _ ((contDiff_hydroPoly_standard i).differentiable
      (by simp))]
  apply Complex.ofReal_eq_zero.mpr
  cases i with
  | mass =>
    exact weakCollision_const K f f 1
  | mom j =>
    have hφ : hydroPoly (0 : V) 1 (.mom j) = fun v => ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ := by
      funext v
      simp [hydroPoly, EuclideanSpace.inner_single_left]
    rw [hφ]
    exact hK.weakCollision_self_inner _ (hm j)
  | energy =>
    have hφ : hydroPoly (0 : V) 1 .energy =
        fun v => (Real.sqrt 6)⁻¹ * ‖v‖ ^ 2 + -(3 / Real.sqrt 6) := by
      funext v
      change (‖v - 0‖ ^ 2 / 1 - (3 : ℝ)) / Real.sqrt (2 * 3) = _
      rw [sub_zero, div_one, show 2 * (3 : ℝ) = 6 by norm_num]
      ring
    have hd : Differentiable ℝ (fun v : V => ‖v‖ ^ 2) :=
      (contDiff_norm_sq (𝕜 := ℝ) (n := 1)).differentiable one_ne_zero
    rw [hφ, weakCollision_const_mul_add_test K f f _ hd,
      hK.weakCollision_self_norm_sq he, mul_zero]

/-- The incoming momentum-transfer integrand is integrable against product velocity measure under
the moment hypotheses. -/
private theorem integrable_incoming_momentumTransfer {K : CollisionKernel 3} {γ : ℝ}
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {f : V → ℝ} (hf : AEMeasurable f) (h4 : Integrable fun v => bracket v ^ 4 * f v)
    {G : V × V → ℝ} (hG : Measurable G) (hG₀ : ∀ v, G (v, v) = 0)
    {D : ℝ} (hD : 0 ≤ D) (hGle : ∀ p, |G p| ≤ D * (bracket p.1 * bracket p.2) ^ 2) :
    Integrable (fun p : V × V =>
      f p.2 * f p.1 * (momentumTransferCrossSection K (p.1 - p.2) * G p))
      ((volume : Measure V).prod volume) := by
  obtain ⟨A, hA, hΛ⟩ := momentumTransferCrossSection_eq_mul_kin K
  let C := 3 * A * D
  have hZ : Measurable (fun p : V × V => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hCross := ((measurable_momentumTransferCrossSection hk hb).comp hZ).mul hG
  refine ((h4.norm.mul_prod h4.norm).const_mul C).mono'
    (((hf.comp_snd.mul hf.comp_fst).mul hCross.aemeasurable).aestronglyMeasurable) ?_
  refine ae_of_all _ fun ⟨v, w⟩ => ?_
  by_cases hz : v - w = 0
  · have he : w = v := (sub_eq_zero.mp hz).symm
    subst w
    simp only [hG₀, mul_zero, norm_zero]
    positivity
  let b := bracket v * bracket w
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_bracket _) (one_le_bracket _)
  have hv : ‖v‖ ≤ b := (norm_le_bracket v).trans
    (le_mul_of_one_le_right (bracket_pos v).le (one_le_bracket w))
  have hw : ‖w‖ ≤ b := (norm_le_bracket w).trans
    (le_mul_of_one_le_left (bracket_pos w).le (one_le_bracket v))
  have hZ' : ‖v - w‖ ≤ 2 * b := (norm_sub_le _ _).trans (by linarith)
  have hpow : ‖v - w‖ ^ γ ≤ 3 * b := by
    by_cases h : ‖v - w‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg _) h hγ).trans (by linarith)
    · exact (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hγ₁ : ‖v - w‖ ^ γ ≤ ‖v - w‖).trans
          (hZ'.trans (by linarith))
  change ‖f w * f v * (momentumTransferCrossSection K (v - w) * G (v, w))‖ ≤
    C * (‖bracket v ^ 4 * f v‖ * ‖bracket w ^ 4 * f w‖)
  rw [hΛ _ hz, hkin _ (norm_nonneg _)]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (v - w)) γ),
    abs_of_nonneg (pow_nonneg (bracket_pos v).le (4 : ℕ)),
    abs_of_nonneg (pow_nonneg (bracket_pos w).le (4 : ℕ))]
  have h := mul_le_mul hpow (hGle (v, w)) (abs_nonneg _) (by positivity)
  calc
    _ = (|f w| * |f v| * A) * (‖v - w‖ ^ γ * |G (v, w)|) := by ring
    _ ≤ (|f w| * |f v| * A) * (3 * b * (D * b ^ 2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (|f w| * |f v|) * b ^ 3 := by dsimp [C]; ring
    _ ≤ C * (|f w| * |f v|) * b ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by norm_num)) (by positivity)
    _ = _ := by dsimp [b]; ring

/-- The localized weak self-collision pairing tends to zero at each velocity
fiber with a finite fourth moment, under the hard-potential bounds of AMSY. -/
theorem tendsto_weakCollision_hydroMomentTest_zero {K : CollisionKernel 3} {γ : ℝ}
    (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {f : V → ℝ} (hf : AEMeasurable f) (h4 : Integrable (fun v => bracket v ^ 4 * f v))
    (i : HydroIdx 3) :
    Tendsto (fun R : ℕ => weakCollision K f f (hydroMomentTest R i : V → ℂ)) atTop (𝓝 0) := by
  have hLim := tendsto_weakCollision_hydroMomentTest_of_integrable hK hk i hf
    (fun _ _ hL hM => integrable_hydroMomentPairMajorant hK hk hγ hγ₁ hkin hL hM hf h4)
  rwa [weakCollision_hydroPoly_eq_zero hK f ?_ ?_ i] at hLim
  · intro j
    refine integrable_incoming_momentumTransfer hk hK.measurable_ang hγ hγ₁ hkin hf h4
      (G := fun p => ⟪EuclideanSpace.single j (1 : ℝ), p.1 - p.2⟫_ℝ)
      (by fun_prop) (fun v => by simp) (D := 2) (by norm_num) ?_
    intro p
    have hv : ‖p.1 - p.2‖ ≤ 2 * (bracket p.1 * bracket p.2) :=
      (norm_sub_le _ _).trans (by
        have hv := (norm_le_bracket p.1).trans
          (le_mul_of_one_le_right (bracket_pos p.1).le (one_le_bracket p.2))
        have hw := (norm_le_bracket p.2).trans
          (le_mul_of_one_le_left (bracket_pos p.2).le (one_le_bracket p.1))
        linarith)
    have hi : |⟪EuclideanSpace.single j (1 : ℝ), p.1 - p.2⟫_ℝ| ≤ ‖p.1 - p.2‖ := by
      simpa using abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) (p.1 - p.2)
    exact (hi.trans hv).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_bracket _) (one_le_bracket _))
        (by norm_num)) (by norm_num))
  · refine integrable_incoming_momentumTransfer hk hK.measurable_ang hγ hγ₁ hkin hf h4
      (G := fun p => ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) (by fun_prop) (fun v => by simp)
      (D := 2) (by norm_num) ?_
    intro p
    have hv : ‖p.1‖ ≤ bracket p.1 * bracket p.2 := (norm_le_bracket p.1).trans
      (le_mul_of_one_le_right (bracket_pos p.1).le (one_le_bracket p.2))
    have hw : ‖p.2‖ ≤ bracket p.1 * bracket p.2 := (norm_le_bracket p.2).trans
      (le_mul_of_one_le_left (bracket_pos p.2).le (one_le_bracket p.1))
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), two_mul]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hw 2)
        (pow_le_pow_left₀ (norm_nonneg _) hv 2))

end KineticTheory.Boltzmann.AMSY
