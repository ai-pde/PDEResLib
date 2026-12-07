import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutatorGaussian
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalSegmentMoment

/-! # AMUXY JFA 2012 local commutator terms controlled absolutely -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1

/-- The local gain after subtracting the term with both tested factors
at the outgoing velocity and the Gaussian frozen at the incoming partner. -/
def localCommutatorRemainder (ℓ : ℝ) (f g h : V → ℝ) (u v : V) (σ : S) : ℝ :=
  let w := postVel v u σ
  let y := postVelStar v u σ
  (bracket w ^ ℓ - bracket v ^ ℓ) * f u * h w *
    (localCommutatorGaussian w y * (g v - g w) +
      (localCommutatorGaussian w y - localCommutatorGaussian w u) * g w)

/-- `localDensity (K.angularTruncation ε) γ x` is bounded above by `localDensity K γ x`. -/
private theorem localDensity_truncation_le (K : CollisionKernel 3) (ε γ : ℝ)
    (x : V × V × S) : localDensity (K.angularTruncation ε) γ x ≤ localDensity K γ x := by
  unfold localDensity
  split_ifs with hx
  · exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (K.angularTruncation_ang_le ε _) (Real.rpow_nonneg hx.1.le _))
  · exact le_rfl

/-- If `g` is measurable and `h` is measurable, then `(∫⁻ v, ‖g v‖ₑ * ‖h v‖ₑ)` is bounded above by
`eLpNorm g 2 volume * eLpNorm h 2 volume`. -/
private theorem lintegral_velocity_product_le {g h : V → ℝ} (hg : Measurable g)
    (hh : Measurable h) :
    (∫⁻ v, ‖g v‖ₑ * ‖h v‖ₑ) ≤ eLpNorm g 2 volume * eLpNorm h 2 volume := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
    Real.HolderConjugate.two_two (f := fun v => ‖g v‖ₑ) (g := fun v => ‖h v‖ₑ)
    hg.enorm.aemeasurable hh.enorm.aemeasurable
  simpa only [Pi.mul_apply, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat] using H

/-- The nonnegative triple integral over the two velocities and scattering direction distributes
over a measurable sum with a common constant multiplier. -/
private theorem lintegral_three_const_mul_add (A : ℝ≥0∞) {X Y : V → V → S → ℝ≥0∞}
    (hX : Measurable (fun x : (V × V) × S => X x.1.1 x.1.2 x.2))
    (hY : Measurable (fun x : (V × V) × S => Y x.1.1 x.1.2 x.2)) :
    (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, A * X u v σ + A * Y u v σ ∂sphereMeasure 3) =
      A * (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) +
      A * ∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3 := by
  simp_rw [show ∀ u v : V, (∫⁻ σ : S, A * X u v σ + A * Y u v σ ∂sphereMeasure 3) =
      A * (∫⁻ σ : S, X u v σ ∂sphereMeasure 3) + A * ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3 by
    intro u v
    have hx : Measurable (X u v) :=
      hX.comp (show Measurable (fun σ : S => ((u, v), σ)) by fun_prop)
    have hy : Measurable (Y u v) :=
      hY.comp (show Measurable (fun σ : S => ((u, v), σ)) by fun_prop)
    rw [lintegral_add_left (hx.const_mul A), lintegral_const_mul _ hx,
      lintegral_const_mul _ hy]]
  have outerX : Measurable (fun u => ∫⁻ v : V, ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) :=
    hX.lintegral_prod_right'.lintegral_prod_right'
  have outerY : Measurable (fun u => ∫⁻ v : V, ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3) :=
    hY.lintegral_prod_right'.lintegral_prod_right'
  have mid (u : V) : (∫⁻ v : V, A * (∫⁻ σ : S, X u v σ ∂sphereMeasure 3) +
      A * ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3) =
      A * (∫⁻ v : V, ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) +
      A * ∫⁻ v : V, ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3 := by
    have hx : Measurable (fun v => ∫⁻ σ : S, X u v σ ∂sphereMeasure 3) :=
      hX.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id :
      Measurable (fun v : V => (u, v)))
    have hy : Measurable (fun v => ∫⁻ σ : S, Y u v σ ∂sphereMeasure 3) :=
      hY.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id :
      Measurable (fun v : V => (u, v)))
    rw [lintegral_add_left (hx.const_mul A), lintegral_const_mul _ hx,
      lintegral_const_mul _ hy]
  simp_rw [mid]
  rw [lintegral_add_left (outerX.const_mul A), lintegral_const_mul _ outerX,
    lintegral_const_mul _ outerY]

/-- AMUXY JFA 2012, Corollary 3.15, the local (H^1) estimate for the
absolute remainder, uniformly in the angular cutoff. -/
theorem exists_lintegral_localCommutatorRemainder_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : s < 1) (hγ : -3 < γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (ε : ℝ) {f g h : V → ℝ},
      Measurable f → ContDiff ℝ 1 g → Continuous h →
      (∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : S, localDensity (K.angularTruncation ε) γ (u, v, σ) *
        ‖localCommutatorRemainder ℓ f g h u v σ‖ₑ ∂sphereMeasure 3) ≤
        D * eLpNorm f 2 volume * (eLpNorm (fderiv ℝ g) 2 volume + eLpNorm g 2 volume) *
          eLpNorm h 2 volume := by
  obtain ⟨A, hA, hFactors⟩ := exists_enorm_localCommutator_gain_factors ℓ hℓ
  obtain ⟨B, hB, hDifference⟩ := exists_lintegral_local_gain_difference_le hK hfwd hs hγ
  obtain ⟨E, hE, hSecond⟩ := exists_lintegral_local_second_product_le hK hfwd hs hγ
  refine ⟨A * (B + E), by finiteness, fun ε {f g h} hf hg hh => ?_⟩
  let w (u v : V) (σ : S) := postVel v u σ
  let X (u v : V) (σ : S) := localDensity K γ (u, v, σ) * ‖f u‖ₑ * ‖g (w u v σ) - g v‖ₑ *
    ‖w u v σ - v‖ₑ * ‖h (w u v σ)‖ₑ
  let Y (u v : V) (σ : S) := localDensity K γ (u, v, σ) * ‖w u v σ - v‖ₑ ^ 2 *
    ‖f u‖ₑ * (‖g (w u v σ)‖ₑ * ‖h (w u v σ)‖ₑ)
  have hpt (u v : V) (σ : S) :
      localDensity (K.angularTruncation ε) γ (u, v, σ) *
        ‖localCommutatorRemainder ℓ f g h u v σ‖ₑ ≤ A * X u v σ + A * Y u v σ := by
    by_cases hr : ‖v - u‖ ∈ Ioc (0 : ℝ) 1
    · have ⟨hW₁, hW₂⟩ := hFactors v u σ hr.2
      let z := postVelStar v u σ
      let Δ := bracket (w u v σ) ^ ℓ - bracket v ^ ℓ
      have he : localCommutatorRemainder ℓ f g h u v σ =
          (localCommutatorGaussian (w u v σ) z * Δ) * f u *
            (g v - g (w u v σ)) * h (w u v σ) +
          ((localCommutatorGaussian (w u v σ) z - localCommutatorGaussian (w u v σ) u) * Δ) *
            f u * g (w u v σ) * h (w u v σ) := by
        unfold localCommutatorRemainder w z Δ
        ring
      rw [he]
      refine (mul_le_mul' (localDensity_truncation_le K ε γ _) (enorm_add_le _ _)).trans ?_
      simp only [enorm_mul, mul_add]
      rw [enorm_sub_rev (g v) (g (w u v σ))]
      apply add_le_add
      · have hw : ‖localCommutatorGaussian (w u v σ) z * Δ‖ₑ ≤ A * ‖w u v σ - v‖ₑ := hW₁
        rw [enorm_mul] at hw
        exact (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' hw
          (le_refl ‖f u‖ₑ)) (le_refl ‖g (w u v σ) - g v‖ₑ)) (le_refl ‖h (w u v σ)‖ₑ))).trans_eq
          (by unfold X; ac_rfl)
      · have hw : ‖(localCommutatorGaussian (w u v σ) z -
            localCommutatorGaussian (w u v σ) u) * Δ‖ₑ ≤ A * ‖w u v σ - v‖ₑ ^ 2 := hW₂
        rw [enorm_mul] at hw
        exact (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' hw
          (le_refl ‖f u‖ₑ)) (le_refl ‖g (w u v σ)‖ₑ)) (le_refl ‖h (w u v σ)‖ₑ))).trans_eq
          (by unfold Y; ac_rfl)
    · simp only [localDensity, if_neg hr, zero_mul, zero_le]
  have hd : Measurable (fun x : (V × V) × S => localDensity K γ (x.1.1, x.1.2, x.2)) :=
    (measurable_localDensity hK.measurable_ang γ).comp (by fun_prop)
  have mh := hh.measurable
  have mg := hg.continuous.measurable
  have hX : Measurable (fun x : (V × V) × S => X x.1.1 x.1.2 x.2) := by
    unfold X w postVel
    exact ((hd.mul (hf.enorm.comp measurable_fst.fst)).mul
      (show Measurable _ from by have := hg.continuous; fun_prop)).mul
      (show Measurable _ from by fun_prop) |>.mul (show Measurable _ from by fun_prop)
  have hY : Measurable (fun x : (V × V) × S => Y x.1.1 x.1.2 x.2) := by
    unfold Y w postVel
    exact ((hd.mul (show Measurable _ from by fun_prop)).mul (hf.enorm.comp measurable_fst.fst)).mul
      (show Measurable _ from by have := hg.continuous; fun_prop)
  refine (lintegral_mono fun u => lintegral_mono fun v => lintegral_mono (hpt u v)).trans ?_
  rw [lintegral_three_const_mul_add A hX hY]
  have hgh : Continuous (fun v => ‖g v‖ₑ * ‖h v‖ₑ) := by
    simpa only [Pi.mul_apply, enorm_mul] using (hg.continuous.mul hh).enorm
  have hy := (hSecond hf hgh).trans
    (mul_le_mul' le_rfl (lintegral_velocity_product_le hg.continuous.measurable hh.measurable))
  refine (add_le_add (mul_le_mul' le_rfl (hDifference hf hg hh)) (mul_le_mul' le_rfl hy)).trans ?_
  simp only [mul_add, add_mul]
  apply add_le_add
  · exact le_add_of_le_left (le_of_eq (by ac_rfl))
  · exact le_add_of_le_right (le_of_eq (by ac_rfl))

end KineticTheory.Boltzmann.AMUXY.JFA
