import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.PowerCancellation

/-! # Signed Gaussian cancellation with a squared partner field -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- A measurable rearrangement of the collision variables that places the partner velocity first.
-/
private def partnerSliceEquiv : Z ≃ᵐ V × (V × S) :=
  ((MeasurableEquiv.prodComm : (V × V) ≃ᵐ (V × V)).prodCongr
    (MeasurableEquiv.refl S)).trans MeasurableEquiv.prodAssoc

/-- `partnerSliceEquiv` pushes `(volume.prod volume).prod (sphereMeasure 3)` forward to
`volume.prod (volume.prod (sphereMeasure 3))`. -/
private theorem measurePreserving_partnerSliceEquiv :
    MeasurePreserving (partnerSliceEquiv )
      ((volume.prod volume).prod (sphereMeasure 3))
      (volume.prod (volume.prod (sphereMeasure 3))) :=
  (measurePreserving_prodAssoc volume volume (sphereMeasure 3)).comp
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id _))

/-- If `F` is integrable with respect to `(volume.prod volume).prod (sphereMeasure 3)`, then for
almost every `w : V` with respect to `volume`, `(fun p : V × S => F ((p.1, w), p.2))` is
integrable with respect to `volume.prod (sphereMeasure 3)`. -/
private theorem integrable_partner_slices {F : Z → ℝ}
    (hF : Integrable F ((volume.prod volume).prod (sphereMeasure 3))) :
    ∀ᵐ w : V ∂volume, Integrable
      (fun p : V × S => F ((p.1, w), p.2)) (volume.prod (sphereMeasure 3)) := by
  have hr : Integrable (F ∘ (partnerSliceEquiv ).symm)
      (volume.prod (volume.prod (sphereMeasure 3))) :=
    ((measurePreserving_partnerSliceEquiv ).symm
      (partnerSliceEquiv )).integrable_comp_emb
        (partnerSliceEquiv ).symm.measurableEmbedding |>.mpr hF
  exact hr.prod_right_ae

/-- If `F` is integrable with respect to `(volume.prod volume).prod (sphereMeasure 3)`, then `(∫
x, F x ∂((volume.prod volume).prod (sphereMeasure 3)))` is the integral `∫ w : V, ∫ p : V × S, F
((p.1, w), p.2) ∂volume.prod (sphereMeasure 3)`. -/
private theorem integral_partner_slices {F : Z → ℝ}
    (hF : Integrable F ((volume.prod volume).prod (sphereMeasure 3))) :
    (∫ x, F x ∂((volume.prod volume).prod (sphereMeasure 3))) =
      ∫ w : V, ∫ p : V × S, F ((p.1, w), p.2) ∂volume.prod (sphereMeasure 3) := by
  let e := partnerSliceEquiv 
  have he := (measurePreserving_partnerSliceEquiv ).symm e
  rw [← he.integral_comp' F]
  exact integral_prod _ ((he.integrable_comp_emb e.symm.measurableEmbedding).2 hF)

/-- Uniform cancellation bound needed for the lower-weight error in Proposition 2.16. -/
theorem JFAKernel.exists_cutoff_diagonal_cancellation_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : JFAKernel K s γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {g : V → ℝ}, Measurable g →
      weightedVelocityEnergy γ g ≠ ⊤ →
      ‖∫ x : Z, (M (postVel x.1.1 x.1.2 x.2) - M x.1.1) * g x.1.2 ^ 2
        ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤ D * weightedVelocityEnergy γ g := by
  obtain ⟨A, hA⟩ := hK.exists_angular_tail_bound
  obtain ⟨B, hB, hker⟩ := hA.exists_enorm_cancellationKernel_power_le hK.s_lt_one γ
  obtain ⟨C, hC, hGauss⟩ := exists_lintegral_norm_sub_rpow_mul_stdMaxwellian_le (d := 3) γ
    (by simpa only [Nat.cast_ofNat] using hK.neg_three_lt_gamma)
  refine ⟨B * C, ENNReal.mul_ne_top hB hC, fun {ε} hε {g} hg hW => ?_⟩
  let J := K.angularTruncation ε
  let X (x : Z) := M x.1.1 * g x.1.2 ^ 2
  let Y (x : Z) := M (postVel x.1.1 x.1.2 x.2) * g x.1.2 ^ 2
  let D (x : Z) := J.B (x.1.1 - x.1.2) x.2
  have hX : Integrable X J.collisionMeasure := by
    simpa [X, J] using hK.integrable_cutoff_gaussian_partner_sq hk hε hg hW 0 (by simp)
  have hY : Integrable Y J.collisionMeasure := by
    simpa [Y, J] using hK.integrable_cutoff_gaussian_partner_sq hk hε hg hW 1 (by simp)
  have hj := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hd {f : Z → ℝ} (hf : Integrable f J.collisionMeasure) :
      Integrable (fun x : Z => D x * f x) ((volume.prod volume).prod (sphereMeasure 3)) :=
    (integrable_collisionMeasure_iff J hk hj).mp hf
  let T (v w : V) := cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖
  simp_rw [sub_mul]
  change ‖∫ x, Y x - X x ∂J.collisionMeasure‖ₑ ≤ _
  rw [integral_collisionMeasure J hk hj]
  change ‖∫ x, D x * (Y x - X x) ∂((volume.prod volume).prod (sphereMeasure 3))‖ₑ ≤ _
  have hin : Integrable (fun x => D x * (Y x - X x))
      ((volume.prod volume).prod (sphereMeasure 3)) := hd (hY.sub hX)
  rw [integral_partner_slices hin]
  have he : (fun w : V => ∫ p : V × S, D ((p.1, w), p.2) *
      (Y ((p.1, w), p.2) - X ((p.1, w), p.2)) ∂volume.prod (sphereMeasure 3))
      =ᵐ[volume] fun w => (∫ v, M v * T v w) * g w ^ 2 := by
    filter_upwards [integrable_partner_slices (hd hX), integrable_partner_slices (hd hY)]
      with w hwX hwY
    by_cases hzero : g w = 0
    · simp [X, Y, hzero]
    let W (p : V × S) := D ((p.1, w), p.2)
    have hD (p : V × S) : W p = ‖p.1 - w‖ ^ γ *
        J.ang (⟪p.1 - w, (p.2 : V)⟫ / ‖p.1 - w‖) := by
      simp only [W, D, CollisionKernel.B, J, CollisionKernel.angularTruncation,
        hkin _ (norm_nonneg _)]
    have hgain : Integrable (fun p : V × S => W p * M (postVel p.1 w p.2))
        (volume.prod (sphereMeasure 3)) := by
      refine (hwY.const_mul (g w ^ 2)⁻¹).congr (Eventually.of_forall fun p => ?_)
      dsimp [W, Y]
      field_simp
    have hloss : Integrable (fun p : V × S => W p * M p.1)
        (volume.prod (sphereMeasure 3)) := by
      refine (hwX.const_mul (g w ^ 2)⁻¹).congr (Eventually.of_forall fun p => ?_)
      dsimp [W, X]
      field_simp
    have heq (p : V × S) : D ((p.1, w), p.2) * (Y ((p.1, w), p.2) - X ((p.1, w), p.2)) =
        (W p * M (postVel p.1 w p.2) - W p * M p.1) * g w ^ 2 := by
      dsimp [W, Y, X]
      ring
    simp_rw [heq, integral_mul_const]
    congr 1
    have hsub : Integrable (fun p : V × S => W p * M (postVel p.1 w p.2) - W p * M p.1)
        (volume.prod (sphereMeasure 3)) := hgain.sub hloss
    rw [integral_prod _ hsub]
    simp_rw [← mul_sub, hD]
    exact integral_cutoff_productDifference_eq_cancellationKernel (by decide)
      hK.forward_supported hK.measurable_angular hε.le _ (measurable_id.pow_const _) w
      continuous_maxwellian.measurable
      (hgain.congr (Eventually.of_forall fun p => by simp only [hD, id_eq, J]))
      (hloss.congr (Eventually.of_forall fun p => by simp only [hD, id_eq, J]))
  rw [integral_congr_ae he, weightedVelocityEnergy, ← lintegral_const_mul]
  · refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_mul
      (bracket_rpow_nonneg _ _), ← mul_assoc]
    refine mul_le_mul_left ?_ _
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hmeas : Measurable (fun v : V => ENNReal.ofReal (‖v - w‖ ^ γ * M v)) :=
      ((continuous_id.sub continuous_const).norm.measurable.pow_const _ |>.mul
        continuous_maxwellian.measurable).ennreal_ofReal
    refine (lintegral_mono (g := fun v : V => B * ENNReal.ofReal (‖v - w‖ ^ γ * M v))
      fun v => ?_).trans ?_
    · change ‖M v * T v w‖ₑ ≤ B * ENNReal.ofReal (‖v - w‖ ^ γ * M v)
      rw [enorm_mul, Real.enorm_eq_ofReal (stdMaxwellian_pos _).le,
        mul_comm (ENNReal.ofReal (M v)) _, ENNReal.ofReal_mul
          (Real.rpow_nonneg (norm_nonneg _) _), ← mul_assoc]
      exact mul_le_mul_left (hker ε hε.le _ (norm_nonneg _)) _
    · rw [lintegral_const_mul _ hmeas, mul_assoc]
      exact mul_le_mul_right (by simpa only [norm_sub_rev] using hGauss w) _
  · exact (((continuous_bracket_rpow _).measurable).mul (hg.pow_const _)).ennreal_ofReal

end KineticTheory.Boltzmann.AMUXY.JFA
