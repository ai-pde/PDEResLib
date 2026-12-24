import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedGaussianEstimate
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedPairing
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing

/-! # Signed cancellation in the mixed quadratic pairing -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}
/-- The unit sphere centered at the origin of `Vel d`. -/
local notation "S" => sphere (0 : Vel d) 1
/-- Local notation for `(Vel d × Vel d) × S`. -/
local notation "Z" => (Vel d × Vel d) × S
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel d => Real.sqrt (stdMaxwellian d v)

/-- A measurable rearrangement of the collision variables that places the partner velocity first.
-/
private def partnerSliceEquiv : Z ≃ᵐ Vel d × (Vel d × S) :=
  ((MeasurableEquiv.prodComm : (Vel d × Vel d) ≃ᵐ (Vel d × Vel d)).prodCongr
    (MeasurableEquiv.refl S)).trans MeasurableEquiv.prodAssoc

/-- `partnerSliceEquiv (d := d)` pushes `(volume.prod volume).prod (sphereMeasure d)` forward to
`volume.prod (volume.prod (sphereMeasure d))`. -/
private theorem measurePreserving_partnerSliceEquiv :
    MeasurePreserving (partnerSliceEquiv (d := d))
      ((volume.prod volume).prod (sphereMeasure d))
      (volume.prod (volume.prod (sphereMeasure d))) :=
  (measurePreserving_prodAssoc volume volume (sphereMeasure d)).comp
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id _))

/-- If `F` is integrable with respect to `(volume.prod volume).prod (sphereMeasure d)`, then for
almost every `w : Vel d` with respect to `volume`, `(fun p : Vel d × S => F ((p.1, w), p.2))` is
integrable with respect to `volume.prod (sphereMeasure d)`. -/
private theorem integrable_partner_slices {F : Z → ℝ}
    (hF : Integrable F ((volume.prod volume).prod (sphereMeasure d))) :
    ∀ᵐ w : Vel d ∂volume, Integrable
      (fun p : Vel d × S => F ((p.1, w), p.2)) (volume.prod (sphereMeasure d)) := by
  have hr : Integrable (F ∘ (partnerSliceEquiv (d := d)).symm)
      (volume.prod (volume.prod (sphereMeasure d))) :=
    ((measurePreserving_partnerSliceEquiv (d := d)).symm
      (partnerSliceEquiv (d := d))).integrable_comp_emb
        (partnerSliceEquiv (d := d)).symm.measurableEmbedding |>.mpr hF
  exact hr.prod_right_ae

/-- If `F` is integrable with respect to `(volume.prod volume).prod (sphereMeasure d)`, then `(∫
x, F x ∂((volume.prod volume).prod (sphereMeasure d)))` is the integral `∫ w : Vel d, ∫ p : Vel d
× S, F ((p.1, w), p.2) ∂volume.prod (sphereMeasure d)`. -/
private theorem integral_partner_slices {F : Z → ℝ}
    (hF : Integrable F ((volume.prod volume).prod (sphereMeasure d))) :
    (∫ x, F x ∂((volume.prod volume).prod (sphereMeasure d))) =
      ∫ w : Vel d, ∫ p : Vel d × S, F ((p.1, w), p.2) ∂volume.prod (sphereMeasure d) := by
  let e := partnerSliceEquiv (d := d)
  have he := (measurePreserving_partnerSliceEquiv (d := d)).symm e
  rw [← he.integral_comp' F]
  exact integral_prod _ ((he.integrable_comp_emb e.symm.measurableEmbedding).2 hF)

/-- `postVelStar v w σ` equals `w + (v - postVel v w σ)`. -/
private theorem postVelStar_eq_add_displacement (v w σ : Vel d) :
    postVelStar v w σ = w + (v - postVel v w σ) := by
  calc
    _ = (postVel v w σ + postVelStar v w σ) - postVel v w σ := by abel
    _ = _ := by rw [postVel_add_postVelStar]; abel

/-- At a positive angular cutoff the signed mixed pairing is the even
Gaussian remainder plus the scalar cancellation-kernel pairing. -/
theorem symmetricPerturbationPairing_mixed_eq_even_add_cancellation
    (hd : 2 ≤ d) {K : CollisionKernel d} (hforward : NonCutoff.IsForwardSupported K)
    (hb : Measurable K.ang) {ε : ℝ} (hε : 0 ≤ ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = φ r) {g : Vel d → ℝ}
    (hg : Measurable g) :
    let J := K.angularTruncation ε
    let p : Vel d → ℝ := fun v => q v * g v
    let R (x : Z) := evenMixedGaussianRemainder (collisionPair x) *
      (g (postVel x.1.1 x.1.2 x.2) * g x.1.2)
    Integrable (fun x : Z => mixedLinearizedLoss g (collisionPair x)) J.collisionMeasure →
    Integrable (fun x : Z => mixedLinearizedGain g (collisionPair x)) J.collisionMeasure →
    Integrable (fun x : Z => p (postVel x.1.1 x.1.2 x.2) * p x.1.2) J.collisionMeasure →
    Integrable R J.collisionMeasure →
    symmetricPerturbationPairing J g q g =
      (∫ x, R x ∂J.collisionMeasure) +
        ∫ w, p w * ∫ v, p v *
          cancellationKernel d (fun u t => φ u * K.ang t) ε ‖v - w‖ := by
  intro J p R hL hG hP hR
  have hJk : Measurable J.kin := hk
  have hkJ (r : ℝ) (hr : 0 ≤ r) : J.kin r = φ r := hkin r hr
  have hJb : Measurable J.ang := K.measurable_angularTruncation_ang hb ε
  have hp : Measurable p := (Real.continuous_sqrt.comp continuous_maxwellian).measurable.mul hg
  let L (x : Z) := mixedLinearizedLoss g (collisionPair x)
  let G (x : Z) := mixedLinearizedGain g (collisionPair x)
  let B (x : Z) := p (postVel x.1.1 x.1.2 x.2) * p x.1.2
  let O (x : Z) := G x - B x - R x
  have hO : Integrable O J.collisionMeasure := (hG.sub hP).sub hR
  let D (x : Z) := J.B (x.1.1 - x.1.2) x.2
  have hden {f : Z → ℝ} (hf : Integrable f J.collisionMeasure) :
      Integrable (fun x : Z => D x * f x) ((volume.prod volume).prod (sphereMeasure d)) :=
    (integrable_collisionMeasure_iff J hJk hJb).mp hf
  have hO0 : ∫ x, O x ∂J.collisionMeasure = 0 := by
    rw [integral_collisionMeasure J hJk hJb]
    change (∫ x, D x * O x ∂((volume.prod volume).prod (sphereMeasure d))) = 0
    rw [integral_partner_slices (hden hO)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [integrable_partner_slices (hden hO)] with w hw
    let F (v : Vel d) (r t : ℝ) (y : Vel d) : ℝ :=
      φ r * J.ang t *
        ((q (v + y) * q (w + y) - q (v - y) * q (w - y)) / 2 * (g v * g w))
    have hodd (v : Vel d) (r t : ℝ) (y : Vel d) : F v r t (-y) = -F v r t y := by
      simp only [F, sub_neg_eq_add, ← sub_eq_add_neg]
      ring
    have he (x : Vel d × S) : D ((x.1, w), x.2) * O ((x.1, w), x.2) =
        F (postVel x.1 w x.2) ‖x.1 - w‖ (⟪x.1 - w, x.2⟫ / ‖x.1 - w‖)
          (x.1 - postVel x.1 w x.2) := by
      simp only [D, O, G, B, R, p, F, CollisionKernel.B,
        hkJ _ (norm_nonneg _), mixedLinearizedGain, collisionPair,
        perturbationTest, evenMixedGaussianRemainder, Prod.fst_swap, Prod.snd_swap,
        add_sub_cancel, ← postVelStar_eq_add_displacement]
      ring
    simp_rw [he] at hw ⊢
    exact integral_prod_eq_zero_of_odd w hodd hw
  have hBL : Integrable (fun x => B x - L x) J.collisionMeasure := hP.sub hL
  have hBLR : Integrable (fun x => B x - L x + R x) J.collisionMeasure := hBL.add hR
  have hGL (x : Z) : G x - L x = ((B x - L x) + R x) + O x := by dsimp [O]; ring
  calc
    _ = (∫ x, G x - L x ∂J.collisionMeasure) := by
      rw [symmetricPerturbationPairing_mixed_eq_gain_sub_loss J hJk hJb hg hL hG]
      exact (integral_sub hG hL).symm
    _ = (∫ x, R x ∂J.collisionMeasure) + ∫ x, B x - L x ∂J.collisionMeasure := by
      simp_rw [hGL]
      rw [integral_add hBLR hO, hO0, add_zero, integral_add hBL hR]
      exact add_comm _ _
    _ = _ := by
      congr 1
      rw [integral_collisionMeasure J hJk hJb]
      change (∫ x, D x * (B x - L x) ∂((volume.prod volume).prod (sphereMeasure d))) = _
      rw [integral_partner_slices (hden hBL)]
      refine integral_congr_ae ?_
      filter_upwards [integrable_partner_slices (hden hP), integrable_partner_slices (hden hL)]
        with w hBw hLw
      let W (x : Vel d × S) := φ ‖x.1 - w‖ *
        J.ang (⟪x.1 - w, x.2⟫ / ‖x.1 - w‖)
      have hD (x : Vel d × S) : D ((x.1, w), x.2) = W x := by
        simp only [D, W, CollisionKernel.B, hkJ _ (norm_nonneg _)]
      have hL' (x : Vel d × S) : L ((x.1, w), x.2) = p x.1 * p w := by
        simp only [L, p, mixedLinearizedLoss, collisionPair, perturbationTest,
          Prod.fst_swap, Prod.snd_swap]
        ring
      simp_rw [hD, hL'] at hLw ⊢
      change (∫ x : Vel d × S, W x * (p (postVel x.1 w x.2) * p w - p x.1 * p w)
        ∂volume.prod (sphereMeasure d)) = _
      by_cases hzero : p w = 0
      · simp [hzero]
      have hgain : Integrable (fun x : Vel d × S => W x * p (postVel x.1 w x.2))
          (volume.prod (sphereMeasure d)) := by
        refine (hBw.const_mul (p w)⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
        change (p w)⁻¹ * (D ((x.1, w), x.2) * (p (postVel x.1 w x.2) * p w)) = _
        rw [hD]
        field_simp
      have hloss : Integrable (fun x : Vel d × S => W x * p x.1)
          (volume.prod (sphereMeasure d)) := by
        refine (hLw.const_mul (p w)⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
        change (p w)⁻¹ * (W x * L ((x.1, w), x.2)) = _
        rw [hL']
        field_simp
      simp_rw [← sub_mul, ← mul_assoc, integral_mul_const]
      have hi : Integrable (fun z : Vel d × S => W z * (p (postVel z.1 w z.2) - p z.1))
          (volume.prod (sphereMeasure d)) :=
        (hgain.sub hloss).congr (Filter.Eventually.of_forall fun x => (mul_sub _ _ _).symm)
      rw [mul_comm (p w), integral_prod _ hi]
      exact congrArg (fun r : ℝ => r * p w)
        (NonCutoff.integral_cutoff_productDifference_eq_cancellationKernel
          hd hforward hb hε φ hφ w hp hgain hloss)

end KineticTheory.Boltzmann
