import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Involution
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing

/-! # The quadratic cancellation identity in AMSY Corollary B.1 -/

open MeasureTheory Metric
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

variable {d : ℕ}
/-- The unit sphere centered at the origin of `Vel d`. -/
local notation "S" => sphere (0 : Vel d) 1
/-- Local notation for `(Vel d × Vel d) × S`. -/
local notation "Z" => (Vel d × Vel d) × S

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

/-- If `H` is integrable with respect to `(volume.prod volume).prod (sphereMeasure d)`, then `(fun
x : Vel d × (Vel d × S) => H ((x.2.1, x.1), x.2.2))` is integrable with respect to `volume.prod
(volume.prod (sphereMeasure d))`. -/
private theorem integrable_partner_slices {H : Z → ℝ}
    (hH : Integrable H ((volume.prod volume).prod (sphereMeasure d))) :
    Integrable (fun x : Vel d × (Vel d × S) => H ((x.2.1, x.1), x.2.2))
      (volume.prod (volume.prod (sphereMeasure d))) :=
  ((measurePreserving_partnerSliceEquiv.symm partnerSliceEquiv).integrable_comp_emb
    partnerSliceEquiv.symm.measurableEmbedding).2 hH

/-- If `H` is integrable with respect to `(volume.prod volume).prod (sphereMeasure d)`, then `(∫
x, H x ∂((volume.prod volume).prod (sphereMeasure d)))` is the integral `∫ w : Vel d, ∫ p : Vel d
× S, H ((p.1, w), p.2) ∂volume.prod (sphereMeasure d)`. -/
private theorem integral_partner_slices {H : Z → ℝ}
    (hH : Integrable H ((volume.prod volume).prod (sphereMeasure d))) :
    (∫ x, H x ∂((volume.prod volume).prod (sphereMeasure d))) =
      ∫ w : Vel d, ∫ p : Vel d × S, H ((p.1, w), p.2) ∂volume.prod (sphereMeasure d) := by
  rw [← (measurePreserving_partnerSliceEquiv.symm partnerSliceEquiv).integral_comp' H]
  exact integral_prod _ (integrable_partner_slices hH)

/-- The cutoff diagonal weak pairing splits into the difference energy and
the scalar cancellation integral. The identity allows signed backgrounds. -/
theorem twice_cutoff_weakCollision_self (hd : 2 ≤ d)
    {K : CollisionKernel d} (hforward : IsForwardSupported K) (hb : Measurable K.ang)
    (hk : Measurable K.kin) {ε : ℝ} (hε : 0 ≤ ε) {F g : Vel d → ℝ} (hg : Measurable g) :
    let J := K.angularTruncation ε
    let G (x : Z) := F x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2
    let L (x : Z) := F x.1.2 * g x.1.1 ^ 2
    let R (x : Z) := F x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2
    Integrable G J.collisionMeasure →
    Integrable L J.collisionMeasure →
    Integrable R J.collisionMeasure →
    2 * Cutoff.weakCollision J F g g =
      (∫ w, F w * ∫ v, g v ^ 2 *
        cancellationKernel d (fun r t => K.kin r * K.ang t) ε ‖v - w‖) -
      ∫ x, R x ∂J.collisionMeasure := by
  intro J G L R hG hL hR
  have hJb := K.measurable_angularTruncation_ang hb ε
  let D (x : Z) := J.B (x.1.1 - x.1.2) x.2
  have hden {H : Z → ℝ} (hH : Integrable H J.collisionMeasure) :
      Integrable (fun x : Z => D x * H x) ((volume.prod volume).prod (sphereMeasure d)) :=
    (integrable_collisionMeasure_iff J hk hJb).mp hH
  let A (x : Z) := F x.1.2 * g x.1.1 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1)
  have hAeq (x : Z) : 2 * A x = (G x - L x) - R x := by
    dsimp [A, G, L, R]
    ring
  have hA : Integrable A J.collisionMeasure := by
    refine (((hG.sub hL).sub hR).const_mul (1 / 2)).congr (ae_of_all _ fun x => ?_)
    change (1 / 2 : ℝ) * (G x - L x - R x) = A x
    rw [← hAeq]
    ring
  have hWeak : Cutoff.weakCollision J F g g = ∫ x, A x ∂J.collisionMeasure := by
    rw [integral_collisionMeasure J hk hJb]
    change _ = ∫ x, D x * A x ∂((volume.prod volume).prod (sphereMeasure d))
    rw [integral_prod _ (hden hA), integral_prod _ (hden hA).integral_prod_left]
    unfold Cutoff.weakCollision
    simp only [smul_eq_mul, D, A]
    congr 1
    funext v
    congr 1
    funext w
    congr 1
    funext σ
    ring
  have hDiff :
      (∫ x, G x - L x ∂J.collisionMeasure) =
        ∫ w, F w * ∫ v, g v ^ 2 *
          cancellationKernel d (fun r t => K.kin r * K.ang t) ε ‖v - w‖ := by
    rw [integral_collisionMeasure J hk hJb]
    change (∫ x, D x * (G x - L x) ∂((volume.prod volume).prod (sphereMeasure d))) = _
    rw [integral_partner_slices (H := fun x => D x * (G x - L x)) (hden (hG.sub hL))]
    refine integral_congr_ae ?_
    filter_upwards [(integrable_partner_slices (hden hG)).prod_right_ae,
      (integrable_partner_slices (hden hL)).prod_right_ae] with w hGw hLw
    let W (x : Vel d × S) := J.B (x.1 - w) x.2
    have he (x : Vel d × S) : D ((x.1, w), x.2) * (G ((x.1, w), x.2) - L ((x.1, w), x.2)) =
        F w * (W x * (g (postVel x.1 w x.2) ^ 2 - g x.1 ^ 2)) := by
      dsimp [D, G, L, W]
      ring
    simp_rw [he]
    by_cases hzero : F w = 0
    · simp [hzero]
    have hwG : Integrable (fun x : Vel d × S => W x * g (postVel x.1 w x.2) ^ 2)
        (volume.prod (sphereMeasure d)) := by
      refine (hGw.const_mul (F w)⁻¹).congr (ae_of_all _ fun x => ?_)
      change (F w)⁻¹ * (W x * (F w * g (postVel x.1 w x.2) ^ 2)) = _
      field_simp
    have hwL : Integrable (fun x : Vel d × S => W x * g x.1 ^ 2)
        (volume.prod (sphereMeasure d)) := by
      refine (hLw.const_mul (F w)⁻¹).congr (ae_of_all _ fun x => ?_)
      change (F w)⁻¹ * (W x * (F w * g x.1 ^ 2)) = _
      field_simp
    rw [integral_const_mul, integral_prod _ ((hwG.sub hwL).congr
      (ae_of_all _ (fun x => (mul_sub (W x) _ _).symm)))]
    congr 1
    exact integral_cutoff_productDifference_eq_cancellationKernel
      hd hforward hb hε K.kin hk w (hg.pow_const (2 : ℕ)) hwG hwL
  rw [hWeak, ← integral_const_mul]
  simp_rw [hAeq]
  change (∫ x, (G - L) x - R x ∂J.collisionMeasure) = _
  rw [integral_sub (hG.sub hL) hR]
  exact congrArg (fun r => r - ∫ x, R x ∂J.collisionMeasure) hDiff

end KineticTheory.Boltzmann.AMSY
