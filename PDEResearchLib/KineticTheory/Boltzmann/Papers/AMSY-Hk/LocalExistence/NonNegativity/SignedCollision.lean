import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignedCollisionEnergy
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignedTestPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.CollisionForms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.Coercivity

/-! # The spatially integrated signed collision term -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Local notation for `fun s w => Lp (Hᵣ s w) 2 (volume : Measure Position)`. -/
local notation "F₂" => fun s w => Lp (Hᵣ s w) 2 (volume : Measure Position)
/-- Local notation for `fun s w => Lp (Hᵣ s w) ⊤ (volume : Measure Position)`. -/
local notation "F∞" => fun s w => Lp (Hᵣ s w) ⊤ (volume : Measure Position)

set_option maxHeartbeats 400000 in
/-- The spatially integrated comparison from (7.15) for the continuous
collision form, with the sign test at the lower velocity weight. -/
theorem phaseCollision_le_phaseNegativePart {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hs₀ : 0 < s) (hs : s < 1)
    (Q : RealWeightedCollisionForm K s γ w) (G : F∞ 0 (w + γ / 2))
    (hG : ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
      0 ≤ velocitySignPivot 0 (w + γ / 2) le_rfl (G x) v) :
    let d := w + γ / 2
    let r := d + 2 * s
    let I := realVelocityInclusion (s := s) le_rfl (show d ≤ r by dsimp [r]; linarith)
    let P := I.compLpL 2 (volume : Measure Position)
    ∀ U : F₂ s r,
      integrateVelocityForm volume Q.pairing G U (phaseNegativePart hs₀ hs (P U)) ≤
        integrateVelocityForm volume Q.pairing G (phaseNegativePart hs₀ hs U)
          (phaseNegativePart hs₀ hs (P U)) := by
  intro d r I P U
  let N := phaseNegativePart hs₀ hs U
  let L := phaseNegativePart hs₀ hs (P U)
  have hn : ∀ᵐ x ∂(volume : Measure Position), N x = velocityNegativePart hs₀ hs (U x) :=
    coeFn_phaseNegativePart hs₀ hs U
  have hL : ∀ᵐ x ∂(volume : Measure Position), L x = I (N x) := by
    filter_upwards [hn, I.coeFn_compLpL U, coeFn_phaseNegativePart hs₀ hs (P U)]
      with x hn' hPx hl
    change P U x = I (U x) at hPx
    rw [hl, hPx, hn']
    exact (velocityNegativePart_weight_inclusion hs₀ hs (show d ≤ r by dsimp [r]; linarith)
      (U x)).symm
  have hi := integrable_velocityForm volume Q.pairing G U L
  have hj := integrable_velocityForm volume Q.pairing G N L
  have hdiag : ∀ᵐ x : Position ∂volume,
      (Q.pairing (G x) (U x) (L x)).re ≤ (Q.pairing (G x) (N x) (L x)).re := by
    filter_upwards [hG, hn, hL] with x hx hn' hl
    rw [hl, hn']
    exact continuousCollision_le_velocityNegativePart hK hfwd hk hkin hγ hs₀ hs Q (G x) hx (U x)
  exact (integrateVelocityForm_eq_integral_re volume Q.pairing G U L).le.trans
    ((integral_mono_ae hi.re hj.re hdiag).trans_eq
      (integrateVelocityForm_eq_integral_re volume Q.pairing G N L).symm)

set_option maxHeartbeats 700000 in
/-- Once the regularity for (7.15) is available, its continuous collision
term is bounded by the signed energy with a single coefficient. -/
theorem exists_phaseCollision_signed_energy_bound {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hγ : 0 < γ) (hs₀ : 0 < s) (hs : s < 1) (hw : 3 / 2 + (3 + γ + 2 * s) < w)
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let d := w + γ / 2
    let e := d + 2 * s
    let P := (realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith))
      |>.compLpL 2 (volume : Measure Position)
    let hwd : w ≤ d := by dsimp [d]; linarith
    let H := phaseSignGelfandBetween (volume : Measure Position) hs₀.le hwd
    let M := WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V) 0 d
      (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ ε > (0 : ℝ), ∃ b ≥ (0 : ℝ),
      ∀ (g G : F∞ 0 d) (U : F₂ s e),
        (∀ᵐ x : Position ∂volume, G x = M + g x) →
        (∀ᵐ x : Position ∂volume, ‖g x‖ ≤ ε) →
        (∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume, 0 ≤ velocitySignPivot 0 d le_rfl (G x) v) →
        integrateVelocityForm volume Q.Q.pairing G U (phaseNegativePart hs₀ hs (P U)) ≤
          b * fiberNegativePartEnergy (H.ι (P U)) := by
  intro d e P hwd H M
  have hEstimate :=
    exists_phaseVelocityCoercivity (K := K) (s := s) (γ := γ) (w := w) hs₀ hs hγ hw Q
  dsimp only at hEstimate
  obtain ⟨ε, hε, b, hb, hdiag⟩ := hEstimate
  refine ⟨ε, hε, 2 * b, by positivity, fun g G U hG hg hpos => ?_⟩
  let N := phaseNegativePart hs₀ hs U
  let L := phaseNegativePart hs₀ hs (P U)
  let I := realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith)
  let J := realVelocityInclusion (s := s) le_rfl (show w ≤ d by dsimp [d]; linarith)
  let R := H.ι (P U)
  have hL : ∀ᵐ x : Position ∂volume, L x = I (N x) := by
    filter_upwards [coeFn_phaseNegativePart hs₀ hs U, I.coeFn_compLpL U,
      coeFn_phaseNegativePart hs₀ hs (P U)] with x hn hu hl
    change P U x = I (U x) at hu
    rw [hl, hu, hn]
    exact (velocityNegativePart_weight_inclusion hs₀ hs (show d ≤ e by dsimp [e]; linarith)
      (U x)).symm
  have hgrade (u : Hᵣ s e) :
      J (I u) = realVelocityInclusion le_rfl (show w ≤ e by dsimp [d, e]; linarith) u := by
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change (spatialCollisionWeakInclusion le_rfl _ (I u).val).toDistribution =
      (spatialCollisionWeakInclusion le_rfl _ u.val).toDistribution
    rw [toDistribution_spatialCollisionWeakInclusion, toDistribution_spatialCollisionWeakInclusion]
    exact toDistribution_spatialCollisionWeakInclusion le_rfl _ u.val
  have hR : ∀ᵐ x : Position ∂volume,
      signedNegativePartL2 (R x) = velocitySignPivot s w hs₀.le (J (I (N x))) := by
    let A := (velocitySignPivot s w hs₀.le).comp J
    filter_upwards [A.coeFn_compLpL (P U), hL, coeFn_phaseNegativePart hs₀ hs (P U)]
      with x ha hl hn
    change R x = velocitySignPivot s w hs₀.le (J (P U x)) at ha
    rw [ha, ← velocitySignPivot_negativePart hs₀ hs,
      ← velocityNegativePart_weight_inclusion hs₀ hs hwd, ← hn, hl]
  have hB : ∀ᵐ x : Position ∂volume, (Q.Q.pairing (G x) (N x) (L x)).re ≤
      (2 * b) * negativePartEnergy (R x) := by
    filter_upwards [hG, hg, hpos, hL, hR] with x hGx hgx hpx hLx hRx
    rw [hGx] at hpx
    have h := hdiag (g x) hgx hpx (N x)
    let Y₀ : WeightedBesselPotentialSpace V ℂ s e 2 →L[ℂ]
      WeightedBesselPotentialSpace V ℂ 0 w 2 :=
      spatialCollisionWeakInclusion hs₀.le (show w ≤ e by dsimp [d, e]; linarith)
    have hn : ‖signedNegativePartL2 (R x)‖ = ‖Y₀ (N x).val‖ := by
      rw [hRx, hgrade]
      exact norm_velocitySignPivot_weight_inclusion hs₀.le _ (N x)
    rw [hLx, hGx, negativePartEnergy_eq_norm_sq, hn]
    have ht := mul_nonneg (div_nonneg Q.velocity_pos.le (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖spatialCollisionWeakInclusion (s := 0) hs₀.le
        (show d ≤ e by dsimp [e]; linarith) (N x).val‖)
    have hf := mul_nonneg Q.fractional_pos.le (sq_nonneg ‖I (N x)‖)
    nlinarith only [h, ht, hf]
  have h₀ := phaseCollision_le_phaseNegativePart hK hfwd hk hkin hγ hs₀ hs Q.Q G hpos U
  have hi := (integrable_velocityForm volume Q.Q.pairing G N L).re
  have hb' := (integrable_negativePartEnergy R).const_mul (2 * b)
  refine h₀.trans ((integrateVelocityForm_eq_integral_re volume Q.Q.pairing G N L).le.trans ?_)
  exact (integral_mono_ae hi hb' hB).trans_eq (integral_const_mul _ _)

end KineticTheory.Boltzmann.AMSY
