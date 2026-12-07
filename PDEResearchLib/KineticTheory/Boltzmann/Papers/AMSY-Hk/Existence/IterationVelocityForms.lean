import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationTopCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.MaxwellianSourceBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.VelocitySignLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.VelocityDissipation

/-! # The two continuous realizations used in the difference energy -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Real Schwartz functions on `V`. -/
local notation "Sᵣ" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

set_option maxHeartbeats 880000 in
/-- The lower-weight continuous forms agree on real arguments whenever
both velocity domains apply. This allows the mixed estimate to be used
with the same tested equation as the diagonal estimate. -/
theorem realWeightedCollisionForm_agrees_complex {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 0 ≤ w) (Q : RealWeightedCollisionForm K s γ w) :
    let d := w + γ / 2
    let e := d + 2 * s
    let I := realVelocityInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    ∀ (R : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, R (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w f g h) →
      ∀ (f : Hᵣ s d) (g : Hᵣ s e) (h : Hᵣ s d),
        Q.pairing (I f) g h = R f.val g.val h.val := by
  intro d e I R hR f g h
  let D (t a : ℝ) := WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) t a
  have h₁ : Continuous (fun u : Hᵣ s d => Q.pairing (I u) g h) :=
    ((Q.pairing.continuous.comp I.continuous).clm_apply continuous_const).clm_apply continuous_const
  have h₂ : Continuous (fun u : Hᵣ s d => R u.val g.val h.val) :=
    ((R.continuous.comp continuous_subtype_val).clm_apply continuous_const).clm_apply
      continuous_const
  refine (D s d).induction_on f (isClosed_eq h₁ h₂) fun φ => ?_
  have h₁ : Continuous (fun u : Hᵣ s e => Q.pairing (I (J s d φ)) u h) :=
    (Q.pairing (I (J s d φ))).continuous.clm_apply continuous_const
  have h₂ : Continuous (fun u : Hᵣ s e => R (J s d φ).val u.val h.val) :=
    ((R (J s d φ).val).continuous.comp continuous_subtype_val).clm_apply continuous_const
  refine (D s e).induction_on g (isClosed_eq h₁ h₂) fun ψ => ?_
  refine (D s d).induction_on h (isClosed_eq (Q.pairing (I (J s d φ)) (J s e ψ)).continuous
    ((R (J s d φ).val (J s e ψ).val).continuous.comp continuous_subtype_val)) fun χ => ?_
  rw [show I (J s d φ) = J 0 d φ from realVelocityInclusion_of_schwartz _ _ φ, Q.agrees]
  change _ = R (WeightedBesselPotentialSpace.ofSchwartz (cS φ))
    (WeightedBesselPotentialSpace.ofSchwartz (cS ψ))
    (WeightedBesselPotentialSpace.ofSchwartz (cS χ))
  rw [hR, weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ hw hkin]

set_option maxHeartbeats 950000 in
/-- The Maxwellian source estimate for the lower difference test retains
the small angular factor and the unshifted velocity error. -/
theorem exists_iteration_velocity_source_bound {K : CollisionKernel 3} {s γ w α : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hweight : (24 : ℝ) ≤ w - (3 + γ) / 2)
    (Q : RealWeightedCollisionForm K s γ w) (hα : 0 < α)
    (hαeq : α = angularCosineLoss K 2 / 32) :
    let d := w + γ / 2
    let e := d + 2 * s
    let μ := J s e (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    let I := realVelocityInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    let Z := spatialCollisionWeakInclusion (t := s) (w := d) (v := d) hs₀.le le_rfl
    let Y := spatialCollisionWeakInclusion (t := s) (w := w) (v := d)
      hs₀.le (by dsimp [d]; linarith)
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g h : Hᵣ s d,
      (Q.pairing (I g) μ h).re ≤
        α / 2 * ‖Z h.val‖ ^ 2 + (α / 256) * ‖Z g.val‖ ^ 2 + A * ‖Y g.val‖ ^ 2 := by
  intro d e μ I Z Y
  have hw₀ : 0 ≤ w := by linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hw' : 9 / 2 + γ / 2 + 2 * s < w := by
    linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  obtain ⟨C, hC, hb⟩ := exists_norm_Maxwellian_mode_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw'
  obtain ⟨_, _, R, _, hR⟩ :=
    exists_weightedCollisionFourierTest_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  have hbound := maxwellian_mode_bound_of_core (γ := γ) (C := C) hs₀.le
    (show w ≤ d by dsimp [d]; linarith) R hR hb
  have hρ : 4 * (partnerAngularMoment K γ w).toReal ≤ α / 16 := by
    have hp := partnerAngularMoment_le_geometric_angularCosineLoss hK hfwd hs₀.le hs 11
      (show (2 : ℝ) * (11 : ℕ) + 2 ≤ w - (3 + γ) / 2 by norm_num; exact hweight)
    norm_num at hp
    linarith
  refine ⟨C ^ 2 / α, by positivity, fun g h => ?_⟩
  rw [realWeightedCollisionForm_agrees_complex hK hfwd hs₀ hs hγ hkin hw₀ Q R hR]
  exact ((Complex.re_le_norm _).trans (hbound g.val h.val)).trans
    (frozen_Maxwellian_source_le_of_angular_loss hα (norm_nonneg _) (norm_nonneg _) hρ)

end KineticTheory.Boltzmann.AMSY
