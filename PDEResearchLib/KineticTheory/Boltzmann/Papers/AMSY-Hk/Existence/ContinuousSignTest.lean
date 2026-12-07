import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.NegativePartCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.VelocitySignDensity

/-! # Testing the continuous collision form against the negative part -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- If `0 ≤ s`, then `u` equals `p + q`. -/
private theorem eq_add_of_velocityProfile_sign_parts {s w : ℝ} (hs : 0 ≤ s)
    (u p q : Hᵣ s w) (F : V → ℝ)
    (hu : (BesselPotentialSpace.toL2 ℂ hs u.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * F v : ℝ))
    (hp : (BesselPotentialSpace.toL2 ℂ hs p.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * max (F v) 0 : ℝ))
    (hq : (BesselPotentialSpace.toL2 ℂ hs q.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * min (F v) 0 : ℝ)) : u = p + q := by
  let L : BesselPotentialSpace V ℂ s 2 →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
    BesselPotentialSpace.toL2 ℂ hs
  apply Subtype.ext
  apply (WeightedBesselPotentialSpace.toBesselₗ V ℂ s w 2).injective
  apply BesselPotentialSpace.toL2_injective (F := ℂ) (E := V) hs
  change L u.val.toBessel = L (WeightedBesselPotentialSpace.toBesselₗ V ℂ s w 2
    (p.val + q.val))
  rw [map_add, map_add]
  apply Lp.ext
  filter_upwards [hu, hp, hq, Lp.coeFn_add (L p.val.toBessel) (L q.val.toBessel)]
    with x hx hpx hqx ha
  change L u.val.toBessel x = (L p.val.toBessel + L q.val.toBessel) x
  rw [ha, Pi.add_apply, hx, hpx, hqx, ← Complex.ofReal_add, ← mul_add]
  rcases le_total (F x) 0 with h | h
  · rw [min_eq_left h, max_eq_right h, zero_add]
  · rw [min_eq_right h, max_eq_left h, add_zero]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The continuous form satisfies the negative-part comparison from
(7.15) at the lower weight of the test. -/
theorem exists_continuousCollision_le_signed_negativePart {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hs₀ : 0 < s) (hs : s < 1)
    (Q : RealWeightedCollisionForm K s γ w)
    (G : Hᵣ 0 (w + γ / 2)) (Gₙ : ℕ → S) (hGₙ : ∀ n v, 0 ≤ Gₙ n v)
    (hG : Tendsto (fun n => J 0 (w + γ / 2) (Gₙ n)) atTop (𝓝 G)) :
    let r := w + γ / 2 + 2 * s
    let I := realVelocityInclusion (s := s) le_rfl (show w + γ / 2 ≤ r by dsimp [r]; linarith)
    ∀ (U : Hᵣ s r) (F : V → ℝ), MemLp (fun v => bracket v ^ r * F v) 2 volume →
      ((BesselPotentialSpace.toL2 ℂ hs₀.le U.val.toBessel : V → ℂ) =ᵐ[volume]
        fun v => (bracket v ^ r * F v : ℝ)) →
      ∃ N : Hᵣ s r,
        ((BesselPotentialSpace.toL2 ℂ hs₀.le N.val.toBessel : V → ℂ) =ᵐ[volume]
          fun v => (bracket v ^ r * min (F v) 0 : ℝ)) ∧
        (Q.pairing G U (I N)).re ≤ (Q.pairing G N (I N)).re := by
  intro r I U F hF hRep
  obtain ⟨P, N, p, q, hsign, hp, hq, hpRep, hqRep⟩ :=
    exists_disjoint_schwartz_of_signed_velocity_parts hs₀ hs U F hF hRep
  have hU := eq_add_of_velocityProfile_sign_parts hs₀.le U P N F hRep hpRep hqRep
  have hq' : Tendsto (fun n => J s (w + γ / 2) (q n)) atTop (𝓝 (I N)) :=
    ((I.continuous.tendsto N).comp hq).congr fun n =>
      realVelocityInclusion_of_schwartz _ _ (q n)
  have hsgn := continuousCollision_nonpos_of_sign_approximation hK hfwd hk hkin hγ hs₀.le hs
    Q G P (I N) Gₙ p q (fun n v => ⟨hGₙ n v, hsign n v⟩) hG hp hq'
  refine ⟨N, hqRep, ?_⟩
  rw [hU, map_add, add_apply, Complex.add_re]
  exact add_le_of_nonpos_left hsgn

end KineticTheory.Boltzmann.AMSY
