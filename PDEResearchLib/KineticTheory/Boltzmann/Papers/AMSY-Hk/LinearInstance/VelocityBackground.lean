import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.VelocityTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest

/-! # The velocity background of the forward collision form -/

open Filter MeasureTheory PDEResLib
open scoped NNReal ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ 0 w 2`. -/
local notation "H[" w "]" => WeightedBesselPotentialSpace V ℂ 0 w 2

/-- If `a + 3 / 2 < p`, then `(fun v : V => bracket v ^ (a - p))` belongs to $L^2$ with respect to
`volume`. -/
private theorem memLp_forward_background_decay {a p : ℝ} (h : a + 3 / 2 < p) :
    MemLp (fun v : V => bracket v ^ (a - p)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (continuous_bracket_rpow _).aestronglyMeasurable).mpr
  have hD := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V))
    (r := 2 * (p - a)) (by norm_num [Vel, finrank_euclideanSpace_fin]; linarith)
  refine hD.congr (ae_of_all _ fun v => ?_)
  change _ = (bracket v ^ (a - p)) ^ 2
  rw [bracket_rpow_eq, ← Real.rpow_natCast ((1 + ‖v‖ ^ 2) ^ ((a - p) / 2)) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)]
  push_cast
  ring_nf

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The first slot of Proposition 2.2 is a bounded image of the weighted
velocity norm whenever the excess weight exceeds half the dimension. -/
theorem exists_forwardVelocityBackground {a p : ℝ} (h : a + 3 / 2 < p) (hp : 0 ≤ p) :
    ∃ B : H[p] →L[ℝ] weightedLpIntersection V volume a 0,
      ∀ u,
        (∀ᵐ v ∂volume, (B u).val.fst v = bracket v ^ a * (velocityRepresentative u v).re) ∧
        (∀ᵐ v ∂volume, (B u).val.snd v = (velocityRepresentative u v).re) := by
  let K := memLp_forward_background_decay h
  let J := (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure V) 2 2 1 (K.toLp _)
  let L₁ := J.comp (weightedVelocityReal p)
  let I : H[p] →L[ℂ] H[0] := WeightedBesselPotentialSpace.inclusionWeight ℂ hp
  let L₂ := (weightedVelocityReal 0).comp (I.restrictScalars ℝ)
  have h₁ (u : H[p]) :
      ∀ᵐ v ∂volume, L₁ u v = bracket v ^ a * (velocityRepresentative u v).re := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1)
        (K.toLp _) (weightedVelocityReal p u), K.coeFn_toLp,
        ae_weightedVelocityReal p u] with v hv hK hu
    change L₁ u v = (K.toLp _) v * weightedVelocityReal p u v at hv
    rw [hv, hK, hu, ← mul_assoc, ← Real.rpow_add (bracket_pos v), sub_add_cancel]
  have h₂ (u : H[p]) : ∀ᵐ v ∂volume, L₂ u v = (velocityRepresentative u v).re := by
    have hI : (I u).toDistribution = u.toDistribution :=
      WeightedBesselPotentialSpace.toDistribution_inclusionWeight hp u
    filter_upwards [ae_weightedVelocityReal 0 (I u), velocityRepresentative_congr _ _ hI]
      with v hv he
    change weightedVelocityReal 0 (I u) v = _
    rw [hv, he, Real.rpow_zero, one_mul]
  let pair := (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp
    (L₁.prod L₂)
  have hPair (u : H[p]) : pair u ∈ weightedLpIntersection V volume a 0 := by
    filter_upwards [h₁ u, h₂ u] with v hv hw
    change L₁ u v = bracket v ^ a * (L₂ u v / bracket v ^ (0 : ℝ))
    rw [hv, hw, Real.rpow_zero, div_one]
  exact ⟨pair.codRestrict _ hPair, fun u => ⟨h₁ u, h₂ u⟩⟩

/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V s w`. -/
local notation "R[" s "," w "]" => WeightedBesselPotentialSpace.realSubmodule V s w
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "ofS" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- Complexification of a real Schwartz function by postcomposition. -/
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `∀ u, (∀ᵐ v ∂volume, (B u).val.fst v = bracket v ^ a * (velocityRepresentative u v).re)
∧ (∀ᵐ v ∂volume, (B u).val.snd v = (velocityRepresentative u v).re)`. Then `B (ofS 0 p g).val`
equals `weightedSchwartzToIntersection a 0 g`. -/
private theorem forwardBackground_agrees_on_schwartz {a p : ℝ}
    (B : H[p] →L[ℝ] weightedLpIntersection V volume a 0)
    (hB : ∀ u,
      (∀ᵐ v ∂volume, (B u).val.fst v = bracket v ^ a * (velocityRepresentative u v).re) ∧
      (∀ᵐ v ∂volume, (B u).val.snd v = (velocityRepresentative u v).re))
    (g : S) : B (ofS 0 p g).val = weightedSchwartzToIntersection a 0 g := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  have hrep : (fun v => (velocityRepresentative (ofS 0 p g).val v).re) =ᵐ[volume] g := by
    filter_upwards [velocityRepresentative_ofSchwartz (w := p) (cS g)] with v hv
    change (velocityRepresentative (WeightedBesselPotentialSpace.ofSchwartz (cS g)) v).re = _
    rw [hv]
    rfl
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(hB (ofS 0 p g).val).1, hrep, coeFn_weightedSchwartzToLp a 1 g]
      with v hv hg hs
    exact (hv.trans (congrArg (bracket v ^ a * ·) hg)).trans hs.symm
  · apply Lp.ext
    filter_upwards [(hB (ofS 0 p g).val).2, hrep, coeFn_weightedSchwartzToLp 0 2 g]
      with v hv hg hs
    change (B (ofS 0 p g).val).val.snd v = weightedSchwartzToLp 0 2 g v
    exact (hv.trans hg).trans (by simpa only [Real.rpow_zero, one_mul] using hs.symm)

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Proposition 2.2 gives the velocity form for the allocated forward weights.
The kernel moment is compatible with the actual weighted Schwartz test. -/
theorem exists_forwardVelocityCollision {K : CollisionKernel 3}
    {s γ w p m b : ℝ} {B : ℝ≥0}
    (hK : NonCutoff.HasAngularTailBound K s B) (hfwd : NonCutoff.IsForwardSupported K)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hm : 0 ≤ m)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hp : γ / 2 - m + 2 * w ≤ p)
    (hb : max (m - γ / 2) 0 + γ + 2 * s + 3 / 2 < b) (hb₀ : 0 ≤ b) :
    let d := γ / 2 + 2 * s + m
    ∃ Q : R[0, b] →L[ℝ] R[s, d] →L[ℝ] R[1, p] →L[ℝ] ℂ,
      ∀ g u φ : S, Q (ofS 0 b g) (ofS s d u) (ofS 1 p φ) =
        weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)) := by
  intro d
  obtain ⟨A, hA⟩ := exists_forwardVelocityBackground hb hb₀
  obtain ⟨Q, hQ⟩ := exists_forwardTestVelocity_pairing hK hfwd hs hs₁ hγ hm hkin hp
  let I := (WeightedBesselPotentialSpace.realSubmodule V 0 b).subtypeL
  refine ⟨Q.comp (A.comp I), fun g u φ => ?_⟩
  change Q (A (ofS 0 b g).val) (ofS s d u) (ofS 1 p φ) = _
  rw [forwardBackground_agrees_on_schwartz A hA g]
  exact hQ g u φ

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The order-zero representative of a real Schwartz function after inclusion. -/
theorem forward_realSchwartz_velocityRepresentative {s w : ℝ} (hs : 0 ≤ s) (f : S) :
    let I : WeightedBesselPotentialSpace V ℂ s w 2 →L[ℂ] H[w] :=
      WeightedBesselPotentialSpace.inclusion ℂ hs
    (fun v => (velocityRepresentative (I (ofS s w f).val) v).re) =ᵐ[volume] f := by
  intro I
  have hI : I (ofS s w f).val = WeightedBesselPotentialSpace.ofSchwartz (cS f) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
    exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).trans
      (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm
  rw [hI]
  filter_upwards [velocityRepresentative_ofSchwartz (w := w) (cS f)] with v hv
  rw [hv]
  rfl

open NonCutoff

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Test the continuous forward velocity form against a Schwartz function
with both collision inputs in their weighted Sobolev domains. -/
theorem forwardVelocityCollision_eq_weakCollision {K : CollisionKernel 3}
    {s γ w b d p : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hb : 9 / 2 < b) (hd : 9 / 2 < d)
    (Q : R[0, b] →L[ℝ] R[s, d] →L[ℝ] R[1, p] →L[ℝ] ℂ)
    (hQ : ∀ g u φ : S, Q (ofS 0 b g) (ofS s d u) (ofS 1 p φ) =
      weakCollision K g u (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)))
    (φ : S) (g : R[0, b]) (u : R[s, d]) :
    let I : WeightedBesselPotentialSpace V ℂ s d 2 →L[ℂ] H[d] :=
      WeightedBesselPotentialSpace.inclusion ℂ hs₀
    Q g u (ofS 1 p φ) = weakCollision K
      (fun v => (velocityRepresentative g.val v).re)
      (fun v => (velocityRepresentative (I u.val) v).re)
      (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)) := by
  intro I
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * w)) (cS φ)
  obtain ⟨A, hA⟩ := exists_weighted_velocity_moment b hb
  obtain ⟨D, hD⟩ := exists_weighted_velocity_moment d hd
  obtain ⟨M, hM⟩ := exists_bilinear_weakCollision_fixed_test hK hk hs hγ hγ₁ hkin ψ
  let P (g : R[0, b]) (u : R[s, d]) := M (A g.val) (D (I u.val))
  have hP (g : R[0, b]) (u : R[s, d]) : P g u =
      weakCollision K (fun v => (velocityRepresentative g.val v).re)
        (fun v => (velocityRepresentative (I u.val) v).re) ψ := by
    let F (v : V) := (velocityRepresentative g.val v).re
    let U (v : V) := (velocityRepresentative (I u.val) v).re
    have hF : MemLp (fun v => bracket v ^ (3 : ℕ) * F v) 1 volume :=
      (Lp.memLp (A g.val)).ae_eq (hA g.val)
    have hU : MemLp (fun v => bracket v ^ (3 : ℕ) * U v) 1 volume :=
      (Lp.memLp (D (I u.val))).ae_eq (hD (I u.val))
    have hA' : A g.val = hF.toLp _ := Lp.ext ((hA g.val).trans hF.coeFn_toLp.symm)
    have hD' : D (I u.val) = hU.toLp _ := Lp.ext ((hD (I u.val)).trans hU.coeFn_toLp.symm)
    change M (A g.val) (D (I u.val)) = weakCollision K F U ψ
    rw [hA', hD']
    exact hM hF hU
  have hcore (g u : S) : P (ofS 0 b g) (ofS s d u) = weakCollision K g u ψ := by
    rw [hP]
    symm
    have hg : (fun v => (velocityRepresentative (ofS 0 b g).val v).re) =ᵐ[volume] g := by
      filter_upwards [velocityRepresentative_ofSchwartz (w := b) (cS g)] with v hv
      change (velocityRepresentative (WeightedBesselPotentialSpace.ofSchwartz (cS g)) v).re = _
      rw [hv]
      rfl
    exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hg.symm
      (forward_realSchwartz_velocityRepresentative (w := d) hs₀ u).symm
      (memLp_moment_schwartz g) (memLp_moment_schwartz u) ψ
  change Q g u (ofS 1 p φ) = _
  rw [← hP g u]
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) 0 b).induction_on g
    (isClosed_eq ((Q.continuous.clm_apply continuous_const).clm_apply continuous_const)
      (M.continuous.clm_apply continuous_const |>.comp
        (A.continuous.comp continuous_subtype_val))) fun G => ?_
  refine (WeightedBesselPotentialSpace.denseRange_ofRealSchwartzₗ (E := V) s d).induction_on u
    (isClosed_eq ((Q (ofS 0 b G)).continuous.clm_apply continuous_const)
      ((M (A (ofS 0 b G).val)).continuous.comp
        (D.continuous.comp (I.continuous.comp continuous_subtype_val)))) fun U => ?_
  exact (hQ G U φ).trans (hcore G U).symm

end KineticTheory.Boltzmann.AMSY
