import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorDifference
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension
import PDEResearchLib.Toolkit.MeasureTheory.WeightedLpIntersection

/-! # The collision sign test in Lemma 7.1 -/

open Filter MeasureTheory PDEResLib
open scoped NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)

/-- For disjoint signed Schwartz inputs the positive part makes a
nonpositive contribution to the negative-part test in (7.15). -/
theorem weakCollision_nonpos_of_disjoint_signs {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (G p q : S) (hG : ∀ v, 0 ≤ G v) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, q v ≤ 0)
    (hpq : ∀ v, p v * q v = 0) :
    weakCollision K G p (weightedSchwartzCLM w (weightedSchwartzCLM w q)) ≤ 0 := by
  let H := weightedSchwartzCLM w (weightedSchwartzCLM w q)
  have hH (v : V) : H v = (bracket v ^ w) ^ 2 * q v := by
    unfold H
    simp only [weightedSchwartzCLM_apply]
    ring
  refine le_of_tendsto (tendsto_cutoff_pairing_schwartz hK hs₀ hs hγ hk hkin G p H) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨_, heq⟩ := integral_cutoff_pairing_schwartz hK hfwd hk hkin hγ.le hε G p H
  rw [heq]
  apply integral_nonpos
  intro z
  let v := z.1.1
  let u := postVel v z.1.2 z.2
  change G z.1.2 * p v * (H u - H v) ≤ 0
  have hpre : G z.1.2 * p v * H v = 0 := by
    rw [hH, show G z.1.2 * p v * ((bracket v ^ w) ^ 2 * q v) =
      (G z.1.2 * (bracket v ^ w) ^ 2) * (p v * q v) by ring, hpq, mul_zero]
  rw [mul_sub, hpre, sub_zero, hH]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hG _) (hp _))
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hq _))

/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- The velocity inclusion used when the negative part is tested at a
lower weight than the trial argument of the continuous collision form. -/
def realVelocityInclusion {s t w v : ℝ} (hst : s ≤ t) (hwv : w ≤ v) :
    Hᵣ t v →L[ℝ] Hᵣ s w := by
  let A := spatialCollisionWeakInclusion hst hwv
  have hReal (u : Hᵣ t v) : (A u.val).toDistribution.IsReal := by
    rw [toDistribution_spatialCollisionWeakInclusion]
    exact u.property
  exact
    { toFun := fun u => ⟨A u.val, hReal u⟩
      map_add' := fun u v => Subtype.ext (A.map_add u.val v.val)
      map_smul' := fun c u => Subtype.ext (A.map_smul (c : ℂ) u.val)
      cont := (A.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- If `s ≤ t` and `w ≤ v`, then `realVelocityInclusion hst hwv (J t v φ)` equals `J s w φ`. -/
theorem realVelocityInclusion_of_schwartz {s t w v : ℝ} (hst : s ≤ t) (hwv : w ≤ v) (φ : S) :
    realVelocityInclusion hst hwv (J t v φ) = J s w φ := by
  apply Subtype.ext
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change (spatialCollisionWeakInclusion hst hwv (J t v φ).val).toDistribution =
    (J s w φ).val.toDistribution
  rw [toDistribution_spatialCollisionWeakInclusion]
  exact (WeightedBesselPotentialSpace.toDistribution_ofSchwartz
    (m := t) (ℓ := v) (φ.postcompCLM Complex.ofRealCLM)).trans
    (WeightedBesselPotentialSpace.toDistribution_ofSchwartz
      (m := s) (ℓ := w) (φ.postcompCLM Complex.ofRealCLM)).symm

set_option synthInstance.maxHeartbeats 150000 in
/-- A simultaneous smooth approximation of the signed parts passes
the gain-term sign to the continuous form in (7.15). -/
theorem continuousCollision_nonpos_of_sign_approximation {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hs₀ : 0 ≤ s) (hs : s < 1)
    (Q : RealWeightedCollisionForm K s γ w)
    (G : Hᵣ 0 (w + γ / 2)) (p : Hᵣ s (w + γ / 2 + 2 * s)) (q : Hᵣ s (w + γ / 2))
    (Gₙ pₙ qₙ : ℕ → S)
    (hSign : ∀ n v, 0 ≤ Gₙ n v ∧ 0 ≤ pₙ n v ∧ qₙ n v ≤ 0 ∧ pₙ n v * qₙ n v = 0)
    (hG : Tendsto (fun n => J 0 (w + γ / 2) (Gₙ n)) atTop (𝓝 G))
    (hp : Tendsto (fun n => J s (w + γ / 2 + 2 * s) (pₙ n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => J s (w + γ / 2) (qₙ n)) atTop (𝓝 q)) :
    (Q.pairing G p q).re ≤ 0 := by
  let Φ (z : Hᵣ 0 (w + γ / 2) ×
      (Hᵣ s (w + γ / 2 + 2 * s) × Hᵣ s (w + γ / 2))) :=
    (Q.pairing z.1 z.2.1 z.2.2).re
  have hΦ : Continuous Φ :=
    Complex.continuous_re.comp (((Q.pairing.continuous.comp continuous_fst).clm_apply
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd))
  have hlim := (hΦ.tendsto (G, p, q)).comp (hG.prodMk_nhds (hp.prodMk_nhds hq))
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  change (Q.pairing (J 0 (w + γ / 2) (Gₙ n)) (J s (w + γ / 2 + 2 * s) (pₙ n))
    (J s (w + γ / 2) (qₙ n))).re ≤ 0
  rw [Q.agrees]
  let h := weightedSchwartzCLM w (weightedSchwartzCLM w (qₙ n))
  change (weakCollision K (Gₙ n) (pₙ n) (fun v => (h v : ℂ))).re ≤ 0
  rw [weakCollision_ofReal_schwartz_test _ _ _ _ h.differentiable, Complex.ofReal_re]
  exact weakCollision_nonpos_of_disjoint_signs hK hfwd hk hkin hγ hs₀ hs (Gₙ n) (pₙ n) (qₙ n)
    (fun v => (hSign n v).1) (fun v => (hSign n v).2.1) (fun v => (hSign n v).2.2.1)
    (fun v => (hSign n v).2.2.2)

end KineticTheory.Boltzmann.AMSY
