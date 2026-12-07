import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.MaxwellianExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy

/-! # The combined diagonal collision terms in AMSY (6.10) -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

set_option maxHeartbeats 850000 in
/-- The weighted velocity contribution of the diagonal part of (6.2).
The Maxwellian term is absorbed using the explicit angular loss coefficient.
The angular-cutoff limit of the self-collision term is allowed to be infinite. -/
theorem exists_diagonal_velocity_dissipation {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hweight : (1 / 2 : ℝ) * (k - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ)) :
    ∃ δ : ℝ≥0∞, ∃ β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧ 0 < D ∧
      ∃ Q : L →L[ℝ] L →L[ℝ] ℂ,
        (∀ f h : 𝓢(V, ℝ),
          Q (weightedSchwartzToLp (k + γ / 2) 2 f) (weightedSchwartzToLp (γ / 2) 2 h) =
            weakCollision K f (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
              (SchwartzMap.postcompCLM Complex.ofRealCLM (weightedSchwartzCLM k h))) ∧
        ∀ {g f : V → ℝ}, Measurable g → Measurable f → N[3 + γ + 2 * s,1,g] ≤ δ →
          N[k + γ / 2,2,g] ≠ ⊤ →
          ∀ (hfW : MemLp (fun v => bracket v ^ (k + γ / 2) * f v) 2 volume)
            (H : WeightedBesselPotentialSpace V ℂ s (γ / 2) 2),
          let F (v : V) := stdMaxwellian 3 v + g v
          (∀ᵐ v ∂volume, 0 ≤ F v) →
          (BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel : V → ℂ) =ᵐ[volume]
            (fun v => (bracket v ^ (k + γ / 2) * f v : ℝ)) →
          let u := hfW.toLp _
          extendedWeightedSelfCollision K γ k F f + Real.toEReal (Q u u).re ≤
            Real.toEReal
              ((partnerAngularMoment K γ k).toReal * n[γ,1,f] *
                n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
                D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) -
                angularCosineLoss K 2 / 32 * n[k + γ / 2,2,f] ^ 2 - β * ‖H‖ ^ 2) := by
  have hk' : 9 / 2 + γ / 2 + 2 * s < k := by linarith
  obtain ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, hαeq, hself⟩ :=
    exists_extendedWeightedSelfCollision_coercive_quantitative hK hs₀ hs hfwd hk hkin
      hγ hγ₁ ha hc hC hang hk'
  obtain ⟨M, hM, Q, _, hQcore, _, hQ⟩ :=
    exists_maxwellian_collision_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hk'
  let R := M ^ 2 / α
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨δ, β, D + R, hδ, hδ₁, hβ, by linarith, Q, hQcore, ?_⟩
  intro g f hg hf hsmall hgW hfW H F hF hrep u
  let W := n[k + γ / 2,2,f]
  let U := n[k,2,f]
  let P := (partnerAngularMoment K γ k).toReal
  let T := n[1 + γ,1,f] * n[k,2,g] * U
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := by unfold T U; positivity
  have hP : P ≤ α / 4 := by
    have h := partnerAngularMoment_le_angularCosineLoss hK hfwd hs₀.le hs hweight
    rw [hαeq] at hα ⊢
    change (partnerAngularMoment K γ k).toReal ≤ _
    linarith
  have he (v : V) :
      bracket v ^ (γ / 2) * (bracket v ^ k * f v) = bracket v ^ (k + γ / 2) * f v := by
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm (γ / 2) k]
  have htest : MemLp (fun v => bracket v ^ (γ / 2) * (bracket v ^ k * f v)) 2 volume :=
    hfW.ae_eq (ae_of_all _ fun v => (he v).symm)
  have hLp : htest.toLp _ = u :=
    MemLp.toLp_congr _ _ (ae_of_all _ he)
  have huv : ‖u‖ = W := by unfold u W; rw [Lp.norm_toLp]
  have hQ' := hQ hfW htest
  rw [hLp, huv] at hQ'
  change ‖Q u u‖ ≤ (P * W + M * U) * W at hQ'
  have hYoung : M * U * W ≤ α / 4 * W ^ 2 + R * U ^ 2 := by
    apply le_of_mul_le_mul_left _ hα
    have heq : α * R = M ^ 2 := by
      unfold R
      field_simp
    rw [mul_add, ← mul_assoc α R, heq]
    nlinarith only [sq_nonneg (α * W / 2 - M * U)]
  have hMax : (Q u u).re ≤ α / 2 * W ^ 2 + R * U ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hP (sq_nonneg W)
    have hnorm := (le_abs_self (Q u u).re).trans (Complex.abs_re_le_norm _)
    nlinarith only [hnorm, hQ', hYoung, h]
  have hs' := hself hg hf hsmall hgW hfW.eLpNorm_ne_top hF H hrep
  refine (add_le_add hs' (EReal.coe_le_coe_iff.mpr hMax)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hn := mul_nonneg hR hT
  change P * n[γ,1,f] * n[k + γ / 2,2,g] * W + D * (U ^ 2 + T) -
      α * W ^ 2 - β * ‖H‖ ^ 2 + (α / 2 * W ^ 2 + R * U ^ 2) ≤
    P * n[γ,1,f] * n[k + γ / 2,2,g] * W + (D + R) * (U ^ 2 + T) -
      angularCosineLoss K 2 / 32 * W ^ 2 - β * ‖H‖ ^ 2
  rw [show angularCosineLoss K 2 / 32 = α / 2 by rw [hαeq]; ring]
  nlinarith only [hn]

/-- The continuous source estimate controls the frozen Maxwellian
pairing with distinct background and test inputs. -/
theorem frozen_Maxwellian_continuous_le {K : CollisionKernel 3} {s γ k : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hweight : (1 / 2 : ℝ) * (k - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ))
    {α : ℝ} (hα : 0 < α) (hαeq : α = angularCosineLoss K 2 / 16) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ Q : L →L[ℝ] L →L[ℝ] ℂ,
      (∀ g h : 𝓢(V, ℝ), Q (weightedSchwartzToLp (k + γ / 2) 2 g)
        (weightedSchwartzToLp (γ / 2) 2 h) =
        weakCollision K g (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
          (SchwartzMap.postcompCLM Complex.ofRealCLM (weightedSchwartzCLM k h))) ∧
      ∀ {g f : V → ℝ} (hg : MemLp (fun v => bracket v ^ (k + γ / 2) * g v) 2 volume)
          (hf : MemLp (fun v => bracket v ^ (k + γ / 2) * f v) 2 volume),
        (Q (hg.toLp _) (hf.toLp _)).re ≤
          α / 2 * ‖hf.toLp _‖ ^ 2 + α / 256 * ‖hg.toLp _‖ ^ 2 +
          M * n[k,2,g] ^ 2 := by
  have hw : 9 / 2 + γ / 2 + 2 * s < k := by linarith
  obtain ⟨D, hD, Q, _, hQ, _, hb⟩ :=
    exists_maxwellian_collision_extension hK hfwd hk hkin hs₀ hs hγ hγ₁ hw
  refine ⟨D ^ 2 / α, by positivity, Q, hQ, fun {g f} hg hf => ?_⟩
  let h (v : V) := bracket v ^ k * f v
  have he (v : V) : bracket v ^ (γ / 2) * h v = bracket v ^ (k + γ / 2) * f v := by
    rw [show h v = bracket v ^ k * f v from rfl, ← mul_assoc,
      ← Real.rpow_add (bracket_pos v), add_comm (γ / 2) k]
  have hh : MemLp (fun v => bracket v ^ (γ / 2) * h v) 2 volume :=
    hf.ae_eq (ae_of_all _ fun v => (he v).symm)
  have hLp : hh.toLp _ = hf.toLp _ := MemLp.toLp_congr _ _ (ae_of_all _ he)
  have hb' := hb hg hh
  rw [hLp] at hb'
  have hP : (partnerAngularMoment K γ k).toReal ≤ α / 16 := by
    have ht := partnerAngularMoment_le_angularCosineLoss hK hfwd hs₀.le hs hweight
    linarith
  exact ((Complex.re_le_norm _).trans hb').trans
    (frozen_Maxwellian_source_le_of_angular_loss hα (norm_nonneg _) (norm_nonneg _) hP)

/-- The diagonal estimate for the frozen viscous equation (7.4), with
both collision terms evaluated by continuous pairings. -/
theorem exists_frozen_velocity_dissipation_continuous {K : CollisionKernel 3} {s γ k a c C : ℝ}
    {B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hweight : (1 / 2 : ℝ) * (k - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ)) :
    let H := WeightedBesselPotentialSpace V ℂ
    let Hᵣ := WeightedBesselPotentialSpace.realSubmodule V
    let J := WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
    let d := k + γ / 2
    let e := d + 2 * s
    let Y : H s e 2 →L[ℂ] H 0 k 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [e, d]; linarith)
    let Z : H s e 2 →L[ℂ] H 0 d 2 :=
      spatialCollisionWeakInclusion hs₀.le (by dsimp [e]; linarith)
    let D : H s e 2 →L[ℂ] H s d 2 :=
      spatialCollisionWeakInclusion le_rfl (by dsimp [e]; linarith)
    let hDreal (f : Hᵣ s e) : (D f).toDistribution.IsReal := by
      rw [toDistribution_spatialCollisionWeakInclusion]
      exact f.property
    let μ := J 0 d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ coercivity : WeightedL2DiagonalCoercivity K s γ k hs₀.le hγ.le,
      ∃ M : ℝ, 0 ≤ M ∧ ∃ Q : L →L[ℝ] L →L[ℝ] ℂ,
        (∀ g h : 𝓢(V, ℝ), Q (weightedSchwartzToLp d 2 g)
          (weightedSchwartzToLp (γ / 2) 2 h) =
            weakCollision K g (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
              (SchwartzMap.postcompCLM Complex.ofRealCLM (weightedSchwartzCLM k h))) ∧
        ∀ {M₀ M₁ : ℝ} {g : Hᵣ 0 d} (f : Hᵣ s e),
          g ∈ closure (J 0 d '' {g : 𝓢(V, ℝ) | (∀ v, 0 ≤ stdMaxwellian 3 v + g v) ∧
            n[3 + γ + 2 * s,1,g] ≤ coercivity.δ ∧ n[k,2,g] ≤ M₀ ∧ n[d,2,g] ≤ M₁}) →
          let W := ‖Z f‖
          let U := ‖Y f‖
          let g₀ (v : V) := (velocityRepresentative (g : H 0 d 2) v).re
          (coercivity.Q.pairing (μ + g) f ⟨D f, hDreal f⟩).re +
            (Q (weightedVelocityReal d g) (weightedVelocityReal d (Z f))).re +
            coercivity.α / 2 * W ^ 2 + coercivity.β * ‖D f‖ ^ 2 ≤
          (partnerAngularMoment K γ k).toReal * coercivity.L * M₁ * U * W +
            coercivity.A * (1 + coercivity.L * M₀) * U ^ 2 +
            coercivity.α / 256 * ‖g‖ ^ 2 + M * n[k,2,g₀] ^ 2 := by
  intro H Hᵣ J d e Y Z D hDreal μ
  have hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k := by
    rw [add_max]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨C₀⟩ := exists_continuous_collision_coercive_weightedL2 hK hfwd hk hkin
    hs₀ hs hγ hγ₁ ha hc hC hang hw
  obtain ⟨M, hM, Q, hQ, hsource⟩ := frozen_Maxwellian_continuous_le hK hfwd hk hkin
    hs₀ hs hγ hγ₁ hweight C₀.velocity_pos C₀.velocity_eq
  refine ⟨C₀, M, hM, Q, hQ, fun {M₀ M₁ g} f hg => ?_⟩
  intro W U g₀
  let f₀ (v : V) := (velocityRepresentative (Z f) v).re
  have hgW : MemLp (fun v => bracket v ^ d * g₀ v) 2 volume :=
    (Lp.memLp (weightedVelocityReal d g)).ae_eq (ae_weightedVelocityReal d g)
  have hfW : MemLp (fun v => bracket v ^ d * f₀ v) 2 volume :=
    (Lp.memLp (weightedVelocityReal d (Z f))).ae_eq (ae_weightedVelocityReal d (Z f))
  have hgLp : hgW.toLp _ = weightedVelocityReal d g := by
    apply Lp.ext
    exact hgW.coeFn_toLp.trans (ae_weightedVelocityReal d g).symm
  have hfLp : hfW.toLp _ = weightedVelocityReal d (Z f) := by
    apply Lp.ext
    exact hfW.coeFn_toLp.trans (ae_weightedVelocityReal d (Z f)).symm
  have hZreal : (Z f).toDistribution.IsReal := by
    rw [toDistribution_spatialCollisionWeakInclusion]
    exact f.property
  have hsrc := hsource hgW hfW
  rw [hgLp, hfLp, norm_weightedVelocityReal_of_isReal _ g.property,
    norm_weightedVelocityReal_of_isReal _ hZreal] at hsrc
  have hb := C₀.estimate f hg
  change (C₀.Q.pairing (μ + g) f ⟨D f, hDreal f⟩).re +
    C₀.α * W ^ 2 + C₀.β * ‖D f‖ ^ 2 ≤
      (partnerAngularMoment K γ k).toReal * C₀.L * M₁ * U * W +
        C₀.A * (1 + C₀.L * M₀) * U ^ 2 at hb
  change (Q (weightedVelocityReal d g) (weightedVelocityReal d (Z f))).re ≤
    C₀.α / 2 * W ^ 2 + C₀.α / 256 * ‖g‖ ^ 2 + M * n[k,2,g₀] ^ 2 at hsrc
  linarith only [hsrc, hb]

end KineticTheory.Boltzmann.AMSY
