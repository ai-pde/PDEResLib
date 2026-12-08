import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.ContinuousCoercivity
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.ContinuousSignTest
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.VelocitySignLift

/-! # The continuous velocity inequality in the signed test (7.15) -/

open Filter MeasureTheory PDEResLib Set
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

/-- `bracket v ^ w * (bracket v ^ (-w) * f v)` equals `f v`. -/
private theorem bracket_unweight (w : ℝ) (f : V → ℝ) (v : V) :
    bracket v ^ w * (bracket v ^ (-w) * f v) = f v := by
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_neg_cancel, Real.rpow_zero, one_mul]

/-- If `∀ᵐ v ∂volume, 0 ≤ velocitySignPivot 0 w le_rfl G v`, then there exists `f : ℕ → S` such
that `(∀ n v, 0 ≤ f n v)` and the map `fun n => J 0 w (f n)` converges to `G` at infinity. -/
private theorem exists_nonneg_schwartz_tendsto {w : ℝ} (G : Hᵣ 0 w)
    (hG : ∀ᵐ v ∂volume, 0 ≤ velocitySignPivot 0 w le_rfl G v) :
    ∃ f : ℕ → S, (∀ n v, 0 ≤ f n v) ∧ Tendsto (fun n => J 0 w (f n)) atTop (𝓝 G) := by
  let g := velocitySignPivot 0 w le_rfl G
  let F (v : V) := bracket v ^ (-w) * max (g v) 0
  have hF (v : V) : 0 ≤ F v :=
    mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (le_max_right _ _)
  have hEq : (fun v => bracket v ^ w * F v) =ᵐ[volume] g := by
    filter_upwards [hG] with v hv
    change bracket v ^ w * (bracket v ^ (-w) * max (g v) 0) = g v
    rw [bracket_unweight w (fun v => max (g v) 0) v, max_eq_left hv]
  have hg : MemLp (fun v => bracket v ^ w * F v) 2 volume :=
    (Lp.memLp g).ae_eq hEq.symm
  have hrep : (BesselPotentialSpace.besselLp G.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ w * F v : ℝ) := by
    have hG := ae_toL2_toBessel_eq_velocitySignPivot le_rfl G
    simp only [BesselPotentialSpace.toL2_apply, BesselPotentialSpace.inclusion_refl] at hG
    exact hG.trans (hEq.symm.mono fun _ hv => congrArg Complex.ofReal hv)
  have h (n : ℕ) : ∃ f : S, (∀ v, 0 ≤ f v) ∧ ‖(J 0 w f).val - G.val‖ < 1 / (n + 1) := by
    obtain ⟨f, hf, hlt, _⟩ := exists_nonneg_schwartz_order_zero_sub_lt
      (show 0 < (1 : ℝ) / (n + 1) by positivity) hF hg G.val hrep
    exact ⟨f, hf, hlt⟩
  choose f hf hdist using h
  refine ⟨f, hf, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (g := fun n : ℕ => (1 : ℝ) / (n + 1))
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [dist_eq_norm]
    exact (hdist n).le
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 350000 in
/-- The signed test for (7.15) on the ordinary weighted solution class.
The background approximants are produced in its weighted (L²) norm. -/
theorem continuousCollision_le_velocityNegativePart {K : CollisionKernel 3}
    {s γ w : ℝ} {B : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hs₀ : 0 < s) (hs : s < 1)
    (Q : RealWeightedCollisionForm K s γ w) (G : Hᵣ 0 (w + γ / 2))
    (hG : ∀ᵐ v ∂volume, 0 ≤ velocitySignPivot 0 (w + γ / 2) le_rfl G v) :
    let r := w + γ / 2 + 2 * s
    let I := realVelocityInclusion (s := s) le_rfl (show w + γ / 2 ≤ r by dsimp [r]; linarith)
    ∀ U : Hᵣ s r,
      (Q.pairing G U (I (velocityNegativePart hs₀ hs U))).re ≤
        (Q.pairing G (velocityNegativePart hs₀ hs U) (I (velocityNegativePart hs₀ hs U))).re := by
  intro r I U
  let A := velocitySignPivot s r hs₀.le
  let F (v : V) := bracket v ^ (-r) * A U v
  have hF := bracket_unweight r (A U)
  have hm : MemLp (fun v => bracket v ^ r * F v) 2 volume :=
    (Lp.memLp (A U)).ae_eq (ae_of_all _ fun v => (hF v).symm)
  have hU : (BesselPotentialSpace.toL2 ℂ hs₀.le U.val.toBessel : V → ℂ) =ᵐ[volume]
      fun v => (bracket v ^ r * F v : ℝ) :=
    (ae_toL2_toBessel_eq_velocitySignPivot hs₀.le U).trans
      (ae_of_all _ fun v => congrArg Complex.ofReal (hF v).symm)
  obtain ⟨Gₙ, hGₙ, hGlim⟩ := exists_nonneg_schwartz_tendsto G hG
  obtain ⟨N, hN, hle⟩ := exists_continuousCollision_le_signed_negativePart hK hfwd hk hkin
    hγ hs₀ hs Q G Gₙ hGₙ hGlim U F hm hU
  have hN' : N = velocityNegativePart hs₀ hs U := by
    apply velocitySignPivot_injective hs₀.le
    apply Lp.ext
    have hsign : (velocitySignPivot s r hs₀.le (velocityNegativePart hs₀ hs U) : V → ℝ)
        =ᵐ[volume] fun v => min (A U v) 0 := by
      rw [velocitySignPivot_negativePart]
      exact coeFn_signedNegativePartL2 (A U)
    filter_upwards [ae_toL2_toBessel_eq_velocitySignPivot hs₀.le N, hN, hsign] with v hv hNv hUv
    rw [hUv]
    apply Complex.ofReal_injective
    rw [← hv, hNv]
    congr 1
    rw [mul_min_of_nonneg (F v) 0 (Real.rpow_nonneg (bracket_pos v).le _), mul_zero]
    rw [show bracket v ^ r * F v = A U v from hF v]
  exact hN' ▸ hle

end KineticTheory.Boltzmann.AMSY
