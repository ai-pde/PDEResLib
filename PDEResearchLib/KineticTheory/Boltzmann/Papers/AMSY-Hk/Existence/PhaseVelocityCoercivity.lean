import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.ContinuousCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseSignPivot

/-! # Coercivity at the lower velocity weight in (7.15) and (7.21) -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology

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
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f
v) q volume)`. -/
local notation "n[" p "," q "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume)

/-- `n[w,2,fun v => (velocityRepresentative g.val v).re]` is bounded above by the norm of `g`. -/
private theorem norm_weighted_velocityRepresentative {w : ℝ} (g : Hᵣ 0 w) :
    n[w,2,fun v => (velocityRepresentative g.val v).re] ≤ ‖g‖ := by
  have h := (weightedVelocityReal w).le_opNorm g.val
  rw [Lp.norm_def, eLpNorm_congr_ae (ae_weightedVelocityReal w g.val)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (norm_weightedVelocityReal_le w)
    (norm_nonneg g.val)).trans_eq (one_mul _))

set_option maxHeartbeats 800000 in
/-- A small order-zero background at the shifted velocity weight yields
the diagonal energy estimate with uniform coefficients. The full
background enters the positivity premise through its weighted pivot. -/
theorem exists_phaseVelocityCoercivity {K : CollisionKernel 3} {s γ w : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ)
    (hw : 3 / 2 + (3 + γ + 2 * s) < w)
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let d := w + γ / 2
    let e := d + 2 * s
    let D := realVelocityInclusion (s := s) le_rfl (show d ≤ e by dsimp [e]; linarith)
    let Z := spatialCollisionWeakInclusion (s := 0) hs₀.le (show d ≤ e by dsimp [e]; linarith)
    let Y := spatialCollisionWeakInclusion (s := 0) hs₀.le
      (show w ≤ e by dsimp [d, e]; linarith)
    let M := J 0 d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    ∃ ε > (0 : ℝ), ∃ b ≥ (0 : ℝ), ∀ g : Hᵣ 0 d, ‖g‖ ≤ ε →
      (∀ᵐ v ∂volume, 0 ≤ velocitySignPivot 0 d le_rfl (M + g) v) →
      ∀ U : Hᵣ s e,
        (Q.Q.pairing (M + g) U (D U)).re + (Q.α / 2) * ‖Z U.val‖ ^ 2 +
          Q.β * ‖D U‖ ^ 2 ≤ b * ‖Y U.val‖ ^ 2 := by
  intro d e D Z Y M
  let p := 3 + γ + 2 * s
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hd : 3 / 2 + p < d := by dsimp [d, p]; linarith
  obtain ⟨A, hA, hmoment⟩ := exists_eLpNorm_weighted_one_le_two hd
  let C := A.toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  let ε := Q.δ / (2 * (C + 1))
  have hε : 0 < ε := div_pos Q.smallness_pos (by positivity)
  let L := (partnerAngularMoment K γ w).toReal * Q.L * (ε + 1)
  have hL : 0 ≤ L := by
    unfold L
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg Q.moment_nonneg) (by positivity)
  let b := Q.A * (1 + Q.L * (ε + 1)) + L ^ 2 / (2 * Q.α)
  have hα := Q.velocity_pos
  have hb : 0 ≤ b := by
    unfold b
    have := Q.error_pos
    have := Q.moment_nonneg
    positivity
  refine ⟨ε, hε, b, hb, fun g hg hpositive U => ?_⟩
  let G (v : V) := (velocityRepresentative g.val v).re
  let F (v : V) := stdMaxwellian 3 v + G v
  have hμ (v : V) : μ v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hGm : Measurable G :=
    Complex.continuous_re.measurable.comp (measurable_velocityRepresentative g.val)
  have hFm : Measurable F := by
    simp only [F, ← hμ]
    exact μ.continuous.measurable.add hGm
  have hgRep : (velocitySignPivot 0 d le_rfl g : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ d * G v := by
    have he : WeightedBesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 0 from le_rfl) g.val =
        g.val := WeightedBesselPotentialSpace.toDistribution_injective
      (WeightedBesselPotentialSpace.toDistribution_inclusion _ _)
    simpa only [G, he] using ae_velocitySignPivot_eq_weighted_velocityRepresentative le_rfl g
  have hF : (velocitySignPivot 0 d le_rfl (M + g) : V → ℝ) =ᵐ[volume]
      fun v => bracket v ^ d * F v := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (velocitySignPivot 0 d le_rfl M) (velocitySignPivot 0 d le_rfl g),
      ae_velocitySignPivot_of_schwartz (s := 0) (w := d) le_rfl μ, hgRep]
      with v ha hm hg'
    rw [ha, Pi.add_apply, show velocitySignPivot 0 d le_rfl M v = _ from hm, hg', hμ, ← mul_add]
  have hFn : ∀ᵐ v ∂volume, 0 ≤ F v := by
    filter_upwards [hF, hpositive] with v hv hn
    rw [hv] at hn
    exact nonneg_of_mul_nonneg_right hn (bracket_rpow_pos v d)
  have hF₂ : MemLp (fun v => bracket v ^ d * F v) 2 volume :=
    (Lp.memLp (velocitySignPivot 0 d le_rfl (M + g))).ae_eq hF
  have hRep : (BesselPotentialSpace.toL2 ℂ (show (0 : ℝ) ≤ 0 from le_rfl)
      (M + g : Hᵣ 0 d).val.toBessel : V → ℂ) =ᵐ[volume] fun v => (bracket v ^ d * F v : ℝ) :=
    (ae_toL2_toBessel_eq_velocitySignPivot le_rfl (M + g)).trans
      (hF.mono fun _ hv => congrArg Complex.ofReal hv)
  have hsub : (fun v => F v - stdMaxwellian 3 v) = G := by
    funext v
    dsimp [F]
    ring
  have hG : MemLp (fun v => bracket v ^ d * G v) 2 volume :=
    (Lp.memLp (weightedVelocityReal d g.val)).ae_eq (ae_weightedVelocityReal d g.val)
  have hnorm : n[d,2,G] ≤ ε := (norm_weighted_velocityRepresentative g).trans hg
  have hsmall : n[p,1,G] < Q.δ := by
    have hmoment' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hA hG.eLpNorm_ne_top) (hmoment hGm)
    rw [ENNReal.toReal_mul] at hmoment'
    calc
      _ ≤ C * ε := hmoment'.trans (mul_le_mul_of_nonneg_left hnorm hC)
      _ ≤ Q.δ / 2 := by
        have h := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) hε.le
        refine h.trans_eq ?_
        dsimp [ε]
        field_simp
      _ < Q.δ := by linarith [Q.smallness_pos]
  have hlow : n[w,2,G] ≤ ε := by
    have hdw : w ≤ d := by dsimp [d]; linarith
    exact (ENNReal.toReal_mono hG.eLpNorm_ne_top (weightedNorm_mono hdw 2 G)).trans hnorm
  have hclosure := mem_closure_admissible_collision_background le_rfl (show (0 : ℝ) < 1 by norm_num)
    hd (show w ≤ d by dsimp [d]; linarith) hFm hFn hF₂ g hRep
    (show n[p,1,fun v => F v - stdMaxwellian 3 v] < Q.δ by rwa [hsub])
    (show n[w,2,fun v => F v - stdMaxwellian 3 v] < ε + 1 by rw [hsub]; linarith)
    (show n[d,2,fun v => F v - stdMaxwellian 3 v] < ε + 1 by rw [hsub]; linarith)
  have hQ := Q.estimate U hclosure
  change (Q.Q.pairing (M + g) U (D U)).re + Q.α * ‖Z U.val‖ ^ 2 +
    Q.β * ‖D U‖ ^ 2 ≤ L * ‖Y U.val‖ * ‖Z U.val‖ +
      Q.A * (1 + Q.L * (ε + 1)) * ‖Y U.val‖ ^ 2 at hQ
  have hYoung : L * ‖Y U.val‖ * ‖Z U.val‖ ≤
      Q.α / 2 * ‖Z U.val‖ ^ 2 + L ^ 2 / (2 * Q.α) * ‖Y U.val‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * Q.α by positivity)).mp
    have he : 2 * Q.α * (L ^ 2 / (2 * Q.α) * ‖Y U.val‖ ^ 2) =
        L ^ 2 * ‖Y U.val‖ ^ 2 := by field_simp
    rw [mul_add, he]
    nlinarith only [sq_nonneg (Q.α * ‖Z U.val‖ - L * ‖Y U.val‖)]
  unfold b
  nlinarith only [hQ, hYoung]

end KineticTheory.Boltzmann.AMSY
