import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationDiagonalCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationPhaseCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationPhaseEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenBackgroundFields

/-! # The lower-weight collision inequality for the difference equation -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- Assume `x = x'`, `y = y'`, and `r + a * x ^ 2 + b * z ^ 2 ≤ c * y ^ 2`. Then `r + a * x' ^ 2 +
b * z ^ 2` is bounded above by `c * y' ^ 2`. -/
private theorem diagonal_energy_congr {a b c r x y z x' y' : ℝ}
    (hx : x = x') (hy : y = y') (h : r + a * x ^ 2 + b * z ^ 2 ≤ c * y ^ 2) :
    r + a * x' ^ 2 + b * z ^ 2 ≤ c * y' ^ 2 := by
  subst x' y'
  exact h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sufficiently small background gives a phase-space coercivity estimate from the weighted
velocity diagonal inequality. -/
theorem exists_phaseVelocityCoercivity_of_small_background {K : CollisionKernel 3}
    {s γ k w : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ)
    (hw : 3 / 2 + (3 + γ + 2 * s) < w) (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let d := w + γ / 2
    let e := d + 2 * s
    let hde : d ≤ e := by dsimp [e]; linarith
    let hwe : w ≤ e := by dsimp [d, e]; linarith
    let D := (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    let Z := (realVelocityInclusion (t := s) (v := e) (w := d) hs₀.le hde).compLpL 2 μ
    let Y := (realVelocityInclusion (t := s) (v := e) (w := w) hs₀.le hwe).compLpL 2 μ
    let G := lowerBackgroundComponent (s := 0) hbg
    let M := maxwellianState 0 m₀ k
    ∃ ε > (0 : ℝ), ∃ b ≥ (0 : ℝ),
      ∀ (g : WeightedJet 0 m₀ k) (U : Lp (Hᵣ s e) 2 μ),
        g.IsReal → g.HasNonnegativeDensity → lowerBackgroundBound 0 hbg * ‖g‖ ≤ ε →
        integrateVelocityForm μ Q.Q.pairing (G (g + M)) U (D U) +
          (Q.α / 2) * ‖Z U‖ ^ 2 + Q.β * ‖D U‖ ^ 2 ≤ b * ‖Y U‖ ^ 2 := by
  intro d e hde hwe D Z Y G M
  have hDiag := exists_phaseVelocityCoercivity_integral (w := w) hs₀ hs hγ hw Q
  dsimp only at hDiag
  obtain ⟨ε, hε, b, hb, hdiag⟩ := hDiag
  refine ⟨ε, hε, b, hb, fun g U hg hpg hsmall => ?_⟩
  have hFull := lowerBackground_full_fields (m₀ := m₀) (k := k) (d := d) hbg (g := g) hg hpg
  dsimp only at hFull
  obtain ⟨hG, hPos⟩ := hFull
  have hSmall : ∀ᵐ x ∂μ, ‖G g x‖ ≤ ε := by
    have h : ∀ᵐ x ∂μ, ‖G g x‖ₑ ≤ eLpNormEssSup (⇑(G g)) μ := ae_le_eLpNormEssSup
    filter_upwards [h] with x hx
    have h : ‖G g x‖ ≤ ‖G g‖ := by
      simpa only [Lp.norm_def, eLpNorm_exponent_top, toReal_enorm] using
        ENNReal.toReal_mono (Lp.memLp (G g)).eLpNorm_ne_top hx
    exact h.trans ((lowerBackgroundComponent_norm_le hbg g).trans hsmall)
  exact hdiag (G g) (G (g + M)) U hG hSmall hPos

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The collision part of (7.21), with (7.22) absorbed by Young's inequality.
The previous difference supplies the two lower norms in the forcing. -/
theorem exists_frozenDifference_collision_energy {K : CollisionKernel 3}
    {s γ k w : ℝ} {B₀ m₀ : ℝ≥0} (hK : HasAngularTailBound K s B₀) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < w)
    (hweight : (24 : ℝ) ≤ w - (3 + γ) / 2)
    (hbg : w + γ / 2 ≤ k - 2 * (m₀ : ℝ))
    (he : w + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ))
    (Q : WeightedL2DiagonalCoercivity K s γ w hs₀.le hγ.le) :
    let d := w + γ / 2
    let e := d + 2 * s
    let hwd : w ≤ d := by dsimp [d]; linarith
    let hde : d ≤ e := by dsimp [e]; linarith
    let htop := (commonWeight_le m₀ (k + γ / 2) none)
    let G := lowerBackgroundComponent (s := 0) hbg
    let J := lowerPhaseEnergyComponent (s := s) (he.trans htop)
    let D := (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    let I := (realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl).compLpL 2 μ
    let H := phaseSignGelfandBetween μ hs₀.le hwd
    let R := lowerBackgroundBound s he
    let S := lowerBackgroundBound 0 (hwd.trans hbg)
    let α := Q.α / 2
    let β := Q.β
    let C := integrateVelocityForm μ Q.Q.pairing
    let M := maxwellianState 0 m₀ k
    let M₁ := maxwellianState s m₀ (k + γ / 2)
    ∃ ε > (0 : ℝ), ∃ b ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ (g p f : WeightedJet 0 m₀ k) (P F U : WeightedJet s m₀ (k + γ / 2)),
        g.IsReal → g.HasNonnegativeDensity → lowerBackgroundBound 0 hbg * ‖g‖ ≤ ε →
        p.IsReal → P.IsReal → p.SameTopCoeffs P →
        f.IsReal → F.IsReal → f.SameTopCoeffs F →
        let u := D (J U)
        let v := D (J P)
        let m := R * ‖F‖
        let n := S * ‖f‖
        (C (G (g + M)) (J U) + C (G p) (J F) + C (G p) (J M₁)) u +
            (α / 2 * ‖I u‖ ^ 2 + β / 2 * ‖u‖ ^ 2) ≤
          b * ‖H.ι u‖ ^ 2 +
            (α / 256 * ‖I v‖ ^ 2 + (A + B * m ^ 2) * ‖H.ι v‖ ^ 2 + B * n ^ 2 * ‖v‖ ^ 2) := by
  intro d e hwd hde htop G J D I H R S α β C M M₁
  have hw' : 3 / 2 + (3 + γ + 2 * s) < w :=
    (add_le_add (le_refl _) (le_max_right _ _)).trans_lt hw
  have hDiag := exists_phaseVelocityCoercivity_of_small_background hs₀ hs hγ hw' hbg Q
  have hα : 0 < α := div_pos Q.velocity_pos (by norm_num)
  have hαeq : α = angularCosineLoss K 2 / 32 := by dsimp [α]; rw [Q.velocity_eq]; ring
  have hSource := exists_iteration_phase_source_bound hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight
    Q.Q hα hαeq
  have hMixed := exists_iteration_phase_mixed_collision_bound hK hfwd hk hkin hs₀ hs hγ hγ₁ hw Q.Q
  dsimp only at hDiag hSource hMixed
  obtain ⟨ε, hε, b, hb, hdiag⟩ := hDiag
  obtain ⟨A, hA, hsource⟩ := hSource
  obtain ⟨A₁, hA₁, hmixed⟩ := hMixed
  refine ⟨ε, hε, b, hb, A, hA, A₁ ^ 2 / β, div_nonneg (sq_nonneg _) Q.fractional_pos.le, ?_⟩
  intro g p f P F U hg hpg hsmall hp hP hpP hf hF hfF u v m n
  have hd := hdiag g (J U) hg hpg hsmall
  have hRel : ∀ᵐ x ∂μ, G p x = realVelocityInclusion hs₀.le le_rfl (v x) := by
    have hEq : v = lowerPhaseEnergyComponent (hde.trans (he.trans htop)) P :=
      lowerPhaseEnergyComponent_weight_comp hde (he.trans htop) P hP
    rw [hEq]
    exact ae_lowerBackgroundComponent_eq_inclusion hs₀.le hbg _ hp hP hpP
  have hM₁ := ae_lowerPhaseEnergyComponent_maxwellian (s := s) (he.trans htop)
  have hSrc := hsource (G p) v u (J M₁) hRel hM₁
  have hOne : F.SameTopCoeffs F := fun _ => rfl
  have hUpper := ae_norm_lowerPhaseEnergyComponent_le le_rfl le_rfl he (he.trans htop) hF hF hOne
  have hAgain : ∀ᵐ x ∂μ, ‖J F x‖ ≤ m := by
    filter_upwards [hUpper] with x hx
    have heq : spatialCollisionWeakInclusion (s := s) (t := s) (w := e) (v := e)
        le_rfl le_rfl (J F x).val = (J F x).val :=
      WeightedBesselPotentialSpace.toDistribution_injective
        (toDistribution_spatialCollisionWeakInclusion le_rfl le_rfl _)
    rw [heq] at hx
    exact hx
  have hLow := ae_norm_lowerPhaseEnergyComponent_le hs₀.le (hwd.trans hde) (hwd.trans hbg)
    (he.trans htop) hf hF hfF
  have hR : 0 < R := lowerBackgroundBound_pos s he
  have hS : 0 < S := lowerBackgroundBound_pos 0 (hwd.trans hbg)
  have hMxd := (le_abs_self _).trans (hmixed (G p) v (J F) u hRel m n
    (by dsimp [m]; positivity) (by dsimp [n]; positivity) hAgain hLow)
  have hzu :
      (realVelocityInclusion (t := s) (v := e) (w := d) hs₀.le hde).compLpL 2 μ (J U) = I u :=
    (realVelocityInclusion_compLpL_comp hs₀.le le_rfl le_rfl hde (J U)).symm
  have hyu :
      ‖(realVelocityInclusion (t := s) (v := e) (w := w) hs₀.le
        (hwd.trans hde)).compLpL 2 μ (J U)‖ = ‖H.ι u‖ := by
    rw [← realVelocityInclusion_compLpL_comp hs₀.le le_rfl hwd hde (J U)]
    exact (norm_phaseSignGelfandBetween_ι hs₀.le hwd u).symm
  have hyv := (norm_phaseSignGelfandBetween_ι hs₀.le hwd v).symm
  have hd' : C (G (g + M)) (J U) u + α * ‖I u‖ ^ 2 + β * ‖u‖ ^ 2 ≤ b * ‖H.ι u‖ ^ 2 :=
    diagonal_energy_congr (congrArg norm hzu) hyu hd
  have hSrc' : C (G p) (J M₁) u ≤
      α / 2 * ‖I u‖ ^ 2 + α / 256 * ‖I v‖ ^ 2 + A * ‖H.ι v‖ ^ 2 :=
    hSrc.trans_eq (congrArg (fun x => α / 2 * ‖I u‖ ^ 2 + α / 256 * ‖I v‖ ^ 2 + A * x ^ 2) hyv)
  have hMxd' : C (G p) (J F) u ≤ A₁ * (m * ‖H.ι v‖ + n * ‖v‖) * ‖u‖ :=
    hMxd.trans_eq (congrArg (fun x => A₁ * (m * x + n * ‖v‖) * ‖u‖) hyv)
  have hY := difference_collision_young (α := α) (A := A) (C := A₁) (a := ‖I v‖)
    (b := ‖v‖) (p := ‖H.ι v‖) (q := ‖u‖) (x := ‖I u‖) (m := m) (n := n) Q.fractional_pos
  simp only [ContinuousLinearMap.add_apply]
  change C (G (g + M)) (J U) u + C (G p) (J F) u + C (G p) (J M₁) u +
    (α / 2 * ‖I u‖ ^ 2 + β / 2 * ‖u‖ ^ 2) ≤ _
  linarith only [hd', hSrc', hMxd', hY]

end KineticTheory.Boltzmann.AMSY
