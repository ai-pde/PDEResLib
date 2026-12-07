import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialUniqueness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseSignedTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationCollisionEnergy

/-! # Applying the lower-weight time derivative to uniqueness for (S1) -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)

set_option maxHeartbeats 975000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous difference in (S1) retains the Maxwellian term
`Q(p, μ)`. Its diagonal is controlled by the collision dissipation
at the lower velocity weight. -/
theorem exists_polynomialDifference_collision_diagonal {K : CollisionKernel 3}
    {s γ k w : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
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
    let G := lowerBackgroundComponent (s := 0) hbg
    let J := lowerPhaseEnergyComponent (s := s)
      (he.trans (commonWeight_le m₀ (k + γ / 2) none))
    let D := (realVelocityInclusion (s := s) le_rfl hde).compLpL 2 μ
    let H := phaseSignGelfandBetween μ hs₀.le hwd
    let C := integrateVelocityForm μ Q.Q.pairing
    let M := maxwellianState 0 m₀ k
    let M₁ := maxwellianState s m₀ (k + γ / 2)
    ∃ ε > (0 : ℝ), ∃ b ≥ (0 : ℝ),
      ∀ (g p : WeightedJet 0 m₀ k) (P : WeightedJet s m₀ (k + γ / 2)),
        g.IsReal → g.HasNonnegativeDensity → lowerBackgroundBound 0 hbg * ‖g‖ ≤ ε →
        p.IsReal → P.IsReal → p.SameTopCoeffs P →
        let u := D (J P)
        (C (G (g + M)) (J P) + C (G p) (J M₁)) u ≤ b * ‖H.ι u‖ ^ 2 := by
  intro d e hwd hde G J D H C M M₁
  let α := Q.α / 2
  have hα : 0 < α := div_pos Q.velocity_pos (by norm_num)
  have hαeq : α = angularCosineLoss K 2 / 32 := by dsimp [α]; rw [Q.velocity_eq]; ring
  have hw' : 3 / 2 + (3 + γ + 2 * s) < w :=
    (add_le_add (le_refl _) (le_max_right _ _)).trans_lt hw
  have hCoercivity := @exists_phaseVelocityCoercivity_of_small_background K s γ k w m₀
    hs₀ hs hγ hw' hbg Q
  dsimp only at hCoercivity
  obtain ⟨ε, hε, b, hb, hc⟩ := hCoercivity
  have hSource := @exists_iteration_phase_source_bound K s γ w α B
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight Q.Q hα hαeq
  dsimp only at hSource
  obtain ⟨A, hA, hsource⟩ := hSource
  refine ⟨ε, hε, b + A, add_nonneg hb hA, ?_⟩
  intro g p P hg hp hgε hr hP hpP u
  let I := (realVelocityInclusion (t := s) (v := d) (w := d) hs₀.le le_rfl).compLpL 2 μ
  let Y := (realVelocityInclusion (t := s) (v := d) (w := w) hs₀.le hwd).compLpL 2 μ
  let htop := commonWeight_le m₀ (k + γ / 2) none
  have hRel : ∀ᵐ x ∂μ, G p x = realVelocityInclusion hs₀.le le_rfl (u x) := by
    have hEq : u = lowerPhaseEnergyComponent (hde.trans (he.trans htop)) P :=
      lowerPhaseEnergyComponent_weight_comp hde (he.trans htop) P hP
    rw [hEq]
    exact ae_lowerBackgroundComponent_eq_inclusion hs₀.le hbg _ hr hP hpP
  have hM₁ := ae_lowerPhaseEnergyComponent_maxwellian (s := s) (he.trans htop)
  have hSrc := hsource (G p) u u (J M₁) hRel hM₁
  have hMain := hc g (J P) hg hp hgε
  have hz₀ := realVelocityInclusion_compLpL_comp hs₀.le le_rfl le_rfl hde (J P)
  have hy₀ := realVelocityInclusion_compLpL_comp hs₀.le le_rfl hwd hde (J P)
  have hy : ‖Y u‖ = ‖H.ι u‖ := (norm_phaseSignGelfandBetween_ι hs₀.le hwd u).symm
  let a := ‖I u‖ ^ 2
  let r := ‖H.ι u‖ ^ 2
  let c := ‖u‖ ^ 2
  let X := C (G (g + M)) (J P) u
  let Z := C (G p) (J M₁) u
  have hL : X + α * a + Q.β * c ≤ b * r := by
    have hdL := congrArg (fun x => X + α * x ^ 2 + Q.β * c) (congrArg norm hz₀)
    have hdR := congrArg (fun x => b * x ^ 2) ((congrArg norm hy₀.symm).trans hy)
    exact hdL.le.trans (hMain.trans_eq hdR)
  have hR : Z ≤ α / 2 * a + α / 256 * a + A * r := by
    exact hSrc.trans_eq (congrArg (fun x => α / 2 * a + α / 256 * a + A * x ^ 2) hy)
  have hαa : 0 ≤ α * a := mul_nonneg hα.le (sq_nonneg _)
  have hβc : 0 ≤ Q.β * c := mul_nonneg Q.fractional_pos.le (sq_nonneg _)
  change X + Z ≤ (b + A) * r
  rw [add_mul]
  linarith only [hL, hR, hαa, hβc]

end KineticTheory.Boltzmann.AMSY
