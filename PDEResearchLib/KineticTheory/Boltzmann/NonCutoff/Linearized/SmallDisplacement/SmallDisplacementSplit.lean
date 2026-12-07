import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementFrequency

/-! # Loss and gain decomposition of the model quadratic form

The small-displacement form splits into its loss-frequency diagonal and three pairings, and the
diagonal is comparable to the unweighted L² square after conjugation (Mouhot–Strain (2007), §4).
The kernel-general splitting is `linearizedEnergy_split_of_symmetries`.
-/

open MeasureTheory Metric Filter PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The incoming diagonal term is multiplication by the model loss frequency. -/
theorem lintegral_smallDisplacement_incoming_sq (q θ₀ : ℝ)
    {g : Vel d → ℝ} (hg : Measurable g) :
    (∫⁻ x : Z, ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2)
      ∂smallDisplacementMeasure q θ₀) =
    ∫⁻ v, smallDisplacementFrequency q θ₀ v * ENNReal.ofReal (g v ^ 2) :=
  lintegral_collision_incoming_sq_withDensity (measurable_smallDisplacementDensity q θ₀) hg

set_option maxHeartbeats 1000000 in
/-- The model energy is the loss-frequency quadratic term plus the incoming cross term
minus the two outgoing gain terms. A finite incoming diagonal suffices for the decomposition. -/
theorem smallDisplacementDirichletForm_split (q θ₀ : ℝ)
    {g : Vel d → ℝ} (hg : Measurable g)
    (hfin : (∫⁻ v, smallDisplacementFrequency q θ₀ v * ENNReal.ofReal (g v ^ 2)) ≠ ⊤) :
    (smallDisplacementDirichletForm q θ₀ g).toReal =
      (∫⁻ v, smallDisplacementFrequency q θ₀ v * ENNReal.ofReal (g v ^ 2)).toReal +
      (∫ x : Z, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).1.swap ∂smallDisplacementMeasure q θ₀) -
      (∫ x : Z, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).2 ∂smallDisplacementMeasure q θ₀) -
      (∫ x : Z, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).2.swap ∂smallDisplacementMeasure q θ₀) := by
  let μ := smallDisplacementMeasure (d := d) q θ₀
  let a (x : Z) := perturbationTest g (collisionPair x).1
  have ha : Measurable a := (measurable_perturbationTest hg).comp
    (measurable_fst.comp continuous_collisionPair.measurable)
  have haI : Integrable (fun x => a x ^ 2) μ := by
    refine ⟨(ha.pow_const _).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (a _))]
    rw [show (∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ) = _ from
      lintegral_smallDisplacement_incoming_sq q θ₀ hg]
    exact lt_top_iff_ne_top.2 hfin
  rw [smallDisplacementDirichletForm, linearizedEnergy_split_of_symmetries
    (map_smallDisplacementCollisionPair_eq q θ₀)
    (measurePreserving_exchangeParticleLabels q θ₀) hg haI]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (a x))
    haI.aestronglyMeasurable, lintegral_smallDisplacement_incoming_sq q θ₀ hg]

/-- After conjugating the model form, the diagonal is bounded above and below
by multiples of the unweighted L² square. -/
theorem exists_smallDisplacement_diagonal_bounds (hd : 2 ≤ d) (γ α : ℝ)
    (hγ : -(d : ℝ) < γ) (hα : 0 ≤ α) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ u : Vel d → ℝ, Measurable u →
      c * (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≤
        (∫⁻ v, smallDisplacementFrequency (γ + α + (d : ℝ) - 1) θ₀ v *
          ENNReal.ofReal (removeVelocityWeight (γ + α) u v ^ 2)) ∧
      (∫⁻ v, smallDisplacementFrequency (γ + α + (d : ℝ) - 1) θ₀ v *
          ENNReal.ofReal (removeVelocityWeight (γ + α) u v ^ 2)) ≤
        C * (∫⁻ v, ENNReal.ofReal (u v ^ 2)) := by
  let q := γ + α + (d : ℝ) - 1
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : -(d : ℝ) < q := by dsimp [q]; linarith
  have hp : q - ((d - 1 : ℕ) : ℝ) = γ + α := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    dsimp [q]
    ring
  obtain ⟨c, hc, hct, hlo⟩ := exists_smallDisplacementFrequency_ge_weight hd γ α hθ₀
  obtain ⟨C, hCt, hhi⟩ := exists_smallDisplacementFrequency_le hd hq θ₀
  refine ⟨c, C, hc, hct, hCt, fun u hu => ?_⟩
  have hu₂ : Measurable (fun v => ENNReal.ofReal (u v ^ 2)) :=
    (hu.pow_const _).ennreal_ofReal
  constructor
  · rw [← lintegral_const_mul _ hu₂]
    apply lintegral_mono
    intro v
    have h := mul_le_mul_left (hlo v) (ENNReal.ofReal (removeVelocityWeight (γ + α) u v ^ 2))
    rw [mul_assoc, ofReal_sq_removeVelocityWeight] at h
    exact h
  · rw [← lintegral_const_mul _ hu₂]
    apply lintegral_mono
    intro v
    have h := mul_le_mul_left (hhi v) (ENNReal.ofReal (removeVelocityWeight (γ + α) u v ^ 2))
    rw [hp, mul_assoc, ofReal_sq_removeVelocityWeight] at h
    exact h

end KineticTheory.Boltzmann
