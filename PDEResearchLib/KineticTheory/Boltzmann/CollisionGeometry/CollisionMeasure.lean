import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Involution

/-! # Symmetries of the collision measure

The exchange of the two particle labels (with reversal of the scattering direction) preserves
every collision measure whose density is exchange symmetric, and the incoming-pair marginal of
a collision density is its angular integral. Used in Mouhot–Strain (2007), §4.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- Product of Lebesgue measure on the incoming velocity pair and surface measure on the
scattering sphere. -/
private abbrev collisionBaseMeasure (d : ℕ) : Measure ((Vel d × Vel d) × sphere (0 : Vel d) 1) :=
  ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)

/-- Exchange the incoming labels and reverse the scattering direction. -/
def exchangeParticleLabels : Z ≃ᵐ Z :=
  MeasurableEquiv.prodComm.prodCongr
    (sphereMeasurableEquiv (LinearIsometryEquiv.neg ℝ : Vel d ≃ₗᵢ[ℝ] Vel d))

/-- Exchanging incoming labels also exchanges outgoing labels. -/
theorem collisionPair_exchangeParticleLabels (x : Z) :
    collisionPair (exchangeParticleLabels x) =
      ((collisionPair x).1.swap, (collisionPair x).2.swap) := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  change ((vs, v), (postVel vs v (-(σ : Vel d)), postVelStar vs v (-(σ : Vel d)))) =
    ((vs, v), (postVelStar v vs σ, postVel v vs σ))
  simp only [postVel, postVelStar, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [norm_sub_rev vs v, add_comm vs v]

/-- Any measurable density invariant under simultaneous exchange of particle labels
gives a collision measure with the same symmetry. -/
theorem measurePreserving_exchangeParticleLabels_withDensity {w : Z → ℝ≥0∞}
    (hw : Measurable w) (hExchange : ∀ x, w (exchangeParticleLabels x) = w x) :
    MeasurePreserving (exchangeParticleLabels (d := d))
      (((volume.prod volume).prod (sphereMeasure d)).withDensity w)
      (((volume.prod volume).prod (sphereMeasure d)).withDensity w) := by
  let ν := collisionBaseMeasure d
  let e := exchangeParticleLabels (d := d)
  have he : MeasurePreserving e ν ν := Measure.measurePreserving_swap.prod
    (measurePreserving_sphereMeasurableEquiv (LinearIsometryEquiv.neg ℝ)
      (LinearIsometryEquiv.neg ℝ : Vel d ≃ₗᵢ[ℝ] Vel d).measurePreserving)
  refine ⟨e.measurable, ?_⟩
  apply Measure.ext
  intro A hA
  change ((ν.withDensity w).map e) A = (ν.withDensity w) A
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (hA.preimage e.measurable),
    withDensity_apply _ hA, ← lintegral_indicator (hA.preimage e.measurable),
    ← lintegral_indicator hA]
  rw [← he.lintegral_comp (hw.indicator hA)]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ A
  · rw [indicator_of_mem (show x ∈ e ⁻¹' A from hx), indicator_of_mem hx]
    exact (hExchange x).symm
  · rw [indicator_of_notMem (show x ∉ e ⁻¹' A from hx), indicator_of_notMem hx]

/-- The incoming pair marginal of a collision density is its angular integral. -/
theorem map_fst_collision_withDensity {W : Z → ℝ≥0∞} (hW : Measurable W) :
    (((volume.prod volume).prod (sphereMeasure d)).withDensity W).map Prod.fst =
      (volume.prod volume).withDensity (fun y =>
        ∫⁻ σ : sphere (0 : Vel d) 1, W (y, σ) ∂sphereMeasure d) := by
  apply Measure.ext
  intro A hA
  let ν : Measure (Vel d × Vel d) := volume.prod volume
  let ρ := sphereMeasure d
  let T (y : Vel d × Vel d) := ∫⁻ σ, W (y, σ) ∂ρ
  change (((ν.prod ρ).withDensity W).map Prod.fst) A = ν.withDensity T A
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (hA.preimage measurable_fst),
    withDensity_apply _ hA, ← lintegral_indicator (hA.preimage measurable_fst),
    ← lintegral_indicator hA,
    lintegral_prod _ (hW.indicator (hA.preimage measurable_fst)).aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ σ, (Prod.fst ⁻¹' A).indicator W (y, σ) ∂ρ) = A.indicator T y
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
    exact lintegral_congr fun σ => indicator_of_mem (show (y, σ) ∈ Prod.fst ⁻¹' A from hy) _
  · rw [indicator_of_notMem hy]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact Filter.Eventually.of_forall fun σ =>
      indicator_of_notMem (show (y, σ) ∉ Prod.fst ⁻¹' A from hy) _

end KineticTheory.Boltzmann
