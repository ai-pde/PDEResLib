import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignedTestPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.NonNegativity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # The real phase-space pivot for the signed velocity test -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure V)`. -/
local notation "L" => Lp ℝ 2 (volume : Measure V)
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

set_option maxHeartbeats 550000 in
/-- If `0 < s` and `s < 1`, then `(phaseSignGelfand μ hs₀.le).ι (phaseNegativePart hs₀ hs u)`
equals `fiberNegativePartL2 ((phaseSignGelfand μ hs₀.le).ι u)`. -/
theorem phaseSignGelfand_negativePart {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w : ℝ} (hs₀ : 0 < s) (hs : s < 1) (u : Lp (Hᵣ s w) 2 μ) :
    (phaseSignGelfand μ hs₀.le).ι (phaseNegativePart hs₀ hs u) =
      fiberNegativePartL2 ((phaseSignGelfand μ hs₀.le).ι u) := by
  let A := velocitySignPivot s w hs₀.le
  let T := A.compLpL 2 μ
  let N := phaseNegativePart hs₀ hs u
  change T N = fiberNegativePartL2 (T u)
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL N, A.coeFn_compLpL u, coeFn_phaseNegativePart hs₀ hs u,
    coeFn_fiberNegativePartL2 (T u)] with x hN hu hN' hf
  change T N x = fiberNegativePartL2 (T u) x
  exact hN.trans ((congrArg A hN').trans
    ((velocitySignPivot_negativePart hs₀ hs (u x)).trans
      ((congrArg signedNegativePartL2 hu.symm).trans hf.symm)))

set_option maxHeartbeats 550000 in
/-- The signed velocity test propagates positivity in the full phase-space pivot. -/
theorem phaseSignGelfand_ae_nonnegative {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s w T : ℝ} (hs₀ : 0 < s) (hs : s < 1) (hT : 0 < T)
    {u : ℝ → Lp (Hᵣ s w) 2 μ} {F : ℝ → StrongDual ℝ (Lp (Hᵣ s w) 2 μ)}
    (hW : (phaseSignGelfand μ hs₀.le).MemW 0 T 2 2 u F)
    (hinit : ∀ᵐ x ∂μ, ∀ᵐ v ∂volume,
      0 ≤ (phaseSignGelfand μ hs₀.le).continuousRep 0 T u 0 x v)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T) (hb₀ : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (henergy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      F t (phaseNegativePart hs₀ hs (u t)) ≤
        b t * fiberNegativePartEnergy ((phaseSignGelfand μ hs₀.le).ι (u t))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂μ, ∀ᵐ v ∂volume,
      0 ≤ (phaseSignGelfand μ hs₀.le).ι (u t) x v := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_phaseNegativePart_le (μ := μ) (w := w) hs₀ hs
  exact ae_nonnegative_of_negative_part_energy (μ := μ) (ν := (volume : Measure V))
    (G := phaseSignGelfand (w := w) μ hs₀.le) hT hW (phaseNegativePart hs₀ hs)
    (continuous_phaseNegativePart hs₀ hs) hC hbound (phaseSignGelfand_negativePart hs₀ hs)
    hinit hb hb₀ henergy

end KineticTheory.Boltzmann.AMSY
