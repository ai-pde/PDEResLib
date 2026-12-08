import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroTensorConvergence
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentDissipation

/-! # Tensor formulas for a weighted phase collision graph coordinate

A graph coordinate whose energy component is a finite tensor expansion `∑ᵢ cᵢ(x) ψᵢ(v)`, with
Schwartz profiles `ψᵢ`, has explicit energy and collision coordinates. Both are the corresponding
sums of `macroTensorLp`. This is used to approximate the weighted macroscopic part in the graph norm
(`MacroApproximation.lean`).

## Main results

* `IsPowerLawNonCutoff.macroTensorLp_collision_ae`: the collision coordinate of `c ⊗ ψ`.
* `macroTensorLp_scalar_ae`: the energy coordinate of `c ⊗ ψ`.
* `IsPowerLawNonCutoff.macroTensor_component_eq`: both coordinates of a stored component with a
  finite tensor expansion.

## Implementation notes

The collision coordinate of a velocity profile `ψ` is taken from the velocity dissipation graph
(`schwartzToVelocityDissipation`). Its tensor with a spatial coefficient is the phase collision
vector of `c(x) ψ(v)` (`macroTensorLp_collision_ae`).
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "I" => PhaseDerivativeIndex
local notation "Z" => Lp ℝ 2 (volume : Measure V)

/-- The tensor of a spatial coefficient `c` with the velocity collision coordinate of `ψ` is the
phase collision vector of `c(x) ψ(v)`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.macroTensorLp_collision_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (c : Z) (ψ : S) :
    ⇑(macroTensorLp c (hK.schwartzToVelocityDissipation ψ).val.snd)
      =ᵐ[phaseCollisionMeasure K] phaseCollisionVector (fun z => c z.1 * ψ z.2) := by
  have hRaw : ⇑(hK.schwartzToVelocityDissipation ψ).val.snd =ᵐ[K.collisionMeasure]
      velocityCollisionVector (ψ.toLp 2 volume) :=
    (hK.schwartzToVelocityDissipation ψ).property
  have hψ := hRaw.trans (velocityCollisionVector_congr_ae K (ψ.coeFn_toLp 2 volume))
  have hψ' := Measure.quasiMeasurePreserving_snd (μ :=  (volume : Measure V))
    (ν :=  K.collisionMeasure)
  refine (macroTensorLp_ae c _).trans ?_
  filter_upwards [hψ'.ae_eq hψ] with y hy
  rw [phaseCollisionVector_tensor]
  change ((hK.schwartzToVelocityDissipation ψ).val.snd : _ → _) y.2 =
    velocityCollisionVector ψ y.2 at hy
  exact congrArg (c y.1 • ·) hy

/-- The tensor of `c` with the `L²` class of `ψ` is a.e. the function `c(x) ψ(v)`. -/
theorem macroTensorLp_scalar_ae (c : Z) (ψ : S) :
    ⇑(macroTensorLp c (ψ.toLp 2 volume)) =ᵐ[volume] fun z : Phase => c z.1 * ψ z.2 := by
  have hψ := Measure.quasiMeasurePreserving_snd (μ :=  (volume : Measure V))
    (ν :=  (volume : Measure V))
  refine (macroTensorLp_ae c _).trans ?_
  filter_upwards [hψ.ae_eq (ψ.coeFn_toLp 2 volume)] with z hz
  change ((ψ.toLp 2 volume : _) : V → ℝ) z.2 = ψ z.2 at hz
  rw [hz, smul_eq_mul]

/-- A finite tensor expansion of a stored component supplies both its energy coordinate and its
collision increments, as sums of `macroTensorLp`. The collision increments are linear, act only in
velocity, and so factor through the tensor (`phaseCollisionVector_tensor`,
`phaseCollisionVector_sum`). -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.macroTensor_component_eq
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {J : PhaseDerivativeSet 3 3} {p : PhaseWeight 3 3}
    (u : PhaseDissipationSpace K J p) (a : I J) (c : HydroIdx 3 → Z) (ψ : HydroIdx 3 → S)
    (he : (u.toEnergy.components a : Phase → ℝ) =ᵐ[volume] fun z => ∑ i, c i z.1 * ψ i z.2) :
    u.toEnergy.components a = ∑ i, macroTensorLp (c i) ((ψ i).toLp 2 volume) ∧
      u.coordinates.snd a =
        ∑ i, macroTensorLp (c i) (hK.schwartzToVelocityDissipation (ψ i)).val.snd := by
  let f (i : HydroIdx 3) (z : Phase) := c i z.1 * ψ i z.2
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · refine he.trans ?_
    let v (i : HydroIdx 3) := macroTensorLp (c i) ((ψ i).toLp 2 volume)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ v,
      ae_all_iff.2 (fun i => macroTensorLp_scalar_ae (c i) (ψ i))] with z hz hs
    change _ = (∑ i, v i) z
    rw [hz, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hs i).symm
  · refine (u.ofGraph.property a).trans ((phaseCollisionVector_congr_ae K he).trans ?_)
    let v (i : HydroIdx 3) := macroTensorLp (c i) (hK.schwartzToVelocityDissipation (ψ i)).val.snd
    filter_upwards [Lp.coeFn_finsetSum Finset.univ v,
      ae_all_iff.2 (fun i => hK.macroTensorLp_collision_ae (c i) (ψ i))] with z hz hs
    change phaseCollisionVector (fun x => ∑ i, f i x) z = (∑ i, v i) z
    rw [phaseCollisionVector_sum, hz, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hs i).symm

end KineticTheory.Boltzmann.AMUXY.JFA
