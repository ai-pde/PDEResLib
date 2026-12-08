import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Linearized.LinearizedMacroNull
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.SpatialMomentBounds
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.WeakMomentDerivative

/-!
# The microscopic linearized term in the weak moment system

This file provides the Schwartz representations of the macroscopic projection `P` and of `μ^{1/2}`
used in the moment equations, and shows that the sum of the linearized velocity forms depends only
on the microscopic component `g − P g` for inputs in the collision graph.

## Main results

* `macroProjectionSchwartz`, `macroProjectionSchwartz_apply`: `P` as a finite Schwartz synthesis.
* `maxwellianHalf`, `maxwellianHalf_apply`: `μ^{1/2}` as a Schwartz test.
* `IsPowerLawNonCutoff.collisionForm_linearized_eq_micro`: the linearized forms see only `g₂`.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "M" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The macroscopic velocity projection is a finite sum of fixed
Schwartz profiles. -/
def macroProjectionSchwartz (f : V → ℝ) : S :=
  ∑ i : HydroIdx 3, (∫ v, f v * macroBasis 0 1 i v) • macroBasisSchwartz i

/-- The Schwartz synthesis equals the velocity projection pointwise. -/
theorem macroProjectionSchwartz_apply (f : V → ℝ) :
    (macroProjectionSchwartz f : V → ℝ) = macroProj 0 1 f := by
  funext v
  simp [macroProjectionSchwartz, macroProj, macroBasisSchwartz_apply, smul_eq_mul]

/-- The square root Maxwellian as a Schwartz velocity test. -/
def maxwellianHalf : S := macroMomentSchwartz MacroMomentIdx.constant

/-- The Schwartz representative is the positive square root of the Maxwellian. -/
theorem maxwellianHalf_apply : (maxwellianHalf : V → ℝ) = M := by
  funext v
  rw [maxwellianHalf, macroMomentSchwartz_apply, Real.sqrt_eq_rpow]
  simp [MacroMomentIdx.constant, macroMomentPolynomial]

/-- The sum of the velocity linearized forms depends only on the
microscopic component for inputs in the collision graph. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.collisionForm_linearized_eq_micro
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f : V → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hfD : nonIsotropicEnergy K f ≠ ⊤) (ψ : S) :
    let g := f - macroProj 0 1 f
    collisionForm K M f ψ + collisionForm K f M ψ =
      collisionForm K M g ψ + collisionForm K g M ψ := by
  intro g
  let q := macroProjectionSchwartz f
  let m := maxwellianHalf
  have hq : (q : V → ℝ) = macroProj 0 1 f := macroProjectionSchwartz_apply f
  have hm : (m : V → ℝ) = M := maxwellianHalf_apply
  obtain ⟨C, hC, hD⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hfin (p : S) : nonIsotropicEnergy K p ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hD p)
  have h₁ := hK.collisionForm_sub_eq hγ m.continuous.measurable hf ψ.continuous.measurable
    m.continuous.measurable q.continuous.measurable ψ.continuous.measurable
    (m.memLp 2 volume) hf₂ (ψ.memLp 2 volume) (m.memLp 2 volume) (q.memLp 2 volume)
    (ψ.memLp 2 volume) (hfin m) hfD (hfin ψ) (hfin m) (hfin q) (hfin ψ)
  have h₂ := hK.collisionForm_sub_eq hγ hf m.continuous.measurable ψ.continuous.measurable
    q.continuous.measurable m.continuous.measurable ψ.continuous.measurable
    hf₂ (m.memLp 2 volume) (ψ.memLp 2 volume) (q.memLp 2 volume) (m.memLp 2 volume)
    (ψ.memLp 2 volume) hfD (hfin m) (hfin ψ) (hfin q) (hfin m) (hfin ψ)
  have hZ (p : S) : collisionForm K 0 p ψ = 0 ∧ collisionForm K p 0 ψ = 0 := by
    obtain ⟨h₁, h₂, _⟩ := hK.collisionForm_smul hγ 0 p.continuous.measurable
      p.continuous.measurable ψ.continuous.measurable (p.memLp 2 volume) (p.memLp 2 volume)
      (ψ.memLp 2 volume) (hfin p) (hfin p) (hfin ψ)
    simpa only [zero_smul, zero_mul] using And.intro h₁ h₂
  have hz₁ : collisionForm K m q 0 = 0 := by
    have h := (hK.collisionForm_smul hγ 0 m.continuous.measurable q.continuous.measurable
      ψ.continuous.measurable (m.memLp 2 volume) (q.memLp 2 volume) (ψ.memLp 2 volume)
      (hfin m) (hfin q) (hfin ψ)).2.2
    simpa only [zero_smul, zero_mul] using h
  have hz₂ : collisionForm K q m 0 = 0 := by
    have h := (hK.collisionForm_smul hγ 0 q.continuous.measurable m.continuous.measurable
      ψ.continuous.measurable (q.memLp 2 volume) (m.memLp 2 volume) (ψ.memLp 2 volume)
      (hfin q) (hfin m) (hfin ψ)).2.2
    simpa only [zero_smul, zero_mul] using h
  have hf₀ : collisionForm K 0 f ψ = 0 := by
    have h := (hK.collisionForm_smul hγ 0 m.continuous.measurable hf ψ.continuous.measurable
      (m.memLp 2 volume) hf₂ (ψ.memLp 2 volume) (hfin m) hfD (hfin ψ)).1
    simpa only [zero_smul, zero_mul] using h
  simp only [sub_self, hf₀, hz₁, zero_add, add_zero] at h₁
  simp only [sub_self, (hZ q).2, hz₂, add_zero] at h₂
  have hnull := hK.collisionForm_linearized_macro_eq_zero q ψ hq
  rw [← hm]
  change collisionForm K m f ψ + collisionForm K f m ψ =
    collisionForm K m (f - macroProj 0 1 f) ψ +
      collisionForm K (f - macroProj 0 1 f) m ψ
  rw [← hm] at hnull
  rw [← hq]
  linarith only [h₁, h₂, hnull]

end KineticTheory.Boltzmann.AMUXY.JFA
