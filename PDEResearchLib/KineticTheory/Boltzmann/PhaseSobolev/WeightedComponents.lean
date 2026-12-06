import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.WeakDerivatives
import Mathlib.MeasureTheory.Function.L2Space
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp

/-! # Weighted real square-integrable components of the phase graph -/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {dx dv : ℕ}

/-- Real square-integrable functions in the Cartesian phase variables. -/
abbrev PhaseL2 (dx dv : ℕ) := Lp ℝ 2 (volume : Measure (PhaseSpace dx dv))

/-- The reciprocal of a positive continuous velocity weight is continuous on phase space. -/
theorem continuous_inv_phaseWeight (w : ContinuousWeight (⊤ : Opens (Vel dv))) :
    Continuous (fun z : PhaseSpace dx dv => (w z.2)⁻¹) :=
  ((continuousOn_univ.mp (by simpa using w.continuousOn)).comp continuous_snd).inv₀
    (fun z => (w.pos z.2 (by simp)).ne')

/-- Recover the physical representative of a weighted component. -/
def unweightPhase (w : ContinuousWeight (⊤ : Opens (Vel dv))) (u : PhaseL2 dx dv)
    (z : PhaseSpace dx dv) : ℝ :=
  (w z.2)⁻¹ * u z

/-- Multiplication by the weight recovers the original component. -/
theorem weight_mul_unweightPhase (w : ContinuousWeight (⊤ : Opens (Vel dv)))
    (u : PhaseL2 dx dv) (z : PhaseSpace dx dv) : w z.2 * unweightPhase w u z = u z := by
  rw [unweightPhase, ← mul_assoc, mul_inv_cancel₀ (w.pos z.2 (by simp)).ne', one_mul]

/-- Weighted component representatives are locally integrable after unweighting. -/
theorem locallyIntegrableOn_unweightPhase (w : ContinuousWeight (⊤ : Opens (Vel dv)))
    (u : PhaseL2 dx dv) :
    LocallyIntegrableOn (unweightPhase w u) (Set.univ : Set (PhaseSpace dx dv)) volume := by
  have h : MemLp u 2 ((volume : Measure (PhaseSpace dx dv)).restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact Lp.memLp u
  have hl := locallyIntegrableOn_of_memLp_restrict
    (Ω := (⊤ : Opens (PhaseSpace dx dv))) h (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact hl.continuousOn_mul (continuous_inv_phaseWeight w).continuousOn
    isClosed_univ.isLocallyClosed

/-- A compact test divided by a velocity weight defines an `L²` pairing. -/
def weightedPhaseTest (w : ContinuousWeight (⊤ : Opens (Vel dv))) (ψ : PhaseSpace dx dv → ℝ)
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) : PhaseL2 dx dv :=
  ((hc.mul (continuous_inv_phaseWeight w)).memLp_of_hasCompactSupport hs.mul_right).toLp _

/-- The weighted `L²` pairing is the physical pairing with the unweighted component. -/
theorem inner_weightedPhaseTest (w : ContinuousWeight (⊤ : Opens (Vel dv)))
    (ψ : PhaseSpace dx dv → ℝ) (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (u : PhaseL2 dx dv) :
    ⟪weightedPhaseTest w ψ hc hs, u⟫_ℝ = ∫ z, ψ z * unweightPhase w u z := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have he : ⇑(weightedPhaseTest w ψ hc hs) =ᵐ[volume]
      fun z => ψ z * (w z.2)⁻¹ := MemLp.coeFn_toLp _
  filter_upwards [he] with z hz
  rw [Real.inner_apply, hz, unweightPhase, mul_assoc]

end KineticTheory
