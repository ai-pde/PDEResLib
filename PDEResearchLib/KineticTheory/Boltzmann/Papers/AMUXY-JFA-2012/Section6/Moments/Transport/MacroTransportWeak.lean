import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.TestIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.DualTests

/-!
# Weak macroscopic transport coefficients in (6.3)

The transport term of the moment equation for `g = g₁ + g₂` splits into the transport of the
macroscopic field, which gives the left sides of (6.3), and the weak transport of the microscopic
field, which is part of `l` in (6.4). This file proves the splitting in weak form, using the same
scalar spacetime test.

## Main results

* `weakMacroTransport`: the thirteen weak transport expressions of the macroscopic field.
* `weakMomentTransport_split_macroMicro`: the splitting.
-/

open MeasureTheory PDEResLib
open scoped SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "e" => fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)

/-- The thirteen weak transport expressions of the macroscopic field,
using the derivatives of the same scalar spacetime test as (6.3). -/
def weakMacroTransport (a : V → MacroCoefficients) (η : 𝓢(ℝ × V, ℝ))
    (t : ℝ) (i : MacroMomentIdx) : ℝ :=
  ∫ x, macroTransportMomentCoefficients
    ((a x).scale (fderiv ℝ η (t, x) (1, 0)))
    (fun j => (a x).scale (fderiv ℝ η (t, x) (0, e j))) i

/-- Testing the transport of the macroscopic projection with the dual
Gaussian profiles yields the coefficients of (6.3). The other term is
precisely the weak transport of the microscopic field. -/
theorem weakMomentTransport_split_macroMicro {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (η : 𝓢(ℝ × V, ℝ))
    (t : ℝ) (i : MacroMomentIdx) :
    weakMomentTransport f η (macroMomentDual i) t =
      weakMacroTransport (fun x => MacroCoefficients.ofVelocity (fun v => f (x, v))) η t i +
      weakMomentTransport (f - phaseMacroProjection f) η (macroMomentDual i) t := by
  let g := phaseMacroProjection f
  let h := f - g
  let a (x : V) := MacroCoefficients.ofVelocity (fun v => f (x, v))
  let ψ := macroMomentDual i
  let F := schwartzFreeDerivative (schwartzMomentTest η ψ) t
  have hF : MemLp F 2 (volume : Measure Phase) := memLp_freeDerivative_momentTest η ψ t
  have hg : MemLp g 2 volume := memLp_phaseMacroProjection hf hf₂
  have hh : MemLp h 2 volume := hf₂.sub hg
  rw [← integral_momentTest_freeDerivative hf₂, ← integral_momentTest_freeDerivative hh]
  change (∫ z, f z * F z) = weakMacroTransport a η t i + ∫ z, h z * F z
  have he (z : Phase) : f z * F z = g z * F z + h z * F z := by
    change f z * F z = g z * F z + (f z - g z) * F z
    ring
  simp_rw [he]
  have ig : Integrable (fun z : Phase => g z * F z) volume := hg.integrable_mul hF
  have ih : Integrable (fun z : Phase => h z * F z) volume := hh.integrable_mul hF
  rw [integral_add ig ih]
  congr 1
  change (∫ z : Phase, g z * F z ∂((volume : Measure V).prod volume)) = _
  rw [integral_prod _ ig]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    let A := (a x).scale (fderiv ℝ η (t, x) (1, 0))
    let B (j : Fin 3) := (a x).scale (fderiv ℝ η (t, x) (0, e j))
    have hg₁ (v : V) : g (x, v) = (a x).field v :=
      macroProj_eq_coefficients_field _ _
    have hPoint (v : V) : g (x, v) * F (x, v) =
        (A.field v + ∑ j, v j * (B j).field v) * ψ v := by
      unfold F
      rw [schwartzFreeDerivative_momentTest, hg₁]
      simp only [A, B, MacroCoefficients.scale_field, mul_add, Finset.mul_sum, add_mul,
        Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hPoint]
    exact integral_macroTransport_mul_dual A B i

end KineticTheory.Boltzmann.AMUXY.JFA
