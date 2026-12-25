import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.LocalHardy
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Slab
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm

/-! # Local relative velocities in AMUXY Proposition 3.3 -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "P" => V × V
local notation "S" => sphere (0 : V) 1
local notation "Z" => P × S
local notation "M" => stdMaxwellian 3

/-- Gaussian localization of a real Schwartz input. -/
def gaussianLocalized (a : ℝ) (ha : 0 < a) (f : 𝓢(V, ℝ)) : 𝓢(V, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (stdMaxwellianPowerRealSchwartz 3 a ha : V → ℝ) f

/-- Evaluate the Gaussian multiplier on a real Schwartz input. -/
theorem gaussianLocalized_apply (a : ℝ) (ha : 0 < a) (f : 𝓢(V, ℝ)) (v : V) :
    gaussianLocalized a ha f v = M v ^ a * f v := by
  rw [gaussianLocalized, SchwartzMap.smulLeftCLM_apply_apply
    (stdMaxwellianPowerRealSchwartz 3 a ha).hasTemperateGrowth]
  simp only [stdMaxwellianPowerRealSchwartz_apply, smul_eq_mul]

/-- Complexification commutes with the real Gaussian multiplier. -/
theorem gaussianLocalized_postcomp_ofReal (a : ℝ) (ha : 0 < a) (f : 𝓢(V, ℝ)) :
    (gaussianLocalized a ha f).postcompCLM Complex.ofRealCLM =
      SchwartzMap.smulLeftCLM ℂ (stdMaxwellianPowerSchwartz 3 a ha : V → ℂ)
        (f.postcompCLM Complex.ofRealCLM) := by
  ext v
  simp only [gaussianLocalized_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (stdMaxwellianPowerSchwartz 3 a ha).hasTemperateGrowth,
    stdMaxwellianPowerSchwartz_apply, smul_eq_mul, Complex.ofReal_mul]

end KineticTheory.Boltzmann.AMUXY.JFA
