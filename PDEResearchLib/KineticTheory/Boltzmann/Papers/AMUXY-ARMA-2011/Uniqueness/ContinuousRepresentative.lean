import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».FunctionClasses
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Continuous
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Uniqueness for the distributionally continuous time representative -/

open MeasureTheory Filter Set PDEResLib
open scoped ContDiff

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

/-- Equality of solutions at almost every time determines all their distributional time slices. -/
theorem DistributionContinuous.ae_eq_at_each_time {T : ℝ} (hT : 0 < T)
    {f g : ℝ → PhaseSpace 3 3 → ℝ}
    (hf : DistributionContinuous T f) (hg : DistributionContinuous T g)
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t =ᵐ[volume] g t) :
    ∀ t ∈ Icc 0 T, f t =ᵐ[volume] g t := by
  intro t ht
  apply ae_eq_of_integral_contDiff_smul_eq (hf.1 t ht) (hg.1 t ht)
  intro ψ hψ hψc
  have hp : (fun r => ∫ z, f r z * ψ z) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun r => ∫ z, g r z * ψ z) :=
    he.mono fun r hr => integral_congr_ae (hr.mul EventuallyEq.rfl)
  have h := TimeDependent.eqOn_Icc_of_ae_eq hT (hf.2 ψ hψ hψc) (hg.2 ψ hψ hψc) hp ht
  simpa only [smul_eq_mul, mul_comm (ψ _)] using h

end KineticTheory.Boltzmann.AMUXY.ARMA
