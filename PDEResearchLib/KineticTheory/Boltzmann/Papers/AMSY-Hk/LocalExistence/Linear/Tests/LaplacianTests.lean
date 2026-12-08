import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.TemperedReal
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Laplacian
import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.WholeSpace
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.WeakForm

/-! # The viscous frozen equation on separated smooth tests -/

section

/-! ## The weighted viscous term of the regularized equation -/

open MeasureTheory PDEResLib FourierTransform
open scoped RealInnerProductSpace InnerProductSpace Laplacian SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "V" => Vel 3

private theorem lineDerivOp_postcomp_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (f : 𝓢(V, ℂ)) (v : V) :
    ∂_{v} (f.postcompCLM L) = (∂_{v} f).postcompCLM L := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply]
  exact congrArg (fun A => A v) (L.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv

theorem laplacian_postcomp_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (f : 𝓢(V, ℂ)) :
    Δ (f.postcompCLM L) = (Δ f).postcompCLM L := by
  let b := stdOrthonormalBasis ℝ V
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b]
  ext x
  simp only [sum_apply, lineDerivOp_postcomp_real, SchwartzMap.postcompCLM_apply, map_sum]

end KineticTheory.Boltzmann.AMSY
end

end

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal PDEResLib.TorusSobolev SchwartzMap Laplacian

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℂ)

/-- The transpose of `⟨v⟩^(6*m₀) (λ - Δᵥ)` in the unweighted weak
form (7.4). Velocity differentiation acts on the weighted test. -/
def viscosityTest (m₀ lam : ℝ) (φ : S) : S :=
  let ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)) φ
  (lam : ℂ) • ψ - Δ ψ

/-- The transpose of the viscosity as a continuous map on the smooth tests. -/
def viscosityTestCLM (m₀ lam : ℝ) : S →L[ℂ] S :=
  ((lam : ℂ) • ContinuousLinearMap.id ℂ S - LineDeriv.laplacianCLM ℂ V S).comp
    (SchwartzMap.smulLeftCLM ℂ (bracketWeight (6 * m₀)))

@[simp] theorem viscosityTestCLM_apply (m₀ lam : ℝ) (φ : S) :
    viscosityTestCLM m₀ lam φ = viscosityTest m₀ lam φ := by
  simp only [viscosityTestCLM, viscosityTest, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, SchwartzMap.laplacianCLM_eq]

end KineticTheory.Boltzmann.AMSY
