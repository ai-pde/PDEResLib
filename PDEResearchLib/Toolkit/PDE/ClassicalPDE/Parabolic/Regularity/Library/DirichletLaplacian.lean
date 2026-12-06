import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.CompactOperators
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.WeakConvergence

/-! ## L32: Poisson's equation: weak formulation and uniqueness of the Dirichlet problem -/

/-!
Weak solutions of `−Δu = f`, `u = 0` on `∂U`, are the Library's
`Elliptic.IsDirichletWeakSolution (laplaceCoeff d) f u`; this section gives the integral form of
the Dirichlet form and of the `L²` pairing on `H¹₀(U)`, the textbook weak formulation, and
uniqueness.  Section L34 gives the spectral theory of coercive symmetric forms on `H¹₀(U)` and
the weak Dirichlet eigenbasis of the Laplacian.
-/

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic
end

/-!
Test functions in the weak Dirichlet problem for the Laplacian: the `H¹₀(U)` element
`Cc_inftyU.toH1U0 hφ` of `φ ∈ C_c^∞(U)` is `φ` a.e., and it weakly solves `−Δu = −Δφ` with the
classical Laplacian `Δφ = Σᵢ ∂ᵢ∂ᵢφ` (`Library.Sobolev.iterDerivAlong φ (fun _ : Fin 2 => i)`).
-/

section
open MeasureTheory Set

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Elliptic

end Elliptic
end

/-! ### The Dirichlet form on `H¹(U)` in integral form

* `Elliptic.dirichletForm_eq_integral`: `dirichletForm u v = ∫_U Σᵢ ∂ᵢu ∂ᵢv` for all
  `u, v ∈ H¹(U)` (the `H¹₀` case is `dirichletForm_val_eq_integral` above).
-/

section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

/-! ## L34: Spectral theory on `H¹₀(U)`: compact embedding, resolvents of coercive symmetric forms, Dirichlet eigenbases of symmetric divergence-form operators, spectral projections -/

section
-- Adapted from reference `PDE/Methods/Galerkin/Basis/RellichKondrachov.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
variable {d : ℕ+}

end

section
-- Adapted from reference `PDE/Methods/Galerkin/Basis/SpectralEigenbasis.lean`
open MeasureTheory ENNReal Filter Topology NNReal Metric
variable {d : ℕ+} {U : Set (Fin d → ℝ)}

end

section
-- Adapted from reference `PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean`
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal ContDiff
namespace Parabolic.ImprovedRegularity
open Elliptic
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
section Resolvent
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ} (hB : IsCoercive B)

end Resolvent
section Eigenbasis
variable {B : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ}

end Eigenbasis
end Parabolic.ImprovedRegularity
end

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic


section
open MeasureTheory Set Bornology Filter Topology
open scoped InnerProductSpace ENNReal

namespace Parabolic.ImprovedRegularity
open Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **Unfolding of `principalFormCLM`**: for measurable coefficients with `|aᵢⱼ| ≤ Λ` a.e. on `U`,
`principalFormCLM a ha Λ u v = B[v, u] = ∫_U Σᵢⱼ aⁱʲ ∂ᵢv ∂ⱼu` (the package `dirichletCoeffs`
transposes `a`; no symmetry needed).
Reference: `Parabolic.ImprovedRegularity.principalFormCLM_apply`
(`PDE/Regularity/Parabolic/DirichletSpectralTheorem.lean`).
[uses: principalFormCLM, principalForm, Library.Elliptic.bilinCLM,
Library.Elliptic.dirichletCoeffs] -/
theorem principalFormCLM_apply {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    (ha : ∀ i j, Measurable (a i j)) {Λ : ℝ} (hΛ : ∀ i j, ∀ᵐ x ∂(μU d U), |a i j x| ≤ Λ)
    (u v : H1U0 d U hU) :
    principalFormCLM (hU := hU) a ha Λ u v = principalForm a v u := by
  show parabilinform (dirichletCoeffs a ha Λ) u v = _
  unfold parabilinform principalForm
  have hae : ∀ᵐ x ∂(μU d U), ∀ i j, boundedRep (a i j) Λ x = a i j x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    filter_upwards [hΛ i j] with x hx
    simp [boundedRep, hx]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  simp only [dirichletCoeffs, hx, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace DirichletEigenbasisH1

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ} (E : DirichletEigenbasisH1 a U hU)

end DirichletEigenbasisH1
end Parabolic.ImprovedRegularity
end

end Library

namespace Library

open MeasureTheory
open scoped InnerProductSpace

namespace Sobolev

section

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

namespace H1U0Grad

end H1U0Grad

end

end Sobolev

end Library

namespace Library

section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace Sobolev

namespace H1U0Grad

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end H1U0Grad

end Sobolev

end

end Library
