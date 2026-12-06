import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticRegularity
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Regularity.Library.DirichletLaplacian
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Regularity.DivergenceForm.Library.DeGiorgi
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.InteriorH2Estimates
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.GradientInterpolation

/-! ## L104: The Dirichlet form on `H¹(U)` as a continuous bilinear map; Poincaré consequences on `H¹₀(U)` -/

/-!
# Weak Dirichlet problems on `H¹₀(U)`: the Dirichlet form, Poisson's equation, Lax–Milgram variants

For open `U ⊆ ℝᵈ` (`Fin d → ℝ`), mostly bounded:

* (L104) `Elliptic.dirichletBilin`, the Dirichlet form `(u, v) ↦ ∫_U Du·Dv` on `H¹(U)` as a
  continuous bilinear map (the building block of Lax–Milgram forms on `H¹(U)` and its closed
  subspaces), the coercivity `∫|Dv|² ≥ ‖v‖²_{H¹}/(1 + C_P)` on `H¹₀(U)` and the bound
  `∫ f v ≤ √C_P ‖f‖ ‖Dv‖` from the Poincaré inequality; its restriction `Elliptic.dirichletFormCLM`
  to `H¹₀(U)` and its coercivity for bounded `U`; the energy bound
  `‖u‖_{H¹} ≤ √((C_P+1)C_P) ‖f‖` from a Poincaré inequality and `∫|Du|² = ⟪f, u⟫`
  (`Elliptic.norm_le_of_dirichletForm_self_eq_inner`);
* (L105) the weak Poisson–Dirichlet problem `−Δu = f`, `u ∈ H¹₀(U)` (in the Library's
  `IsDirichletWeakSolution (laplaceCoeff d)` form of L32): existence and uniqueness, the weak
  maximum principle `f ≥ 0 ⇒ u ≥ 0`, and essential boundedness for `L²` data in dimension `d ≤ 3`;
  the Dirichlet solution operator `Elliptic.poissonSolOp : L²(U) →L H¹₀(U)` (the Lax–Milgram
  resolvent `coerciveResolvent` of `dirichletFormCLM`) with its defining identity
  `dirichletForm_poissonSolOp` and exit `poissonSolOp_isDirichletWeakSolution`;
* (L106) Lax–Milgram for divergence-form operators (`ParabolicCoeffs`, `parabilinform`,
  `bilinCLM` of L7): `−Δu + αu = f` with a nonnegative potential, the principal-part lower bound,
  coercivity for a potential bounded below, the `H⁻¹` formulation `IsWeakSolutionDual`, first-order
  drifts (integration by parts against `H¹₀`, constant and radial drifts, the Poincaré inequality
  on subsets of a ball, coercivity with a radial drift); the dual variational principle for
  `−Δu = f`: a field `ξ ∈ L²` with `div ξ = f` (`HasWeakDivergenceOn`) tests every `w ∈ H¹₀(U)`
  (`HasWeakDivergenceOn.sum_inner_gradComp`), completing the square and weak duality
  (`primal_eq_sq_add_dual`, `dual_le_primal`), and `ξ = −Du` is optimal
  (`IsDirichletWeakSolution.hasWeakDivergenceOn_neg_gradComp`, `primal_eq_dual_neg_gradComp`).
-/

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **The Dirichlet form as a continuous bilinear map** `H¹(U) →L H¹(U) →L ℝ`,
`(u, v) ↦ ∫_U Du·Dv = dirichletForm u v`, with bound `|∫ Du·Dv| ≤ ‖u‖_{H¹} ‖v‖_{H¹}`.
Encoding: built from the Library's `dirichletForm` (so `dirichletBilin u v = dirichletForm u v`
holds by `rfl`); compose with `Submodule.subtypeL` (`ContinuousLinearMap.bilinearComp`) to restrict
it to a closed subspace (`H¹₀(U)`, zero-trace or mean-zero subspaces). -/
noncomputable def dirichletBilin : HkU d 1 U hU →L[ℝ] HkU d 1 U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v : HkU d 1 U hU => dirichletForm u v)
      (fun u₁ u₂ v => dirichletForm_add_left _ _ _)
      (fun c u v => dirichletForm_smul_left _ _ _)
      (fun u v₁ v₂ => dirichletForm_add_right _ _ _)
      (fun c u v => dirichletForm_smul_right _ _ _))
    1 (fun u v => by
      show ‖dirichletForm u v‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs, one_mul]
      calc |dirichletForm u v|
          ≤ Real.sqrt (dirichletEnergy u) * Real.sqrt (dirichletEnergy v) := by
            rw [← Real.sqrt_mul (dirichletEnergy_nonneg _)]
            exact Real.abs_le_sqrt (sq_dirichletForm_le _ _)
        _ ≤ ‖u‖ * ‖v‖ :=
            mul_le_mul (sqrt_dirichletEnergy_le _) (sqrt_dirichletEnergy_le _)
              (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Defining equation of `dirichletBilin`. -/
@[simp] theorem dirichletBilin_apply (u v : HkU d 1 U hU) :
    dirichletBilin u v = dirichletForm u v := rfl

end Elliptic

end Library

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **The Dirichlet form on `H¹₀(U)` as a continuous bilinear map**, `(u, v) ↦ ∫_U Du·Dv`.
Encoding: the restriction of the Library's `Elliptic.dirichletBilin` on `H¹(U)` to the closed
subspace `H¹₀(U)` (`ContinuousLinearMap.bilinearComp` with `Submodule.subtypeL`), so
`dirichletFormCLM u v = dirichletForm u.val v.val` by `rfl`; it is the coercive form whose
Lax–Milgram resolvent is the Dirichlet solution operator `poissonSolOp` of `−Δ`.
Reference: `Elliptic.dirichletFormCLM` (`PDE/Equations/Elliptic/PoissonWeakSolution.lean`). -/
noncomputable def dirichletFormCLM : H1U0 d U hU →L[ℝ] H1U0 d U hU →L[ℝ] ℝ :=
  (dirichletBilin (d := d) (U := U) (hU := hU)).bilinearComp
    (Submodule.subtypeL _) (Submodule.subtypeL _)

/-- Defining equation of `dirichletFormCLM`. -/
@[simp] theorem dirichletFormCLM_apply (u v : H1U0 d U hU) :
    dirichletFormCLM (hU := hU) u v = dirichletForm u.val v.val := rfl

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

/-! ## L105: The weak Poisson–Dirichlet problem: existence, the weak maximum principle, `L^∞` bounds for `d ≤ 3` -/

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

section

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

end Elliptic

end Library

namespace Library

section
open MeasureTheory Set Bornology Filter Topology
open scoped ENNReal InnerProductSpace Laplacian

namespace Elliptic

section
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
open GeneralizedDivergenceStandalone Sobolev.DomainEN
variable {m : ℕ}

end

end Elliptic

end

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

namespace H1U0

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end H1U0

end Elliptic

end Library

namespace Library

/-! ## L106: Lax–Milgram on `H¹₀(U)`: nonnegative potentials, coercivity of divergence-form operators, `H⁻¹` data, first-order drifts -/

open MeasureTheory Set Filter Topology ParabolicCoeffs
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### `−Δu + α u = f` with a nonnegative potential -/

/-! ### Boundedness and coercivity of `parabilinform`; the `H⁻¹` weak formulation -/

/-! ### First-order drifts -/

end Elliptic

end Library

namespace Library

section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

end

end Library

namespace Library

section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace Elliptic

/-! ### Drift forms with `L^d` drifts; `−div(A∇u) + cu = f` on small balls -/

end Elliptic
end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Symmetric `L^∞` divergence-form energies on `H¹(U)`; energy estimates for weak Dirichlet solutions -/

section
variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end

/-! ### Lax–Milgram for `L^∞` divergence-form coefficients -/

/-! ### `−Δu + hu = f` with a constant `h ≥ 0`, and the limit `h → 0⁺` -/

end Elliptic

end

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

end Elliptic

end Library

namespace Library

section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Elliptic

end

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### `−Δu + cu = f` with an `L²` potential `c ≥ 0`: Lax–Milgram on `𝓥_c` -/

/-! ### `L²` potentials under the embedding `H¹₀(U) ↪ L⁴(U)` -/

/-! ### First-order drifts with a weak divergence -/

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### The dual variational principle for `−Δu = f` -/

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology ParabolicCoeffs
open scoped ENNReal InnerProductSpace

namespace Elliptic

section LinftyCoefficients

/-!
### `L^∞` coefficients for `parabilinform`

Evans' hypothesis `aⁱʲ, bⁱ, c ∈ L^∞(U)` is an a.e. bound on `U`, while `ParabolicCoeffs.IsBounded`
(and `bilinCLM`) need everywhere bounds. The coefficients enter `parabilinform` only through an
integral over `U` (`parabilinform_congr_ae`), so every `IsBounded` result transfers to a.e.-bounded
data through the representatives `boundedRep (P.a i j) M` (L7). The drift-free operator
`−Σ (aⁱʲ u_{xᵢ})_{xⱼ} + c u` is the package `driftFreeCoeffs a ha c hc`.
-/

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end LinftyCoefficients

end Elliptic

end Library

namespace Library

section DriftSignCondition

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end DriftSignCondition

end Library

namespace Library

section CoefficientEnergy

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Symmetric `L^∞` coefficients: weak solutions with boundary values, Dirichlet's principle -/

section

variable {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end

/-! ### Lax–Milgram for `L^∞` divergence-form coefficients on bounded domains -/

end Elliptic

end CoefficientEnergy

section
open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Elliptic regularization `−εΔu + u = f` -/

/-! ### The Helmholtz operator `−Δ + λ` with a constant potential: linearity, energy estimates, Dirichlet data -/

end Elliptic

end

section
open MeasureTheory Set Filter Bornology
open scoped ENNReal ContDiff InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### The source form of `−Σᵢⱼ ∂ᵢ(aᵢⱼ ∂ⱼu) + cu`; singularity of `−Δ − λ₁` -/

end Elliptic

end

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Elliptic

/-! ### Energy estimates for `−Δ + b·∇ + c` with `L^∞` coefficients `bᵢ, c` given as `MemLp · ⊤` -/

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

/-! ### `−div(a Du) = F` with a scalar coefficient -/

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Constant drifts `−Δu + β·Du` -/

/-! ### Drift-free operators `−Σᵢⱼ ∂ⱼ(aᵢⱼ ∂ᵢu) + cu` with `L^∞` coefficients -/

/-! ### `−Δu = f − ∇·G` with divergence data -/

end Elliptic

end Library

namespace Library


open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library

namespace Library

/-! ### Weak Dirichlet solutions with `H⁻¹` data in integrable form

For coefficients `aᵢⱼ` given as plain functions (no measurability, no global bound), the weak
formulation records the integrability of `Σᵢⱼ aᵢⱼ ∂ⱼu ∂ᵢφ` for every `φ ∈ H¹₀(U)`. -/

section

open MeasureTheory Set

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library

namespace Library

open MeasureTheory


namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U} {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}

end Elliptic

end Library

namespace Library

section
open MeasureTheory Set Bornology
open scoped ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library

namespace Library

open MeasureTheory

section

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end

end Library

namespace Library

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Elliptic

end Library
