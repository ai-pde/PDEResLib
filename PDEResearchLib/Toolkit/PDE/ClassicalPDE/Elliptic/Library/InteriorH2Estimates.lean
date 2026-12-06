import PDEResearchLib.Toolkit.Calculus.Library.SmoothCutoff
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators
import PDEResearchLib.Toolkit.Calculus.Library.InteriorCutoffs
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms

/-!
# Interior `H²` estimates for classical divergence-form solutions on `ℝⁿ`

For `u ∈ C²(U)` solving `Σᵢ ∂ᵢ(Σⱼ aᵢⱼ ∂ⱼu) = 0` with symmetric coefficients,
`λ|ξ|² ≤ ξ·A ξ ≤ Λ|ξ|²` and `aᵢⱼ ∈ C¹(U)` (Evans §6.3.1, MIT 18.156):

* `Elliptic.caccioppoli_source` — the Caccioppoli inequality with a divergence source on
  concentric balls, from the tested identity;
* `Elliptic.caccioppoli_classical` — `∫_{B(y,r)} |∇u|² ≤ C ∫_{B(y,R)} u²` for classical solutions;
* `Elliptic.weak_differentiated_equation` — `v = ∂ₖu` solves `div(A∇v) = −div((∂ₖA)∇u)` weakly;
* `Elliptic.weak_identity_of_C2_tests` — weak divergence identities pass from `C²_c` to `C¹_c`
  test functions (so `η² ∂ₖu` is an admissible test function);
* `Elliptic.sum_sq_flux_le` — `|Bv|² ≤ n² L² |v|²` for entrywise bounded `B`;
* `Elliptic.interior_H2_estimate_radii` — `∫_{B(y,r)} |D²u|² ≤ C ∫_{B(y,R)} |∇u|²`.

Encoding. The ambient space is `EuclideanSpace ℝ (Fin n)` with the Library's coordinate partials
`HolderSpace.partialDeriv` (the reference's `pd`, definitionally); coefficients are a matrix field
`A : ℝⁿ → Matrix (Fin n) (Fin n) ℝ` as in L39, symmetry is Mathlib's `Matrix.IsSymm`, the lower
ellipticity bound is the Library's `Elliptic.IsUniformlyElliptic A U λ` and the upper bound is
written `ξ ⬝ᵥ A(x) ξ ≤ Λ |ξ|²` in the same quadratic-form encoding. The divergence-form equation
is written `Σᵢ ∂ᵢ(Σⱼ aᵢⱼ ∂ⱼu) = 0`, the index order of the Library's
`Elliptic.neg_sum_partialDeriv_sum_mul_partialDeriv_eq_ellipticOp` (the reference uses the
transposed order `Σⱼ ∂ⱼ(Σᵢ aᵢⱼ ∂ᵢu)`; for symmetric `A` they agree). The Library's
divergence-form Caccioppoli inequality `Library.Elliptic.caccioppoli_weighted_source` (L7) has a
scalar source `f` and the `Fin d → ℝ` model, so it does not give the divergence-source form here.

Adapted from the reference snapshot
`PDE/Equations/Elliptic/DivergenceForm/CaccioppoliInequality.lean`,
`PDE/Regularity/Elliptic/DivergenceForm/InteriorH2Estimate.lean` and
`PDE/Regularity/Elliptic/DivergenceForm/InteriorH2EstimateRadii.lean`.
-/

/-! ## L112: Interior `H²` estimates for classical divergence-form solutions on `ℝⁿ`: Caccioppoli with a divergence source, the differentiated equation -/

namespace Library

section
open MeasureTheory Set Metric HolderSpace
open scoped Matrix Convolution ContDiff

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section

namespace Elliptic

/-- [tbnode: ref:7055137c077fbaf3c9e8c2a9] **Cauchy–Schwarz for a positive semidefinite symmetric
matrix**: if `A = (a_{kl})` is a symmetric real matrix indexed by a finite type `ι` with
`ξᵀAξ ≥ 0` for all `ξ ∈ ℝ^ι`, then `(ξᵀAζ)² ≤ (ξᵀAξ)(ζᵀAζ)` for all `ξ, ζ ∈ ℝ^ι`.
This generalises the Library's `Library.Elliptic.sq_sum_bilin_le` (index type `Fin n`, the
same inequality written `Σᵢⱼ aᵢⱼ ξⱼ ζᵢ`) to an arbitrary finite index type, which is what systems
need (the index `(α, i) ∈ Fin N × Fin d` of a gradient matrix). The two declarations use
transposed index orders (`a k l * ξ k * ζ l` here, `a i j * ξ j * ζ i` in `sq_sum_bilin_le`).
Reference: `Elliptic.sq_sum_bilin_le`
(`PDE/Equations/Elliptic/DivergenceForm/CaccioppoliInequality.lean`; there for `Fin d`). -/
theorem sq_sum_bilin_le_of_fintype {ι : Type*} [Fintype ι] {a : ι → ι → ℝ}
    (hsymm : ∀ k l, a k l = a l k)
    (hpsd : ∀ ξ : ι → ℝ, 0 ≤ ∑ k, ∑ l, a k l * ξ k * ξ l) (ξ ζ : ι → ℝ) :
    (∑ k, ∑ l, a k l * ξ k * ζ l) ^ 2 ≤
      (∑ k, ∑ l, a k l * ξ k * ξ l) * (∑ k, ∑ l, a k l * ζ k * ζ l) := by
  set Bξξ := ∑ k, ∑ l, a k l * ξ k * ξ l
  set Bξζ := ∑ k, ∑ l, a k l * ξ k * ζ l
  set Bζζ := ∑ k, ∑ l, a k l * ζ k * ζ l
  have hcross : ∑ k, ∑ l, a k l * ζ k * ξ l = Bξζ := by
    trans ∑ l, ∑ k, a k l * ζ k * ξ l
    · exact Finset.sum_comm
    · congr 1; ext l; congr 1; ext k; rw [hsymm k l]; ring
  have hquad : ∀ t : ℝ, 0 ≤ Bξξ + 2 * t * Bξζ + t ^ 2 * Bζζ := by
    intro t
    have pw : ∀ k l, a k l * (ξ k + t * ζ k) * (ξ l + t * ζ l) =
        a k l * ξ k * ξ l + t * (a k l * ξ k * ζ l) +
        t * (a k l * ζ k * ξ l) + t ^ 2 * (a k l * ζ k * ζ l) := fun k l => by ring
    have hexp : ∑ k, ∑ l, a k l * (ξ k + t * ζ k) * (ξ l + t * ζ l) =
        Bξξ + 2 * t * Bξζ + t ^ 2 * Bζζ := by
      simp_rw [pw]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
      ring
    rw [← hexp]; exact hpsd _
  have hBζζ_nn : 0 ≤ Bζζ := hpsd ζ
  by_cases hBζζ : Bζζ = 0
  · have hBξζ_eq : Bξζ = 0 := by
      by_contra hne
      have h1 := hquad (-(Bξξ + 1) / (2 * Bξζ))
      simp only [hBζζ, mul_zero, add_zero] at h1
      have h3 : 2 * (-(Bξξ + 1) / (2 * Bξζ)) * Bξζ = -(Bξξ + 1) := by
        field_simp
      linarith
    simp [hBξζ_eq, hBζζ]
  · have hBζζ_pos : 0 < Bζζ := lt_of_le_of_ne hBζζ_nn (Ne.symm hBζζ)
    have h1 := hquad (-Bξζ / Bζζ)
    rw [← sub_nonneg]
    have key : 0 ≤ (Bξξ + 2 * (-Bξζ / Bζζ) * Bξζ + (-Bξζ / Bζζ) ^ 2 * Bζζ) * Bζζ :=
      mul_nonneg h1 hBζζ_pos.le
    have halg : (Bξξ + 2 * (-Bξζ / Bζζ) * Bξζ + (-Bξζ / Bζζ) ^ 2 * Bζζ) * Bζζ =
        Bξξ * Bζζ - Bξζ ^ 2 := by
      have := hBζζ_pos.ne'
      field_simp
      ring
    linarith

end Elliptic
end

end Library

namespace Library

section

open MeasureTheory Set Bornology
open scoped RealInnerProductSpace Laplacian

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Elliptic

end

end Library

namespace Library

section
open MeasureTheory Set Metric HolderSpace
open scoped Matrix

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section

open MeasureTheory Set HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end


/-!
# Interior energy estimate for classical solutions of `−Δu + ⟪b, ∇u⟫ + cu = f`

For `u ∈ C²(Ω)` solving `−Δu + ⟪b, ∇u⟫ + cu = f` in an open `Ω` of a finite-dimensional real
inner product space `E` (Mathlib's `Δ`, `gradient`, Lebesgue measure):

* `Elliptic.setIntegral_drift_tested_identity` — the tested identity obtained by multiplying the
  equation by `ξ²u` (`ξ ∈ C¹_c(Ω)`) and integrating by parts;
* `Elliptic.interior_energy_estimate_drift_domain` — the interior energy estimate
  `∫⁻_{Ω'} |∇u|² ≤ C (∫⁻_Ω u² + ∫⁻_Ω f²)` on `Ω' ⋐ Ω` with the explicit constant
  `C = max {4(2n²(4/δ)² + M_b² + M_c + ½), 2}` (`n = dim E`, `δ ≤ dist(Ω', ∂Ω)`,
  `‖b‖ ≤ M_b`, `|c| ≤ M_c`), in lower integrals so that no integrability of `u` is assumed.
-/

section

open MeasureTheory Metric Set Filter Topology Bornology
open scoped RealInnerProductSpace ContDiff Laplacian ENNReal

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end Elliptic

end

end Library
