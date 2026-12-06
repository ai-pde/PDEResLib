import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.EulerLagrange1D
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces

/-! ## L78: Weak time derivatives in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹`; the parabolic weak formulation -/

/-!
# Weak time derivatives in the Gelfand triple `H¹₀ ⊂ L² ⊂ H⁻¹` (Evans §5.9.2, §7.1)

Encoding decisions (frozen).
* Time-dependent functions are elements of the Library's Bochner spaces `L2TH10U = L²(0,T;H¹₀(U))`,
  `L2TH10U_dual = L²(0,T;H⁻¹(U))`, `L2TL2 = L²(0,T;L²(U))` — plain Mathlib `Lp` spaces over
  `volume.restrict (Icc 0 T)` (Library entry L2) — so every Mathlib `Lp` lemma applies and the
  value `u t` is the chosen representative.
* Time test functions are `C¹` bumps compactly supported in `(0,T)` (`IsTimeTestFn`), the class
  of Evans' definition; this is the weakest class a weak-limit argument needs (`φ, φ'` bounded,
  compactly supported), and it contains `C_c^∞(0,T)`.
* `IsWeakTimeDeriv T u w` says `w = u'`: `∫₀ᵀ φ'(t) (u(t), v)_{L²(U)} dt = −∫₀ᵀ φ(t) ⟨w(t), v⟩ dt`
  for all test vectors `v ∈ H¹₀(U)` and all `φ`; the `L²` pairing is read through the Gelfand
  inclusion `H1U0_inclusion_Hinv` (L2), so both sides are `H⁻¹ × H¹₀` evaluations.
* A time-dependent divergence-form operator is a family `P : ℝ → ParabolicCoeffs d` (L7) with
  `B[p, q; t] = parabilinform (P t) p q`; Evans' standing assumption `aⁱʲ, bⁱ, c ∈ L^∞(U_T)` is
  a uniform bound `∀ t, (P t).IsBounded M` plus joint measurability of the coefficients in
  `(t, x)`.

Reference: `PDE/Methods/Galerkin/Parabolic/{WeakFormulation,HilbertWeakTimeDerivative,
WeakTimeDerivativeLimit,LimitPassage}.lean`.
-/

namespace Library

section
open MeasureTheory Filter Topology
variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end

section
open MeasureTheory Set
open scoped InnerProductSpace

namespace HilbertBochner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

end HilbertBochner

end

end Library
