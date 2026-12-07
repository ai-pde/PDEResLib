import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PDEResearchLib.Toolkit.MeasureTheory.EssentiallyBounded

/-!
# A Gårding-type inequality forces pointwise ellipticity

Let `U ⊆ ℝᵈ` be open and `A(x) = (aⁱʲ(x))` bounded measurable coefficients. If

  `θ ∫_U |∇v|² ≤ ∫_U Σᵢⱼ aⁱʲ ∂ᵢv ∂ⱼv + c ∫_U v²`   for every `v ∈ C_c^∞(U)`     (P)

then `A(x) − θ I ≥ 0` for a.e. `x ∈ U`, i.e. `θ |ξ|² ≤ Σᵢⱼ aⁱʲ(x) ξᵢ ξⱼ` for all `ξ ∈ ℝᵈ`
(`GardingPointwise.ae_pointwise_elliptic`). No symmetry of `A` is needed.

The proof follows the classical oscillatory-test-function argument:

* insert `v_k(x) = w(x) sin(k x·ξ)` (`w ∈ C_c^∞(U)`) into (P); the integrand is a quadratic
  polynomial in `k`, `k² w² cos²(k x·ξ) G_ξ + k (⋯) + (⋯)` with `G_ξ = ξᵀAξ − θ|ξ|²` and
  `k`-uniformly bounded lower-order terms (`GardingPointwise.integrand_eq`);
* by the Riemann–Lebesgue lemma `∫_U w² cos²(k x·ξ) G_ξ → ½ ∫_U w² G_ξ`, so `∫_U w² G_ξ ≥ 0` for
  every `w ∈ C_c^∞(U)` (`GardingPointwise.integral_sq_mul_nonneg`);
* testing with bump functions and using the Lebesgue differentiation theorem gives `G_ξ ≥ 0` a.e.
  on `U` (`GardingPointwise.ae_nonneg_of_forall_integral_sq_mul_nonneg`), first for rational `ξ`
  and then for all `ξ` by continuity.

For coefficients that are merely `aⁱʲ ∈ L^∞(U)` (a.e.-measurable, essentially bounded on `U`),
`GardingPointwise.ae_pointwise_elliptic_of_memLp` reduces to the bounded measurable case through
everywhere-bounded measurable representatives: (P) only sees the coefficients through integrals
over `U` (`GardingPointwise.GardingIneq.congr_ae`), and the conclusion is an a.e. statement.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace GardingPointwise

variable {d : ℕ}

/-! ### Bounded functions -/

/-- A real function is bounded. -/
def Bdd {X : Type*} (g : X → ℝ) : Prop := ∃ M, ∀ x, |g x| ≤ M

section BddLemmas

variable {X : Type*}

/-- `(fun _ : X => c)` is bounded. -/
theorem bdd_const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩

/-- If `f` is bounded and `g` is bounded, then the map `fun x => f x * g x` is bounded. -/
theorem Bdd.mul {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M 0 * max N 0, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hM x).trans (le_max_left _ _)) ((hN x).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

/-- If `f` is bounded, then the map `fun x => c * f x` is bounded. -/
theorem Bdd.const_mul {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd (fun x => c * f x) :=
  (bdd_const c).mul hf

end BddLemmas

/-! ### Integrability of bounded measurable functions supported in a compact set -/

/-! ### Test functions, partial derivatives and the quadratic form -/

/-- The partial derivative `∂ᵢ v (x) = Dv(x) eᵢ`. -/
noncomputable def pd (v : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i 1)

section Derivatives

variable {w : EuclideanSpace ℝ (Fin d) → ℝ}

/-- If `w` is smooth, then the partial derivative of `i` in direction `w` is continuous. -/
theorem continuous_pd (hw : ContDiff ℝ ∞ w) (i : Fin d) : Continuous (pd w i) :=
  (hw.continuous_fderiv (by simp)).clm_apply continuous_const

/-- If `w` has compact support, then the partial derivative of `i` in direction `w` has compact
support. -/
theorem hasCompactSupport_pd (hwc : HasCompactSupport w) (i : Fin d) : HasCompactSupport (pd w i) := by
  refine HasCompactSupport.comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    L (EuclideanSpace.single i 1)) (hwc.fderiv ℝ) rfl

end Derivatives

/-! ### The algebraic expansion of the integrand -/

section Algebra

variable (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)

end Algebra

/-! ### The integrand for the oscillatory test functions -/

section Integrand

variable {U : Set (EuclideanSpace ℝ (Fin d))} {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
  {θ c : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}

/-! Measurability, support and boundedness of the various integrands. -/

end Integrand

/-! ### The Riemann–Lebesgue limit -/

section Limit

variable {U : Set (EuclideanSpace ℝ (Fin d))} {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
  {θ c : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}

end Limit

/-! ### Localization: from `∫_U w² g ≥ 0` for all test functions to `g ≥ 0` a.e. -/

section Localization

variable {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}

end Localization

/-! ### The main theorem -/

section Main

variable {U : Set (EuclideanSpace ℝ (Fin d))} {a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
  {θ c : ℝ}

end Main

/-! ### `L^∞(U)` coefficients -/

section LinftyCoefficients

variable {U : Set (EuclideanSpace ℝ (Fin d))} {a a' : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
  {θ c : ℝ}

end LinftyCoefficients

end GardingPointwise
