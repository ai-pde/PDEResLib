import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convex Compositions of Solutions are Subsolutions

For a symmetric uniformly elliptic coefficient matrix `A ∈ L^∞(U)` and a weak
solution `u ∈ H¹_loc(U)` of `−div(A∇u) = 0`, the composition `v = Φ(u)` with a
convex `Φ : ℝ → ℝ` is a weak subsolution: `∫ A∇v·∇φ ≤ 0` for every nonnegative
test function `φ` (USTC PDE2, Homework 4.10.2 / graduate training problem 1472).

The informal route: mollify `Φ` to a smooth convex `Φε`, test the weak
formulation with `ψε = Φε'(u)φ`, expand via the product/chain rules

  `∇ψε = Φε''(u) φ ∇u + Φε'(u) ∇φ`,

use `Φε'' ≥ 0` (convexity) together with ellipticity `A∇u·∇u ≥ λ|∇u|² ≥ 0`
and `φ ≥ 0` to discard the curvature term with the right sign, and pass
`ε → 0` by dominated convergence.

## Formalization design

Following the established idiom of `CaccioppoliInequality.lean` (Problem 462),
the weak solution enters through its **function-level data**: the weak gradient
`p : E → Fin d → ℝ` of `u`, and the weak formulation **already tested against
`ψ = Φ'(u)φ`** with the product/chain-rule expansion applied:

  `∫_U Σᵢⱼ aᵢⱼ pᵢ (Φ''(u) pⱼ φ + Φ'(u) ∂ⱼφ) = 0`.

The admissibility of `Φ'(u)φ` as a test function (product rule for weak
derivatives + chain rule `∇(Φ'(u)) = Φ''(u)∇u`, the machinery of
`ChainRule.lean`'s `Sobolev.isWeakPartial_comp` given a smooth approximating
sequence) is standard but requires the Meyers–Serrin mollification convergence
not yet in the library — it is recorded as a gap and hypothesized, exactly as
in Problem 462. The formalized content is the **core sign argument**:

* `deriv2_nonneg_of_convexOn` — a differentiable convex function on `ℝ` has
  `Φ'' ≥ 0` (monotone derivative);
* `convex_subsolution_inequality` — the curvature term
  `∫ Φ''(u) φ (A∇u·∇u)` is nonnegative (convexity + ellipticity + `φ ≥ 0`),
  hence the tested identity forces the subsolution inequality
  `∫ Σᵢⱼ aᵢⱼ pᵢ Φ'(u) ∂ⱼφ ≤ 0`;
* `convex_subsolution_inequality_of_subsolution` — the variant for `u` only a
  weak **sub**solution and `Φ` nondecreasing: then `ψ = Φ'(u)φ ≥ 0` is an
  admissible nonnegative test (witnessed in the conclusion), the tested
  quantity is `≤ 0`, and the same sign chain applies;
* `memLp_comp_of_lipschitz`, `memLp_deriv_mul_of_bounded` — the `L²`
  membership bounds `|Φ(u)| ≤ M|u|` (for `Φ(0) = 0`) and `|Φ'(u)pᵢ| ≤ M|pᵢ|`
  behind `Φ(u) ∈ H¹` and part (iii);
* `mem_zeroTrace_of_tendsto` — the closed-subspace limit step behind
  `Φ(u) ∈ H¹₀` for `u ∈ H¹₀`, `Φ` globally Lipschitz, `Φ(0) = 0`.
-/

open MeasureTheory Real

namespace Elliptic

/-- **A differentiable convex function on `ℝ` has nonnegative second
derivative**: convexity makes `deriv Φ` monotone, and the derivative of a
monotone function is nonnegative (whether or not it exists classically —
Mathlib's `deriv` junk value is `0`). -/
theorem deriv2_nonneg_of_convexOn {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ Φ)
    (hdiff : Differentiable ℝ Φ) (s : ℝ) : 0 ≤ deriv (deriv Φ) s := by
  have hm : Monotone (deriv Φ) :=
    monotoneOn_univ.mp (hconv.monotoneOn_deriv fun x _ => hdiff x)
  exact hm.deriv_nonneg

variable {d : ℕ}

-- Abbreviation for the Euclidean space we work on.
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The convexity sign argument** (part (i) of the source problem, smooth
convex case). Data: coefficients `a` with the ellipticity lower bound
(`0 ≤ lam` suffices for the sign), the weak gradient `p` of `u`, a `C²`-type
convex composite `Φ` with `Φ'' ≥ 0`, a nonnegative test `φ` with gradient
`Dφ`, and the **tested identity** — the weak formulation `∫ A∇u·∇ψ = 0`
evaluated at `ψ = Φ'(u)φ` with the product/chain rule
`∇ψ = Φ''(u) p φ + Φ'(u) Dφ` applied (hypothesized: admissibility of the test
and the weak product/chain rules, as in Problem 462).

Conclusion: the subsolution inequality `∫ Σᵢⱼ aᵢⱼ pᵢ Φ'(u) ∂ⱼφ ≤ 0`, i.e.
`∫ A∇(Φ(u))·∇φ ≤ 0` after the chain rule `∇(Φ(u)) = Φ'(u)∇u`.

Proof: split the tested identity; the curvature term
`∫ Φ''(u) φ (Σᵢⱼ aᵢⱼ pᵢ pⱼ)` is nonnegative pointwise since
`Σᵢⱼ aᵢⱼ pᵢ pⱼ ≥ lam |p|² ≥ 0` (ellipticity), `Φ'' ≥ 0` (convexity), and
`φ ≥ 0`. -/
theorem convex_subsolution_inequality
    {U : Set E} (hU : IsOpen U)
    (a : E → Fin d → Fin d → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hell_lower : ∀ x ∈ U, ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (u : E → ℝ) (p : E → Fin d → ℝ)
    (Φ : ℝ → ℝ) (hΦ'' : ∀ s, 0 ≤ deriv (deriv Φ) s)
    (φ : E → ℝ) (Dφ : E → Fin d → ℝ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hint_curv : IntegrableOn
      (fun x => ∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x)) U)
    (hint_flux : IntegrableOn
      (fun x => ∑ i, ∑ j, a x i j * p x i * (deriv Φ (u x) * Dφ x j)) U)
    (htested : ∫ x in U, (∑ i, ∑ j, a x i j * p x i *
        (deriv (deriv Φ) (u x) * p x j * φ x + deriv Φ (u x) * Dφ x j)) = 0) :
    ∫ x in U, (∑ i, ∑ j, a x i j * p x i * (deriv Φ (u x) * Dφ x j)) ≤ 0 := by
  -- Split the tested identity into curvature + flux terms
  have hsplit : ∫ x in U, (∑ i, ∑ j, a x i j * p x i *
      (deriv (deriv Φ) (u x) * p x j * φ x + deriv Φ (u x) * Dφ x j)) =
      (∫ x in U, (∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x))) +
      ∫ x in U, (∑ i, ∑ j, a x i j * p x i * (deriv Φ (u x) * Dφ x j)) := by
    rw [← integral_add hint_curv hint_flux]
    congr 1; ext x
    simp only [mul_add, Finset.sum_add_distrib]
  -- The curvature term is pointwise nonnegative on U
  have hcurv_nonneg : 0 ≤ ∫ x in U,
      (∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x)) := by
    apply setIntegral_nonneg hU.measurableSet
    intro x hx
    have hfact : ∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x) =
        deriv (deriv Φ) (u x) * φ x * ∑ i, ∑ j, a x i j * p x i * p x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfact]
    have hpsd : 0 ≤ ∑ i, ∑ j, a x i j * p x i * p x j :=
      le_trans (mul_nonneg hlam (Finset.sum_nonneg fun i _ => sq_nonneg _))
        (hell_lower x hx (p x))
    exact mul_nonneg (mul_nonneg (hΦ'' (u x)) (hφ_nonneg x)) hpsd
  linarith [htested, hsplit]

/-- **The subsolution variant** (part (ii) of the source problem, smooth
case): if `u` is only a weak **sub**solution and `Φ` is additionally
nondecreasing (`Φ' ≥ 0`), the same conclusion holds. The test function
`ψ = Φ'(u)φ` is now **nonnegative** (`Φ' ≥ 0`, `φ ≥ 0` — the reason for the
source's extra monotonicity condition), so it is admissible for the
subsolution inequality: the tested quantity is `≤ 0` rather than `= 0`
(`htested_le`). The curvature term is nonnegative by the identical sign chain,
so the flux term is still `≤ 0`. -/
theorem convex_subsolution_inequality_of_subsolution
    {U : Set E} (hU : IsOpen U)
    (a : E → Fin d → Fin d → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hell_lower : ∀ x ∈ U, ∀ ξ : Fin d → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (u : E → ℝ) (p : E → Fin d → ℝ)
    (Φ : ℝ → ℝ) (hΦ'' : ∀ s, 0 ≤ deriv (deriv Φ) s)
    (φ : E → ℝ) (Dφ : E → Fin d → ℝ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hint_curv : IntegrableOn
      (fun x => ∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x)) U)
    (hint_flux : IntegrableOn
      (fun x => ∑ i, ∑ j, a x i j * p x i * (deriv Φ (u x) * Dφ x j)) U)
    -- the subsolution inequality tested at the nonnegative `ψ = Φ'(u)φ`
    (htested_le : ∫ x in U, (∑ i, ∑ j, a x i j * p x i *
        (deriv (deriv Φ) (u x) * p x j * φ x + deriv Φ (u x) * Dφ x j)) ≤ 0) :
    ∫ x in U, (∑ i, ∑ j, a x i j * p x i * (deriv Φ (u x) * Dφ x j)) ≤ 0 := by
  have hsplit : ∫ x in U, (∑ i, ∑ j, a x i j * p x i *
      (deriv (deriv Φ) (u x) * p x j * φ x + deriv Φ (u x) * Dφ x j)) =
      (∫ x in U, (∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x))) +
      ∫ x in U, (∑ i, ∑ j, a x i j * p x i * (deriv Φ (u x) * Dφ x j)) := by
    rw [← integral_add hint_curv hint_flux]
    congr 1; ext x
    simp only [mul_add, Finset.sum_add_distrib]
  have hcurv_nonneg : 0 ≤ ∫ x in U,
      (∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x)) := by
    apply setIntegral_nonneg hU.measurableSet
    intro x hx
    have hfact : ∑ i, ∑ j, a x i j * p x i * (deriv (deriv Φ) (u x) * p x j * φ x) =
        deriv (deriv Φ) (u x) * φ x * ∑ i, ∑ j, a x i j * p x i * p x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfact]
    have hpsd : 0 ≤ ∑ i, ∑ j, a x i j * p x i * p x j :=
      le_trans (mul_nonneg hlam (Finset.sum_nonneg fun i _ => sq_nonneg _))
        (hell_lower x hx (p x))
    exact mul_nonneg (mul_nonneg (hΦ'' (u x)) (hφ_nonneg x)) hpsd
  linarith [htested_le, hsplit]

/-- The nonnegativity of the test function `ψ = Φ'(u)φ` used in part (ii):
for nondecreasing differentiable `Φ` (so `Φ' ≥ 0` pointwise via
`Monotone.deriv_nonneg`) and `φ ≥ 0`. This is what makes `ψ` admissible for
the subsolution inequality and explains the source's condition `Φ' ≥ 0`. -/
theorem test_nonneg_of_monotone {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ)
    (φ : E → ℝ) (hφ_nonneg : ∀ x, 0 ≤ φ x) (u : E → ℝ) (x : E) :
    0 ≤ deriv Φ (u x) * φ x :=
  mul_nonneg hΦ_mono.deriv_nonneg (hφ_nonneg x)

/-! ### `Lᵖ` membership bounds (parts (i) and (iii)) -/

/-- **`Lᵖ` membership of the composition** (the `|Φ(u)| ≤ M|u|` bound of the
source, for `Φ(0) = 0`): a globally `M`-Lipschitz `Φ` with `Φ(0) = 0`
composed with `u ∈ Lᵖ(μ)` stays in `Lᵖ(μ)`. For general Lipschitz `Φ` (as in
part (i), where only local membership is claimed) apply this to
`Φ - Φ(0)` on a finite-measure compact piece. -/
theorem memLp_comp_of_lipschitz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ENNReal} {u : α → ℝ}
    {Φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hΦ_lip : ∀ a b, |Φ a - Φ b| ≤ M * |a - b|) (hΦ0 : Φ 0 = 0)
    (hu : MemLp u p μ) : MemLp (fun x => Φ (u x)) p μ := by
  have hlip : LipschitzWith (Real.toNNReal M) Φ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM]
      exact hΦ_lip a b
  exact hlip.comp_memLp hΦ0 hu

/-- **`Lᵖ` membership of the weak gradient of the composition** (the
`|Φ'(u)pᵢ| ≤ M|pᵢ|` bound of the source): if `|Φ'| ≤ M` everywhere and the
weak partial `pᵢ ∈ Lᵖ(μ)`, then `Φ'(u)·pᵢ ∈ Lᵖ(μ)`. Measurability of
`deriv Φ` comes from Mathlib's `measurable_deriv`. -/
theorem memLp_deriv_mul_of_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ENNReal} {u pi : α → ℝ}
    {Φ : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |deriv Φ s| ≤ M)
    (hu_meas : AEMeasurable u μ) (hpi : MemLp pi p μ) :
    MemLp (fun x => deriv Φ (u x) * pi x) p μ := by
  have hmeas : AEStronglyMeasurable (fun x => deriv Φ (u x) * pi x) μ :=
    (((measurable_deriv Φ).comp_aemeasurable hu_meas).aestronglyMeasurable).mul
      hpi.aestronglyMeasurable
  refine MemLp.of_le_mul (c := M) hpi hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM (u x)) (abs_nonneg _)

/-! ### The `ε → 0` passage (from smooth convex `Φε` to Lipschitz convex `Φ`) -/

/-- **The limit passage `ε → 0`** (the source's step (20)–(4)): if each smooth
convex mollification satisfies the subsolution inequality
`∫ hseq k ≤ 0` (with `hseq k x = Σᵢⱼ aᵢⱼ pᵢ Φε'(u) ∂ⱼφ`), the integrands
converge a.e. (`Φε'(u)∇u → Φ'(u)∇u` off the null set `u⁻¹(N)`, using the
Sobolev level-set property (10) and the countability of the
nondifferentiability set of a convex function), and they admit an integrable
majorant (`|Φε'| ≤ L` uniformly — the source's `L|∇u|·|A|·|∇φ|` bound), then
the limit satisfies `∫ h ≤ 0`. Dominated convergence + "limits preserve `≤`". -/
theorem flux_nonpos_of_dominated_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {hseq : ℕ → α → ℝ} {h bound : α → ℝ}
    (hmeas : ∀ k, AEStronglyMeasurable (hseq k) μ)
    (hbound_int : Integrable bound μ)
    (hbound : ∀ k, ∀ᵐ x ∂μ, ‖hseq k x‖ ≤ bound x)
    (hae : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => hseq k x) Filter.atTop (nhds (h x)))
    (hle : ∀ k, ∫ x, hseq k x ∂μ ≤ 0) :
    ∫ x, h x ∂μ ≤ 0 :=
  le_of_tendsto'
    (tendsto_integral_of_dominated_convergence bound hmeas hbound_int hbound hae) hle

/-- **The zero-trace closure step** (part (iii)): membership in `H¹₀` — the
closure of the smooth compactly supported functions in `H¹` — passes to
limits. Given approximations `vseq k ∈ S` (in this repo's `H¹₀` design,
`S = WkpU0.baseSet`, whose closure is the zero-trace submodule `HkU0`) with
`vseq k → v` in the ambient norm, `v` lies in the closure. This is the limit
step of the source's argument (12): approximate `u ∈ H¹₀` by `uₖ ∈ C_c^∞`,
compose with the Lipschitz `Φ`, and pass to the limit. -/
theorem mem_zeroTrace_of_tendsto {X : Type*} [TopologicalSpace X]
    {S : Set X} {vseq : ℕ → X} {v : X}
    (hmem : ∀ k, vseq k ∈ S)
    (hlim : Filter.Tendsto vseq Filter.atTop (nhds v)) :
    v ∈ closure S :=
  mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

end Elliptic
