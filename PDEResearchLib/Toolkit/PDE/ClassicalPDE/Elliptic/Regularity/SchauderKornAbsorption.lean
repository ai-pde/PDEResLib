import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.NonDivergenceOperator
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.C2NormDecomposition

/-!
# Schauder estimate for a near-Laplacian operator from a Korn estimate (rearrangement + absorption)

Let `L₀u = Σᵢⱼ aᵢⱼ ∂ᵢⱼu + Σᵢ bᵢ ∂ᵢu` on a set `Ω ⊆ ℝⁿ` with coefficients close to the Laplacian,
`|aᵢⱼ − δᵢⱼ| < ε`, and `‖aᵢⱼ‖_{C^α(Ω̄)}, ‖bᵢ‖_{C^α(Ω̄)} ≤ B`. Suppose a **Korn estimate**

  `[∂ᵢⱼv]_{α;Ω} ≤ C_K [Δv]_{α;Ω}`   for every admissible `v ∈ C^{2,α}(Ω̄)`   (K)

is available as a black box on some class `P` of admissible functions (e.g. the boundary Korn
estimate of MIT 18.156 Spring 2016, Problem Set 2: `Ω = H` the half-space, `P v` = "`v` has compact
support and `v = 0` on `∂H`"; or the interior estimate for compactly supported functions). Then
for `ε = ε(n, C_K)` small, every admissible `u ∈ C^{2,α}(Ω̄)` satisfies the Schauder-type estimate

  `‖u‖_{C^{2,α}(Ω̄)} ≤ C(n, B, α, C_K, Ω) (‖L₀u‖_{C^α(Ω̄)} + ‖u‖_{C²(Ω̄)})`.

The proof is the textbook **rearrangement trick**:

* `Elliptic.Schauder.sum_hessianEntry_diag_eq` — the pointwise rearrangement
  `Δu = L₀u + Σᵢⱼ (δᵢⱼ − aᵢⱼ) ∂ᵢⱼu − Σᵢ bᵢ ∂ᵢu`;
* `Elliptic.Schauder.holderSeminorm_sum_hessianEntry_diag_le` — the Hölder product inequality
  (`HolderSpace.holderSeminorm_mul_le`) applied to each term:
  `[Δu]_α ≤ [L₀u]_α + Σᵢⱼ (ε [∂ᵢⱼu]_α + B sup|∂ᵢⱼu|) + Σᵢ (B [∂ᵢu]_α + B sup|∂ᵢu|)`;
* the **mean value bound** `[∂ᵢu]_α ≤ K ρ^{1−α} Σⱼ sup|∂ⱼᵢu| + 2ρ^{−α} sup|∂ᵢu|` on a
  chain-quasiconvex `Ω` (`HolderSpace.holderSeminorm_fderiv_single_le_of_isChainQuasiconvex`;
  `K = 1`, any `ρ`, on convex sets such as the half-space), so that every term except the one
  containing `[D²u]_α` is bounded by `C(n, B, α, Ω) (‖L₀u‖_α + ‖u‖_{C²})`;
* **absorption**: by (K), `[D²u]_α ≤ C_K n² ε [D²u]_α + C(…)(‖L₀u‖_α + ‖u‖_{C²})`; with
  `ε ≤ (2 C_K n²)⁻¹` the first term is absorbed (`Elliptic.Schauder.ennreal_le_two_mul_of_le_half_add`),
  and `‖u‖_{C^{2,α}} = ‖u‖_{C²} + Σᵢⱼ [∂ᵢⱼu]_α` (`HolderSpace.holderC2ENorm_eq_c2ENorm_add`) gives
  the estimate (`Elliptic.Schauder.exists_eps_holderC2ENorm_le_of_korn_black_box`).

**Pure second-order version (MIT 18.156 Spring 2016, Problem Set 1, Problem 1).** For `L = Σᵢⱼ aᵢⱼ∂ᵢⱼ`
(no first-order terms) the same rearrangement gives the sharper seminorm estimate

  `[D²u]_α ≤ C(n, B, C_K) ([Lu]_α + ‖D²u‖_{C⁰})`,   `[D²u]_α = maxᵢⱼ [∂ᵢⱼu]_α`, `‖D²u‖_{C⁰} = maxᵢⱼ sup|∂ᵢⱼu|`,

on an arbitrary set `Ω` (no mean value bound is needed since no `[Du]_α` term appears):
`Elliptic.Schauder.sum_hessianEntry_diag_eq_pure` (rearrangement),
`Elliptic.Schauder.holderSeminorm_sum_hessianEntry_diag_le_pure` (product inequality:
`[Δu]_α ≤ [Lu]_α + Σᵢⱼ (ε [∂ᵢⱼu]_α + B sup|∂ᵢⱼu|)`), and
`Elliptic.Schauder.exists_eps_iSup_holderSeminorm_hessian_le_of_korn_black_box` (absorption with
`ε = 1/(2(n² max(C_K,0) + 1))`, `C = 2 max(C_K,0)(1 + n² max(B,0)) + 1`).

All norms are the extended-real quantities of `HolderSpace` over `Ω` (`holderENorm α · Ω`,
`holderSeminorm α · Ω`, `c2ENorm · Ω`, `holderC2ENorm α · Ω`); `u ∈ C^{2,α}(Ω̄)` is `u ∈ C²(Ω)` with
`holderC2ENorm α u Ω < ∞`. The coordinate derivatives are `∂ᵢu x = fderiv ℝ u x eᵢ` and
`∂ᵢⱼu x = Elliptic.hessianEntry u x i j`, and `Δu x = Σᵢ hessianEntry u x i i`.
-/

open ENNReal Set HolderSpace GeneralizedDivergenceStandalone

namespace Elliptic.Schauder

variable {n : ℕ}

/-! ### Pure second-order operators: `[D²u]_α ≤ C ([Lu]_α + ‖D²u‖_{C⁰})` -/

end Elliptic.Schauder
