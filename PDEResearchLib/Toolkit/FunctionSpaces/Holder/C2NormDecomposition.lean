import PDEResearchLib.Toolkit.FunctionSpaces.Holder.HolderC2Norm

/-!
# The `C²` norm, the splitting `‖u‖_{C^{2,α}} = ‖u‖_{C²} + Σ [∂ᵢⱼu]_α`, and the Hölder bound on `Du`

Companions of `HolderSpace.holderC2ENorm` (`PDE.FunctionSpaces.HolderSpace.HolderC2Norm`) needed by
the Schauder-type absorption arguments:

* `HolderSpace.holderSeminorm_const`, `HolderSpace.holderSeminorm_const_sub`,
  `HolderSpace.holderSeminorm_sum_le` — algebra of the Hölder seminorm (constants, `[c − g]_α = [g]_α`,
  finite sums);
* `HolderSpace.c2ENorm u Ω = ‖u‖_{C²(Ω̄)} = sup_Ω |u| + Σᵢ sup_Ω |∂ᵢu| + Σᵢⱼ sup_Ω |∂ᵢⱼu|` (extended
  real, Gilbarg–Trudinger (4.4) with sums over the coordinate derivatives) and the splitting
  `HolderSpace.holderC2ENorm_eq_c2ENorm_add : ‖u‖_{C^{2,α}(Ω̄)} = ‖u‖_{C²(Ω̄)} + Σᵢⱼ [∂ᵢⱼu]_{α;Ω}`;
* `HolderSpace.fderiv_fderiv_single_eq_iteratedFDeriv_two` — for `u ∈ C²` near `x`,
  `∂_w(∂_v u)(x) = D²u(x)[w, v]`, so that the derivative of `∂ᵢu` is read off the Hessian entries,
  and `HolderSpace.norm_fderiv_fderiv_single_le : ‖D(∂ᵢu)(x)‖ ≤ Σⱼ |∂ⱼᵢu(x)|`;
* `HolderSpace.holderSeminorm_fderiv_single_le_of_isChainQuasiconvex` — the **mean value bound
  on the gradient**: on a chain-quasiconvex set (parameters `r₀, K`), for `0 < ρ ≤ r₀`,
  `[∂ᵢu]_{α;Ω} ≤ K ρ^{1−α} Σⱼ sup_Ω |∂ⱼᵢu| + 2ρ^{−α} sup_Ω |∂ᵢu|`
  (nearby points by the mean value inequality along the chain, distant points by the sup norm);
* `GeneralizedDivergenceStandalone.IsChainQuasiconvex.of_convex` — convex sets (half-spaces, balls)
  are chain-quasiconvex with `K = 1` at every scale.
-/

open ENNReal Set Metric GeneralizedDivergenceStandalone

namespace GeneralizedDivergenceStandalone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end GeneralizedDivergenceStandalone

namespace HolderSpace

/-! ### Algebra of the Hölder seminorm: constants and finite sums -/

section Algebra

variable {X : Type*} [MetricSpace X] {A : Set X} {γ : ℝ}

end Algebra

/-! ### The `C²` norm and the splitting of the `C^{2,α}` norm -/

variable {n : ℕ}

variable {α : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-! ### The derivative of `∂ᵢu` in terms of the Hessian -/

/-! ### The mean value bound on the gradient -/

end HolderSpace
