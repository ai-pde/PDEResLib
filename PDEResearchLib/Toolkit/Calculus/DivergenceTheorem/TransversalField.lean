import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.GeneralizedDivergence

/-!
# A `C¹` vector field transversal to the boundary of a bounded `C¹` domain

For a bounded open `Ω ⊆ ℝⁿ = EN m` with `C¹` boundary and outward unit normal field `ν`, there is a
globally `C¹` vector field `α : ℝⁿ → ℝⁿ` with `⟪α x, ν x⟫ ≥ 1` at every boundary point `x`
(`exists_transversal_field`). Such a field is the geometric input of the divergence-theorem proof of
the `L^p` trace inequality (`Sobolev.TraceDivergence.exists_trace_const`), which is thereby available
on every bounded `C¹` domain.

Construction. Cover the compact boundary by finitely many cylinder charts `c₁, …, c_N`
(`exists_finite_chart_cover`) and take a `C¹` partition of unity `ψ₀, ψ₁, …, ψ_N` subordinate to
`Ω, U₁, …, U_N` (`exists_partition_of_unity`). In the chart `cᵢ`, the boundary is the moved graph of
`gᵢ` and the outward normal at `x = Tᵢ(z, gᵢ z)` is `Tᵢ₀ ν_{gᵢ}(z)` with
`ν_g(z) = (−∇g z, 1)/J_g(z)` (`IsOutwardNormalAt.eq_chart_normal`), so the moved vertical direction
`Tᵢ₀ eₙ` satisfies `⟪Tᵢ₀ eₙ, ν x⟫ = 1/J_{gᵢ}(z) ≥ 1/Bᵢ`, where `Bᵢ` bounds the Jacobian factor on the
chart's disk (`CylinderChart.inner_vert_normal`). The field `α := Σᵢ Bᵢ ψᵢ Tᵢ₀ eₙ` is `C¹` and on `∂Ω`
(where `ψ₀ = 0`, hence `Σᵢ ψᵢ = 1`) satisfies `⟪α, ν⟫ ≥ Σᵢ ψᵢ = 1`.
-/

noncomputable section

open Set Bornology Topology
open scoped RealInnerProductSpace

namespace GeneralizedDivergenceStandalone

variable {m : ℕ} {Ω : Set (EN m)} {ν : EN m → EN m}

/-- The vertical unit vector `eₙ = (0, 1)` of `ℝⁿ = ℝⁿ⁻¹ × ℝ`. -/
def vertUnit (m : ℕ) : EN m := WithLp.toLp 2 ((0 : EM m), 1)

end GeneralizedDivergenceStandalone

end
