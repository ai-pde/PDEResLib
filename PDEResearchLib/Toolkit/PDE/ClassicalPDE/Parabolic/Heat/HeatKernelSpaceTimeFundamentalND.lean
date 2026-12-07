import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.LaplacianBridge
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelBoundedDataND
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairingND
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat kernel as a space–time fundamental solution (`ℝⁿ × ℝ`)

Let `Φ(x,t) = (4πt)^{−n/2} e^{−|x|²/(4t)}` for `t > 0` and `Φ(x,t) = 0` for `t ≤ 0`
(`heatKernelExtND 1`). For every test function `ψ ∈ C_c^∞(ℝⁿ × ℝ)`,

  `∫_{ℝⁿ × ℝ} (Δₓψ + ∂ₜψ) Φ dx dt = −ψ(0,0)`        (`integral_heatAdjointOp_mul_heatKernelExtND`),

i.e. `Φ` is a fundamental solution of the heat operator `∂ₜ − Δ` with pole at the space–time origin
(`(∂ₜ − Δ)Φ = δ₍₀,₀₎` in the sense of distributions).

The proof is the classical `ε`-truncation argument:

* `heatAdjointOp ψ = Δₓψ + ∂ₜψ` is continuous with compact support
  (`continuous_heatAdjointOp`, `hasCompactSupport_heatAdjointOp`), so `(Δψ + ψₜ)Φ` is integrable on
  `ℝⁿ × ℝ` because `∫ₓ Φ(x,t) dx = 1` for `t > 0` (`integrable_mul_heatKernelExtND`);
* for fixed `t > 0`, two spatial integrations by parts give `∫ₓ Δψ Φ = ∫ₓ ψ ΔΦ = ∫ₓ ψ ∂ₜΦ`
  (`integral_laplacian_slice_mul_heatKernelND`; uses the heat equation `∂ₜΦ = ΔΦ`);
* Fubini and the fundamental theorem of calculus in `t` on `(ε, ∞)` turn the truncated integral
  `∫_{t>ε} ∫ₓ (Δψ + ψₜ)Φ` into the boundary term `−∫ₓ ψ(x,ε) Φ(x,ε) dx`
  (`integral_cutoff_eq_neg_boundary`);
* the boundary term tends to `−ψ(0,0)` as `ε ↓ 0` (approximate identity + uniform continuity of `ψ`,
  `tendsto_boundary_term`), and the truncated integrals tend to the full integral by dominated
  convergence.

The dimension is assumed positive (`0 < n`), as required by the library's approximate-identity
theorem `Heat.tendsto_heatConvolutionHKND_of_bounded_continuous`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Heat.SpaceTimeFundamentalND

open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

variable {n : ℕ}

/-! ## The heat kernel extended by zero to `t ≤ 0` -/

/-- `Φ(x,t) = heatKernelND α x t` for `t > 0`, and `0` for `t ≤ 0`. -/
noncomputable def heatKernelExtND (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  if 0 < t then heatKernelND α x t else 0

/-- If `0 < t`, then `heatKernelExtND α x t` equals `heatKernelND α x t`. -/
theorem heatKernelExtND_of_pos (α : ℝ) (x : E n) {t : ℝ} (ht : 0 < t) :
    heatKernelExtND α x t = heatKernelND α x t := if_pos ht

/-- If `t ≤ 0`, then `heatKernelExtND α x t` vanishes. -/
theorem heatKernelExtND_of_nonpos (α : ℝ) (x : E n) {t : ℝ} (ht : t ≤ 0) :
    heatKernelExtND α x t = 0 := if_neg (not_lt.mpr ht)

/-! ## Slices of a smooth function on `ℝⁿ × ℝ` -/

section Slices

variable {F : E n × ℝ → ℝ}

end Slices

/-! ## The operator `Δₓψ + ∂ₜψ` -/

section AdjointOp

variable {ψ : E n × ℝ → ℝ}

end AdjointOp

/-! ## Integrability against `Φ` on `ℝⁿ × ℝ` -/

/-! ## Spatial integration by parts at fixed time -/

section IBP

variable {ψ : E n × ℝ → ℝ}

end IBP

/-! ## The truncated identity -/

section Cutoff

variable {ψ : E n × ℝ → ℝ}

end Cutoff

/-! ## The limit `ε ↓ 0` and the fundamental-solution identity -/

section Limit

variable {ψ : E n × ℝ → ℝ}

end Limit

end Heat.SpaceTimeFundamentalND
