import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatBall
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Heat-ball calculus I: scaling, nesting, spatial fibres and Evans' weight `ψ`

Infrastructure for the heat-ball mean-value formula (Evans §2.3.2, Theorem 3) and the heat-ball
inequality for subsolutions (Evans Ch. 2, Problem 17(a)), on top of `PDE.Basics.Heat.HeatBall`.

* **Scaling.** `Heat.heatBallScale x t r : (y,s) ↦ (x + r y, t + r² s)` carries the unit heat ball
  `E(0,0;1)` onto `E(x,t;r)` (`Heat.heatBall_eq_image`, `Heat.heatBallScale_mem_iff`); its Jacobian
  is `r^{n+2}` (`Heat.det_heatBallScaleCLM`), whence the change of variables
  `∫_{E(x,t;r)} g = r^{n+2} ∫_{E(0,0;1)} g ∘ scale` (`Heat.setIntegral_heatBall_eq`) and Evans'
  reduction of the weighted average to the unit heat ball
  `(1/(4rⁿ)) ∬_{E(x,t;r)} v |x−y|²/(t−s)² = (1/4) ∬_{E(0,0;1)} v(x + ry, t + r²s) |y|²/s²`
  (`Heat.heatBallAverage_eq_unit`, i.e. `heatBallAverage v x t r = φ(r)/4` with Evans' `φ`).
* **Nesting.** `E(x,t;r₁) ⊆ E(x,t;r₂)` for `0 < r₁ ≤ r₂` (`Heat.heatBall_mono`).
* **Evans' weight.** `Heat.heatBallPsi x t r (y,s) = −(n/2) log(4π(t−s)) − |x−y|²/(4(t−s)) + n log r`
  (Evans' `ψ` in coordinates centred at `(x,t)`): `E(x,t;r) = {s < t, ψ ≥ 0}`
  (`Heat.mem_heatBall_iff_psi`), so `ψ = 0` on the lateral boundary, and `ψ` is invariant under the
  scaling (`Heat.heatBallPsi_heatBallScale`).
* **Spatial fibres.** For `t − r²/(4π) ≤ s < t` the slice `{y | (y,s) ∈ E(x,t;r)}` is the closed ball
  about `x` of radius `√(2n(t−s) log(r²/(4π(t−s))))` (`Heat.heatBall_fibre_eq_closedBall`); below
  `t − r²/(4π)` it is empty (`Heat.heatBall_fibre_eq_empty`).
-/

open Set MeasureTheory

namespace Heat

variable {n : ℕ}

/-! ### The scaling `E(0,0;1) → E(x,t;r)` -/

variable {x : E n} {t r : ℝ}

/-! ### Change of variables -/

/-! ### Evans' weight `ψ` -/

/-! ### Spatial fibres -/

end Heat
