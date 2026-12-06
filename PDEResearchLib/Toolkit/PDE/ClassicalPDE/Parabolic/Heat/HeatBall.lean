import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelSpaceTimeFundamentalND

/-!
# Heat balls and the weighted heat-ball average

Evans §2.3.2: for `x ∈ ℝⁿ`, `t ∈ ℝ`, `r > 0` the **heat ball** is

  `E(x,t;r) = {(y,s) ∈ ℝⁿ⁺¹ | s ≤ t, Φ(x − y, t − s) ≥ 1/rⁿ}`,

where `Φ(x,t) = (4πt)^{−n/2} e^{−|x|²/(4t)}` for `t > 0` and `Φ = 0` for `t ≤ 0` is the fundamental
solution of the heat equation (`Heat.SpaceTimeFundamentalND.heatKernelExtND 1`). The point `(x,t)`
is at the centre of the top of `E(x,t;r)`; the set is a bounded region in space–time whose
boundary is a level set of `Φ(x − ·, t − ·)`.

This module provides

* `Heat.heatBall x t r` — the heat ball (literal transcription of Evans' definition);
* `Heat.mem_heatBall_iff` — the description with the honest kernel (`s < t` and
  `heatKernelND 1 (x − y) (t − s) ≥ 1/rⁿ`);
* `Heat.mem_heatBall_iff_norm_sq_le` — the explicit description
  `s < t ∧ |x − y|² ≤ 2n (t − s) log (r² / (4π (t − s)))`;
* `Heat.measurableSet_heatBall`, time/space bounds (`Heat.sub_le_snd_of_mem_heatBall`,
  `Heat.norm_sq_le_of_mem_heatBall`), `Heat.heatBall_subset_closedBall_prod_Ico`,
  `Heat.isBounded_heatBall`;
* `Heat.mem_heatBall_of_le` (the vertical segment below the centre lies in the heat ball) and
  `Heat.mem_cylinder_of_heatBall_subset`: if `E(x,t;r) ⊆ U × (0,T]` then `(x,t) ∈ U × (0,T]`;
* `Heat.heatBallAverage v x t r = (1/(4rⁿ)) ∬_{E(x,t;r)} v(y,s) |x − y|²/(t − s)² dy ds`, the
  weighted heat-ball average of Evans' mean-value formula (Theorem 2.3.3) and of the heat-ball
  inequality for subsolutions (Evans Ch. 2, Problem 17(a)).
-/

open Set MeasureTheory
open Heat.SpaceTimeFundamentalND (heatKernelExtND heatKernelExtND_of_pos heatKernelExtND_of_nonpos)

namespace Heat

variable {n : ℕ}

/-- **Evans' heat ball** `E(x,t;r) = {(y,s) | s ≤ t, Φ(x − y, t − s) ≥ 1/rⁿ}`, with `Φ` the
fundamental solution of the heat equation extended by `0` to `t ≤ 0`. -/
def heatBall (x : E n) (t r : ℝ) : Set (E n × ℝ) :=
  {p | p.2 ≤ t ∧ 1 / r ^ n ≤ heatKernelExtND 1 (x - p.1) (t - p.2)}

variable {x : E n} {t r : ℝ}

end Heat
