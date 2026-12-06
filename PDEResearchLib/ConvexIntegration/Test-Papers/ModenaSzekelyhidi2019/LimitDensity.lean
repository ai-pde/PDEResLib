import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Iteration
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitContinuity
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitWeak
import PDEResearchLib.ConvexIntegration.Library.Scheme.LpSummable

/-!
# Non-renormalized solutions, III: the limit density `ρ ∈ C([0,1]; L¹)`

The increments `‖ρ_{q+1}(t) − ρ_q(t)‖_{L¹} ≤ M σ a_q` of the iteration (`Iteration.lean`) are
summable uniformly on `[0,1]`, so the sequence `ρ_q(t)`, viewed in `L¹(𝕋^{n+1})` through the
library's `IsSmoothPeriodic.toLp`, converges uniformly on `[0,1]` to a limit `limρ t ∈ L¹`
(estimate (43) of the paper). This is the `LocallySummableIncrements` mechanism of
`Scheme/Convergence.lean`, with the constant family of sets `I q = [0,1]`.

The concrete density is `ρ t = ρ₀ t` where `R₀(t) = 0` (so that part (c) of Theorem 1.2 holds as an
equality of functions) and `ρ t = limρ t` otherwise; the two agree a.e. (`ρ_ae_eq`). We prove

* `memLp_ρ`, `continuousLp_ρ`: `ρ ∈ C([0,1]; L¹(𝕋^{n+1}))` (part (a));
* `eLpNorm_ρ_sub_ρ₀_le`: `‖ρ(t) − ρ₀(t)‖_{L¹} ≤ M σ (K + 2)` (the estimate behind (d));
* `ρ_eq_of_R₀_eq_zero`: `ρ(t) = ρ₀(t)` where `R₀(t) = 0` (part (c));
* `tendstoLocUnifLp_ρ`, `locBddLp_ρ`: the hypotheses on `ρ` of the passage to the limit in the weak
  formulation (`Transport/Limit.lean`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal Classical

namespace ConvexIntegration.NonRenormalized

namespace IterationData

variable {n : ℕ} (D : IterationData n)

/-- The sequence `ρ_q`, with increments `≤ M σ a_q` in `L¹` (41), constant where `R₀(t) = 0`; an
instance of the library's `LpSummableSeq` with `r = 1`. -/
noncomputable def ρSeq : LpSummableSeq n ℝ 1 where
  F q := (D.sq q).ρ
  smooth q := (D.sq q).ρ_smooth
  b q := D.M * D.σ * D.a q
  summable := D.summable_a.mul_left _
  le q _ ht := D.eLpNorm_ρ_succ_sub_le q ht
  Z := {t | D.s₀.R t = 0}
  const _ ht hZ q := (D.eq_of_R₀_eq_zero ht hZ q).1

/-- The limit density: `ρ(t) = ρ₀(t)` where `R₀(t) = 0`, `ρ(t) = lim_q ρ_q(t)` (in `L¹`)
otherwise. -/
noncomputable def ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ := D.ρSeq.f

theorem ρ_eq_of_R₀_eq_zero {t : ℝ} (hR : D.s₀.R t = 0) : D.ρ t = D.s₀.ρ t :=
  D.ρSeq.f_eq_of_mem hR

theorem memLp_ρ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (D.ρ t) 1 (vol (Fin (n + 1))) :=
  D.ρSeq.memLp_f ht

/-- **Part (a)**: `ρ ∈ C([0,1]; L¹(𝕋^{n+1}))`. -/
theorem continuousLp_ρ : ContinuousLp D.ρ 1 (Icc 0 1) := D.ρSeq.continuousLp_f

/-- The estimate behind **(d)**: `‖ρ(t) − ρ₀(t)‖_{L¹} ≤ M σ (K + 2)` on `[0, 1]`. -/
theorem eLpNorm_ρ_sub_ρ₀_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun x => D.ρ t x - D.s₀.ρ t x) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (D.M * D.σ * (D.K + 2)) := by
  refine D.ρSeq.eLpNorm_f_sub_le ht fun N => ?_
  show ∑ q ∈ Finset.range N, D.M * D.σ * D.a q ≤ D.M * D.σ * (D.K + 2)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (D.sum_a_le N) (mul_pos D.M_pos D.σ_pos).le

theorem tendstoLocUnifLp_ρ : TendstoLocUnifLp (fun q => (D.sq q).ρ) D.ρ 1 :=
  D.ρSeq.tendstoLocUnifLp_f

theorem locBddLp_ρ : LocBddLp D.ρ 1 := D.ρSeq.locBddLp_f

end IterationData

end ConvexIntegration.NonRenormalized
