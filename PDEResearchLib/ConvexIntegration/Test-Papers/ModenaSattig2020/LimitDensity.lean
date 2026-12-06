import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Iteration
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitWeak
import PDEResearchLib.ConvexIntegration.Library.Scheme.LimitContinuity
import PDEResearchLib.ConvexIntegration.Library.Scheme.LpSummable

/-!
# Full dimensional concentration, III: limits in `C([0,1]; L^r)`, and the limit density

**Generic part.** A sequence `F_q` of smooth periodic space-time functions whose increments
`‖F_{q+1}(t) − F_q(t)‖_{L^r}` are bounded on `[0,1]` by a summable sequence `b_q` (and which is
constant in `q` at the times of a set `Z`) converges, through the library's
`IsSmoothPeriodic.toLp` and the `LocallySummableIncrements` mechanism of
`Scheme/Convergence.lean`, uniformly on `[0,1]` in `L^r(𝕋^{n+1})` to a limit `lim t`. This is
packaged in the library's `LpSummableSeq` (`Library/Scheme/LpSummable.lean`); the concrete limit function is `f t = F_0 t` on `Z` and
`f t = lim t` otherwise (the two agree a.e.), and we prove

* `memLp_f`, `continuousLp_f`: `f ∈ C([0,1]; L^r(𝕋^{n+1}))`;
* `eLpNorm_f_sub_le`: `‖f(t) − F_0(t)‖_{L^r} ≤ B` whenever `∑_{q<N} b_q ≤ B` for all `N`;
* `f_eq_of_mem`: `f(t) = F_0(t)` on `Z`;
* `tendstoLocUnifLp_f`, `locBddLp_f`, `tendsto_eLpNorm_sub`: the hypotheses of the passage to the
  limit in the weak formulation (`Transport/Limit.lean`).

The generic part is used twice: for the density (`L^p`, this file) and for the field (`L^{p'}`,
`LimitField.lean`).

**The density.** For the iteration of `Iteration.lean`, `ρ_q` has increments `≤ M σ a_q` in
`L^p` (2.4a), so `ρ = lim ρ_q ∈ C([0,1]; L^p)` (part (i) of Theorem 1.2), `ρ(t) = ρ₀(t)` where
`R₀(t) = 0`, and `‖ρ(t) − ρ₀(t)‖_{L^p} ≤ M σ (K + 2)` (behind part (iv)).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal Classical

namespace ConvexIntegration.ModenaSattig


/-! ### The limit density -/

namespace IterationData

variable {n : ℕ} {p p' : ℝ} (D : IterationData n p p')

/-- The sequence `ρ_q`, with increments `≤ M σ a_q` in `L^p` (2.4a), constant where
`R₀(t) = 0` (2.4e). -/
noncomputable def ρSeq : LpSummableSeq n ℝ (ENNReal.ofReal p) where
  F q := (D.sq q).ρ
  smooth q := (D.sq q).ρ_smooth
  b q := D.M * D.σ * D.a q
  summable := D.summable_a.mul_left _
  le q _ ht := D.eLpNorm_ρ_succ_sub_le q ht
  Z := {t | D.s₀.R t = 0}
  const _ ht hZ q := (D.eq_of_R₀_eq_zero ht hZ q).1

variable [Fact (1 ≤ ENNReal.ofReal p)]

/-- The limit density: `ρ(t) = ρ₀(t)` where `R₀(t) = 0`, `ρ(t) = lim_q ρ_q(t)` (in `L^p`)
otherwise. -/
noncomputable def ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ := D.ρSeq.f

theorem ρ_eq_of_R₀_eq_zero {t : ℝ} (hR : D.s₀.R t = 0) : D.ρ t = D.s₀.ρ t :=
  D.ρSeq.f_eq_of_mem hR

theorem memLp_ρ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (D.ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))) :=
  D.ρSeq.memLp_f ht

/-- **Part (i), density**: `ρ ∈ C([0,1]; L^p(𝕋^{n+1}))`. -/
theorem continuousLp_ρ : ContinuousLp D.ρ (ENNReal.ofReal p) (Icc 0 1) := D.ρSeq.continuousLp_f

/-- The estimate behind **(iv)**: `‖ρ(t) − ρ₀(t)‖_{L^p} ≤ M σ (K + 2)` on `[0, 1]`. -/
theorem eLpNorm_ρ_sub_ρ₀_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun x => D.ρ t x - D.s₀.ρ t x) (ENNReal.ofReal p) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (D.M * D.σ * (D.K + 2)) := by
  refine D.ρSeq.eLpNorm_f_sub_le ht fun N => ?_
  show ∑ q ∈ Finset.range N, D.M * D.σ * D.a q ≤ D.M * D.σ * (D.K + 2)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (D.sum_a_le N) (mul_pos D.M_pos D.σ_pos).le

theorem tendstoLocUnifLp_ρ :
    TendstoLocUnifLp (fun q => (D.sq q).ρ) D.ρ (ENNReal.ofReal p) :=
  D.ρSeq.tendstoLocUnifLp_f

theorem locBddLp_ρ : LocBddLp D.ρ (ENNReal.ofReal p) := D.ρSeq.locBddLp_f

end IterationData

end ConvexIntegration.ModenaSattig
