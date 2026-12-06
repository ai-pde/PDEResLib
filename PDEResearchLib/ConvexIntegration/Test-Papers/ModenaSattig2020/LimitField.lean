import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.LimitDensity

/-!
# Full dimensional concentration, IV: the limit field `u ∈ C([0,1]; L^{p'})`

The increments `‖u_{q+1}(t) − u_q(t)‖_{L^{p'}} ≤ M a_q / σ` of the iteration (2.4b) are summable
uniformly on `[0,1]`, so the generic machinery `LpSummableSeq` of `LimitDensity.lean` gives the
limit field `u = lim u_q` in `C([0,1]; L^{p'}(𝕋^{n+1}))` (part (i) of Theorem 1.2), with
`u(t) = u₀(t)` where `R₀(t) = 0` (part (iii)) and `‖u(t) − u₀(t)‖_{L^{p'}} ≤ M (K + 2) / σ`
(behind part (iv')).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration.ModenaSattig

namespace IterationData

variable {n : ℕ} {p p' : ℝ} (D : IterationData n p p')

/-- The sequence `u_q`, with increments `≤ M a_q / σ` in `L^{p'}` (2.4b), constant where
`R₀(t) = 0` (2.4e). -/
noncomputable def uSeq : LpSummableSeq n (Fin (n + 1) → ℝ) (ENNReal.ofReal p') where
  F q := (D.sq q).u
  smooth q := (D.sq q).u_smooth
  b q := D.M * D.a q / D.σ
  summable := by
    have : (fun q => D.M * D.a q / D.σ) = fun q => (D.M / D.σ) * D.a q := by
      funext q; ring
    rw [this]
    exact D.summable_a.mul_left _
  le q _ ht := D.eLpNorm_u_succ_sub_le q ht
  Z := {t | D.s₀.R t = 0}
  const _ ht hZ q := (D.eq_of_R₀_eq_zero ht hZ q).2.1

variable [Fact (1 ≤ ENNReal.ofReal p')]

/-- The limit field: `u(t) = u₀(t)` where `R₀(t) = 0`, `u(t) = lim_q u_q(t)` (in `L^{p'}`)
otherwise. -/
noncomputable def u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := D.uSeq.f

/-- **Part (iii)** for the field: `u(t) = u₀(t)` where `R₀(t) = 0`. -/
theorem u_eq_of_R₀_eq_zero {t : ℝ} (hR : D.s₀.R t = 0) : D.u t = D.s₀.u t :=
  D.uSeq.f_eq_of_mem hR

theorem memLp_u {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MemLp (D.u t) (ENNReal.ofReal p') (vol (Fin (n + 1))) :=
  D.uSeq.memLp_f ht

/-- **Part (i), field**: `u ∈ C([0,1]; L^{p'}(𝕋^{n+1}))`. -/
theorem continuousLp_u : ContinuousLp D.u (ENNReal.ofReal p') (Icc 0 1) := D.uSeq.continuousLp_f

/-- The estimate behind **(iv')**: `‖u(t) − u₀(t)‖_{L^{p'}} ≤ M (K + 2) / σ` on `[0, 1]`. -/
theorem eLpNorm_u_sub_u₀_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun x => D.u t x - D.s₀.u t x) (ENNReal.ofReal p') (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (D.M * (D.K + 2) / D.σ) := by
  refine D.uSeq.eLpNorm_f_sub_le ht fun N => ?_
  show ∑ q ∈ Finset.range N, D.M * D.a q / D.σ ≤ D.M * (D.K + 2) / D.σ
  have e : ∑ q ∈ Finset.range N, D.M * D.a q / D.σ
      = D.M / D.σ * ∑ q ∈ Finset.range N, D.a q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (D.sum_a_le N) (div_pos D.M_pos D.σ_pos).le

/-- `‖u_q(t) − u(t)‖_{L^{p'}} → 0` for every `t ∈ [0, 1]`. -/
theorem tendsto_eLpNorm_u_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q => eLpNorm (fun x => (D.sq q).u t x - D.u t x) (ENNReal.ofReal p')
      (vol (Fin (n + 1)))) atTop (𝓝 0) :=
  D.uSeq.tendsto_eLpNorm_sub ht

theorem tendstoLocUnifLp_u :
    TendstoLocUnifLp (fun q => (D.sq q).u) D.u (ENNReal.ofReal p') :=
  D.uSeq.tendstoLocUnifLp_f

theorem locBddLp_u : LocBddLp D.u (ENNReal.ofReal p') := D.uSeq.locBddLp_f

end IterationData

end ConvexIntegration.ModenaSattig
