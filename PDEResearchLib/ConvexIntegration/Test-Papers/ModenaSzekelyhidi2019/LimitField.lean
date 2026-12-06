import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Iteration
import PDEResearchLib.ConvexIntegration.Library.Transport.Limit
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks
import PDEResearchLib.ConvexIntegration.Library.Operators.AntidivergenceParam
import PDEResearchLib.ConvexIntegration.Library.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Library.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Library.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Library.Transport.WeakSolution
import PDEResearchLib.ConvexIntegration.Library.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Library.Torus.LpTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.Library.Scheme.ParameterLimits

/-!
# Non-renormalized solutions, IV: the limit field `u ∈ C([0,1] × 𝕋^{n+1})`

The increments `‖u_{q+1}(t) − u_q(t)‖_{C⁰} ≤ M a_q / σ` of the iteration are summable, so the
sequence `u_q(t, x)` converges uniformly on `[0,1] × ℝ^{n+1}` (estimate (44) of the paper); this is
again the `LocallySummableIncrements` mechanism of `Scheme/Convergence.lean`, now applied to the
space-time functions `(t, x) ↦ u_q(t, x)` on the constant family of sets `[0,1] × ℝ^{n+1}`.

The limit `u t x = lim_q u_q(t, x)` is defined pointwise. We prove

* `continuousOn_u`, `periodic_u`: `u` is continuous on `[0,1] × ℝ^{n+1}` and `u(t)` is periodic
  (part (a): `u ∈ C([0,1] × 𝕋^{n+1})`), hence `u(t) ∈ L^p(𝕋^{n+1})` for every `p` (`memLp_u`);
* `norm_u_sub_u₀_le`: `‖u − u₀‖_{C⁰} ≤ M (K + 2) / σ` (the estimate behind (d'));
* `u_eq_of_R₀_eq_zero`: `u(t) = u₀(t)` where `R₀(t) = 0` (part (c));
* `tendsto_eLpNorm_u_sub`, `tendstoLocUnifLp_u`, `locBddLp_u`: `u_q → u` in every `L^p`, uniformly
  in time, and the hypotheses on `u` (in `L^∞`) of the passage to the limit in the weak formulation.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration.NonRenormalized

/-- Every positive `ε ∈ ℝ≥0∞` dominates `ENNReal.ofReal r` for some real `r > 0`. -/
theorem exists_pos_ofReal_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
  refine ⟨(min ε 1).toReal, ENNReal.toReal_pos ?_ (by simp), ?_⟩
  · simp [hε.ne']
  · rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _

namespace IterationData

variable {n : ℕ} (D : IterationData n)

/-- `u_q` as a function on space-time. -/
noncomputable def uF (q : ℕ) : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
  Function.uncurry (D.sq q).u

theorem uF_apply (q : ℕ) (t : ℝ) (x : Fin (n + 1) → ℝ) : D.uF q (t, x) = (D.sq q).u t x := rfl

theorem locallySummable_u :
    LocallySummableIncrements D.uF (fun _ => Icc (0 : ℝ) 1 ×ˢ univ)
      (fun q => D.M * D.a q / D.σ) where
  mono := monotone_const
  summable := by
    have : (fun q => D.M * D.a q / D.σ) = fun q => (D.M / D.σ) * D.a q := by
      funext q; ring
    rw [this]
    exact D.summable_a.mul_left _
  dist_le q p hp := by
    rw [dist_eq_norm]
    exact D.norm_u_succ_sub_le q hp.1 p.2

/-- The limit field `u(t, x) = lim_q u_q(t, x)`. -/
noncomputable def u (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := limit D.uF (t, x)

theorem tendsto_u {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) :
    Tendsto (fun q => (D.sq q).u t x) atTop (𝓝 (D.u t x)) :=
  D.locallySummable_u.tendsto_limit (q := 0) (⟨ht, mem_univ x⟩ : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ univ)

theorem tendstoUniformlyOn_uF :
    TendstoUniformlyOn D.uF (fun p => D.u p.1 p.2) atTop (Icc (0 : ℝ) 1 ×ˢ univ) :=
  D.locallySummable_u.tendstoUniformlyOn 0

/-- **Part (a)**: `u` is continuous on `[0,1] × ℝ^{n+1}`. -/
theorem continuousOn_u : ContinuousOn (Function.uncurry D.u) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  D.tendstoUniformlyOn_uF.continuousOn
    (Eventually.of_forall fun q => (D.sq q).u_smooth.continuous.continuousOn).frequently

theorem continuous_u_slice {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (D.u t) := by
  have h := D.continuousOn_u.comp_continuous (continuous_const.prodMk continuous_id)
    fun x => (⟨ht, mem_univ x⟩ : ((t, x) : ℝ × (Fin (n + 1) → ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ univ)
  exact h

/-- `u(t)` is periodic for `t ∈ [0, 1]`. -/
theorem periodic_u {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsPeriodic (D.u t) := fun m x => by
  refine tendsto_nhds_unique (D.tendsto_u ht (x + latticePt m)) ?_
  have : (fun q => (D.sq q).u t (x + latticePt m)) = fun q => (D.sq q).u t x :=
    funext fun q => (D.sq q).u_smooth.periodic t m x
  rw [this]
  exact D.tendsto_u ht x

theorem memLp_u {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ≥0∞) : MemLp (D.u t) p (vol (Fin (n + 1))) :=
  (D.periodic_u ht).memLp (D.continuous_u_slice ht) p

/-- **Part (c)** for the field: `u(t) = u₀(t)` where `R₀(t) = 0`. -/
theorem u_eq_of_R₀_eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hR : D.s₀.R t = 0) :
    D.u t = D.s₀.u t := by
  funext x
  refine tendsto_nhds_unique (D.tendsto_u ht x) ?_
  have : (fun q => (D.sq q).u t x) = fun _ => D.s₀.u t x := funext fun q => by
    rw [(D.eq_of_R₀_eq_zero ht hR q).2.1]
  rw [this]
  exact tendsto_const_nhds

/-- (44): `‖u(t, x) − u₀(t, x)‖ ≤ M (K + 2) / σ` on `[0, 1] × ℝ^{n+1}`. -/
theorem norm_u_sub_u₀_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) :
    ‖D.u t x - D.s₀.u t x‖ ≤ D.M * (D.K + 2) / D.σ := by
  rw [← dist_eq_norm, dist_comm]
  refine D.locallySummable_u.dist_limit_le_of_forall_sum_le (q := 0)
    (⟨ht, mem_univ x⟩ : ((t, x) : ℝ × (Fin (n + 1) → ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ univ) fun N => ?_
  have hc : 0 ≤ D.M / D.σ := (div_pos D.M_pos D.σ_pos).le
  calc ∑ q ∈ Finset.range N, dist (D.uF q (t, x)) (D.uF (q + 1) (t, x))
      ≤ ∑ q ∈ Finset.range N, D.M * D.a q / D.σ :=
        Finset.sum_le_sum fun q _ => by
          rw [dist_comm]; exact D.locallySummable_u.dist_le q (t, x) ⟨ht, mem_univ x⟩
    _ = D.M / D.σ * ∑ q ∈ Finset.range N, D.a q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ D.M / D.σ * (D.K + 2) := by gcongr; exact D.sum_a_le N
    _ = D.M * (D.K + 2) / D.σ := by ring

/-- A uniform bound on `u` over `[0, 1] × ℝ^{n+1}`. -/
theorem exists_bound_u : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖D.u t x‖ ≤ C := by
  obtain ⟨C₀, hC₀, hC⟩ := D.s₀.u_smooth.exists_bound_nonneg 0 1
  have hK := D.K_nonneg
  have hM := D.M_pos
  have hσ := D.σ_pos
  refine ⟨C₀ + D.M * (D.K + 2) / D.σ, by positivity, fun t ht x => ?_⟩
  calc ‖D.u t x‖ = ‖D.s₀.u t x + (D.u t x - D.s₀.u t x)‖ := by ring_nf
    _ ≤ ‖D.s₀.u t x‖ + ‖D.u t x - D.s₀.u t x‖ := norm_add_le _ _
    _ ≤ C₀ + D.M * (D.K + 2) / D.σ := add_le_add (hC t ht x) (D.norm_u_sub_u₀_le ht x)

/-- `‖u_q(t) − u(t)‖_{L^p} → 0` for every `t ∈ [0,1]` and every `p`. -/
theorem tendsto_eLpNorm_u_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ≥0∞) :
    Tendsto (fun q => eLpNorm (fun x => (D.sq q).u t x - D.u t x) p (vol (Fin (n + 1)))) atTop
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ := exists_pos_ofReal_le hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 D.tendstoUniformlyOn_uF r hr0] with q hq
  refine (eLpNorm_le_of_forall_le fun x => ?_).trans hrε
  have := hq (t, x) ⟨ht, mem_univ x⟩
  rw [dist_comm, dist_eq_norm] at this
  exact this.le

/-- `u_q → u` in `L^∞`, uniformly in time on compact subintervals of `(0,1)`. -/
theorem tendstoLocUnifLp_u : TendstoLocUnifLp (fun q => (D.sq q).u) D.u ∞ := by
  intro a b ha hb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ := exists_pos_ofReal_le hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 D.tendstoUniformlyOn_uF r hr0] with q hq
  refine iSup₂_le fun t ht => ?_
  refine (eLpNorm_le_of_forall_le fun x => ?_).trans hrε
  have := hq (t, x) ⟨hsub ht, mem_univ x⟩
  rw [dist_comm, dist_eq_norm] at this
  exact this.le

/-- `u` is bounded in `L^∞` on compact subintervals of `(0,1)`. -/
theorem locBddLp_u : LocBddLp D.u ∞ := by
  intro a b ha hb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  obtain ⟨C, hC0, hC⟩ := D.exists_bound_u
  exact ⟨C, hC0, fun t ht =>
    ENNReal.toReal_le_of_le_ofReal hC0 (eLpNorm_le_of_forall_le (hC t (hsub ht)))⟩

end IterationData

end ConvexIntegration.NonRenormalized
