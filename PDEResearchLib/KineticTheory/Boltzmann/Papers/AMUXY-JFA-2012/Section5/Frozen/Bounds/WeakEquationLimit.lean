import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.FrozenCorrection

/-!
# Strong convergence in the linear weak equation with a varying source

The weak formulation of the linear problem (5.1) in the framework `LinearEvolutionData` is linear in
the solution and in the source. This file shows that it is closed under strong time `L²` convergence
of both, which lets the frozen iterates pass to the limit.

## Main results

* `weakSolution_of_timeLp_tendsto`: if `uₙ` solves the weak equation with source `Fₙ`, and `uₙ → u`,
  `Fₙ → F` in time `L²`, then `u` solves it with source `F`.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace W] in
/-- If the dual-valued sources converge in time `L²`, their time integrals against a fixed time `L²`
test converge. This is Cauchy–Schwarz in time. -/
private theorem tendsto_integral_dual_apply_of_source {μ : Measure ℝ}
    {F : ℕ → ℝ → StrongDual ℝ W} {f : ℝ → StrongDual ℝ W} {v : ℝ → W}
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ) (hv : MemLp v 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (F n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, F n t (v t) ∂μ) atTop (𝓝 (∫ t, f t (v t) ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have h0 : Tendsto (fun n => (eLpNorm (F n - f) 2 μ).toReal * (eLpNorm v 2 μ).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv).mul_const (eLpNorm v 2 μ).toReal
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  have hFn := (hF n).sub hf
  have hDelta : (∫ t, F n t (v t) ∂μ) - (∫ t, f t (v t) ∂μ) =
      ∫ t, (F n - f) t (v t) ∂μ := by
    simp_rw [Pi.sub_apply, sub_apply]
    exact (integral_sub (integrable_dual_apply (hF n) hv)
      (integrable_dual_apply hf hv)).symm
  rw [hDelta]
  refine (norm_integral_le_of_norm_le (hFn.norm.integrable_mul hv.norm)
    (ae_of_all _ fun t => ((F n - f) t).le_opNorm (v t))).trans ?_
  exact integral_norm_mul_norm_le hFn hv

/-- The linear weak evolution identity is closed under strong time (L²)
convergence of the solution and of its forcing. -/
theorem weakSolution_of_timeLp_tendsto (P : LinearEvolutionData V W H) {u₀ : H}
    {F : ℕ → ℝ → StrongDual ℝ W} {f : ℝ → StrongDual ℝ W}
    {u : ℕ → ℝ → W} {g : ℝ → W} (hF : ∀ n, MemLp (F n) 2 P.μ) (hf : MemLp f 2 P.μ)
    (hu : ∀ n, MemLp (u n) 2 P.μ) (hg : MemLp g 2 P.μ)
    (hFn : Tendsto (fun n => eLpNorm (F n - f) 2 P.μ) atTop (𝓝 0))
    (hun : Tendsto (fun n => eLpNorm (u n - g) 2 P.μ) atTop (𝓝 0))
    (hEq : ∀ n, P.IsWeakSolution u₀ (F n) (u n)) :
    P.IsWeakSolution u₀ f g := by
  intro h hh
  let U (n : ℕ) := (hu n).toLp (u n)
  have hU : Tendsto U atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have he (n : ℕ) : ‖U n - hg.toLp g‖ = (eLpNorm (u n - g) 2 P.μ).toReal := by
      rw [show U n = (hu n).toLp (u n) from rfl, ← MemLp.toLp_sub, Lp.norm_toLp]
    simpa only [he, Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hun
  have hA := P.memLp_adjointDual hh
  have hLeft (n : ℕ) : ⟪U n, l2Rep P.μ (P.adjointDual h)⟫ =
      ∫ t, P.adjointDual h t (u n t) ∂P.μ := by
    rw [inner_l2Rep hA]
    exact integral_congr_ae ((hu n).coeFn_toLp.mono fun _ ht => congrArg _ ht)
  have hlim : Tendsto (fun n => ∫ t, P.adjointDual h t (u n t) ∂P.μ) atTop
      (𝓝 (∫ t, P.adjointDual h t (g t) ∂P.μ)) := by
    have hC : Continuous (fun v : Lp W 2 P.μ => ⟪v, l2Rep P.μ (P.adjointDual h)⟫) :=
      continuous_id.inner continuous_const
    have hT := (hC.tendsto (hg.toLp g)).comp hU
    rw [inner_l2Rep hA, integral_congr_ae (hg.coeFn_toLp.mono fun _ ht => congrArg _ ht)] at hT
    exact hT.congr hLeft
  have hV : MemLp (fun t => P.incVW (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc (P.incVW.continuous.comp
      (differentiable_of_mem_backwardTests hh).continuous).continuousOn
  have hR := (tendsto_integral_dual_apply_of_source hF hf hV hFn).const_add ⟪u₀, P.ι (h 0)⟫
  simp_rw [← P.adjointDual_apply]
  have hForm (n : ℕ) := hEq n h hh
  simp_rw [← P.adjointDual_apply, LinearEvolutionData.dataFunctional] at hForm
  exact tendsto_nhds_unique hlim (hR.congr fun n => (hForm n).symm)

end KineticTheory.Boltzmann.AMUXY.JFA
