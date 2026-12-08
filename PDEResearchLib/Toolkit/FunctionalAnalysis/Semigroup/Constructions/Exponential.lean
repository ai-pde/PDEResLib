import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.LumerPhillips

/-!
# The exponential `exp(tB)` of a bounded operator

`C0Semigroup.ofBounded B`: the uniformly continuous semigroup `t ↦ exp (t B)` of a bounded operator
`B`; its generator is `B` on all of `X`, and `‖exp (t B)‖ ≤ e^{‖B‖ t}`. In finite dimensions this is
the matrix exponential.
-/

open Filter Topology Set

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `‖exp x‖ ≤ e^{‖x‖}` in the operator algebra (series bound; `‖1‖ ≤ 1` there). -/
private theorem norm_exp_clm_le (x : X →L[𝕜] X) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) x
  have hr : HasSum (fun n : ℕ => ‖x‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (‖x‖)
  refine hs.norm_le_of_bounded hr fun n => ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases n with _ | n
  · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' x n.succ_pos

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
private theorem hasDerivAt_exp_smul_clm (B : X →L[𝕜] X) (u : 𝕜) :
    HasDerivAt (fun v : 𝕜 => NormedSpace.exp (v • B)) (NormedSpace.exp (u • B) * B) u :=
  hasDerivAt_exp_smul_const (𝕂 := 𝕜) B u

/-- The semigroup `t ↦ exp (t B)` of a bounded operator. -/
def ofBounded (B : X →L[𝕜] X) : C0Semigroup 𝕜 X where
  toFun t := NormedSpace.exp ((t : 𝕜) • B)
  map_zero' := by simp
  map_add' s t hs ht := by
    rw [RCLike.ofReal_add, add_smul]
    have hb : ∀ y : X →L[𝕜] X, y ∈ Metric.eball (0 : X →L[𝕜] X)
        (NormedSpace.expSeries 𝕜 (X →L[𝕜] X)).radius := fun y => by
      rw [NormedSpace.expSeries_radius_eq_top]; exact Metric.mem_eball.2 (edist_lt_top _ _)
    exact NormedSpace.exp_add_of_commute_of_mem_ball
      ((Commute.refl B).smul_left _ |>.smul_right _) (hb _) (hb _)
  continuousOn_apply' x := by
    have hc : Continuous fun u : 𝕜 => NormedSpace.exp (u • B) :=
      continuous_iff_continuousAt.2 fun u => (hasDerivAt_exp_smul_clm B u).continuousAt
    exact ((hc.comp RCLike.continuous_ofReal).clm_apply continuous_const).continuousOn

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
theorem ofBounded_apply (B : X →L[𝕜] X) (t : ℝ) :
    ofBounded B t = NormedSpace.exp ((t : 𝕜) • B) := rfl

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
theorem ofBounded_isBound (B : X →L[𝕜] X) : (ofBounded B).IsBound 1 ‖B‖ := by
  intro t ht
  rw [one_mul, ofBounded_apply]
  refine (norm_exp_clm_le _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht, mul_comm]

/-- Every `x` has generator value `B x` for `exp (t B)`. -/
theorem ofBounded_hasGenAt (B : X →L[𝕜] X) (x : X) : (ofBounded B).HasGenAt x (B x) := by
  have hd := hasDerivAt_exp_smul_clm B 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul, hasDerivAt_iff_tendsto_slope] at hd
  have hof : Tendsto (fun h : ℝ => (h : 𝕜)) (𝓝[>] 0) (𝓝[≠] (0 : 𝕜)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
      rw [RCLike.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact RCLike.ofReal_ne_zero.2 hh.ne'
  have hcont : Continuous fun L : X →L[𝕜] X => L x := continuous_id.clm_apply continuous_const
  have hev := (hcont.tendsto B).comp (hd.comp hof)
  refine hev.congr fun h => ?_
  simp only [Function.comp_apply, slope, sub_zero, zero_smul, NormedSpace.exp_zero,
    FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, vsub_eq_sub,
    ofBounded_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv]; rfl

theorem ofBounded_generator_domain (B : X →L[𝕜] X) : (ofBounded B).generator.domain = ⊤ :=
  eq_top_iff.2 fun x _ => (ofBounded B).mem_domain_of_hasGenAt (ofBounded_hasGenAt B x)

theorem ofBounded_generator_apply (B : X →L[𝕜] X) (x : (ofBounded B).generator.domain) :
    (ofBounded B).generator x = B x :=
  (ofBounded B).generator_eq_of_hasGenAt x.2 (ofBounded_hasGenAt B x)

end C0Semigroup
