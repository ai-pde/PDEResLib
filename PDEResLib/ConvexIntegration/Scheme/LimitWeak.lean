import PDEResLib.ConvexIntegration.Scheme.LimitFunctions
import PDEResLib.ConvexIntegration.Transport.Limit

/-!
# The limit of the `L^p` scheme is a weak solution

For the data `D : LpIterationData n p p' pt` of one run of the iteration (Scheme/LimitFunctions),
the sequence `(ρ_q, u_q, R_q) = D.sq q` of classical solutions of the continuity-defect equation
converges to the concrete limit `(D.ρ, D.u)` locally uniformly in time on `(0,1)`, in `L^p`
(density), `L^{p'}` (field) and `L¹` (defect, to `0`). This is exactly the hypothesis
`LimitData` of the passage to the limit in the weak formulation (Transport/Limit.lean), so
`(D.ρ, D.u)` is a weak solution of the transport equation (part (b) of Theorem 1.2 of
Modena–Székelyhidi): `LpIterationData.isWeakSolution`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration

/-- Uniform convergence on `s` in a metric space gives `⨆ t ∈ s, edist (G q t) (g t) → 0`. -/
theorem tendsto_iSup_edist_of_tendstoUniformlyOn {X : Type*} [PseudoMetricSpace X]
    {G : ℕ → ℝ → X} {g : ℝ → X} {s : Set ℝ} (h : TendstoUniformlyOn G g atTop s) :
    Tendsto (fun q => ⨆ t ∈ s, edist (G q t) (g t)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  · have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h _ hε'] with q hq
    refine iSup₂_le fun t ht => ?_
    rw [edist_dist, dist_comm]
    exact (ENNReal.ofReal_le_iff_le_toReal hεt).2 (hq t ht).le

namespace LpIterationData

variable {n : ℕ} {p p' pt : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ pt)]
  (D : LpIterationData n p p' pt)

/-- If `0 < a` and `b < 1`, then `Icc a b` is contained in `Ioo (0 : ℝ) 1`. -/
theorem Icc_subset_Ioo_of {a b : ℝ} (ha : 0 < a) (hb : b < 1) : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
  fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩

/-- `ρ_q → ρ` in `L^p`, locally uniformly in time on `(0,1)`. -/
theorem tendstoLocUnifLp_ρ : TendstoLocUnifLp (fun q => (D.sq q).ρ) D.ρ p := by
  intro a b ha hb
  have hsub := Icc_subset_Ioo_of ha hb
  have hU : TendstoUniformlyOn (fun q t => (D.sq q).ρ_smooth.toLp p t) D.limρ atTop (Icc a b) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
      (D.tendstoLocallyUniformlyOn_ρ.mono hsub)
  refine (tendsto_iSup_edist_of_tendstoUniformlyOn hU).congr fun q => ?_
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  have hm := (((D.sq q).ρ_smooth.memLp t p).sub (D.memLp_ρ t)).aestronglyMeasurable
  exact (D.eLpNorm_ρ_sq_sub_ρ (hsub ht) q).symm.trans
    (PDEResLib.eLpNormWithoutMeasurability_eq (p := p) hm).symm

/-- `u_q → u` in `L^{p'}`, locally uniformly in time on `(0,1)`. -/
theorem tendstoLocUnifLp_u : TendstoLocUnifLp (fun q => (D.sq q).u) D.u p' := by
  intro a b ha hb
  have hsub := Icc_subset_Ioo_of ha hb
  have hU : TendstoUniformlyOn (fun q t => (D.sq q).u_smooth.toLp p' t) D.limu atTop
      (Icc a b) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
      (D.tendstoLocallyUniformlyOn_u.mono hsub)
  refine (tendsto_iSup_edist_of_tendstoUniformlyOn hU).congr fun q => ?_
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  have hm := (((D.sq q).u_smooth.memLp t p').sub (D.memLp_u t)).aestronglyMeasurable
  exact (D.eLpNorm_u_sq_sub_u (hsub ht) q).symm.trans
    (PDEResLib.eLpNormWithoutMeasurability_eq (p := p') hm).symm

/-- `R_q → 0` in `L¹`, locally uniformly in time on `(0,1)`. -/
theorem tendstoLocUnifLp_R : TendstoLocUnifLp (fun q => (D.sq q).R) (fun _ _ => 0) 1 := by
  intro a b ha hb
  by_cases hab : b < a
  · have : Icc a b = ∅ := Icc_eq_empty (not_le.2 hab)
    simp [this]
  push Not at hab
  obtain ⟨q₀, hq₀⟩ := exists_dyad_lt (lt_min ha (by linarith) : 0 < min a (1 - b))
  have hsub : ∀ q ≥ q₀, Icc a b ⊆ J q := fun q hq t ht =>
    J_mono hq (mem_J_iff_lt_min.2 (hq₀.trans_le (min_le_min ht.1 (by linarith [ht.2]))))
  have hbound : ∀ q ≥ q₀,
      (⨆ t ∈ Icc a b, PDEResLib.eLpNormWithoutMeasurability
        (fun x => (D.sq q).R t x - 0) 1 (vol (Fin (n + 1))))
        ≤ ENNReal.ofReal (dyad (q + 1)) := by
    intro q hq
    refine iSup₂_le fun t ht => ?_
    simp only [sub_zero]
    rw [PDEResLib.eLpNormWithoutMeasurability_eq ((D.sq q).R_smooth.continuous_slice t).aestronglyMeasurable]
    have hfin : eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1))) ≠ ⊤ :=
      ((D.sq q).R_smooth.periodic t).eLpNorm_ne_top ((D.sq q).R_smooth.continuous_slice t) 1
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (D.defect_sq_le q (hsub q hq ht))
  have hlim : Tendsto (fun q => ENNReal.ofReal (dyad (q + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_dyad.comp (tendsto_add_atTop_nat 1))
    rwa [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (eventually_atTop.2 ⟨q₀, fun q hq => hbound q hq⟩)

/-- `ρ` is bounded in `L^p` on compact subintervals of `(0,1)`. -/
theorem locBddLp_ρ : LocBddLp D.ρ p := by
  intro a b ha hb
  have hsub := Icc_subset_Ioo_of ha hb
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (D.continuousOn_limρ.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [PDEResLib.eLpNormWithoutMeasurability_eq (D.memLp_ρ t).aestronglyMeasurable,
    D.ρ_eq_of_mem (hsub ht), ← Lp.norm_def]
  exact (hC t ht).trans (le_max_left _ _)

/-- `u` is bounded in `L^{p'}` on compact subintervals of `(0,1)`. -/
theorem locBddLp_u : LocBddLp D.u p' := by
  intro a b ha hb
  have hsub := Icc_subset_Ioo_of ha hb
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (D.continuousOn_limu.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  rw [PDEResLib.eLpNormWithoutMeasurability_eq (D.memLp_u t).aestronglyMeasurable,
    D.u_eq_of_mem (hsub ht), ← Lp.norm_def]
  exact (hC t ht).trans (le_max_left _ _)

/-- The hypotheses of the passage to the limit in the weak formulation. -/
theorem limitData [ENNReal.HolderConjugate p p'] :
    LimitData (fun q => (D.sq q).ρ) (fun q => (D.sq q).u) (fun q => (D.sq q).R) D.ρ D.u p p' where
  weak q := (D.sq q).sol.isWeakDefectSolution
  ρq_memLp q t _ := (D.sq q).ρ_smooth.memLp t p
  uq_memLp q t _ := (D.sq q).u_smooth.memLp t p'
  Rq_memLp q t _ := (D.sq q).R_smooth.memLp t 1
  ρ_memLp t _ := D.memLp_ρ t
  u_memLp t _ := D.memLp_u t
  ρ_bdd := D.locBddLp_ρ
  u_bdd := D.locBddLp_u
  ρ_lim := D.tendstoLocUnifLp_ρ
  u_lim := D.tendstoLocUnifLp_u
  R_lim := D.tendstoLocUnifLp_R

/-- **Part (b) of Theorem 1.2**: the limit `(ρ, u)` is a weak solution of the transport
equation. -/
theorem isWeakSolution [ENNReal.HolderConjugate p p'] : IsWeakSolution D.ρ D.u :=
  D.limitData.isWeakSolution

end LpIterationData

end ConvexIntegration
