import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitDensity
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitField

/-!
# Non-renormalized solutions, V: the limit is a weak solution

The sequence `(ρ_q, u_q, R_q)` of classical solutions of the continuity-defect equation converges
to `(ρ, u, 0)` uniformly in time on `[0,1]`, in `L¹` (density), `L^∞` (field) and `L¹` (defect).
These are exactly the hypotheses `LimitData` of the passage to the limit in the weak formulation
proved in `Transport/Limit.lean` for the 2018 paper (with the Hölder pair `(p, p') = (1, ∞)`), so
`(ρ, u)` is a weak solution of the continuity equation: part (b) of Theorem 1.2.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration.NonRenormalized

namespace IterationData

variable {n : ℕ} (D : IterationData n)

/-- `R_q → 0` in `L¹`, uniformly in time on compact subintervals of `(0,1)`. -/
theorem tendstoLocUnifLp_R : TendstoLocUnifLp (fun q => (D.sq q).R) (fun _ _ => 0) 1 := by
  intro a b ha hb
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
  have hbound : ∀ q,
      (⨆ t ∈ Icc a b, eLpNorm (fun x => (D.sq q).R t x - 0) 1 (vol (Fin (n + 1))))
        ≤ ENNReal.ofReal (D.Dq q) := by
    intro q
    refine iSup₂_le fun t ht => ?_
    simp only [sub_zero]
    have hfin : eLpNorm ((D.sq q).R t) 1 (vol (Fin (n + 1))) ≠ ⊤ :=
      ((D.sq q).R_smooth.periodic t).eLpNorm_ne_top ((D.sq q).R_smooth.continuous_slice t) 1
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (D.defect_le q (hsub ht))
  have hlim : Tendsto (fun q => ENNReal.ofReal (D.Dq q)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal D.tendsto_Dq
    rwa [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    hbound

/-- The hypotheses of the passage to the limit in the weak formulation, with `(p, p') = (1, ∞)`. -/
theorem limitData :
    LimitData (fun q => (D.sq q).ρ) (fun q => (D.sq q).u) (fun q => (D.sq q).R) D.ρ D.u 1 ∞ where
  weak q := (D.sq q).sol.isWeakDefectSolution
  ρq_memLp q t _ := (D.sq q).ρ_smooth.memLp t 1
  uq_memLp q t _ := (D.sq q).u_smooth.memLp t ∞
  Rq_memLp q t _ := (D.sq q).R_smooth.memLp t 1
  ρ_memLp _ ht := D.memLp_ρ (Ioo_subset_Icc_self ht)
  u_memLp _ ht := D.memLp_u (Ioo_subset_Icc_self ht) ∞
  ρ_bdd := D.locBddLp_ρ
  u_bdd := D.locBddLp_u
  ρ_lim := D.tendstoLocUnifLp_ρ
  u_lim := D.tendstoLocUnifLp_u
  R_lim := D.tendstoLocUnifLp_R

/-- **Part (b) of Theorem 1.2**: `(ρ, u)` is a weak solution of the continuity equation. -/
theorem isWeakSolution : IsWeakSolution D.ρ D.u := D.limitData.isWeakSolution

end IterationData

end ConvexIntegration.NonRenormalized
