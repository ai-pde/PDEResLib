import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.LimitField

/-!
# Full dimensional concentration, V: the limit is a weak solution

The sequence `(ρ_q, u_q, R_q)` of classical solutions of the continuity-defect equation converges
to `(ρ, u, 0)` uniformly in time on `[0,1]`, in `L^p` (density), `L^{p'}` (field) and `L¹`
(defect, by (2.4d)). These are exactly the hypotheses `LimitData` of the passage to the limit in
the weak formulation (`Transport/Limit.lean`, proved for the 2018 paper), so `(ρ, u)` is a weak
solution of the transport equation: part (ii) of Theorem 1.2.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration.ModenaSattig

namespace IterationData

variable {n : ℕ} {p p' : ℝ} (D : IterationData n p p')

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

include D in
/-- The Hölder conjugacy of `ENNReal.ofReal p` and `ENNReal.ofReal p'`. -/
theorem holderConjugate : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
  Real.HolderConjugate.ennrealOfReal
    ⟨by rw [inv_one]; simpa [one_div] using D.hpp', D.p_pos, D.p'_pos⟩

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal p')]

/-- The hypotheses of the passage to the limit in the weak formulation, with the Hölder pair
`(p, p')`. -/
theorem limitData :
    LimitData (fun q => (D.sq q).ρ) (fun q => (D.sq q).u) (fun q => (D.sq q).R) D.ρ D.u
      (ENNReal.ofReal p) (ENNReal.ofReal p') where
  weak q := (D.sq q).sol.isWeakDefectSolution
  ρq_memLp q t _ := (D.sq q).ρ_smooth.memLp t _
  uq_memLp q t _ := (D.sq q).u_smooth.memLp t _
  Rq_memLp q t _ := (D.sq q).R_smooth.memLp t 1
  ρ_memLp _ ht := D.memLp_ρ (Ioo_subset_Icc_self ht)
  u_memLp _ ht := D.memLp_u (Ioo_subset_Icc_self ht)
  ρ_bdd := D.locBddLp_ρ
  u_bdd := D.locBddLp_u
  ρ_lim := D.tendstoLocUnifLp_ρ
  u_lim := D.tendstoLocUnifLp_u
  R_lim := D.tendstoLocUnifLp_R

/-- **Part (ii) of Theorem 1.2**: `(ρ, u)` is a weak solution of the transport equation. -/
theorem isWeakSolution : IsWeakSolution D.ρ D.u :=
  haveI := D.holderConjugate
  D.limitData.isWeakSolution

end IterationData

end ConvexIntegration.ModenaSattig
