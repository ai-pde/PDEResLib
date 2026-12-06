import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.EquationTools

/-!
# `(ρ₁, u₁, R₁)` solves the continuity-defect equation (Section 6.1)

`StepData.isClassicalDefectSolution`: for admissible parameters the new triple is a classical
solution of the continuity-defect equation (38). The computation (59)–(62):

* `div u₁ = 0`: `w` is a sum of pullbacks of the divergence-free field `Wvec`
  (Lemma 3.2, `SDiff.div_pullback_eq_zero`);
* the transport identity (`SFlow.dt_add_div_comp`, the flows `Φₖ` being transported by `u₀`
  where `ζₖ ≠ 0`) gives `∂ₜϑ + div(ϑ u₀) = Σₖⱼ Fₖⱼ(Φₖ) Θʲ(λₖ Φₖ)`, and with `ϑ_c' = −∫(…)` and
  Lemma 3.6 (`div_bilinearAntidiv_eq_sub_integral`, `SDiff.div_pullback`) this is `div R_transport`;
* `ϑ w − R₀ = Σₖ ψ² ζₖ² Φₖ^*(Σⱼ R̃ₖⱼ (θwⱼ(λₖ·) − 1) eⱼ) + R_int + R_ψ` (the product rule
  `sum_Θ_smul_pipe` and `R₀ = Φₖ^* R̃ₖ`), and the divergence of the first sum is `div R_quadr`
  (`div_mul_θw_sub_one_smul`, `SDiff.div_pullback`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized.StepData

variable {n : ℕ} (D : StepData n) {l : Fin 2 → ℕ} {m : Fin 2 → ℝ}

/-- **The continuity-defect equation for the new triple.** -/
theorem isClassicalDefectSolution (hm : ∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) (hl : ∀ i, l i ≠ 0) :
    IsClassicalDefectSolution (D.ρ₁ l m) (D.u₁ l m) (D.R₁ l m) where
  ρ_smooth := D.ρ₁_smooth hm
  u_smooth := D.u₁_smooth hm
  R_smooth := D.R₁_smooth hm
  divFree t x := by
    have h : D.u₁ l m t = fun y => D.s₀.u t y + D.w l m t y := rfl
    rw [h, div_add_apply ((D.s₀.u_smooth.contDiff_slice t).differentiable (by simp))
      (((D.w_smooth hm).contDiff_slice t).differentiable (by simp)), D.s₀.sol.divFree t x,
      D.div_w hm t x, add_zero]
  eq t x := by
    have dS : ∀ {F : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}, IsSmoothPeriodic F →
        Differentiable ℝ (F t) := fun hF => (hF.contDiff_slice t).differentiable (by simp)
    have hu := D.s₀.u_smooth
    have hρ := D.s₀.ρ_smooth
    have hϑ := D.ϑ_smooth (l := l) hm
    have hw := D.w_smooth (l := l) hm
    have hc := D.ϑc_smooth (l := l) hm
    -- the time derivative of `ρ₁`
    have hdt : dt (D.ρ₁ l m) t x = dt D.s₀.ρ t x + dt (D.ϑ l m) t x + deriv (D.ϑc l m) t := by
      have e : D.ρ₁ l m = fun t x => (D.s₀.ρ t x + D.ϑ l m t x) + D.ϑc l m t := rfl
      rw [e, IsSmoothPeriodic.dt_add (hρ.add hϑ) hc, IsSmoothPeriodic.dt_add hρ hϑ]
      rfl
    -- the decomposition of the flux `ρ₁ u₁`
    have hdec := D.ϑ_smul_w_sub (l := l) hm t
    have hflux : (fun y => D.ρ₁ l m t y • D.u₁ l m t y) =
        (fun y => D.s₀.ρ t y • D.s₀.u t y) + ((fun y => D.ϑ l m t y • D.s₀.u t y)
          + ((fun y => D.ϑc l m t • D.s₀.u t y) + (D.RNash l m t + (D.Rcorr l m t
            + (D.Squadr l m t + D.Rint l m t + D.Rψ t + D.s₀.R t))))) := by
      funext y
      have h6 := eq_add_of_sub_eq (hdec y)
      simp only [Pi.add_apply, ρ₁, u₁, RNash, Rcorr, add_smul, smul_add, h6]
      abel
    have dQ : Differentiable ℝ (D.Squadr l m t) := by
      have e : D.Squadr l m t = fun x => ∑ k ∈ Finset.range D.N,
          ((D.ψ.ψ t ^ 2 * zeta D.N k t ^ 2) • (D.Φ k t).pullback (D.Q l m k t)) x := rfl
      rw [e]
      exact Differentiable.fun_sum fun k _ =>
        (((D.Φ k t).contDiff_pullback_smooth (D.contDiff_Q hm k t)).differentiable
          (by simp)).const_smul _
    have d1 := dS (hρ.smul hu)
    have d2 := dS (hϑ.smul hu)
    have d3 := dS (hc.smul hu)
    have d4 := dS (D.RNash_smooth (l := l) hm)
    have d5 := dS (D.Rcorr_smooth (l := l) hm)
    have d6 := dS (D.Rint_smooth (l := l) hm)
    have d7 := dS D.Rψ_smooth
    have d8 := dS D.s₀.R_smooth
    have d9 := dS (D.Rquadr_smooth (l := l) hm)
    have d10 := dS (D.Rtr_smooth (l := l) hm)
    rw [hdt, hflux, div_add d1 (d2.add (d3.add (d4.add (d5.add (((dQ.add d6).add d7).add d8))))),
      div_add d2 (d3.add (d4.add (d5.add (((dQ.add d6).add d7).add d8)))),
      div_add d3 (d4.add (d5.add (((dQ.add d6).add d7).add d8))),
      div_add d4 (d5.add (((dQ.add d6).add d7).add d8)),
      div_add d5 (((dQ.add d6).add d7).add d8),
      div_add ((dQ.add d6).add d7) d8, div_add (dQ.add d6) d7, div_add dQ d6]
    simp only [Pi.add_apply]
    -- the right-hand side
    have hR1 : D.R₁ l m t = -(D.Rquadr l m t + D.Rint l m t + D.Rψ t
        + D.Rtr l m t + D.RNash l m t + D.Rcorr l m t) := rfl
    rw [hR1, div_neg', div_add ((((d9.add d6).add d7).add d10).add d4) d5,
      div_add (((d9.add d6).add d7).add d10) d4, div_add ((d9.add d6).add d7) d10,
      div_add (d9.add d6) d7, div_add d9 d6]
    simp only [Pi.add_apply, Pi.neg_apply]
    -- the individual identities
    have e0 := D.s₀.sol.eq t x
    have eT := D.dt_add_div_ϑ (l := l) hm t x
    have eTr := D.div_Rtr hm hl t x
    have eC := D.deriv_ϑc (l := l) hm t
    have eQ : div (D.Squadr l m t) x = div (D.Rquadr l m t) x := congrFun (D.div_Squadr hm hl t) x
    have e3 : div (fun y => D.ϑc l m t • D.s₀.u t y) x = 0 := by
      have : (fun y => D.ϑc l m t • D.s₀.u t y) = D.ϑc l m t • D.s₀.u t := rfl
      rw [this, div_const_smul (dS hu), Pi.smul_apply, D.s₀.sol.divFree t x, smul_zero]
    rw [e3, eQ]
    linarith

end ConvexIntegration.NonRenormalized.StepData
