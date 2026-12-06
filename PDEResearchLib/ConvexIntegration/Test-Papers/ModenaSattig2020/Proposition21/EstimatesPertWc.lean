import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.Proposition21.EstimatesPertFW

/-!
# Lemmas 4.11, 4.12: `L^r` bounds of the corrector `w_c` and its derivatives

From the Leibniz bound `exists_bound_fW_ep` (Lemma 4.10) and `(3.10)`:
`‖w_c(t)‖_{L^r} ≤ d √2 (1 + 2d) C μ^{b−d/r} · oscErr` (`eLpNorm_wc_le_ep`) and
`‖∂ᵢ w_c(t)‖_{L^r} ≤ d √2 (1 + 2d)(1 + 2π) C μ^{b−d/r} (λμ + ν) · oscErr` (`eLpNorm_pd_wc_le_ep`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

theorem eLpNorm_fun_sum_le_ep {d : ℕ} {E : Type*} [NormedAddCommGroup E] {δ : Type*}
    (s : Finset δ) {F : δ → (Fin d → ℝ) → E} (hF : ∀ j ∈ s, Continuous (F j)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ j ∈ s, F j x) p (vol (Fin d)) ≤ ∑ j ∈ s, eLpNorm (F j) p (vol (Fin d)) := by
  have : (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, F j := by funext x; simp [Finset.sum_apply]
  rw [this]
  exact eLpNorm_sum_le (fun j hj => (hF j hj).aestronglyMeasurable) hp

namespace Base

variable {n : ℕ} (B : Base n)

theorem oscErr_nonneg_ep (Q : Params n) : 0 ≤ B.oscErr Q := by
  have h0 : (0 : ℝ) ≤ (Q.lam : ℝ) * Q.μ := mul_nonneg Q.lam_pos.le Q.μ_pos.le
  have h1 : (0 : ℝ) ≤ (Q.ν : ℝ) := Nat.cast_nonneg _
  exact add_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg (div_nonneg h0 h1) _)
    (div_nonneg (pow_nonneg h0 _) (pow_nonneg h1 _))

theorem eLpNorm_wc_le_ep {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n + 1), ∀ r : ℝ, 1 ≤ r → ∀ k ≤ B.N,
      eLpNorm (pdIter (B.σ j) k (B.fW Q j t)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))) * ((Q.lam : ℝ) * Q.μ) ^ (k + 1))
      ∧ ∀ i, eLpNorm (pdIter (B.σ j) k (pd i (B.fW Q j t))) (ENNReal.ofReal r)
          (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))) *
          ((Q.lam : ℝ) * Q.μ) ^ (k + 2)))
    (Q : Params n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (B.wc Q t) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (Real.sqrt 2 * ((1 + 2 * ((n + 1 : ℕ) : ℝ)) *
          (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r)))) * B.oscErr Q))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hμ := Q.μ_pos
  have hlam := Q.lam_pos
  have e : B.wc Q t = -(fun x => ∑ j, Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x) :=
    rfl
  rw [e, eLpNorm_neg]
  have hRc : ∀ j, ContDiff ℝ ∞ (dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t)) := fun j =>
    contDiff_dirAntidiv ((B.fW_smooth Q j).contDiff_slice t)
  refine (eLpNorm_fun_sum_le_ep Finset.univ
    (F := fun j x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x)
    (fun j _ => (hRc j).continuous.const_smul (Real.sqrt 2)) hr1).trans ?_
  rw [← Torus.sum_const_ofReal]
  refine Finset.sum_le_sum fun j _ => ?_
  have e2 : (fun x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x)
      = Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) := rfl
  rw [e2, eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg 2)]
  refine ofReal_mul_le_ofReal_ep (Real.sqrt_nonneg 2) ?_
  exact eLpNorm_dirAntidiv_le_osc_ep ((B.fW_smooth Q j).periodic t)
    ((B.fW_smooth Q j).contDiff_slice t) Q.ν_ne hr1 ENNReal.ofReal_ne_top B.N
    (by positivity) (by positivity) fun k hk => (hC Q t ht j r hr k hk).1

theorem eLpNorm_pd_wc_le_ep {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (Q : Params n), ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n + 1), ∀ r : ℝ, 1 ≤ r → ∀ k ≤ B.N,
      eLpNorm (pdIter (B.σ j) k (B.fW Q j t)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))) * ((Q.lam : ℝ) * Q.μ) ^ (k + 1))
      ∧ ∀ i, eLpNorm (pdIter (B.σ j) k (pd i (B.fW Q j t))) (ENNReal.ofReal r)
          (vol (Fin (n + 1)))
        ≤ ENNReal.ofReal (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))) *
          ((Q.lam : ℝ) * Q.μ) ^ (k + 2)))
    (Q : Params n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) (i : Fin (n + 1)) :
    eLpNorm (pd i (B.wc Q t)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (Real.sqrt 2 * ((1 + 2 * ((n + 1 : ℕ) : ℝ)) *
          (1 + 2 * Real.pi) * (C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r)))) *
          ((Q.lam : ℝ) * Q.μ + Q.ν) * B.oscErr Q))) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hμ := Q.μ_pos
  have hlam := Q.lam_pos
  have hRc : ∀ j, ContDiff ℝ ∞ (dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t)) := fun j =>
    contDiff_dirAntidiv ((B.fW_smooth Q j).contDiff_slice t)
  have e : B.wc Q t = -(fun x => ∑ j, Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x) :=
    rfl
  have e1 : ∀ j, (fun x => Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) x)
      = Real.sqrt 2 • dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t) := fun j => rfl
  rw [e, pd_neg, pd_sum _ (fun j _ => ((hRc j).const_smul (Real.sqrt 2)).differentiable
    (by simp))]
  simp_rw [e1, pd_const_smul ((hRc _).differentiable (by simp))]
  rw [eLpNorm_neg]
  have hc : ∀ j, Continuous (Real.sqrt 2 • pd i (dirAntidiv (B.σ j) Q.ν 0 B.N (B.fW Q j t))) :=
    fun j => continuous_const.smul (continuous_pd (hRc j) (by simp) i)
  refine (eLpNorm_fun_sum_le_ep _ (fun j _ => hc j) hr1).trans ?_
  rw [← Torus.sum_const_ofReal]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg 2)]
  refine ofReal_mul_le_ofReal_ep (Real.sqrt_nonneg 2) ?_
  have h := eLpNorm_pd_dirAntidiv_le_osc_ep ((B.fW_smooth Q j).periodic t)
    ((B.fW_smooth Q j).contDiff_slice t) (σ := B.σ j) (θ := 0) Q.ν_ne hr1
    ENNReal.ofReal_ne_top B.N i (A := C * (Q.μ ^ B.b * Q.μ ^ (-(B.dR / r))))
    (L := (Q.lam : ℝ) * Q.μ) (by positivity) (by positivity)
    (fun k hk => (hC Q t ht j r hr k hk).1) (fun k hk => (hC Q t ht j r hr k hk).2 i)
  exact h

end Base

end ConvexIntegration.ModenaSattig
