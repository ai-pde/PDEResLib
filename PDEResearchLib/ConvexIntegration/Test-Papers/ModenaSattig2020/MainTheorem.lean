import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.LimitWeak
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSattig2020.LimitSobolev
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation
import PDEResearchLib.ConvexIntegration.Library.Transport.CorollaryTools

/-!
# Full dimensional concentration, VII: Theorems 1.2 and 1.1 (assuming Proposition 2.1)

`ModenaSattig.exists_weak_solution_of_mainProposition` and
`ModenaSattig.exists_weak_solution_of_mainProposition'` are **Theorem 1.2** of Modena–Sattig
(2020), with conclusion (iv) resp. (iv'), for `p ∈ (1, ∞)`, proved from Proposition 2.1
(hypothesis `hP : MainProposition n`, see `Step.lean`): on `𝕋^d`, `d = n + 1`, for smooth
`(ρ₀, u₀)` with time-independent mean of `ρ₀` and `div u₀ = 0`, and every `ε > 0`, there are
`(ρ, u)` with

* (i) `ρ ∈ C([0,1]; L^p)`, `u ∈ C([0,1]; L^{p'})` and `u ∈ C([0,1]; W^{1,p̃})` for every
  `p̃ ≥ 1` with `1/p + 1/p̃ > 1 + 1/d`;
* (ii) `(ρ, u)` is a weak solution of the transport equation;
* (iii) `ρ(t) = ρ₀(t)`, `u(t) = u₀(t)` at every `t ∈ [0,1]` of the set `E` where
  `∂ₜρ₀(t) + div (ρ₀(t) u₀(t)) = 0`;
* (iv) `‖ρ(t) − ρ₀(t)‖_{L^p} ≤ ε` on `[0,1]`, or alternatively (iv') `‖u(t) − u₀(t)‖_{L^{p'}} ≤ ε`.

The hypothesis `p < d` is needed to apply Proposition 2.1 at all: the iteration needs some
admissible Sobolev exponent `p̃ ≥ 1` with `1/p + 1/p̃ > 1 + 1/d`, which exists iff `p < d`.
(For `p ≥ d` the Sobolev part of (i) is vacuous, but Proposition 2.1 gives no step.)

`ModenaSattig.exists_weak_solution_zero_initial_of_mainProposition` is **Theorem 1.1**: for smooth
periodic `ρ̄` with zero mean there is a weak solution `(ρ, u)` in the class (i) with `ρ(0) ≡ 0`,
`ρ(1) ≡ ρ̄`; since `ρ ≡ 0` is a weak solution for the same `u`, uniqueness fails. The data
`ρ₀(t, x) = χ(t) ρ̄(x)`, `u₀ = 0` are those of the 2018/2019 corollaries
(`Transport/CorollaryTools.lean`, `residual_timeProduct_eq_zero`).

The proofs assemble `Iteration.lean` and the four limit files; the only choice left is the
parameter `σ` of the iteration (`σ = ε / (M (K + 2))` for (iv), `σ = M (K + 2) / ε` for (iv')).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

variable {n : ℕ}

/-- The output of one run of the iteration: parts (i)–(iii) of Theorem 1.2 and the two bounds
behind (iv), (iv') in terms of the parameter `σ`. -/
theorem IterationData.main {p p' : ℝ} (D : IterationData n p p') [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal p')] :
    (∀ t ∈ Icc (0 : ℝ) 1, MemLp (D.ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp D.ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (D.u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp D.u (ENNReal.ofReal p') (Icc 0 1)
      ∧ (∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
          ContinuousW1p D.u (ENNReal.ofReal pt) (Icc 0 1))
      ∧ IsWeakSolution D.ρ D.u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, D.s₀.R t = 0 → D.ρ t = D.s₀.ρ t ∧ D.u t = D.s₀.u t)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => D.ρ t x - D.s₀.ρ t x) (ENNReal.ofReal p) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal (D.M * D.σ * (D.K + 2)))
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => D.u t x - D.s₀.u t x) (ENNReal.ofReal p') (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal (D.M * (D.K + 2) / D.σ) :=
  ⟨fun _ ht => D.memLp_ρ ht, D.continuousLp_ρ, fun _ ht => D.memLp_u ht, D.continuousLp_u,
    fun _ hpt h => D.continuousW1p_of_admissible hpt h, D.isWeakSolution,
    fun _ _ hR => ⟨D.ρ_eq_of_R₀_eq_zero hR, D.u_eq_of_R₀_eq_zero hR⟩,
    fun _ ht => D.eLpNorm_ρ_sub_ρ₀_le ht, fun _ ht => D.eLpNorm_u_sub_u₀_le ht⟩

/-- `1 < p` and `1/p + 1/p' = 1` give `1 < p'`. -/
theorem one_lt_conj {p p' : ℝ} (hp : 1 < p) (hpp' : 1 / p + 1 / p' = 1) : 1 < p' := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1 / p := one_div_pos.2 hp0
  have h2 : 1 / p < 1 := (div_lt_one hp0).2 hp
  have h3 : 0 < 1 / p' := by linarith
  have h4 : 1 / p' < 1 := by linarith
  have hp'0 : 0 < p' := one_div_pos.1 h3
  rwa [div_lt_one hp'0] at h4

theorem fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

section theorem12

variable (hP : MainProposition n) {p p' : ℝ} (hp : 1 < p) (hpp' : 1 / p + 1 / p' = 1)
  (hpd : p < ((n + 1 : ℕ) : ℝ))
  {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
  (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
  (hdiv : ∀ t x, div (u₀ t) x = 0)

include hP hp hpp' hpd hρ hu hmean hdiv in
/-- The common part of the two variants of Theorem 1.2: for every `σ > 0` one run of the
iteration, started at `(ρ₀, u₀, R₀)`, with the bounds `M σ (K + 2)` and `M (K + 2) / σ` behind
(iv) and (iv'). -/
theorem exists_weak_solution_aux :
    ∃ (M K : ℝ), 0 < M ∧ 0 ≤ K ∧ ∀ σ : ℝ, 0 < σ →
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ (∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
          ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1))
      ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => ρ t x - ρ₀ t x) (ENNReal.ofReal p) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal (M * σ * (K + 2)))
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => u t x - u₀ t x) (ENNReal.ofReal p') (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal (M * (K + 2) / σ) := by
  haveI := fact_one_le_ofReal hp.le
  haveI := fact_one_le_ofReal (one_lt_conj hp hpp').le
  obtain ⟨M, hM, hstep⟩ := hP
  obtain ⟨K, hK0, hK⟩ := exists_bound_initialDefect hρ hu
  refine ⟨M, K, hM, hK0, fun σ hσ => ?_⟩
  let D : IterationData n p p' :=
    ⟨hp, hpp', hpd, M, hM, fun pt h1 h2 => hstep p p' pt hp hpp' h1 h2, σ, hσ, K, hK0,
      initialState hρ hu hmean hdiv, hK⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, hE, hd, hd'⟩ := D.main
  exact ⟨D.ρ, D.u, h1, h2, h3, h4, h5, h6, fun t ht h => hE t ht (residualDefect_eq_zero h),
    hd, hd'⟩

include hP hp hpp' hpd hρ hu hmean hdiv in
/-- **Theorem 1.2** (with (iv)) of Modena–Sattig, for `p ∈ (1, ∞)`, assuming Proposition 2.1.
The hypothesis `p < d` is needed because Proposition 2.1 requires some admissible `p̃ ≥ 1` with
`1/p + 1/p̃ > 1 + 1/d`. -/
theorem exists_weak_solution_of_mainProposition {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ (∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
          ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1))
      ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => ρ t x - ρ₀ t x) (ENNReal.ofReal p) (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal ε := by
  obtain ⟨M, K, hM, hK0, hmain⟩ := exists_weak_solution_aux hP hp hpp' hpd hρ hu hmean hdiv
  have hA : 0 < M * (K + 2) := by positivity
  obtain ⟨ρ, u, h1, h2, h3, h4, h5, h6, hE, hd, -⟩ := hmain (ε / (M * (K + 2))) (by positivity)
  refine ⟨ρ, u, h1, h2, h3, h4, h5, h6, hE, fun t ht => (hd t ht).trans (le_of_eq ?_)⟩
  congr 1
  field_simp

include hP hp hpp' hpd hρ hu hmean hdiv in
/-- **Theorem 1.2** (with (iv')) of Modena–Sattig, for `p ∈ (1, ∞)`, assuming Proposition 2.1.
The hypothesis `p < d` is needed because Proposition 2.1 requires some admissible `p̃ ≥ 1` with
`1/p + 1/p̃ > 1 + 1/d`. -/
theorem exists_weak_solution_of_mainProposition' {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ (∀ pt : ℝ, 1 ≤ pt → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
          ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1))
      ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => u t x - u₀ t x) (ENNReal.ofReal p') (vol (Fin (n + 1)))
            ≤ ENNReal.ofReal ε := by
  obtain ⟨M, K, hM, hK0, hmain⟩ := exists_weak_solution_aux hP hp hpp' hpd hρ hu hmean hdiv
  have hA : 0 < M * (K + 2) := by positivity
  obtain ⟨ρ, u, h1, h2, h3, h4, h5, h6, hE, -, hd'⟩ := hmain (M * (K + 2) / ε) (by positivity)
  refine ⟨ρ, u, h1, h2, h3, h4, h5, h6, hE, fun t ht => (hd' t ht).trans (le_of_eq ?_)⟩
  congr 1
  field_simp

end theorem12

/-! ### Theorem 1.1 -/

/-- Condition (2.2) for some `p̃ ≥ 1` forces `p < d`. -/
theorem lt_of_admissible {p pt : ℝ} (hp : 1 < p) (hpt : 1 ≤ pt)
    (h12 : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt) : p < ((n + 1 : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 / pt ≤ 1 := (div_le_one (by linarith)).2 hpt
  have h2 : 1 / ((n + 1 : ℕ) : ℝ) < 1 / p := by linarith
  exact (one_div_lt_one_div hd (by linarith)).1 h2

/-- **Theorem 1.1** of Modena–Sattig (non-uniqueness), for `p ∈ (1, ∞)`, assuming
Proposition 2.1: for `p̃ ≥ 1` with `1/p + 1/p̃ > 1 + 1/d` and smooth periodic `ρ̄` with `∫ ρ̄ = 0`
there is a weak solution `(ρ, u)` of the transport equation with `ρ ∈ C([0,1]; L^p)`,
`u ∈ C([0,1]; L^{p'} ∩ W^{1,p̃})`, `ρ(0) ≡ 0` and `ρ(1) ≡ ρ̄`; the zero density is a weak solution
for the same field `u`. -/
theorem exists_weak_solution_zero_initial_of_mainProposition (hP : MainProposition n)
    {p p' pt : ℝ} (hp : 1 < p) (hpp' : 1 / p + 1 / p' = 1) (hpt : 1 ≤ pt)
    (h12 : 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt)
    {ρb : (Fin (n + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ ρb) (hper : IsPeriodic ρb)
    (h0 : ∫ x, ρb x ∂(vol (Fin (n + 1))) = 0) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) (ENNReal.ofReal p) (vol (Fin (n + 1))))
      ∧ ContinuousLp ρ (ENNReal.ofReal p) (Icc 0 1)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, MemLp (u t) (ENNReal.ofReal p') (vol (Fin (n + 1))))
      ∧ ContinuousLp u (ENNReal.ofReal p') (Icc 0 1)
      ∧ ContinuousW1p u (ENNReal.ofReal pt) (Icc 0 1)
      ∧ IsWeakSolution ρ u ∧ ρ 0 = (fun _ => 0) ∧ ρ 1 = ρb
      ∧ IsWeakSolution (fun _ _ => (0 : ℝ)) u := by
  have hρ := isSmoothPeriodic_timeProduct (ι := Fin (n + 1)) contDiff_timeCutoff hc hper
  have hu : IsSmoothPeriodic fun (_ : ℝ) (_ : Fin (n + 1) → ℝ) => (0 : Fin (n + 1) → ℝ) :=
    IsSmoothPeriodic.const 0
  have hmean := integral_timeProduct_eq (ι := Fin (n + 1)) timeCutoff h0
  have hdiv : ∀ (t : ℝ) (x : Fin (n + 1) → ℝ),
      div ((fun (_ : ℝ) (_ : Fin (n + 1) → ℝ) => (0 : Fin (n + 1) → ℝ)) t) x = 0 :=
    fun _ x => div_zero_fun x
  obtain ⟨ρ, u, h1, h2, h3, h4, h5, hsol, hE, -⟩ :=
    exists_weak_solution_of_mainProposition hP hp hpp' (lt_of_admissible hp hpt h12) hρ hu hmean
      hdiv one_pos
  refine ⟨ρ, u, h1, h2, h3, h4, h5 pt hpt h12, hsol, ?_, ?_, hsol.zero_of⟩
  · rw [(hE 0 (by norm_num)
      (residual_timeProduct_eq_zero (Or.inl (by norm_num)))).1,
      timeProduct_timeCutoff_zero]
  · rw [(hE 1 (by norm_num)
      (residual_timeProduct_eq_zero (Or.inr (by norm_num)))).1,
      timeProduct_timeCutoff_one]

end ConvexIntegration.ModenaSattig
