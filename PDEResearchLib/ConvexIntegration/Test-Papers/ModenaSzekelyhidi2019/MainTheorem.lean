import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitWeak
import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.LimitSobolev
import PDEResearchLib.ConvexIntegration.Library.Transport.CorollaryTools
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation

/-!
# Non-renormalized solutions, VII: Theorems 1.2 and 1.1 (assuming Proposition 4.1)

`NonRenormalized.exists_weak_solution_of_hasStep` and
`NonRenormalized.exists_weak_solution_of_hasStep'` are **Theorem 1.2** of Modena–Székelyhidi
(2019), with conclusion (d) resp. (d'), proved from Proposition 4.1 (hypothesis `hstep`, see
`Step.lean`): on `𝕋^{n+1}`, `n ≥ 2`, for smooth `(ρ₀, u₀)` with time-independent mean of `ρ₀` and
`div u₀ = 0`, and every `ε > 0`, there are `(ρ, u)` with

* (a) `ρ ∈ C([0,1]; L¹)`, `u ∈ C([0,1] × 𝕋^{n+1}) ∩ ⋂_{1 ≤ p < n} C([0,1]; W^{1,p})`
  (`NonRenormalized.HasRegularity`);
* (b) `(ρ, u)` is a weak solution of the continuity equation;
* (c) `ρ(t) = ρ₀(t)`, `u(t) = u₀(t)` for every `t ∈ [0,1]` in the exceptional set `E` of (12),
  i.e. where `∂ₜρ₀(t) + div (ρ₀(t) u₀(t)) = 0`;
* (d) `‖ρ(t) − ρ₀(t)‖_{L¹} ≤ ε` on `[0,1]`, or alternatively (d') `‖u − u₀‖_{C⁰} ≤ ε`.

`NonRenormalized.exists_weak_solution_zero_initial_of_hasStep` is **Theorem 1.1**: for smooth
periodic `ρ̄` with zero mean there is a weak solution `(ρ, u)` in the class (a) with `ρ(0) ≡ 0`,
`ρ(1) ≡ ρ̄` and `max |u| ≤ ε`; since `ρ ≡ 0` is a weak solution for the same `u`, uniqueness fails
for the continuous Sobolev field `u`. The data `ρ₀(t, x) = χ(t) ρ̄(x)`, `u₀ = 0` are those of the
corollaries of the 2018 paper (`ModenaSzekelyhidi/CorollaryTools.lean`).

The proofs assemble `Iteration.lean` and the four limit files: the only choice left is the parameter
`σ` of the iteration (`σ = ε / (M (K + 2))` for (d), `σ = M (K + 2) / ε` for (d')).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

variable {n : ℕ}

/-- The regularity class (a) of Theorem 1.2:
`ρ ∈ C([0,1]; L¹(𝕋^{n+1}))`, `u ∈ C([0,1] × 𝕋^{n+1}) ∩ ⋂_{1 ≤ p < n} C([0,1]; W^{1,p}(𝕋^{n+1}))`. -/
structure HasRegularity (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) : Prop where
  memLp_ρ : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ρ t) 1 (vol (Fin (n + 1)))
  continuousLp_ρ : ContinuousLp ρ 1 (Icc 0 1)
  continuousOn_u : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ univ)
  periodic_u : ∀ t ∈ Icc (0 : ℝ) 1, IsPeriodic (u t)
  continuousW1p_u : ∀ p : ℝ, 1 ≤ p → p < n → ContinuousW1p u (ENNReal.ofReal p) (Icc 0 1)

/-- The output of one run of the iteration: parts (a)–(c) of Theorem 1.2 and the two bounds
(43), (44) in terms of the parameter `σ`. -/
theorem IterationData.main (D : IterationData n) :
    HasRegularity D.ρ D.u ∧ IsWeakSolution D.ρ D.u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, D.s₀.R t = 0 → D.ρ t = D.s₀.ρ t ∧ D.u t = D.s₀.u t)
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, eLpNorm (fun x => D.ρ t x - D.s₀.ρ t x) 1 (vol (Fin (n + 1)))
          ≤ ENNReal.ofReal (D.M * D.σ * (D.K + 2)))
      ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖D.u t x - D.s₀.u t x‖ ≤ D.M * (D.K + 2) / D.σ :=
  ⟨⟨fun _ ht => D.memLp_ρ ht, D.continuousLp_ρ, D.continuousOn_u, fun _ ht => D.periodic_u ht,
      fun _ hp1 hpn => D.continuousW1p_of_lt hp1 hpn⟩,
    D.isWeakSolution,
    fun _ ht hR => ⟨D.ρ_eq_of_R₀_eq_zero hR, D.u_eq_of_R₀_eq_zero ht hR⟩,
    fun _ ht => D.eLpNorm_ρ_sub_ρ₀_le ht,
    fun _ ht x => D.norm_u_sub_u₀_le ht x⟩

section theorem12

variable (hn : 2 ≤ n) {M : ℝ} (hM : 0 < M)
  (hstep : ∀ p : ℝ, 1 ≤ p → p < n → HasStep (Fin (n + 1)) (ENNReal.ofReal p) M)
  {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
  (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
  (hdiv : ∀ t x, div (u₀ t) x = 0)

include hn hM hstep hρ hu hmean hdiv in
/-- **Theorem 1.2** (with (d)), assuming Proposition 4.1. -/
theorem exists_weak_solution_of_hasStep {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      HasRegularity ρ u ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => ρ t x - ρ₀ t x) 1 (vol (Fin (n + 1))) ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_initialDefect hρ hu
  have hA : 0 < M * (K + 2) := by positivity
  let D : IterationData n :=
    ⟨hn, M, hM, hstep, ε / (M * (K + 2)), by positivity, K, hK0, initialState hρ hu hmean hdiv, hK⟩
  obtain ⟨hreg, hsol, hE, hd, -⟩ := D.main
  refine ⟨D.ρ, D.u, hreg, hsol, fun t ht h => hE t ht (residualDefect_eq_zero h),
    fun t ht => (hd t ht).trans (le_of_eq ?_)⟩
  show ENNReal.ofReal (M * (ε / (M * (K + 2))) * (K + 2)) = ENNReal.ofReal ε
  congr 1
  field_simp

include hn hM hstep hρ hu hmean hdiv in
/-- **Theorem 1.2** (with (d')), assuming Proposition 4.1. -/
theorem exists_weak_solution_of_hasStep' {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      HasRegularity ρ u ∧ IsWeakSolution ρ u
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, residual ρ₀ u₀ t = 0 → ρ t = ρ₀ t ∧ u t = u₀ t)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x - u₀ t x‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_initialDefect hρ hu
  have hA : 0 < M * (K + 2) := by positivity
  let D : IterationData n :=
    ⟨hn, M, hM, hstep, M * (K + 2) / ε, by positivity, K, hK0, initialState hρ hu hmean hdiv, hK⟩
  obtain ⟨hreg, hsol, hE, -, hd'⟩ := D.main
  refine ⟨D.ρ, D.u, hreg, hsol, fun t ht h => hE t ht (residualDefect_eq_zero h),
    fun t ht x => (hd' t ht x).trans (le_of_eq ?_)⟩
  show M * (K + 2) / (M * (K + 2) / ε) = ε
  field_simp

end theorem12

/-! ### Theorem 1.1 -/

section theorem11

variable {ρb : (Fin (n + 1) → ℝ) → ℝ}

/-- **Theorem 1.1** (non-uniqueness for continuous Sobolev fields), assuming Proposition 4.1: for
smooth periodic `ρ̄` with `∫ ρ̄ = 0` and `ε > 0` there is a weak solution `(ρ, u)` of the continuity
equation in the class (a) with `ρ(0) ≡ 0`, `ρ(1) ≡ ρ̄` and `|u| ≤ ε` on `[0,1] × 𝕋^{n+1}`; the
zero density is a weak solution for the same field `u`. -/
theorem exists_weak_solution_zero_initial_of_hasStep (hn : 2 ≤ n) {M : ℝ} (hM : 0 < M)
    (hstep : ∀ p : ℝ, 1 ≤ p → p < n → HasStep (Fin (n + 1)) (ENNReal.ofReal p) M)
    (hc : ContDiff ℝ ∞ ρb) (hper : IsPeriodic ρb) (h0 : ∫ x, ρb x ∂(vol (Fin (n + 1))) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → (Fin (n + 1) → ℝ) → ℝ) (u : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      HasRegularity ρ u ∧ IsWeakSolution ρ u
      ∧ ρ 0 = (fun _ => 0) ∧ ρ 1 = ρb
      ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ ε)
      ∧ IsWeakSolution (fun _ _ => (0 : ℝ)) u := by
  have hρ := isSmoothPeriodic_timeProduct (ι := Fin (n + 1)) contDiff_timeCutoff hc hper
  have hu : IsSmoothPeriodic fun (_ : ℝ) (_ : Fin (n + 1) → ℝ) => (0 : Fin (n + 1) → ℝ) :=
    IsSmoothPeriodic.const 0
  have hmean := integral_timeProduct_eq (ι := Fin (n + 1)) timeCutoff h0
  have hdiv : ∀ (t : ℝ) (x : Fin (n + 1) → ℝ),
      div ((fun (_ : ℝ) (_ : Fin (n + 1) → ℝ) => (0 : Fin (n + 1) → ℝ)) t) x = 0 :=
    fun _ x => div_zero_fun x
  obtain ⟨ρ, u, hreg, hsol, hE, hd'⟩ :=
    exists_weak_solution_of_hasStep' hn hM hstep hρ hu hmean hdiv hε
  refine ⟨ρ, u, hreg, hsol, ?_, ?_, fun t ht x => by simpa using hd' t ht x, hsol.zero_of⟩
  · rw [(hE 0 (by norm_num) (residual_timeProduct_eq_zero (Or.inl (by norm_num)))).1,
      timeProduct_timeCutoff_zero]
  · rw [(hE 1 (by norm_num) (residual_timeProduct_eq_zero (Or.inr (by norm_num)))).1,
      timeProduct_timeCutoff_one]

end theorem11

end ConvexIntegration.NonRenormalized
