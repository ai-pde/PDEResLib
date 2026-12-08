import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Approximation.TrotterKato
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.PseudoResolvent
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Trotter–Kato theorem: existence of the limit semigroup

Let `S i` be `C₀`-semigroups with a common bound `‖S i t‖ ≤ M e^{ωt}`. If for one `λ₀ > ω` the
resolvents `R(λ₀, A i) x` converge for every `x` and the limit has dense range, then the limit is
the resolvent of a `C₀`-semigroup `T` with the same bound, and `S i t x → T t x` uniformly for `t`
in compact intervals. No limit semigroup or limit generator is assumed.

## Main results

* `C0Semigroup.hasSum_resolvent_iterate`: the Neumann series
  `R(λ) x = ∑ₙ (μ − λ)ⁿ R(μ)ⁿ⁺¹ x` for `|μ − λ| < μ − ω`;
* `C0Semigroup.exists_tendstoUniformlyOn_of_tendsto_resolvent`: the theorem above.

## Implementation notes

Convergence of the resolvents at `λ₀` spreads to every `λ > ω`: from `μ` to every `λ` with
`|μ − λ| < μ − ω` by the Neumann series and Tannery's theorem (the series are dominated uniformly in
`i`), and from there to all of `(ω, ∞)` by moving `μ` up in steps of ratio `3/2`. The limits form a
pseudo-resolvent with the power bounds and dense range (`exists_resolvent_eq_of_pseudoResolvent`),
and the first Trotter–Kato theorem (`tendstoUniformlyOn_of_tendsto_resolvent`) gives the
convergence of the semigroups. All statements hold along an arbitrary nontrivial filter.

## References

* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  Theorem III.4.9.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer 1983, Theorem 3.4.5.
* T. Kato, *Remarks on pseudo-resolvents and infinitesimal generators of semi-groups*, Proc. Japan
  Acad. 35 (1959).
* H. F. Trotter, *Approximation of semi-groups of operators*, Pacific J. Math. 8 (1958).
-/

open Filter Topology Set

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-! ### The Neumann series of the resolvent -/

section Neumann

variable {T : C0Semigroup 𝕜 X} {M ω : ℝ}

omit [CompleteSpace X] in
/-- `R(μ)^[k] = R(μ) ^ k`. -/
private theorem resolvent_iterate_eq_pow (hT : T.IsBound M ω) {mu : ℝ} (hmu : ω < mu) (k : ℕ)
    (y : X) : (T.resolvent mu)^[k] y = (T.resolventCLM hT hmu ^ k) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp, resolventCLM_apply]

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- The terms of the Neumann series are dominated by a geometric sequence. -/
private theorem norm_neumann_term_le {P : X →L[𝕜] X} {mu lam : ℝ} (hmu : ω < mu)
    (hP : ∀ k : ℕ, ‖P ^ k‖ ≤ M / (mu - ω) ^ k) (n : ℕ) (x : X) :
    ‖(mu - lam) ^ n • (P ^ (n + 1)) x‖ ≤
      M * ‖x‖ / (mu - ω) * (|mu - lam| / (mu - ω)) ^ n := by
  have hd : 0 < mu - ω := sub_pos.2 hmu
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  calc |mu - lam| ^ n * ‖(P ^ (n + 1)) x‖ ≤ |mu - lam| ^ n * (M / (mu - ω) ^ (n + 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((P ^ (n + 1)).le_of_opNorm_le (hP _) x) (by positivity)
    _ = M * ‖x‖ / (mu - ω) * (|mu - lam| / (mu - ω)) ^ n := by
        rw [div_pow, pow_succ]; field_simp

/-- The Neumann series of `R(λ)` around `μ`: `R(λ) x = ∑ₙ (μ − λ)ⁿ R(μ)ⁿ⁺¹ x` whenever
`|μ − λ| < μ − ω`. -/
theorem hasSum_resolvent_iterate (hT : T.IsBound M ω) {lam mu : ℝ} (hmu : ω < mu)
    (hlm : |mu - lam| < mu - ω) (x : X) :
    HasSum (fun n : ℕ => (mu - lam) ^ n • (T.resolvent mu)^[n + 1] x) (T.resolvent lam x) := by
  have hlam : ω < lam := by linarith [le_abs_self (mu - lam)]
  have hd : 0 < mu - ω := sub_pos.2 hmu
  set R := T.resolventCLM hT hmu
  set q := |mu - lam| / (mu - ω)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hd).2 hlm
  have hP : ∀ k : ℕ, ‖R ^ k‖ ≤ M / (mu - ω) ^ k := norm_resolventCLM_pow_le hT hmu
  simp only [resolvent_iterate_eq_pow hT hmu]
  have hsum : Summable fun n : ℕ => (mu - lam) ^ n • (R ^ (n + 1)) x :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
      (norm_neumann_term_le hmu hP · x)
  set v := T.resolvent lam x with hv
  have key : v = R x + (mu - lam) • R v := by
    have h := resolvent_sub_resolvent hT hmu hlam x
    rw [← hv] at h
    calc v = R x - (T.resolvent mu x - v) := by rw [resolventCLM_apply]; abel
      _ = R x + (mu - lam) • R v := by
          rw [h, resolventCLM_apply, resolventCLM_apply]; module
  have hstep : ∀ N : ℕ, (mu - lam) ^ N • (R ^ N) v =
      (mu - lam) ^ N • (R ^ (N + 1)) x + (mu - lam) ^ (N + 1) • (R ^ (N + 1)) v := by
    intro N
    conv_lhs => rw [key]
    rw [_root_.map_add, ContinuousLinearMap.map_smul_of_tower, smul_add, smul_smul, ← pow_succ,
      pow_succ R N, mul_apply_eq_comp, mul_apply_eq_comp]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (mu - lam) ^ n • (R ^ (n + 1)) x =
      v - (mu - lam) ^ N • (R ^ N) v := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, hstep N]; abel
  have hrem : Tendsto (fun N : ℕ => (mu - lam) ^ N • (R ^ N) v) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (M * ‖v‖))
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    calc |mu - lam| ^ N * ‖(R ^ N) v‖ ≤ |mu - lam| ^ N * (M / (mu - ω) ^ N * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((R ^ N).le_of_opNorm_le (hP N) v) (by positivity)
      _ = M * ‖v‖ * q ^ N := by rw [div_pow]; field_simp
  refine (hsum.hasSum_iff_tendsto_nat).2 ?_
  have := tendsto_const_nhds (x := v) |>.sub hrem
  rw [sub_zero] at this
  exact this.congr fun N => (hpart N).symm

end Neumann

/-! ### Convergence of the resolvents at every `λ > ω` -/

section Spread

variable {ι : Type*} {l : Filter ι} {S : ι → C0Semigroup 𝕜 X} {M ω : ℝ}

/-- Convergence of the resolvents at `μ` gives convergence at every `λ` with
`|μ − λ| < μ − ω`. -/
private theorem exists_tendsto_resolvent_of_near [l.NeBot] (hS : ∀ i, (S i).IsBound M ω)
    {mu : ℝ} (hmu : ω < mu) {L : X →L[𝕜] X}
    (hL : ∀ x, Tendsto (fun i => (S i).resolvent mu x) l (𝓝 (L x)))
    {lam : ℝ} (hlm : |mu - lam| < mu - ω) :
    ∃ L' : X →L[𝕜] X, ∀ x, Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (L' x)) := by
  have hlam : ω < lam := by linarith [le_abs_self (mu - lam)]
  have hd : 0 < mu - ω := sub_pos.2 hmu
  set q := |mu - lam| / (mu - ω)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hd).2 hlm
  have hconv : ∀ x, Tendsto (fun i => (S i).resolvent lam x) l
      (𝓝 (∑' n : ℕ, (mu - lam) ^ n • (L ^ (n + 1)) x)) := by
    intro x
    have heq : ∀ i, (S i).resolvent lam x =
        ∑' n : ℕ, (mu - lam) ^ n • ((S i).resolventCLM (hS i) hmu ^ (n + 1)) x := fun i => by
      rw [← (hasSum_resolvent_iterate (hS i) hmu hlm x).tsum_eq]
      simp only [resolvent_iterate_eq_pow (hS i) hmu]
    simp only [heq]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (M * ‖x‖ / (mu - ω))) (fun n => ?_)
      (Eventually.of_forall fun i n =>
        norm_neumann_term_le hmu (norm_resolventCLM_pow_le (hS i) hmu) n x)
    exact (ContinuousLinearMap.tendsto_pow_apply_of_norm_le
      (fun i => norm_resolventCLM_le (hS i) hmu) hL (n + 1) x).const_smul _
  obtain ⟨L', hL'⟩ := ContinuousLinearMap.exists_coe_eq_of_tendsto
    (T := fun i => (S i).resolventCLM (hS i) hlam) (fun i => norm_resolventCLM_le (hS i) hlam)
    hconv
  exact ⟨L', fun x => by rw [hL']; exact hconv x⟩

/-- Convergence of the resolvents at one `λ₀ > ω` gives convergence at every `λ > ω`. -/
private theorem exists_tendsto_resolvent [l.NeBot] (hS : ∀ i, (S i).IsBound M ω)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) {L₀ : X →L[𝕜] X}
    (hL₀ : ∀ x, Tendsto (fun i => (S i).resolvent lam₀ x) l (𝓝 (L₀ x)))
    {lam : ℝ} (hlam : ω < lam) :
    ∃ L : X →L[𝕜] X, ∀ x, Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (L x)) := by
  set d := lam₀ - ω
  have hd : 0 < d := sub_pos.2 hlam₀
  have hk : ∀ k : ℕ, ∀ lam, ω < lam → lam ≤ ω + (3 / 2 : ℝ) ^ k * d →
      ∃ L : X →L[𝕜] X, ∀ x, Tendsto (fun i => (S i).resolvent lam x) l (𝓝 (L x)) := by
    intro k
    induction k with
    | zero =>
      intro lam hlam hle
      refine exists_tendsto_resolvent_of_near hS hlam₀ hL₀ ?_
      rw [abs_of_nonneg (by simp at hle; linarith)]
      linarith
    | succ k ih =>
      intro lam hlam hle
      set mu := ω + (3 / 2 : ℝ) ^ k * d
      have hmu : ω < mu := by have : 0 < (3 / 2 : ℝ) ^ k * d := by positivity
                              linarith
      rcases le_or_gt lam mu with h | h
      · exact ih lam hlam h
      · obtain ⟨L, hL⟩ := ih mu hmu le_rfl
        refine exists_tendsto_resolvent_of_near hS hmu hL ?_
        rw [abs_of_neg (by linarith), pow_succ] at *
        have : 0 < (3 / 2 : ℝ) ^ k * d := by positivity
        linarith
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((lam - ω) / d) (by norm_num : (1 : ℝ) < 3 / 2)
  refine hk k lam hlam ?_
  rw [div_lt_iff₀ hd] at hk'
  linarith

end Spread

/-! ### The second Trotter–Kato theorem -/

/-- **Trotter–Kato theorem, existence of the limit.** Let `S i` be `C₀`-semigroups with
`‖S i t‖ ≤ M e^{ωt}`, and suppose that for one `λ₀ > ω` the resolvents `R(λ₀, A i) x` converge to
`R₀ x` for every `x`, where `R₀` has dense range. Then there is a `C₀`-semigroup `T` with
`‖T t‖ ≤ M e^{ωt}` and `R(λ₀, A) = R₀`, and `S i t x → T t x` uniformly for `t` in compact
intervals. -/
theorem exists_tendstoUniformlyOn_of_tendsto_resolvent {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : ι → C0Semigroup 𝕜 X} {M ω : ℝ} (hS : ∀ i, (S i).IsBound M ω) {lam₀ : ℝ}
    (hlam₀ : ω < lam₀) {R₀ : X → X}
    (h : ∀ x, Tendsto (fun i => (S i).resolvent lam₀ x) l (𝓝 (R₀ x)))
    (hR₀ : Dense (range R₀)) :
    ∃ T : C0Semigroup 𝕜 X, T.IsBound M ω ∧ (∀ x, T.resolvent lam₀ x = R₀ x) ∧
      ∀ x τ, TendstoUniformlyOn (fun i t => S i t x) (fun t => T t x) l (Icc 0 τ) := by
  obtain ⟨i₀⟩ : Nonempty ι := l.nonempty_of_neBot
  have hM : 0 ≤ M := (hS i₀).nonneg
  obtain ⟨L₀, hL₀⟩ := ContinuousLinearMap.exists_coe_eq_of_tendsto
    (T := fun i => (S i).resolventCLM (hS i) hlam₀) (fun i => norm_resolventCLM_le (hS i) hlam₀) h
  have hL₀' : ∀ x, Tendsto (fun i => (S i).resolvent lam₀ x) l (𝓝 (L₀ x)) := fun x => by
    rw [hL₀]; exact h x
  have hP := fun lam (hlam : ω < lam) => exists_tendsto_resolvent hS hlam₀ hL₀' hlam
  set R : ℝ → X →L[𝕜] X := fun lam => if hlam : ω < lam then (hP lam hlam).choose else 0
  have hR : ∀ lam (hlam : ω < lam) x, Tendsto (fun i => (S i).resolvent lam x) l
      (𝓝 (R lam x)) := fun lam hlam x => by
    simp only [R, dif_pos hlam]; exact (hP lam hlam).choose_spec x
  have hid : ∀ lam mu, ω < lam → ω < mu → ∀ x,
      R lam x - R mu x = (mu - lam) • R lam (R mu x) := by
    intro lam mu hlam hmu x
    have h2 : Tendsto (fun i => (S i).resolvent lam ((S i).resolvent mu x)) l
        (𝓝 (R lam (R mu x))) :=
      ContinuousLinearMap.tendsto_apply_apply_of_norm_le
        (T := fun i => (S i).resolventCLM (hS i) hlam) (fun i => norm_resolventCLM_le (hS i) hlam)
        (hR mu hmu x) (hR lam hlam _)
    refine tendsto_nhds_unique ((hR lam hlam x).sub (hR mu hmu x)) ?_
    exact (h2.const_smul (mu - lam)).congr fun i =>
      (resolvent_sub_resolvent (hS i) hlam hmu x).symm
  have hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n := by
    intro lam hlam n
    exact ContinuousLinearMap.opNorm_le_of_tendsto (by positivity [sub_pos.2 hlam])
      (fun i => norm_resolventCLM_pow_le (hS i) hlam n)
      (ContinuousLinearMap.tendsto_pow_apply_of_norm_le
        (fun i => norm_resolventCLM_le (hS i) hlam) (hR lam hlam) n)
  have hR₀eq : ∀ x, R lam₀ x = R₀ x := fun x => tendsto_nhds_unique (hR lam₀ hlam₀ x) (h x)
  have hdense : Dense (range (R lam₀)) := by
    rwa [show (⇑(R lam₀)) = R₀ from funext hR₀eq]
  obtain ⟨T, hT, hTR⟩ := exists_resolvent_eq_of_pseudoResolvent hid hpow hlam₀ hdense
  have hT₀ : ∀ x, T.resolvent lam₀ x = R₀ x := fun x => (hTR lam₀ hlam₀ x).trans (hR₀eq x)
  refine ⟨T, hT, hT₀, tendstoUniformlyOn_of_tendsto_resolvent hS hT hlam₀ fun x => ?_⟩
  rw [hT₀]; exact h x

end C0Semigroup
