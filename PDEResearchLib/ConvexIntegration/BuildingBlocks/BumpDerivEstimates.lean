import PDEResearchLib.ConvexIntegration.BuildingBlocks.MovingBump
import PDEResearchLib.ConvexIntegration.Operators.DirectionalAntidiv
import PDEResearchLib.ConvexIntegration.Operators.ImprovedHolder
import PDEResearchLib.ConvexIntegration.Transport.SmoothFamilies
import PDEResearchLib.ConvexIntegration.Torus.EstimateTools
import PDEResearchLib.ConvexIntegration.Scheme.StepEstimatesLp
import PDEResearchLib.ConvexIntegration.BuildingBlocks.BumpEstimates

/-!
# Derivative estimates for concentrated bumps (generic tools)

`dbump_ep φ m μ λ c`: the product bump whose slot `i` carries `φ^{(mᵢ)}`, with its derivative
formulas and the bound `‖·‖_{L^r} ≤ μ^{−d/r} K^d`; `L^r` bounds of `∂_σ^k` of slow coefficients
times such bumps (Lemma 4.10 of Modena–Sattig 2020); uniform bounds for finite families of smooth
coefficients; (3.10) and its derivative version in oscillation-sum form.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

section general

variable {d : ℕ}

/-- If `φ` is a bump profile, then there exists `K` such that `1` is bounded above by `K` and for
every `k ≤ M`, for every `s`, the absolute value of `deriv^[k] φ s` is bounded above by `K`. -/
theorem exists_bound_iterate_deriv_ep {φ : ℝ → ℝ} (h : IsBumpProfile φ) (M : ℕ) :
    ∃ K, 1 ≤ K ∧ ∀ k ≤ M, ∀ s, |deriv^[k] φ s| ≤ K := by
  choose K hK0 hK using fun k : Fin (M + 1) => (h.iterate_deriv k).exists_bound
  have hS : 0 ≤ ∑ k, K k := Finset.sum_nonneg fun k _ => hK0 k
  refine ⟨1 + ∑ k, K k, by linarith, fun k hk s => ?_⟩
  have h2 : K ⟨k, by omega⟩ ≤ ∑ k, K k :=
    Finset.single_le_sum (f := K) (fun k _ => hK0 k) (Finset.mem_univ _)
  calc |deriv^[k] φ s| ≤ K ⟨k, by omega⟩ := hK ⟨k, by omega⟩ s
    _ ≤ 1 + ∑ k, K k := by linarith

/-- The bump with the profile `φ^{(mᵢ)}` in the `i`-th slot. -/
noncomputable def dbump_ep (φ : ℝ → ℝ) (m : Fin d → ℕ) (μ lam : ℝ) (c : Fin d → ℝ) :
    (Fin d → ℝ) → ℝ :=
  gbump (fun i => deriv^[m i] φ) μ lam c

variable {φ : ℝ → ℝ} {μ : ℝ}

/-- If `φ` is a bump profile, then for every `i`, `(fun i => deriv^[m i] φ) i` is a bump profile.
-/
theorem dbump_profiles_ep (hφ : IsBumpProfile φ) (m : Fin d → ℕ) :
    ∀ i, IsBumpProfile ((fun i => deriv^[m i] φ) i) := fun i => hφ.iterate_deriv (m i)

/-- If `φ` is a bump profile and `2 ≤ μ`, then `dbump_ep φ m μ lam c` is smooth. -/
theorem contDiff_dbump_ep (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) (m : Fin d → ℕ) (lam : ℝ)
    (c : Fin d → ℝ) : ContDiff ℝ ∞ (dbump_ep φ m μ lam c) :=
  contDiff_gbump (dbump_profiles_ep hφ m) hμ lam c

/-- `dbump_ep φ m μ lam c` is periodic. -/
theorem isPeriodic_dbump_ep (m : Fin d → ℕ) (lam : ℕ) (c : Fin d → ℝ) :
    IsPeriodic (dbump_ep φ m μ lam c) := isPeriodic_gbump lam c

/-- If `φ` is a bump profile and `2 ≤ μ`, then `pdIter σ k (dbump_ep φ m μ lam c)` is given
pointwise by `fun x => (lam * μ) ^ k * dbump_ep φ (Function.update m σ (m σ + k)) μ lam c x`. -/
theorem pdIter_dbump_ep (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) (lam : ℝ) (c : Fin d → ℝ)
    (m : Fin d → ℕ) (σ : Fin d) (k : ℕ) :
    pdIter σ k (dbump_ep φ m μ lam c)
      = fun x => (lam * μ) ^ k * dbump_ep φ (Function.update m σ (m σ + k)) μ lam c x := by
  have h := iterate_pd_gbump (dbump_profiles_ep hφ m) hμ lam c σ k
  unfold pdIter dbump_ep
  rw [h]
  funext x
  congr 2
  funext i
  by_cases hi : i = σ
  · subst hi
    simp only [Function.update_self]
    rw [← Function.iterate_add_apply, add_comm]
  · simp only [Function.update_of_ne hi]

/-- If `φ` is a bump profile and `2 ≤ μ`, then the partial derivative of `dbump_ep φ m μ lam c` in
direction `i` is given pointwise by `fun x => (lam * μ) * dbump_ep φ (Function.update m i (m i +
1)) μ lam c x`. -/
theorem pd_dbump_ep (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) (lam : ℝ) (c : Fin d → ℝ)
    (m : Fin d → ℕ) (i : Fin d) :
    pd i (dbump_ep φ m μ lam c)
      = fun x => (lam * μ) * dbump_ep φ (Function.update m i (m i + 1)) μ lam c x := by
  have h := pdIter_dbump_ep hφ hμ lam c m i 1
  rw [pdIter_succ, pdIter_zero] at h
  rw [h]
  funext x
  rw [pow_one]

/-- If `∀ l ≤ M, ∀ s, |deriv^[l] φ s| ≤ K` and `∀ i, m i ≤ M`, then the absolute value of
`dbump_ep φ m μ lam c x` is bounded above by `K ^ d`. -/
theorem abs_dbump_le_ep {M : ℕ} {K : ℝ} (hK : ∀ l ≤ M, ∀ s, |deriv^[l] φ s| ≤ K)
    {m : Fin d → ℕ} (hm : ∀ i, m i ≤ M) (lam : ℝ) (c : Fin d → ℝ) (x : Fin d → ℝ) :
    |dbump_ep φ m μ lam c x| ≤ K ^ d :=
  abs_gbump_le (fun i s => hK (m i) (hm i) s) lam c x

/-- The periodic product bump has $L^r$ seminorm at most $K^d μ^{-d/r}$ when its one-dimensional
factors and their derivatives obey the stated bounds. -/
theorem eLpNorm_dbump_le_ep (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) {lam : ℕ} (hlam : lam ≠ 0)
    (c : Fin d → ℝ) {r : ℝ} (hr : 1 ≤ r) {M : ℕ} {K : ℝ}
    (hK : ∀ l ≤ M, ∀ s, |deriv^[l] φ s| ≤ K) {m : Fin d → ℕ} (hm : ∀ i, m i ≤ M) :
    eLpNorm (dbump_ep φ m μ lam c) (ENNReal.ofReal r) (vol (Fin d))
      ≤ ENNReal.ofReal (μ ^ (-((d : ℝ) / r)) * K ^ d) :=
  eLpNorm_gbump_le (dbump_profiles_ep hφ m) hμ hlam c hr (fun i s => hK (m i) (hm i) s)

/-- If `f` is smooth, then `pdIter σ k (fun x => a * f x)` is given pointwise by `fun x => a *
pdIter σ k f x`. -/
theorem pdIter_const_mul_ep {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (σ : Fin d) (a : ℝ)
    (k : ℕ) : pdIter σ k (fun x => a * f x) = fun x => a * pdIter σ k f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdIter_succ, pdIter_succ, ih]
    exact pd_const_smul ((contDiff_pdIter hf k).differentiable (by simp)) a σ

/-- **Lemma 4.10** for one term: `‖∂_σ^k (b · a · dbump_ep m)‖_{L^r} ≤ 2^k B |a| μ^{−d/r} K^d (λμ)^k`
when `|∂_σ^i b| ≤ B` for `i ≤ k`. -/
theorem eLpNorm_pdIter_term_le_ep (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) {lam : ℕ} (hlam : lam ≠ 0)
    (hΛ : 1 ≤ (lam : ℝ) * μ) (c : Fin d → ℝ) {b : (Fin d → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbp : IsPeriodic b) (σ : Fin d) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ i ≤ k, ∀ x, |pdIter σ i b x| ≤ B) {M : ℕ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ l ≤ M, ∀ s, |deriv^[l] φ s| ≤ K) {m : Fin d → ℕ} (hm : ∀ i, m i + k ≤ M) (a : ℝ)
    {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (pdIter σ k fun x => b x * (a * dbump_ep φ m μ lam c x)) (ENNReal.ofReal r)
        (vol (Fin d))
      ≤ ENNReal.ofReal (2 ^ k * B * (|a| * μ ^ (-((d : ℝ) / r)) * K ^ d) * ((lam : ℝ) * μ) ^ k) := by
  have hμ0 : 0 < μ := by linarith
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  refine eLpNorm_pdIter_mul_le (h := fun x => a * dbump_ep φ m μ lam c x) hb hbp
    (contDiff_const.mul (contDiff_dbump_ep hφ hμ m lam c)) hr1 k hB
    (by positivity) hΛ hbB fun i hi => ?_
  have e : pdIter σ i (fun x => a * dbump_ep φ m μ lam c x)
      = (a * ((lam : ℝ) * μ) ^ i) • dbump_ep φ (Function.update m σ (m σ + i)) μ lam c := by
    rw [pdIter_const_mul_ep (contDiff_dbump_ep hφ hμ m lam c), pdIter_dbump_ep hφ hμ]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  have hm' : ∀ l, Function.update m σ (m σ + i) l ≤ M := by
    intro l
    by_cases hl : l = σ
    · subst hl; rw [Function.update_self]; have := hm l; omega
    · rw [Function.update_of_ne hl]; have := hm l; omega
  refine (mul_le_mul_right (eLpNorm_dbump_le_ep hφ hμ hlam c hr hK hm') _).trans ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hΛ0 : 0 ≤ (lam : ℝ) * μ := by linarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg hΛ0 i)]
  ring

/-- Uniform bounds on `[0, 1]` for the directional derivatives of a smooth periodic family. -/
theorem exists_bound_pdIter_ep {α : Type*} [Fintype α] {F : α → ℝ → (Fin d → ℝ) → ℝ}
    (hF : ∀ a, IsSmoothPeriodic (F a)) (N : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ : Fin d, ∀ k ≤ N, ∀ x,
      |pdIter σ k (F a t) x| ≤ B := by
  choose K hK0 hK using fun p : α × Fin d × Fin (N + 1) =>
    ((hF p.1).pdIter p.2.1 p.2.2).exists_bound_nonneg 0 1
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK0 p, fun a t ht σ k hk x => ?_⟩
  have h1 := hK (a, σ, ⟨k, by omega⟩) t ht x
  have h2 : K (a, σ, ⟨k, by omega⟩) ≤ ∑ p, K p :=
    Finset.single_le_sum (f := K) (fun p _ => hK0 p) (Finset.mem_univ _)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2

/-- If `f` is smooth and `g` is smooth, then `pdIter σ k (fun x => f x + g x)` is given pointwise
by `fun x => pdIter σ k f x + pdIter σ k g x`. -/
theorem pdIter_add_ep {σ : Fin d} {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    pdIter σ k (fun x => f x + g x) = fun x => pdIter σ k f x + pdIter σ k g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdIter_succ, pdIter_succ, pdIter_succ, ih]
    exact pd_add ((contDiff_pdIter hf k).differentiable (by simp))
      ((contDiff_pdIter hg k).differentiable (by simp)) σ

/-- If `0 ≤ a` and `x ≤ ENNReal.ofReal b`, then `ENNReal.ofReal a * x` is bounded above by the
nonnegative extended-real value of `a * b`. -/
theorem ofReal_mul_le_ofReal_ep {a b : ℝ} {x : ℝ≥0∞} (ha : 0 ≤ a) (hx : x ≤ ENNReal.ofReal b) :
    ENNReal.ofReal a * x ≤ ENNReal.ofReal (a * b) := by
  rw [ENNReal.ofReal_mul ha]; gcongr

/-- `(2 : ℝ≥0∞) * d` equals the nonnegative extended-real value of `2 * d`. -/
theorem two_mul_natCast_eq_ep (d : ℕ) : (2 : ℝ≥0∞) * d = ENNReal.ofReal (2 * d) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- `(3.10)` for a function with `‖∂_σ^k f‖_{L^p} ≤ A L^{k+1}`, `k ≤ N`. -/
theorem eLpNorm_dirAntidiv_le_osc_ep {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ ∞ f) {σ : Fin d} {m : ℕ} (hm : m ≠ 0) {θ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (N : ℕ) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hS : ∀ k ≤ N, eLpNorm (pdIter σ k f) p (vol (Fin d)) ≤ ENNReal.ofReal (A * L ^ (k + 1))) :
    eLpNorm (dirAntidiv σ m θ N f) p (vol (Fin d))
      ≤ ENNReal.ofReal ((1 + 2 * d) * A *
          (∑ k ∈ Finset.range N, (L / m) ^ (k + 1) + L ^ (N + 1) / (m : ℝ) ^ N)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  refine (eLpNorm_dirAntidiv_le hf hfc hm hp hp' N).trans ?_
  have h1 : ∑ k ∈ Finset.range N, ((m : ℝ≥0∞)⁻¹) ^ (k + 1) * eLpNorm (pdIter σ k f) p (vol (Fin d))
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, A * (L / m) ^ (k + 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← ofReal_inv_natCast_pow hm]
    refine (ofReal_mul_le_ofReal_ep (by positivity) (hS k (by simp at hk; omega))).trans
      (le_of_eq ?_)
    congr 1
    rw [div_eq_mul_inv, mul_pow]; ring
  have h2 : 2 * (d : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹) ^ N * eLpNorm (pdIter σ N f) p (vol (Fin d))
      ≤ ENNReal.ofReal (2 * d * A * (L ^ (N + 1) / (m : ℝ) ^ N)) := by
    rw [← ofReal_inv_natCast_pow hm, two_mul_natCast_eq_ep, ← ENNReal.ofReal_mul (by positivity)]
    refine (ofReal_mul_le_ofReal_ep (by positivity) (hS N le_rfl)).trans (le_of_eq ?_)
    congr 1
    rw [div_eq_mul_inv, inv_pow]; ring
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have hX : 0 ≤ ∑ k ∈ Finset.range N, (L / m) ^ (k + 1) := by positivity
  have hY : 0 ≤ L ^ (N + 1) / (m : ℝ) ^ N := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [mul_nonneg hA hX, mul_nonneg hA hY, mul_nonneg (mul_nonneg hd hA) hX]

/-- The derivative version: if moreover `‖∂_σ^k ∂ᵢ f‖_{L^p} ≤ A L^{k+2}`, then
`‖∂ᵢ R_N f‖_{L^p} ≤ (1 + 2d)(1 + 2π) A (L + m) · (Σ_{k<N} (L/m)^{k+1} + L^{N+1}/m^N)`. -/
theorem eLpNorm_pd_dirAntidiv_le_osc_ep {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ ∞ f) {σ : Fin d} {m : ℕ} (hm : m ≠ 0) {θ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (N : ℕ) (i : Fin d) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hS : ∀ k ≤ N, eLpNorm (pdIter σ k f) p (vol (Fin d)) ≤ ENNReal.ofReal (A * L ^ (k + 1)))
    (hT : ∀ k ≤ N, eLpNorm (pdIter σ k (pd i f)) p (vol (Fin d))
      ≤ ENNReal.ofReal (A * L ^ (k + 2))) :
    eLpNorm (pd i (dirAntidiv σ m θ N f)) p (vol (Fin d))
      ≤ ENNReal.ofReal ((1 + 2 * d) * (1 + 2 * Real.pi) * A * (L + m) *
          (∑ k ∈ Finset.range N, (L / m) ^ (k + 1) + L ^ (N + 1) / (m : ℝ) ^ N)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hπ := Real.pi_pos
  set E := (1 + 2 * Real.pi) * A * (L + m) with hE
  have hE0 : 0 ≤ E := by positivity
  refine (eLpNorm_pd_dirAntidiv_le hf hfc hm hp hp' N i).trans ?_
  have h1 : ∑ k ∈ Finset.range N, ((m : ℝ≥0∞)⁻¹) ^ (k + 1) *
        (eLpNorm (pdIter σ k (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (2 * Real.pi * m) * eLpNorm (pdIter σ k f) p (vol (Fin d)))
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, E * (L / m) ^ (k + 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ N := by simp at hk; omega
    rw [← ofReal_inv_natCast_pow hm]
    have hin : eLpNorm (pdIter σ k (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (2 * Real.pi * m) * eLpNorm (pdIter σ k f) p (vol (Fin d))
        ≤ ENNReal.ofReal (A * L ^ (k + 2) + 2 * Real.pi * m * (A * L ^ (k + 1))) := by
      exact (add_le_add (hT k hk') (ofReal_mul_le_ofReal_ep (by positivity) (hS k hk'))).trans
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm.le
    refine (ofReal_mul_le_ofReal_ep (by positivity) hin).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : ((m : ℝ)⁻¹) ^ (k + 1) * (A * L ^ (k + 2) + 2 * Real.pi * m * (A * L ^ (k + 1)))
        = A * (L / m) ^ (k + 1) * (L + 2 * Real.pi * m) := by
      rw [div_eq_mul_inv, mul_pow]; ring
    rw [e, hE]
    have hX : 0 ≤ A * (L / m) ^ (k + 1) := by positivity
    nlinarith [mul_nonneg hX (mul_nonneg hπ.le hL), mul_nonneg hX hm0.le]
  have h2 : 2 * (d : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹) ^ N *
        (eLpNorm (pdIter σ N (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (1 + 2 * Real.pi * m) * eLpNorm (pdIter σ N f) p (vol (Fin d)))
      ≤ ENNReal.ofReal (2 * d * E * (L ^ (N + 1) / (m : ℝ) ^ N)) := by
    rw [← ofReal_inv_natCast_pow hm, two_mul_natCast_eq_ep, ← ENNReal.ofReal_mul (by positivity)]
    have hin : eLpNorm (pdIter σ N (pd i f)) p (vol (Fin d))
          + ENNReal.ofReal (1 + 2 * Real.pi * m) * eLpNorm (pdIter σ N f) p (vol (Fin d))
        ≤ ENNReal.ofReal (A * L ^ (N + 2) + (1 + 2 * Real.pi * m) * (A * L ^ (N + 1))) := by
      exact (add_le_add (hT N le_rfl) (ofReal_mul_le_ofReal_ep (by positivity) (hS N le_rfl))).trans
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm.le
    refine (ofReal_mul_le_ofReal_ep (by positivity) hin).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : 2 * d * ((m : ℝ)⁻¹) ^ N * (A * L ^ (N + 2) + (1 + 2 * Real.pi * m) * (A * L ^ (N + 1)))
        = 2 * d * (A * (L ^ (N + 1) / (m : ℝ) ^ N)) * (L + 1 + 2 * Real.pi * m) := by
      rw [div_eq_mul_inv, inv_pow]; ring
    rw [e, hE]
    have hX : 0 ≤ 2 * d * (A * (L ^ (N + 1) / (m : ℝ) ^ N)) := by positivity
    have : L + 1 + 2 * Real.pi * m ≤ (1 + 2 * Real.pi) * (L + m) := by nlinarith
    calc 2 * d * (A * (L ^ (N + 1) / (m : ℝ) ^ N)) * (L + 1 + 2 * Real.pi * m)
        ≤ 2 * d * (A * (L ^ (N + 1) / (m : ℝ) ^ N)) * ((1 + 2 * Real.pi) * (L + m)) := by gcongr
      _ = _ := by ring
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have hX : 0 ≤ ∑ k ∈ Finset.range N, (L / m) ^ (k + 1) := by positivity
  have hY : 0 ≤ L ^ (N + 1) / (m : ℝ) ^ N := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e : (1 + 2 * d) * (1 + 2 * Real.pi) * A * (L + m) *
      (∑ k ∈ Finset.range N, (L / m) ^ (k + 1) + L ^ (N + 1) / (m : ℝ) ^ N)
      = (1 + 2 * d) * E * (∑ k ∈ Finset.range N, (L / m) ^ (k + 1) + L ^ (N + 1) / (m : ℝ) ^ N) := by
    rw [hE]; ring
  rw [e]
  nlinarith [mul_nonneg hE0 hX, mul_nonneg hE0 hY, mul_nonneg (mul_nonneg hd hE0) hX]

/-- Assume `φ` is a bump profile, `2 ≤ μ`, and `b` is differentiable. Then the partial derivative
of `fun x => b x * (a * dbump_ep φ m μ lam c x)` in direction `i` is given pointwise by `fun x =>
pd i b x * (a * dbump_ep φ m μ lam c x) + b x * ((a * (lam * μ)) * dbump_ep φ (Function.update m i
(m i + 1)) μ lam c x)`. -/
theorem pd_term_dbump_ep (hφ : IsBumpProfile φ) (hμ : 2 ≤ μ) (lam : ℝ) (c : Fin d → ℝ)
    {b : (Fin d → ℝ) → ℝ} (hb : Differentiable ℝ b) (a : ℝ) (m : Fin d → ℕ) (i : Fin d) :
    pd i (fun x => b x * (a * dbump_ep φ m μ lam c x))
      = fun x => pd i b x * (a * dbump_ep φ m μ lam c x)
        + b x * ((a * (lam * μ)) * dbump_ep φ (Function.update m i (m i + 1)) μ lam c x) := by
  have hD := (contDiff_dbump_ep hφ hμ m lam c).differentiable (by simp)
  have e : (fun x => b x * (a * dbump_ep φ m μ lam c x)) = b * (a • dbump_ep φ m μ lam c) := rfl
  rw [e, pd_mul hb (hD.const_smul a), pd_const_smul hD, pd_dbump_ep hφ hμ]
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The $L^p$ bound for an iterated directional derivative of a sum is the sum of the
corresponding derivative bounds when $p≥1$. -/
theorem eLpNorm_pdIter_add_le_ep {σ : Fin d} {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (h₁ : eLpNorm (pdIter σ k f) p (vol (Fin d)) ≤ ENNReal.ofReal A₁)
    (h₂ : eLpNorm (pdIter σ k g) p (vol (Fin d)) ≤ ENNReal.ofReal A₂) :
    eLpNorm (pdIter σ k fun x => f x + g x) p (vol (Fin d)) ≤ ENNReal.ofReal (A₁ + A₂) := by
  rw [pdIter_add_ep hf hg, ENNReal.ofReal_add hA₁ hA₂]
  exact (eLpNorm_add_le (contDiff_pdIter hf k).continuous.aestronglyMeasurable
    (contDiff_pdIter hg k).continuous.aestronglyMeasurable hp).trans (add_le_add h₁ h₂)

end general

end ConvexIntegration
