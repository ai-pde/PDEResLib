import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Approximation.TrotterKato
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Exponential

/-!
# The Chernoff and Trotter product formulas

Let `F : ℝ → (X →L X)` satisfy `F 0 = 1` and the stability bound `‖F h ^ n‖ ≤ M e^{ωnh}`, and let
`T` be a `C₀`-semigroup whose generator `A` has a core `D` with `h⁻¹ (F h x − x) → A x` as `h → 0⁺`
for `x ∈ D`. Then `F (t/n) ^ n → T t` strongly, uniformly for `t` in compact intervals
(Chernoff). With `F h = S h U h` for two semigroups this is Trotter's product formula
`e^{t(A + B)} = lim (e^{tA/n} e^{tB/n}) ^ n`.

## Main results

* `C0Semigroup.norm_exp_smul_sub_one_apply_sub_pow_apply_le`: **Chernoff's lemma**: if `‖Lᵏ‖ ≤ M`
  for all `k`, then `‖exp (n (L − 1)) x − Lⁿ x‖ ≤ √n M ‖L x − x‖`;
* `C0Semigroup.norm_exp_smul_sub_one_le`: under the same bound, `‖exp (s (L − 1))‖ ≤ M` for `s ≥ 0`;
* `C0Semigroup.tendstoUniformlyOn_pow_of_hasCore`: **Chernoff's product formula**;
* `C0Semigroup.tendstoUniformlyOn_mul_pow_of_hasCore`: **Trotter's product formula**, under the
  stability condition `‖(S h U h) ^ n‖ ≤ M e^{ωnh}`;
* `C0Semigroup.tendstoUniformlyOn_mul_pow_of_hasCore_of_isBound`: Trotter's formula for
  quasi-contraction semigroups, where stability is automatic.

## Implementation notes

The proof follows Chernoff. The bounded operators `C_h = h⁻¹ (F h − 1)` generate the semigroups
`exp (t C_h)`, bounded uniformly in `h` by the Poisson representation
`exp (a (L − 1)) = ∑ₖ e^{-a} aᵏ / k! Lᵏ`. The Trotter–Kato theorem in its generator form
(`C0Semigroup.tendstoUniformlyOn_of_hasGenAt`, along the filter `𝓝[>] 0`) gives
`exp (t C_h) x → T t x` uniformly in `t`, and Chernoff's lemma at `h = t/n` compares
`exp (t C_{t/n}) = exp (n (F (t/n) − 1))` with `F (t/n) ^ n` on the core. Growth `e^{ωt}` is
removed by rescaling `F` and `T`. The square-root bound uses the Poisson variance
`∑ₖ e^{-a} aᵏ / k! (k − a)² = a` through `|d| ≤ (d² + a) / (2√a)`.

## References

* P. R. Chernoff, *Note on product formulas for operator semigroups*, J. Funct. Anal. 2 (1968),
  238–242.
* H. F. Trotter, *On the product of semi-groups of operators*, Proc. Amer. Math. Soc. 10 (1959),
  545–551.
* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  §III.5.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer 1983, §3.5.
-/

open Filter Topology Set

noncomputable section

namespace C0Semigroup

/-! ### Poisson weights -/

/-- The Poisson weights `p_k(a) = e^{-a} a^k / k!`. -/
def poissonWeight (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * (a ^ k / k.factorial)

/-- `∑ₖ aᵏ / k! = e^a`. -/
private theorem hasSum_pow_div_factorial (a : ℝ) :
    HasSum (fun k : ℕ => a ^ k / k.factorial) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

/-- `∑ₖ k aᵏ / k! = a e^a`. -/
private theorem hasSum_mul_pow_div_factorial (a : ℝ) :
    HasSum (fun k : ℕ => k * a ^ k / k.factorial) (a * Real.exp a) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, zero_div,
    sub_zero]
  convert (hasSum_pow_div_factorial a).mul_left a using 1
  all_goals try rfl
  funext k
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `∑ₖ k (k − 1) aᵏ / k! = a² e^a`. -/
private theorem hasSum_mul_sub_one_mul_pow_div_factorial (a : ℝ) :
    HasSum (fun k : ℕ => k * (k - 1) * a ^ k / k.factorial) (a ^ 2 * Real.exp a) := by
  refine (hasSum_nat_add_iff' 2).1 ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero,
    zero_mul, zero_div, Nat.cast_one, sub_self, mul_zero, add_zero, sub_zero]
  convert (hasSum_pow_div_factorial a).mul_left (a ^ 2) using 1
  all_goals try rfl
  funext k
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Poisson weights sum to `1`. -/
theorem hasSum_poissonWeight (a : ℝ) : HasSum (poissonWeight a) 1 := by
  have h := (hasSum_pow_div_factorial a).mul_left (Real.exp (-a))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

/-- The variance of the Poisson weights is `a`: `∑ p_k(a) (k − a)² = a`. -/
theorem hasSum_poissonWeight_mul_sq (a : ℝ) :
    HasSum (fun k : ℕ => poissonWeight a k * ((k : ℝ) - a) ^ 2) a := by
  have h := (((hasSum_mul_sub_one_mul_pow_div_factorial a).add
    (hasSum_mul_pow_div_factorial a)).sub (((hasSum_mul_pow_div_factorial a).mul_left (2 * a)).sub
      ((hasSum_pow_div_factorial a).mul_left (a ^ 2)))).mul_left (Real.exp (-a))
  have he : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  convert h using 1
  all_goals try rfl
  · funext k
    simp only [poissonWeight]
    ring
  · linear_combination (-a) * he

/-- The Poisson weights are nonnegative for `a ≥ 0`. -/
theorem poissonWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ poissonWeight a k := by
  unfold poissonWeight
  positivity

/-! ### Chernoff's lemma -/

section ChernoffLemma

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

omit [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  [CompleteSpace X] in
/-- `exp (r : 𝕜) = e^r` for real `r`. -/
private theorem exp_ofReal (r : ℝ) : NormedSpace.exp ((r : ℝ) : 𝕜) = ((Real.exp r : ℝ) : 𝕜) := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := 𝕜) r
  rw [RCLike.algebraMap_eq_ofReal] at h
  rw [Real.exp_eq_exp_ℝ]
  exact h.symm

/-- `exp (a (L − 1)) x = ∑ₖ p_k(a) Lᵏ x`, with the Poisson weights `p_k(a) = e^{-a} aᵏ / k!`. -/
theorem hasSum_poissonWeight_smul_pow_apply (L : X →L[𝕜] X) (a : ℝ) (x : X) :
    HasSum (fun k : ℕ => poissonWeight a k • (L ^ k) x)
      (NormedSpace.exp ((a : 𝕜) • (L - 1)) x) := by
  have hsplit : (a : 𝕜) • (L - 1) = (a : 𝕜) • L + algebraMap 𝕜 (X →L[𝕜] X) (-(a : 𝕜)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul, sub_eq_add_neg]
  have hexp : NormedSpace.exp ((a : 𝕜) • (L - 1)) =
      NormedSpace.exp ((a : 𝕜) • L) * algebraMap 𝕜 (X →L[𝕜] X) ((Real.exp (-a) : ℝ) : 𝕜) := by
    have hb : ∀ y : X →L[𝕜] X, y ∈ Metric.eball (0 : X →L[𝕜] X)
        (NormedSpace.expSeries 𝕜 (X →L[𝕜] X)).radius := fun y => by
      rw [NormedSpace.expSeries_radius_eq_top]; exact Metric.mem_eball.2 (edist_lt_top _ _)
    rw [hsplit, NormedSpace.exp_add_of_commute_of_mem_ball
      (Algebra.commute_algebraMap_right _ _) (hb _) (hb _),
      ← NormedSpace.algebraMap_exp_comm, ← RCLike.ofReal_neg, exp_ofReal]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) ((a : 𝕜) • L)).mapL
    (ContinuousLinearMap.apply 𝕜 X (((Real.exp (-a) : ℝ) : 𝕜) • x))
  rw [hexp]
  convert hs using 1
  all_goals try rfl
  · funext k
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    simp only [ContinuousLinearMap.apply_apply, smul_pow, smul_apply,
      map_smul, smul_smul]
    congr 1
    simp only [poissonWeight]
    push_cast
    ring

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Telescoping: `‖Lᵏ x − Lⁿ x‖ ≤ M |k − n| ‖L x − x‖` when all powers of `L` are bounded by `M`. -/
theorem norm_pow_apply_sub_pow_apply_le {L : X →L[𝕜] X} {M : ℝ} (hL : ∀ k, ‖L ^ k‖ ≤ M)
    (k n : ℕ) (x : X) : ‖(L ^ k) x - (L ^ n) x‖ ≤ M * |(k : ℝ) - n| * ‖L x - x‖ := by
  have aux : ∀ n m : ℕ, ‖(L ^ (n + m)) x - (L ^ n) x‖ ≤ M * m * ‖L x - x‖ := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (L ^ (n + (m + 1))) x - (L ^ n) x =
          (L ^ (n + m)) (L x - x) + ((L ^ (n + m)) x - (L ^ n) x) := by
        rw [← add_assoc, pow_succ, mul_apply_eq_comp, _root_.map_sub]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := (L ^ (n + m)).le_of_opNorm_le (hL (n + m)) (L x - x)
      rw [Nat.cast_succ]
      linarith
  rcases le_total n k with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have := aux n m
    rwa [show |((n + m : ℕ) : ℝ) - n| = m by push_cast; simp]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have := aux k m
    rwa [norm_sub_rev, show |(k : ℝ) - ((k + m : ℕ) : ℝ)| = m by push_cast; simp]

/-- **Chernoff's lemma.** If `‖Lᵏ‖ ≤ M` for all `k`, then
`‖exp (n (L − 1)) x − Lⁿ x‖ ≤ √n M ‖L x − x‖`. -/
theorem norm_exp_smul_sub_one_apply_sub_pow_apply_le {L : X →L[𝕜] X} {M : ℝ}
    (hL : ∀ k, ‖L ^ k‖ ≤ M) (n : ℕ) (x : X) :
    ‖NormedSpace.exp (((n : ℝ) : 𝕜) • (L - 1)) x - (L ^ n) x‖ ≤ √n * M * ‖L x - x‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hL 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a : ℝ := (n : ℝ) with ha
  have ha0 : 0 < a := Nat.cast_pos.2 hn
  have hsa : 0 < √a := Real.sqrt_pos.2 ha0
  set c := M * ‖L x - x‖ / (2 * √a)
  have hc : 0 ≤ c := by positivity
  have hd := (hasSum_poissonWeight_smul_pow_apply L a x).sub
    ((hasSum_poissonWeight a).smul_const ((L ^ n) x))
  have hg := (((hasSum_poissonWeight_mul_sq a).add ((hasSum_poissonWeight a).mul_right a)).mul_right
    c)
  rw [one_smul] at hd
  refine (hd.norm_le_of_bounded hg fun k => ?_).trans (le_of_eq ?_)
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (poissonWeight_nonneg ha0.le k)]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg ha0.le k))
      (by ring : poissonWeight a k * ((((k : ℝ) - a) ^ 2 + a) * c) = _)
    refine (norm_pow_apply_sub_pow_apply_le hL k n x).trans ?_
    have hab : |(k : ℝ) - a| * (2 * √a) ≤ ((k : ℝ) - a) ^ 2 + a := by
      nlinarith [sq_nonneg (|(k : ℝ) - a| - √a), sq_abs ((k : ℝ) - a), Real.sq_sqrt ha0.le]
    have hab' : |(k : ℝ) - a| ≤ (((k : ℝ) - a) ^ 2 + a) / (2 * √a) :=
      (le_div_iff₀ (by positivity)).2 hab
    calc M * |(k : ℝ) - n| * ‖L x - x‖ = M * ‖L x - x‖ * |(k : ℝ) - a| := by ring
      _ ≤ M * ‖L x - x‖ * ((((k : ℝ) - a) ^ 2 + a) / (2 * √a)) :=
          mul_le_mul_of_nonneg_left hab' (by positivity)
      _ = (((k : ℝ) - a) ^ 2 + a) * c := by simp only [c]; ring
  · have hsq : √a * √a = a := Real.mul_self_sqrt ha0.le
    rw [show a + 1 * a = 2 * (√a * √a) by rw [hsq]; ring]
    simp only [c]
    field_simp

/-- If `‖Lᵏ‖ ≤ M` for all `k`, then `‖exp (s (L − 1))‖ ≤ M` for `s ≥ 0`. -/
theorem norm_exp_smul_sub_one_le {L : X →L[𝕜] X} {M : ℝ} (hL : ∀ k, ‖L ^ k‖ ≤ M) {s : ℝ}
    (hs : 0 ≤ s) : ‖NormedSpace.exp ((s : 𝕜) • (L - 1))‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hL 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  refine ((hasSum_poissonWeight_smul_pow_apply L s x).norm_le_of_bounded
    ((hasSum_poissonWeight s).mul_right (M * ‖x‖)) fun k => ?_).trans (by rw [one_mul])
  rw [norm_smul, Real.norm_of_nonneg (poissonWeight_nonneg hs k)]
  exact mul_le_mul_of_nonneg_left ((L ^ k).le_of_opNorm_le (hL k) x) (poissonWeight_nonneg hs k)

end ChernoffLemma

/-! ### Chernoff's product formula -/

section Chernoff

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-- The bounded generators `h⁻¹ (G h − 1)` of Chernoff's approximation, with `h` replaced by
`max h 0` (so that they are defined, and generate bounded semigroups, for every `h`). -/
private def chernoffGenerator (G : ℝ → X →L[𝕜] X) (h : ℝ) : X →L[𝕜] X :=
  (((max h 0)⁻¹ : ℝ) : 𝕜) • (G (max h 0) - 1)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- `exp (t C_h) = exp ((t / h) (G h − 1))`. -/
private theorem ofBounded_chernoffGenerator_apply (G : ℝ → X →L[𝕜] X) (h t : ℝ) :
    ofBounded (chernoffGenerator G h) t =
      NormedSpace.exp (((t * (max h 0)⁻¹ : ℝ) : 𝕜) • (G (max h 0) - 1)) := by
  rw [ofBounded_apply, chernoffGenerator, smul_smul, RCLike.ofReal_mul]

/-- The semigroups `exp (t C_h)` are bounded by `M`, uniformly in `h`. -/
private theorem isBound_ofBounded_chernoffGenerator {G : ℝ → X →L[𝕜] X} {M : ℝ}
    (hG : ∀ h, 0 ≤ h → ∀ n : ℕ, ‖G h ^ n‖ ≤ M) (h : ℝ) :
    (ofBounded (chernoffGenerator G h)).IsBound M 0 := by
  intro t ht
  rw [zero_mul, Real.exp_zero, mul_one, ofBounded_chernoffGenerator_apply]
  exact norm_exp_smul_sub_one_le (hG _ (le_max_right h 0))
    (mul_nonneg ht (inv_nonneg.2 (le_max_right h 0)))

/-- Chernoff's product formula for powers bounded by `M` (no growth), with the limit generator
given on a set `D` such that `D` and `{λ x − A x : x ∈ D}` are dense. -/
private theorem tendstoUniformlyOn_pow_of_norm_pow_le {G : ℝ → X →L[𝕜] X} {M : ℝ}
    (hG0 : G 0 = 1) (hG : ∀ h, 0 ≤ h → ∀ n : ℕ, ‖G h ^ n‖ ≤ M) {T : C0Semigroup 𝕜 X}
    {MT ωT lam : ℝ} (hT : T.IsBound MT ωT) (hlam : max 0 ωT < lam) {D : Set X} (hD : Dense D)
    (hdense : Dense {y | ∃ x ∈ D, ∃ z, T.HasGenAt x z ∧ lam • x - z = y})
    (hA : ∀ x ∈ D, ∃ z, T.HasGenAt x z ∧
      Tendsto (fun h : ℝ => h⁻¹ • (G h x - x)) (𝓝[>] 0) (𝓝 z)) (x : X) (τ : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) t => (G (t / n) ^ n) x) (fun t => T t x) atTop
      (Icc 0 τ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hG 0 le_rfl 0)
  have hSb : ∀ h, (ofBounded (chernoffGenerator G h)).IsBound (max M MT) (max 0 ωT) := fun h =>
    (isBound_ofBounded_chernoffGenerator hG h).mono (le_max_left _ _) (le_max_left _ _)
  have hTb : T.IsBound (max M MT) (max 0 ωT) := hT.mono (le_max_right _ _) (le_max_right _ _)
  have hTK := tendstoUniformlyOn_of_hasGenAt (l := 𝓝[>] (0 : ℝ)) hSb hTb hlam hdense
    (fun x hx => by
      obtain ⟨z, hz, hlim⟩ := hA x hx
      refine ⟨z, hz, fun h => chernoffGenerator G h x,
        Eventually.of_forall fun h => ofBounded_hasGenAt _ x, hlim.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [chernoffGenerator, max_eq_left hh.le, smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      rfl)
  refine ContinuousLinearMap.tendstoUniformlyOn_apply_of_dense
    (G := fun (n : ℕ) t => G (t / n) ^ n) (G' := fun t => T t)
    (s := Icc 0 τ) (C := max M (MT * Real.exp (|ωT| * τ)))
    (fun n t ht => (hG _ (div_nonneg ht.1 n.cast_nonneg) n).trans (le_max_left _ _))
    (fun t ht => (hT.norm_le_of_mem_Icc ht).trans (le_max_right _ _)) hD (fun x hx => ?_) x
  obtain ⟨z, -, hlim⟩ := hA x hx
  have hTKx := Metric.tendstoUniformlyOn_iff.1 (hTK x τ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨h0, hh0, hP0⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hTKx (ε / 2) (by positivity))
  set K := ‖z‖ + 1
  obtain ⟨h1, hh1, hP1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖)))
  have hm : 0 < min h0 h1 := lt_min hh0 hh1
  have hn1 := (tendsto_const_div_atTop_nhds_zero_nat |τ|).eventually (gt_mem_nhds hm)
  have hsq : Tendsto (fun n : ℕ => M * K * |τ| * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (M * K * |τ|)
    simpa [Function.comp_def, Real.sqrt_inv] using h
  filter_upwards [hn1, hsq.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0]
    with n hn1 hn2 hn0 t ht
  rcases ht.1.eq_or_lt with rfl | htpos
  · simpa [hG0] using hε
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hh : 0 < t / (n : ℝ) := div_pos htpos hnpos
  have hhm : t / (n : ℝ) < min h0 h1 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (ht.2.trans (le_abs_self τ)) hnpos.le) hn1
  have e1 := hP0 (show t / (n : ℝ) ∈ Ioo 0 h0 from ⟨hh, hhm.trans_le (min_le_left _ _)⟩) t ht
  rw [ofBounded_chernoffGenerator_apply, max_eq_left hh.le,
    show t * (t / (n : ℝ))⁻¹ = n by field_simp] at e1
  have hGh : ‖G (t / (n : ℝ)) x - x‖ ≤ t / (n : ℝ) * K := by
    have := hP1 (show t / (n : ℝ) ∈ Ioo 0 h1 from ⟨hh, hhm.trans_le (min_le_right _ _)⟩)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)] at this
    rw [← inv_mul_le_iff₀ hh]
    exact this.le
  have e2 := norm_exp_smul_sub_one_apply_sub_pow_apply_le (hG (t / (n : ℝ)) hh.le) n x
  have e3 : √(n : ℝ) * M * ‖G (t / (n : ℝ)) x - x‖ < ε / 2 := by
    calc √(n : ℝ) * M * ‖G (t / (n : ℝ)) x - x‖ ≤ √(n : ℝ) * M * (t / (n : ℝ) * K) :=
          mul_le_mul_of_nonneg_left hGh (by positivity)
      _ = M * K * t * (√(n : ℝ) / n) := by ring
      _ = M * K * t * (√(n : ℝ))⁻¹ := by rw [Real.sqrt_div_self', one_div]
      _ ≤ M * K * |τ| * (√(n : ℝ))⁻¹ := by
          gcongr
          exact ht.2.trans (le_abs_self τ)
      _ < ε / 2 := hn2
  set E := NormedSpace.exp (((n : ℝ) : 𝕜) • (G (t / (n : ℝ)) - 1))
  calc dist (T t x) ((G (t / (n : ℝ)) ^ n) x)
      ≤ dist (T t x) (E x) + dist (E x) ((G (t / (n : ℝ)) ^ n) x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add e1 (by rw [dist_eq_norm]; exact e2.trans_lt e3)
    _ = ε := add_halves ε

/-- **Chernoff's product formula.** Let `F : ℝ → (X →L X)` with `F 0 = 1` and
`‖F h ^ n‖ ≤ M e^{ωnh}` for `h ≥ 0`, and let `D` be a core of the generator `A` of a
`C₀`-semigroup `T` with `h⁻¹ (F h x − x) → A x` as `h → 0⁺` for `x ∈ D`. Then
`F (t/n) ^ n x → T t x` as `n → ∞`, uniformly for `t` in compact intervals. -/
theorem tendstoUniformlyOn_pow_of_hasCore {F : ℝ → X →L[𝕜] X} {M ω : ℝ} (hF0 : F 0 = 1)
    (hF : ∀ h, 0 ≤ h → ∀ n : ℕ, ‖F h ^ n‖ ≤ M * Real.exp (ω * n * h)) {T : C0Semigroup 𝕜 X}
    {D : Submodule 𝕜 X} (hD : T.generator.HasCore D)
    (hA : ∀ x (hx : x ∈ D), Tendsto (fun h : ℝ => h⁻¹ • (F h x - x)) (𝓝[>] 0)
      (𝓝 (T.generator ⟨x, hD.le_domain hx⟩)))
    (x : X) (τ : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) t => (F (t / n) ^ n) x) (fun t => T t x) atTop
      (Icc 0 τ) := by
  obtain ⟨MT, ωT, -, -, hT⟩ := T.exists_isBound
  set G : ℝ → X →L[𝕜] X := fun h => ((Real.exp (-(ω * h)) : ℝ) : 𝕜) • F h with hGdef
  have hGpow : ∀ h (n : ℕ), G h ^ n = ((Real.exp (-(ω * n * h)) : ℝ) : 𝕜) • F h ^ n := by
    intro h n
    rw [hGdef, smul_pow, ← RCLike.ofReal_pow, ← Real.exp_nat_mul]
    congr 3
    ring
  have hG0 : G 0 = 1 := by simp [hGdef, hF0]
  have hG : ∀ h, 0 ≤ h → ∀ n : ℕ, ‖G h ^ n‖ ≤ M := by
    intro h hh n
    rw [hGpow, norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(ω * n * h)) * ‖F h ^ n‖
        ≤ Real.exp (-(ω * n * h)) * (M * Real.exp (ω * n * h)) :=
          mul_le_mul_of_nonneg_left (hF h hh n) (Real.exp_pos _).le
      _ = M := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlam : max 0 (ωT - ω) < max 0 (ωT - ω) + 1 := lt_add_one _
  have hdense : Dense {y | ∃ x ∈ (D : Set X), ∃ z, (T.rescale ω).HasGenAt x z ∧
      (max 0 (ωT - ω) + 1) • x - z = y} := by
    refine (dense_smul_sub_generator_of_hasCore hT (lam := max 0 (ωT - ω) + 1 + ω) ?_
      hD).mono ?_
    · linarith [le_max_right 0 (ωT - ω)]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, hx, _, (T.hasGenAt_generator ⟨x, hD.le_domain hx⟩).rescale (μ := ω), ?_⟩
      simp only [add_smul]
      abel
  have hA' : ∀ x ∈ (D : Set X), ∃ z, (T.rescale ω).HasGenAt x z ∧
      Tendsto (fun h : ℝ => h⁻¹ • (G h x - x)) (𝓝[>] 0) (𝓝 z) := by
    intro x hx
    refine ⟨_, (T.hasGenAt_generator ⟨x, hD.le_domain hx⟩).rescale (μ := ω), ?_⟩
    have hder : HasDerivAt (fun h : ℝ => Real.exp (-(ω * h))) (-ω) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul ω).neg.exp
      simpa using this
    have hexp : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (-(ω * h)) - 1)) (𝓝[>] 0) (𝓝 (-ω)) := by
      have := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hh => hh.ne'))
      refine this.congr fun h => ?_
      simp [slope_def_field]
      ring
    have hc1 : Tendsto (fun h : ℝ => Real.exp (-(ω * h))) (𝓝[>] 0) (𝓝 1) := by
      simpa using hder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (hc1.smul (hA x hx)).add (hexp.smul_const x)
    rw [one_smul, neg_smul, ← sub_eq_add_neg] at hlim
    refine hlim.congr fun h => ?_
    simp only [hGdef, smul_apply, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    module
  have hmain := tendstoUniformlyOn_pow_of_norm_pow_le hG0 hG (IsBound.rescale T hT ω) hlam
    (dense_of_hasCore hD) hdense hA' x τ
  rw [Metric.tendstoUniformlyOn_iff] at hmain ⊢
  intro ε hε
  have hE : 0 < Real.exp (|ω| * τ) := Real.exp_pos _
  filter_upwards [hmain (ε / Real.exp (|ω| * τ)) (div_pos hε hE), eventually_gt_atTop 0]
    with n hn hn0 t ht
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  have key : T t x - (F (t / n) ^ n) x =
      ((Real.exp (ω * t) : ℝ) : 𝕜) • ((T.rescale ω) t x - (G (t / n) ^ n) x) := by
    rw [hGpow, rescale_apply, smul_apply, smul_sub, smul_smul, smul_smul, ← RCLike.ofReal_mul,
      ← RCLike.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
      show ω * t + -(ω * t) = 0 by ring, show ω * t + -(ω * n * (t / n)) = 0 by field_simp; ring,
      Real.exp_zero, RCLike.ofReal_one, one_smul, one_smul]
  have hle : Real.exp (ω * t) ≤ Real.exp (|ω| * τ) :=
    Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self ω) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ω)))
  rw [dist_eq_norm, key, norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  have := hn t ht
  rw [dist_eq_norm] at this
  calc Real.exp (ω * t) * ‖(T.rescale ω) t x - (G (t / n) ^ n) x‖
      ≤ Real.exp (|ω| * τ) * ‖(T.rescale ω) t x - (G (t / n) ^ n) x‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < Real.exp (|ω| * τ) * (ε / Real.exp (|ω| * τ)) := mul_lt_mul_of_pos_left this hE
    _ = ε := by field_simp

end Chernoff

/-! ### Trotter's product formula -/

section Trotter

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- If `y h → b` as `h → 0⁺`, then `S h (y h) → b` (joint continuity of `(t, x) ↦ S t x`). -/
theorem tendsto_apply_of_tendsto (S : C0Semigroup 𝕜 X) {y : ℝ → X} {b : X}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 b)) : Tendsto (fun h => S h (y h)) (𝓝[>] 0) (𝓝 b) := by
  have hc := (S.continuousOn_uncurry (0, b) ⟨self_mem_Ici, mem_univ _⟩).tendsto
  have hp : Tendsto (fun h => (h, y h)) (𝓝[>] (0 : ℝ)) (𝓝[Ici 0 ×ˢ univ] ((0 : ℝ), b)) :=
    tendsto_nhdsWithin_iff.2 ⟨(nhdsWithin_le_nhds.trans_eq rfl |> tendsto_id.mono_left).prodMk_nhds
      hy, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ⟨mem_Ici.2 hh.le, mem_univ _⟩⟩
  have h := hc.comp hp
  rw [map_zero_apply] at h
  exact h

/-- **Trotter's product formula.** Let `S`, `U` be `C₀`-semigroups with generators `A`, `B`,
satisfying the stability condition `‖(S h U h) ^ n‖ ≤ M e^{ωnh}`, and let `T` be a `C₀`-semigroup
whose generator `C` has a core `D` on which `C x = A x + B x`. Then
`(S (t/n) U (t/n)) ^ n x → T t x` as `n → ∞`, uniformly for `t` in compact intervals. -/
theorem tendstoUniformlyOn_mul_pow_of_hasCore (S U T : C0Semigroup 𝕜 X) {M ω : ℝ}
    (hstab : ∀ h, 0 ≤ h → ∀ n : ℕ, ‖(S h * U h) ^ n‖ ≤ M * Real.exp (ω * n * h))
    {D : Submodule 𝕜 X} (hD : T.generator.HasCore D)
    (hsum : ∀ x ∈ D, ∃ a b, S.HasGenAt x a ∧ U.HasGenAt x b ∧ T.HasGenAt x (a + b))
    (x : X) (τ : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) t => ((S (t / n) * U (t / n)) ^ n) x) (fun t => T t x) atTop
      (Icc 0 τ) := by
  refine tendstoUniformlyOn_pow_of_hasCore (F := fun h => S h * U h) (by simp) hstab hD
    (fun x hx => ?_) x τ
  obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
  rw [T.generator_eq_of_hasGenAt (hD.le_domain hx) hab, add_comm]
  refine ((S.tendsto_apply_of_tendsto hb).add ha).congr fun h => ?_
  simp only [mul_apply_eq_comp, ContinuousLinearMap.map_smul_of_tower, _root_.map_sub]
  module

/-- Trotter's product formula for quasi-contraction semigroups (`‖S t‖ ≤ e^{ωt}`,
`‖U t‖ ≤ e^{ω't}`), where the stability condition holds automatically. -/
theorem tendstoUniformlyOn_mul_pow_of_hasCore_of_isBound {S U T : C0Semigroup 𝕜 X} {ω ω' : ℝ}
    (hS : S.IsBound 1 ω) (hU : U.IsBound 1 ω') {D : Submodule 𝕜 X} (hD : T.generator.HasCore D)
    (hsum : ∀ x ∈ D, ∃ a b, S.HasGenAt x a ∧ U.HasGenAt x b ∧ T.HasGenAt x (a + b))
    (x : X) (τ : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) t => ((S (t / n) * U (t / n)) ^ n) x) (fun t => T t x) atTop
      (Icc 0 τ) := by
  refine tendstoUniformlyOn_mul_pow_of_hasCore S U T (M := 1) (ω := ω + ω') (fun h hh n => ?_)
    hD hsum x τ
  have hSU : ‖S h * U h‖ ≤ Real.exp ((ω + ω') * h) := by
    refine (norm_mul_le _ _).trans ?_
    rw [add_mul, Real.exp_add]
    exact mul_le_mul (by simpa using hS h hh) (by simpa using hU h hh) (norm_nonneg _)
      (Real.exp_pos _).le
  rcases n with _ | n
  · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
  · refine (norm_pow_le' _ n.succ_pos).trans ?_
    rw [one_mul, show (ω + ω') * ((n + 1 : ℕ) : ℝ) * h = ((n + 1 : ℕ) : ℝ) * ((ω + ω') * h) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hSU _

end Trotter

end C0Semigroup
