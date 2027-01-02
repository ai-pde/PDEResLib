import PDEResLib.Toolkit.FunctionalAnalysis.Operators.StrongConvergence
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Exponential

/-!
# Pseudo-resolvents with power bounds are resolvents of generators

Let `R : ℝ → X →L[𝕜] X` satisfy, for real `λ, μ > ω`,

* the resolvent identity `R(λ) − R(μ) = (μ − λ) R(λ) R(μ)` (a *pseudo-resolvent*),
* the power bounds `‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n`,

and let `R(λ₀)` have dense range for one `λ₀ > ω`. Then `R` is the resolvent of the generator of a
`C₀`-semigroup `T` with `‖T t‖ ≤ M e^{ωt}`.

## Main results

* `C0Semigroup.exists_resolvent_eq_of_pseudoResolvent`: the statement above.

## Proof outline

The proof is the Yosida approximation, carried out for the pseudo-resolvent itself, so that the
Hille–Yosida theorem (`exists_of_hyPowerConditions`) is a direct consequence. Let `μₙ = n + 1`.

* `yosidaL n = μₙ R(ω + μₙ)` has powers bounded by `M` and tends strongly to `1`, first on
  `range R(λ₀)`, then everywhere by the uniform bound;
* `yosidaK n = μₙ (yosidaL n − 1)` are commuting bounded operators with `‖exp (t yosidaK n)‖ ≤ M`
  for `t ≥ 0`, and `yosidaK n (R(λ₀) z) → (λ₀ − ω) R(λ₀) z − z`;
* by `norm_ofBounded_apply_sub_le` the semigroups `exp (t yosidaK n)` converge strongly, uniformly
  for `t` in compact intervals. The limit has the bound `M`, and its generator takes `R(λ₀) z` to
  `(λ₀ − ω) R(λ₀) z − z`;
* multiplication by `e^{ωt}` gives the semigroup `T`, whose generator takes `R(λ) y` to
  `λ R(λ) y − y` for every `λ > ω`.

## References

* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  §III.4.a (pseudo-resolvents), Theorem II.3.8.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer 1983, §1.9 and §3.4.
-/

open Filter Topology Set

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- **Strong limits of semigroups.** Let `U n` be `C₀`-semigroups such that `‖U n t‖` is bounded in
`n` for every `t ≥ 0`. If `U n t y → S t y` uniformly for `t ∈ [0, τ]`, for all `y` and `τ`, then
`S` is a `C₀`-semigroup. -/
def ofTendstoUniformlyOn (U : ℕ → C0Semigroup 𝕜 X) (S : ℝ → X →L[𝕜] X)
    (hU : ∀ t, 0 ≤ t → ∃ C, ∀ n, ‖U n t‖ ≤ C)
    (h : ∀ y τ, TendstoUniformlyOn (fun n t ↦ U n t y) (fun t ↦ S t y) atTop (Icc 0 τ)) :
    C0Semigroup 𝕜 X where
  toFun := S
  map_zero' := ContinuousLinearMap.ext fun y ↦ tendsto_nhds_unique
    ((h y 0).tendsto_at ⟨le_rfl, le_rfl⟩) (by simp)
  map_add' s t hs ht := by
    have hS {r : ℝ} (hr : 0 ≤ r) (y : X) := (h y r).tendsto_at ⟨hr, le_rfl⟩
    obtain ⟨C, hC⟩ := hU s hs
    refine ContinuousLinearMap.ext fun y ↦ tendsto_nhds_unique (hS (add_nonneg hs ht) y) ?_
    simpa only [(U _).map_add hs ht, mul_apply_eq_comp] using
      ContinuousLinearMap.tendsto_apply_apply_of_norm_le hC (hS ht y) (hS hs _)
  continuousOn_apply' y t ht :=
    ((h y (t + 1)).continuousOn (Frequently.of_forall fun n ↦
      ((U n).continuousOn_apply y).mono Icc_subset_Ici_self) t ⟨ht, (lt_add_one t).le⟩)
        |>.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t)))

section PseudoResolvent

variable {R : ℝ → X →L[𝕜] X} {M ω : ℝ}

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Pseudo-resolvents commute. -/
private theorem pr_comm
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    {lam mu : ℝ} (hlam : ω < lam) (hmu : ω < mu) (x : X) :
    R lam (R mu x) = R mu (R lam x) := by
  rcases eq_or_ne lam mu with h | h
  · rw [h]
  · refine smul_right_injective X (sub_ne_zero.2 (Ne.symm h)) ?_
    linear_combination (norm := module) -hid lam mu hlam hmu x - hid mu lam hmu hlam x

omit [CompleteSpace X] in
/-- `R(λ) y = R(λ₀) (y + (λ₀ − λ) R(λ) y)`: the range of `R(λ)` does not depend on `λ`. -/
private theorem pr_eq_apply
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    {lam lam₀ : ℝ} (hlam : ω < lam) (hlam₀ : ω < lam₀) (y : X) :
    R lam y = R lam₀ (y + (lam₀ - lam) • R lam y) := by
  have h := hid lam lam₀ hlam hlam₀ y
  rw [pr_comm hid hlam hlam₀] at h
  rw [_root_.map_add, ContinuousLinearMap.map_smul_of_tower, ← h]
  abel

variable (R ω) in
/-- The operators `yosidaL n = μₙ R(ω + μₙ)` with `μₙ = n + 1`. -/
private def yosidaL (n : ℕ) : X →L[𝕜] X := ((n + 1 : ℝ) : 𝕜) • R (ω + (n + 1))

variable (R ω) in
/-- The Yosida approximants `yosidaK n = μₙ (yosidaL n − 1)` with `μₙ = n + 1`. -/
private def yosidaK (n : ℕ) : X →L[𝕜] X := ((n + 1 : ℝ) : 𝕜) • (yosidaL R ω n - 1)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- The powers of `yosidaL n` are bounded by `M`. -/
private theorem norm_yosidaL_pow_le
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n) (n k : ℕ) :
    ‖yosidaL R ω n ^ k‖ ≤ M := by
  have h := hpow (ω + (n + 1)) (lt_add_of_pos_right ω n.cast_add_one_pos) k
  rw [add_sub_cancel_left, le_div_iff₀ (by positivity)] at h
  rwa [yosidaL, smul_pow, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos n.cast_add_one_pos,
    mul_comm]

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- The semigroups `exp (t yosidaK n)` are bounded by `M`. -/
private theorem isBound_yosidaK
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n) (n : ℕ) :
    (ofBounded (yosidaK R ω n)).IsBound M 0 := fun t ht ↦ by
  rw [ofBounded_apply, yosidaK, smul_smul, ← RCLike.ofReal_mul, zero_mul, Real.exp_zero, mul_one]
  exact norm_exp_smul_sub_one_le (norm_yosidaL_pow_le hpow n) (by positivity)

omit [CompleteSpace X] in
/-- `yosidaL n y → y` for every `y`. -/
private theorem tendsto_yosidaL
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hdense : Dense (range (R lam₀))) (y : X) :
    Tendsto (fun n ↦ yosidaL R ω n y) atTop (𝓝 y) := by
  have hL (n : ℕ) : ‖yosidaL R ω n‖ ≤ M := by simpa using norm_yosidaL_pow_le hpow n 1
  refine ContinuousLinearMap.tendsto_apply_of_dense (T' := 1) hL hdense ?_ y
  rintro _ ⟨z, rfl⟩
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • yosidaL R ω n ((lam₀ - ω) • R lam₀ z - z))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((yosidaL R ω n).le_of_opNorm_le (hL n) _) (norm_nonneg _))) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).norm.mul_const
      (M * ‖(lam₀ - ω) • R lam₀ z - z‖)
  rw [one_apply_eq_self, ← tendsto_sub_nhds_zero_iff]
  refine h0.congr fun n ↦ ?_
  have h := hid (ω + (n + 1)) lam₀ (lt_add_of_pos_right ω n.cast_add_one_pos) hlam₀ z
  have hn : (n : ℝ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  rw [yosidaL, smul_apply, smul_apply, ← RCLike.real_smul_eq_coe_smul,
    ← RCLike.real_smul_eq_coe_smul, inv_smul_smul₀ hn, _root_.map_sub,
    ContinuousLinearMap.map_smul_of_tower]
  linear_combination (norm := module) -h

omit [CompleteSpace X] in
/-- `yosidaK n (R(λ₀) z) → (λ₀ − ω) R(λ₀) z − z`. -/
private theorem tendsto_yosidaK
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hdense : Dense (range (R lam₀))) (z : X) :
    Tendsto (fun n ↦ yosidaK R ω n (R lam₀ z)) atTop (𝓝 ((lam₀ - ω) • R lam₀ z - z)) := by
  refine (tendsto_yosidaL hid hpow hlam₀ hdense _).congr fun n ↦ ?_
  have h := hid (ω + (n + 1)) lam₀ (lt_add_of_pos_right ω n.cast_add_one_pos) hlam₀ z
  simp only [yosidaK, yosidaL, smul_apply, sub_apply, one_apply_eq_self, _root_.map_sub,
    ContinuousLinearMap.map_smul_of_tower, ← RCLike.real_smul_eq_coe_smul]
  linear_combination (norm := module) -((n : ℝ) + 1) • h

/-- The strong limit of the semigroups `exp (t yosidaK n)`. -/
private theorem exists_limit_semigroup
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hdense : Dense (range (R lam₀))) :
    ∃ S : C0Semigroup 𝕜 X, S.IsBound M 0 ∧
      ∀ z, S.HasGenAt (R lam₀ z) ((lam₀ - ω) • R lam₀ z - z) := by
  set K := yosidaK R ω
  set U : ℕ → C0Semigroup 𝕜 X := fun n ↦ ofBounded (K n)
  have hK := tendsto_yosidaK hid hpow hlam₀ hdense
  have hU (n : ℕ) : (U n).IsBound M 0 := isBound_yosidaK hpow n
  have hU' (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖U n t‖ ≤ M := by simpa using hU n t ht
  have hM : 0 ≤ M := (hU 0).nonneg
  have hcomm (n m : ℕ) : Commute (K n) (K m) := by
    have h : Commute (R (ω + (n + 1))) (R (ω + (m + 1))) := ContinuousLinearMap.ext
      (pr_comm hid (lt_add_of_pos_right ω n.cast_add_one_pos)
        (lt_add_of_pos_right ω m.cast_add_one_pos))
    exact ((((h.smul_left _).smul_right _).sub_left (Commute.one_left _)).sub_right
      (Commute.one_right _)).smul_left _ |>.smul_right _
  have hdiff (n m : ℕ) (z : X) {t : ℝ} (ht : 0 ≤ t) :=
    norm_ofBounded_apply_sub_le (hcomm n m) (hU n) (hU m) (R lam₀ z) ht
  have hlim (t : ℝ) : ∃ S : X →L[𝕜] X, 0 ≤ t → ∀ y, Tendsto (fun n ↦ U n t y) atTop (𝓝 (S y)) := by
    by_cases ht : 0 ≤ t
    · have hc := ContinuousLinearMap.cauchySeq_apply_of_dense (fun n ↦ hU' n ht) hdense <| by
        rintro _ ⟨z, rfl⟩
        refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun p ↦ (dist_eq_norm _ _).trans_le (hdiff p.1 p.2 z ht)) ?_)
        simpa [dist_eq_norm] using ((cauchySeq_iff_tendsto_dist_atTop_0.1
          (hK z).cauchySeq).const_mul (M ^ 2)).mul_const t
      choose f hf using fun y ↦ cauchySeq_tendsto_of_complete (hc y)
      obtain ⟨L, rfl⟩ := ContinuousLinearMap.exists_coe_eq_of_tendsto (fun n ↦ hU' n ht) hf
      exact ⟨L, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose S hS using hlim
  have hSM (t : ℝ) (ht : 0 ≤ t) : ‖S t‖ ≤ M :=
    ContinuousLinearMap.opNorm_le_of_tendsto hM (fun n ↦ hU' n ht) (hS t ht)
  have herr (n : ℕ) (z : X) {t : ℝ} (ht : 0 ≤ t) : ‖U n t (R lam₀ z) - S t (R lam₀ z)‖ ≤
      M ^ 2 * ‖K n (R lam₀ z) - ((lam₀ - ω) • R lam₀ z - z)‖ * t :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hS t ht _)).norm
      (((tendsto_const_nhds.sub (hK z)).norm.const_mul _).mul_const t) fun m ↦ hdiff n m z ht
  have hsmall (z : X) : Tendsto (fun n ↦ M ^ 2 * ‖K n (R lam₀ z) - ((lam₀ - ω) • R lam₀ z - z)‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hK z)).const_mul (M ^ 2))
  have hunif (y : X) (τ : ℝ) :
      TendstoUniformlyOn (fun n t ↦ U n t y) (fun t ↦ S t y) atTop (Icc 0 τ) := by
    refine ContinuousLinearMap.tendstoUniformlyOn_apply_of_dense (G := fun n ↦ U n) (G' := S)
      (s := Icc 0 τ) (fun n t ht ↦ hU' n ht.1) (fun t ht ↦ hSM t ht.1) hdense ?_ y
    rintro _ ⟨z, rfl⟩
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (((hsmall z).mul_const τ).eventually_lt_const
      (by simpa using hε)).mono fun n hn t ht ↦ ?_
    rw [dist_comm, dist_eq_norm]
    exact ((herr n z ht.1).trans (by gcongr; exact ht.2)).trans_lt hn
  refine ⟨ofTendstoUniformlyOn U S (fun t ht ↦ ⟨M, fun n ↦ hU' n ht⟩) hunif,
    fun t ht ↦ (hSM t ht).trans_eq (by simp), fun z ↦ ?_⟩
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto (p := atTop)
    (F := fun n t ↦ t⁻¹ • (U n t (R lam₀ z) - R lam₀ z)) ?_
    (Eventually.of_forall fun n ↦ ofBounded_hasGenAt (K n) (R lam₀ z)) (hK z)
  refine (TendstoUniformlyOn.tendstoUniformlyOnFilter (s := Ioi 0) <|
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ((hsmall z).eventually_lt_const hε).mono
      fun n hn t (ht : 0 < t) ↦ ?_).mono_right inf_le_right
  rw [dist_comm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
    Real.norm_of_nonneg ht.le, inv_mul_eq_div]
  exact ((div_le_iff₀ ht).2 (herr n z ht.le)).trans_lt hn

end PseudoResolvent

/-- **Pseudo-resolvents.** Let `R : ℝ → X →L[𝕜] X` satisfy the resolvent identity
`R(λ) − R(μ) = (μ − λ) R(λ) R(μ)` and the bounds `‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n` for real
`λ, μ > ω`, and let `R(λ₀)` have dense range for one `λ₀ > ω`. Then `R(λ)` is the resolvent of a
`C₀`-semigroup `T` with `‖T t‖ ≤ M e^{ωt}`, for every `λ > ω`. -/
theorem exists_resolvent_eq_of_pseudoResolvent {R : ℝ → X →L[𝕜] X} {M ω : ℝ}
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hdense : Dense (range (R lam₀))) :
    ∃ T : C0Semigroup 𝕜 X, T.IsBound M ω ∧ ∀ lam, ω < lam → ∀ x, T.resolvent lam x = R lam x := by
  obtain ⟨S, hS, hgen⟩ := exists_limit_semigroup hid hpow hlam₀ hdense
  have hT : (S.rescale (-ω)).IsBound M ω := by simpa using hS.rescale S (-ω)
  refine ⟨S.rescale (-ω), hT, fun lam hlam x ↦ ?_⟩
  have h := (hgen (x + (lam₀ - lam) • R lam x)).rescale (μ := -ω)
  rw [← pr_eq_apply hid hlam hlam₀] at h
  have hx := (S.rescale (-ω)).mem_domain_of_hasGenAt h
  have h1 := resolvent_smul_sub_generator hT hlam ⟨R lam x, hx⟩
  rw [generator_eq_of_hasGenAt _ hx h] at h1
  refine (congrArg _ ?_).trans h1
  module

end C0Semigroup
