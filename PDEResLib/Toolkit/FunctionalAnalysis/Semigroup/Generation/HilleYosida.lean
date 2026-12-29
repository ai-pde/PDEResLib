import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Resolvent
import PDEResLib.Toolkit.FunctionalAnalysis.Operators.StrongConvergence

/-!
# The Hille–Yosida theorem

A partial linear map `A : X →ₗ.[𝕜] X` on a Banach space generates a `C₀`-semigroup with
`‖T t‖ ≤ M e^{ωt}` if and only if `D(A)` is dense and, for every real `λ > ω`, `λ − A` has a
bounded inverse `R(λ)` with `‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n` for all `n` (`HYPowerConditions`). For
`M = 1` the condition reduces to `(λ − ω) ‖x‖ ≤ ‖λ x − A x‖` and the surjectivity of `λ − A`
(`HYConditions`). The semigroup is unique (`C0Semigroup.eq_of_generator_eq`).

## Main statements

* `C0Semigroup.exists_of_hyPowerConditions`: sufficiency, by Yosida approximation
  `A_λ = λ A R(λ) = λ² R(λ) − λ` and `T t = lim exp (t A_λ)`;
* `C0Semigroup.hyPowerConditions_generator`: necessity;
* `C0Semigroup.generates_iff_hyPowerConditions`: the equivalence;
* `C0Semigroup.exists_of_resolvent`, `resolvent_conditions`, `generates_iff`: the case `M = 1`
  (quasi-contraction semigroups), via `HYConditions.hyPowerConditions`.

## Proof outline (sufficiency)

* `hyRes`: the resolvent `R(λ)` given by the conditions, with the resolvent identity;
* `hyY n = μₙ² R(μₙ) − μₙ`, `μₙ = n + 2|ω| + 1`: the Yosida approximants (real-linear bounded
  operators), with `hyY n z → A z` on `D(A)`;
* `hyU n t = exp (t • hyY n)`, with `‖hyU n t‖ ≤ M e^{rₙ t}`, `rₙ = μₙ ω / (μₙ − ω) → ω`, from the
  power bounds through the exponential series, and the key difference estimate
  `‖hyU n t z − hyU m t z‖ ≤ M² e^{2|ω| t} t ‖hyY n z − hyY m z‖`;
* `hyS t`: the strong limit (Banach–Steinhaus, `continuousLinearMapOfTendsto`), which is the
  semigroup; its generator contains `A`, and equals `A` because `λ − A` is onto while `λ − G`
  is injective for the generator `G` (`resolvent_smul_sub_generator`).

## References

* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  Theorem II.3.8.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer 1983, Theorem 1.5.3.
-/

open Filter Topology Set MeasureTheory NormedSpace

noncomputable section

namespace C0Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-- The resolvent conditions of the Hille–Yosida theorem for growth rate `ω`. -/
structure HYConditions (A : X →ₗ.[𝕜] X) (ω : ℝ) : Prop where
  /-- The domain is dense. -/
  dense : Dense (A.domain : Set X)
  /-- The lower bound `(λ − ω) ‖x‖ ≤ ‖λ x − A x‖` for `λ > ω`. -/
  lower : ∀ lam : ℝ, ω < lam → ∀ x : A.domain, (lam - ω) * ‖(x : X)‖ ≤ ‖lam • (x : X) - A x‖
  /-- `λ − A` is surjective for `λ > ω`. -/
  surj : ∀ lam : ℝ, ω < lam → ∀ y : X, ∃ x : A.domain, lam • (x : X) - A x = y

/-- `R` is a bounded two-sided inverse of `λ − A : D(A) → X`, for a real `λ`. -/
def HasRealResolventAt (A : X →ₗ.[𝕜] X) (lam : ℝ) (R : X →L[𝕜] X) : Prop :=
  (∀ y : X, ∃ h : R y ∈ A.domain, lam • R y - A ⟨R y, h⟩ = y) ∧
    ∀ x : A.domain, R (lam • (x : X) - A x) = x

/-- The resolvent conditions of the Hille–Yosida theorem with constant `M` and growth rate `ω`:
`D(A)` is dense and, for every real `λ > ω`, `λ − A` has a bounded inverse `R(λ)` with
`‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n` for all `n`. -/
structure HYPowerConditions (A : X →ₗ.[𝕜] X) (M ω : ℝ) : Prop where
  /-- The domain is dense. -/
  dense : Dense (A.domain : Set X)
  /-- For `λ > ω` the resolvent exists and its powers satisfy `‖R(λ)ⁿ‖ ≤ M / (λ − ω)ⁿ`. -/
  exists_resolvent : ∀ lam : ℝ, ω < lam → ∃ R : X →L[𝕜] X,
    HasRealResolventAt A lam R ∧ ∀ n : ℕ, ‖R ^ n‖ ≤ M / (lam - ω) ^ n

/-! ### Uniformly bounded operator families on a dense set -/

section Dense

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- A pointwise Cauchy, uniformly bounded sequence on a dense set is pointwise Cauchy (Banach-space
version of pde_ai's `StoneTheorem.cauchySeq_apply_of_dense`). -/
private theorem hy_cauchySeq_apply_of_dense {T : ℕ → X →L[ℝ] X} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C)
    {s : Set X} (hs : Dense s) (h : ∀ z ∈ s, CauchySeq fun n ↦ T n z) (y : X) :
    CauchySeq fun n ↦ T n y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  have hδ : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨w, hw, hyw⟩ := hs.exists_dist_lt y hδ
  rw [dist_eq_norm] at hyw
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h w hw) (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hi := hN m hm n hn
  rw [dist_eq_norm] at hi ⊢
  have e1 : ‖T m (y - w)‖ ≤ C * ‖y - w‖ := (T m).le_of_opNorm_le (hT m) _
  have e2 : ‖T n (w - y)‖ ≤ C * ‖w - y‖ := (T n).le_of_opNorm_le (hT n) _
  rw [norm_sub_rev] at e2
  have hC1 : C * ‖y - w‖ ≤ (C + 1) * ‖y - w‖ := by nlinarith [norm_nonneg (y - w)]
  have hC2 : (C + 1) * ‖y - w‖ < ε / 4 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 4 * (C + 1))] at hyw
    linarith
  calc ‖T m y - T n y‖ = ‖T m (y - w) + (T m w - T n w) + T n (w - y)‖ := by
        congr 1; simp only [map_sub]; abel
    _ ≤ ‖T m (y - w)‖ + ‖T m w - T n w‖ + ‖T n (w - y)‖ := norm_add₃_le
    _ < ε := by linarith

end Dense

/-! ### The resolvent from the conditions with `M = 1` -/

section ResolventOne

variable {A : X →ₗ.[𝕜] X} {ω : ℝ}

omit [CompleteSpace X] in
/-- `L (r • x)` equals `r • L x`. -/
private theorem hy_map_rsmul (L : X →L[𝕜] X) (r : ℝ) (x : X) : L (r • x) = r • L x := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, ← RCLike.real_smul_eq_coe_smul]

/-- `λ − A : D(A) → X`, as a `𝕜`-linear map. -/
private def hyShift (A : X →ₗ.[𝕜] X) (lam : ℝ) : A.domain →ₗ[𝕜] X :=
  (lam : 𝕜) • A.domain.subtype - A.toFun

omit [CompleteSpace X] in
/-- `hyShift A lam x` equals `lam • (x : X) - A x`. -/
private theorem hyShift_apply (A : X →ₗ.[𝕜] X) (lam : ℝ) (x : A.domain) :
    hyShift A lam x = lam • (x : X) - A x := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; rfl

omit [CompleteSpace X] in
/-- If `ω < lam` and `HYConditions A ω`, then the norm of `(x : X)` is bounded above by `(lam -
ω)⁻¹ * ‖hyShift A lam x‖`. -/
private theorem hy_norm_le (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam) (x : A.domain) :
    ‖(x : X)‖ ≤ (lam - ω)⁻¹ * ‖hyShift A lam x‖ := by
  rw [hyShift_apply, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hlam), mul_comm]
  exact hA.lower lam hlam x

omit [CompleteSpace X] in
/-- If `ω < lam` and `HYConditions A ω`, then `hyShift A lam` is bijective. -/
private theorem hyShift_bijective (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam) :
    Function.Bijective (hyShift A lam) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h := hy_norm_le hA hlam (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at h
    have h0 : ((x - y : A.domain) : X) = 0 := norm_le_zero_iff.mp h
    exact sub_eq_zero.mp (Submodule.coe_eq_zero.mp h0)
  · obtain ⟨x, hx⟩ := hA.surj lam hlam y
    exact ⟨x, by rw [hyShift_apply]; exact hx⟩

/-- `(λ − A)⁻¹ : X → D(A)`. -/
private def hyResD (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam) : X →ₗ[𝕜] A.domain :=
  (LinearEquiv.ofBijective (hyShift A lam) (hyShift_bijective hA hlam)).symm.toLinearMap

omit [CompleteSpace X] in
/-- If `ω < lam` and `HYConditions A ω`, then `hyShift A lam (hyResD hA hlam y)` equals `y`. -/
private theorem hyShift_hyResD (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam) (y : X) :
    hyShift A lam (hyResD hA hlam y) = y :=
  (LinearEquiv.ofBijective _ (hyShift_bijective hA hlam)).apply_symm_apply y

omit [CompleteSpace X] in
/-- If `ω < lam` and `HYConditions A ω`, then `hyResD hA hlam (hyShift A lam z)` equals `z`. -/
private theorem hyResD_hyShift (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam)
    (z : A.domain) : hyResD hA hlam (hyShift A lam z) = z :=
  (LinearEquiv.ofBijective _ (hyShift_bijective hA hlam)).symm_apply_apply z

/-- The resolvent `(λ − A)⁻¹` under the `M = 1` conditions, with `‖R(λ)‖ ≤ (λ − ω)⁻¹`. -/
private def hyResOne (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam) : X →L[𝕜] X :=
  (A.domain.subtype ∘ₗ hyResD hA hlam).mkContinuous (lam - ω)⁻¹ fun y ↦ by
    have h := hy_norm_le hA hlam (hyResD hA hlam y)
    rwa [hyShift_hyResD] at h

omit [CompleteSpace X] in
/-- The rescaled Hille–Yosida resolvent satisfies the real resolvent identity at the indicated
parameter. -/
private theorem hasRealResolventAt_hyResOne (hA : HYConditions A ω) {lam : ℝ}
    (hlam : ω < lam) : HasRealResolventAt A lam (hyResOne hA hlam) := by
  refine ⟨fun y ↦ ⟨(hyResD hA hlam y).property, ?_⟩, fun z ↦ ?_⟩
  · have h := hyShift_hyResD hA hlam y
    rwa [hyShift_apply] at h
  · change ((hyResD hA hlam (lam • (z : X) - A z) : A.domain) : X) = z
    rw [← hyShift_apply, hyResD_hyShift]

omit [CompleteSpace X] in
/-- If `ω < lam` and `HYConditions A ω`, then the norm of `hyResOne hA hlam` is bounded above by
`(lam - ω)⁻¹`. -/
private theorem norm_hyResOne_le (hA : HYConditions A ω) {lam : ℝ} (hlam : ω < lam) :
    ‖hyResOne hA hlam‖ ≤ (lam - ω)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 (sub_pos.2 hlam).le) _

omit [CompleteSpace X] in
/-- The `M = 1` conditions are the power conditions with `M = 1`. -/
theorem HYConditions.hyPowerConditions (hA : HYConditions A ω) : HYPowerConditions A 1 ω where
  dense := hA.dense
  exists_resolvent lam hlam := by
    refine ⟨hyResOne hA hlam, hasRealResolventAt_hyResOne hA hlam, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
    · rw [one_div, ← inv_pow]
      exact (norm_pow_le' _ h).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_hyResOne_le hA hlam) n)

end ResolventOne

/-! ### The resolvent from the power conditions -/

section Resolvent

variable {A : X →ₗ.[𝕜] X} {M ω : ℝ}

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- The constant in the power conditions is nonnegative (take `n = 0`). -/
theorem HYPowerConditions.nonneg (hA : HYPowerConditions A M ω) : 0 ≤ M := by
  obtain ⟨R, -, hR⟩ := hA.exists_resolvent (ω + 1) (lt_add_one ω)
  simpa using (norm_nonneg _).trans (hR 0)

variable (hA : HYPowerConditions A M ω)

/-- The resolvent `R(λ)` chosen from the conditions. -/
private def hyRes {lam : ℝ} (hlam : ω < lam) : X →L[𝕜] X :=
  (hA.exists_resolvent lam hlam).choose

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `ω < lam`, then `HasRealResolventAt A lam (hyRes hA hlam)` and for every `n : ℕ`, the norm
of `hyRes hA hlam ^ n` is bounded above by `M / (lam - ω) ^ n`. -/
private theorem hyRes_spec {lam : ℝ} (hlam : ω < lam) :
    HasRealResolventAt A lam (hyRes hA hlam) ∧
      ∀ n : ℕ, ‖hyRes hA hlam ^ n‖ ≤ M / (lam - ω) ^ n :=
  (hA.exists_resolvent lam hlam).choose_spec

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `ω < lam`, then `hyRes hA hlam y` belongs to `A.domain`. -/
private theorem hyRes_mem {lam : ℝ} (hlam : ω < lam) (y : X) : hyRes hA hlam y ∈ A.domain :=
  ((hyRes_spec hA hlam).1.1 y).1

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `ω < lam`, then `lam • hyRes hA hlam y - A ⟨hyRes hA hlam y, hyRes_mem hA hlam y⟩` equals
`y`. -/
private theorem hyShift_hyRes {lam : ℝ} (hlam : ω < lam) (y : X) :
    lam • hyRes hA hlam y - A ⟨hyRes hA hlam y, hyRes_mem hA hlam y⟩ = y :=
  ((hyRes_spec hA hlam).1.1 y).2

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `ω < lam`, then `hyRes hA hlam (lam • (z : X) - A z)` equals `z`. -/
private theorem hyRes_hyShift {lam : ℝ} (hlam : ω < lam) (z : A.domain) :
    hyRes hA hlam (lam • (z : X) - A z) = z :=
  (hyRes_spec hA hlam).1.2 z

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `ω < lam`, then the norm of `hyRes hA hlam ^ k` is bounded above by `M / (lam - ω) ^ k`. -/
private theorem norm_hyRes_pow_le {lam : ℝ} (hlam : ω < lam) (k : ℕ) :
    ‖hyRes hA hlam ^ k‖ ≤ M / (lam - ω) ^ k :=
  (hyRes_spec hA hlam).2 k

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `ω < lam`, then the norm of `hyRes hA hlam` is bounded above by `M / (lam - ω)`. -/
private theorem norm_hyRes_le {lam : ℝ} (hlam : ω < lam) : ‖hyRes hA hlam‖ ≤ M / (lam - ω) := by
  simpa using norm_hyRes_pow_le hA hlam 1

omit [CompleteSpace X] in
/-- `λ R(λ) z − z = R(λ) (A z)` for `z ∈ D(A)`. -/
private theorem smul_hyRes_sub {lam : ℝ} (hlam : ω < lam) (z : A.domain) :
    lam • hyRes hA hlam z - z = hyRes hA hlam (A z) := by
  have h := hyRes_hyShift hA hlam z
  rw [map_sub, hy_map_rsmul] at h
  calc lam • hyRes hA hlam z - z
      = lam • hyRes hA hlam z - (lam • hyRes hA hlam z - hyRes hA hlam (A z)) := by rw [h]
    _ = hyRes hA hlam (A z) := by abel

omit [CompleteSpace X] in
/-- The resolvent identity `(μ − λ) R(λ) R(μ) y = R(λ) y − R(μ) y`. -/
private theorem hyRes_identity {lam mu : ℝ} (hlam : ω < lam) (hmu : ω < mu) (y : X) :
    (mu - lam) • hyRes hA hlam (hyRes hA hmu y) = hyRes hA hlam y - hyRes hA hmu y := by
  set U : A.domain := ⟨hyRes hA hmu y, hyRes_mem hA hmu y⟩
  set V : A.domain := ⟨hyRes hA hlam y, hyRes_mem hA hlam y⟩
  have hu : mu • (U : X) - A U = y := hyShift_hyRes hA hmu y
  have hv : lam • (V : X) - A V = y := hyShift_hyRes hA hlam y
  have key : lam • ((V - U : A.domain) : X) - A (V - U) = (mu - lam) • (U : X) := by
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, sub_smul]
    have : A V = lam • (V : X) - y := by rw [← hv]; abel
    have h' : A U = mu • (U : X) - y := by rw [← hu]; abel
    rw [this, h']; abel
  have h2 := hyRes_hyShift hA hlam (V - U)
  rw [key, Submodule.coe_sub] at h2
  rw [← hy_map_rsmul, h2]

omit [CompleteSpace X] in
/-- If `ω < lam` and `ω < mu`, then `hyRes hA hlam` commutes with `hyRes hA hmu`. -/
private theorem hyRes_commute {lam mu : ℝ} (hlam : ω < lam) (hmu : ω < mu) :
    Commute (hyRes hA hlam) (hyRes hA hmu) := by
  rcases eq_or_ne lam mu with h | h
  · subst h; exact Commute.refl _
  · ext y
    have hne : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h1 := hyRes_identity hA hlam hmu y
    have h2 := hyRes_identity hA hmu hlam y
    have h2' : (mu - lam) • hyRes hA hmu (hyRes hA hlam y) = hyRes hA hlam y - hyRes hA hmu y := by
      rw [← neg_sub, neg_smul, h2, neg_sub]
    exact smul_right_injective X hne (h1.trans h2'.symm)

end Resolvent

/-! ### The Yosida approximants -/

section Yosida

variable {A : X →ₗ.[𝕜] X} {M ω : ℝ}

/-- The algebra of real bounded operators as a normed `ℚ`-algebra (needed by
`NormedSpace.exp_add_of_commute`). -/
local instance hyRatAlg : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ _

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `‖exp (s • K)‖ ≤ M e^{s c}` for `s ≥ 0` when `‖K ^ k‖ ≤ M c ^ k` for every `k`. -/
private theorem hy_norm_exp_smul_le {K : X →L[ℝ] X} {M c s : ℝ} (hs : 0 ≤ s)
    (hK : ∀ k : ℕ, ‖K ^ k‖ ≤ M * c ^ k) : ‖exp (s • K)‖ ≤ M * Real.exp (s * c) := by
  rw [exp_eq_tsum ℝ]
  have hs' := norm_expSeries_summable' (𝕂 := ℝ) (s • K)
  have hr : HasSum (fun k : ℕ ↦ M * ((s * c) ^ k / k.factorial)) (M * Real.exp (s * c)) := by
    have := expSeries_div_hasSum_exp (s * c)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left M
  refine (norm_tsum_le_tsum_norm hs').trans
    ((Summable.tsum_le_tsum (fun k ↦ ?_) hs' hr.summable).trans hr.tsum_eq.le)
  rw [smul_pow, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hs k)]
  calc (k.factorial : ℝ)⁻¹ * (s ^ k * ‖K ^ k‖) ≤ (k.factorial : ℝ)⁻¹ * (s ^ k * (M * c ^ k)) := by
        gcongr; exact hK k
    _ = M * ((s * c) ^ k / k.factorial) := by rw [mul_pow]; ring

/-- `μₙ = n + 2|ω| + 1`. -/
private def hyMu (ω : ℝ) (n : ℕ) : ℝ := n + (2 * |ω| + 1)

/-- `ω` is strictly less than `hyMu ω n`. -/
private theorem hyMu_gt (ω : ℝ) (n : ℕ) : ω < hyMu ω n := by
  unfold hyMu
  have := le_abs_self ω
  have := abs_nonneg ω
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- `hyMu ω n` is positive. -/
private theorem hyMu_pos (ω : ℝ) (n : ℕ) : 0 < hyMu ω n := by
  unfold hyMu; positivity

/-- `hyMu ω n` is bounded above by `2 * (hyMu ω n - ω)`. -/
private theorem hyMu_le (ω : ℝ) (n : ℕ) : hyMu ω n ≤ 2 * (hyMu ω n - ω) := by
  unfold hyMu
  have := le_abs_self ω
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- The map `fun n ↦ hyMu ω n - ω` tends to `atTop` at infinity. -/
private theorem tendsto_hyMu_sub (ω : ℝ) : Tendsto (fun n ↦ hyMu ω n - ω) atTop atTop := by
  unfold hyMu
  exact tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The exponential rate `rₙ = μₙ ω / (μₙ − ω)` of the approximants. -/
private def hyRate (ω : ℝ) (n : ℕ) : ℝ := hyMu ω n * ω / (hyMu ω n - ω)

/-- `hyRate ω n` is bounded above by `2 * |ω|`. -/
private theorem hyRate_le (ω : ℝ) (n : ℕ) : hyRate ω n ≤ 2 * |ω| := by
  unfold hyRate
  have hd := sub_pos.2 (hyMu_gt ω n)
  have hμ := hyMu_pos ω n
  have hle := hyMu_le ω n
  rw [div_le_iff₀ hd]
  rcases le_or_gt 0 ω with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith

/-- `hyRate ω` converges to `ω` at infinity. -/
private theorem tendsto_hyRate (ω : ℝ) : Tendsto (hyRate ω) atTop (𝓝 ω) := by
  have h : Tendsto (fun n ↦ ω + ω ^ 2 / (hyMu ω n - ω)) atTop (𝓝 (ω + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_hyMu_sub ω))
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  have hd := (sub_pos.2 (hyMu_gt ω n)).ne'
  unfold hyRate
  field_simp
  ring

variable (hA : HYPowerConditions A M ω)

/-- The real restriction of `R(μₙ)`. -/
private def hyRn (n : ℕ) : X →L[ℝ] X := (hyRes hA (hyMu_gt ω n)).restrictScalars ℝ

omit [CompleteSpace X] in
/-- `hyRn hA n y` equals `hyRes hA (hyMu_gt ω n) y`. -/
private theorem hyRn_apply (n : ℕ) (y : X) : hyRn hA n y = hyRes hA (hyMu_gt ω n) y := rfl

omit [CompleteSpace X] in
/-- The norm of `hyRn hA n` is bounded above by `M / (hyMu ω n - ω)`. -/
private theorem norm_hyRn_le (n : ℕ) : ‖hyRn hA n‖ ≤ M / (hyMu ω n - ω) := by
  rw [hyRn, ContinuousLinearMap.norm_restrictScalars]; exact norm_hyRes_le hA _

omit [CompleteSpace X] in
/-- `(hyRn hA n ^ k) y` equals `(hyRes hA (hyMu_gt ω n) ^ k) y`. -/
private theorem hyRn_pow_apply (n k : ℕ) (y : X) :
    (hyRn hA n ^ k) y = (hyRes hA (hyMu_gt ω n) ^ k) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hyRn_apply, ih]

omit [CompleteSpace X] in
/-- The norm of `hyRn hA n ^ k` is bounded above by `M * ((hyMu ω n - ω)⁻¹) ^ k`. -/
private theorem norm_hyRn_pow_le (n k : ℕ) :
    ‖hyRn hA n ^ k‖ ≤ M * ((hyMu ω n - ω)⁻¹) ^ k := by
  have hd := sub_pos.2 (hyMu_gt ω n)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hA.nonneg (pow_nonneg (inv_nonneg.2 hd.le) k)) fun y ↦ ?_
  rw [hyRn_pow_apply]
  refine ((hyRes hA (hyMu_gt ω n) ^ k).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [inv_pow, ← div_eq_mul_inv]
  exact norm_hyRes_pow_le hA _ k

omit [CompleteSpace X] in
/-- `hyRn hA n` commutes with `hyRn hA m`. -/
private theorem hyRn_commute (n m : ℕ) : Commute (hyRn hA n) (hyRn hA m) := by
  have h := hyRes_commute hA (hyMu_gt ω n) (hyMu_gt ω m)
  ext y
  simpa only [mul_apply_eq_comp, hyRn_apply] using DFunLike.congr_fun h.eq y

/-- The Yosida approximant `μₙ² R(μₙ) − μₙ`. -/
private def hyY (n : ℕ) : X →L[ℝ] X := hyMu ω n ^ 2 • hyRn hA n - hyMu ω n • 1

omit [CompleteSpace X] in
/-- `hyY hA n y` equals `hyMu ω n ^ 2 • hyRes hA (hyMu_gt ω n) y - hyMu ω n • y`. -/
private theorem hyY_apply (n : ℕ) (y : X) :
    hyY hA n y = hyMu ω n ^ 2 • hyRes hA (hyMu_gt ω n) y - hyMu ω n • y := rfl

omit [CompleteSpace X] in
/-- `hyY hA n` commutes with `hyY hA m`. -/
private theorem hyY_commute (n m : ℕ) : Commute (hyY hA n) (hyY hA m) := by
  have h := hyRn_commute hA n m
  have h1 := (h.smul_left (hyMu ω n ^ 2)).smul_right (hyMu ω m ^ 2)
  have h2 := ((Commute.one_right (hyRn hA n)).smul_left (hyMu ω n ^ 2)).smul_right (hyMu ω m)
  have h3 := ((Commute.one_left (hyRn hA m)).smul_left (hyMu ω n)).smul_right (hyMu ω m ^ 2)
  have h4 := ((Commute.one_left (1 : X →L[ℝ] X)).smul_left (hyMu ω n)).smul_right (hyMu ω m)
  exact (h1.sub_right h2).sub_left (h3.sub_right h4)

omit [CompleteSpace X] in
/-- `hyY n z = μₙ R(μₙ) (A z)` on `D(A)`. -/
private theorem hyY_apply_dom (n : ℕ) (z : A.domain) :
    hyY hA n z = hyMu ω n • hyRes hA (hyMu_gt ω n) (A z) := by
  rw [hyY_apply, ← smul_hyRes_sub, smul_sub, smul_smul, sq]

omit [CompleteSpace X] in
/-- `μₙ R(μₙ) y → y`. -/
private theorem tendsto_smul_hyRes (y : X) :
    Tendsto (fun n ↦ hyMu ω n • hyRes hA (hyMu_gt ω n) y) atTop (𝓝 y) := by
  have hT : ∀ n, ‖hyMu ω n • hyRn hA n‖ ≤ 2 * M := fun n ↦ by
    have hd := sub_pos.2 (hyMu_gt ω n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hyMu_pos ω n)]
    calc hyMu ω n * ‖hyRn hA n‖ ≤ hyMu ω n * (M / (hyMu ω n - ω)) :=
          mul_le_mul_of_nonneg_left (norm_hyRn_le hA n) (hyMu_pos ω n).le
      _ = M * (hyMu ω n / (hyMu ω n - ω)) := by ring
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hd]; exact hyMu_le ω n)
          hA.nonneg
      _ = 2 * M := mul_comm _ _
  have key : ∀ z ∈ (A.domain : Set X), Tendsto (fun n ↦ (hyMu ω n • hyRn hA n) z)
      atTop (𝓝 ((1 : X →L[ℝ] X) z)) := by
    intro z hz
    have heq : ∀ n, (hyMu ω n • hyRn hA n) z - z = hyRes hA (hyMu_gt ω n) (A ⟨z, hz⟩) :=
      fun n ↦ smul_hyRes_sub hA (hyMu_gt ω n) ⟨z, hz⟩
    have h2 : Tendsto (fun n ↦ hyRes hA (hyMu_gt ω n) (A ⟨z, hz⟩)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦
        (hyRes hA (hyMu_gt ω n)).le_of_opNorm_le (norm_hyRes_le hA _) _) ?_
      simpa using (tendsto_const_nhds.div_atTop (tendsto_hyMu_sub ω)).mul_const ‖A ⟨z, hz⟩‖
    rw [one_apply_eq_self, ← tendsto_sub_nhds_zero_iff]
    exact h2.congr fun n ↦ (heq n).symm
  simpa [hyRn_apply] using ContinuousLinearMap.tendsto_apply_of_dense hT hA.dense key y

omit [CompleteSpace X] in
/-- `hyY n z → A z` on `D(A)`. -/
private theorem tendsto_hyY (z : A.domain) :
    Tendsto (fun n ↦ hyY hA n z) atTop (𝓝 (A z)) :=
  (tendsto_smul_hyRes hA (A z)).congr fun n ↦ (hyY_apply_dom hA n z).symm

/-- The approximating semigroups `exp (t • hyY n)`. -/
private def hyU (n : ℕ) (t : ℝ) : X →L[ℝ] X := exp (t • hyY hA n)

omit [CompleteSpace X] in
/-- `hyU hA n 0` equals one. -/
private theorem hyU_zero (n : ℕ) : hyU hA n 0 = 1 := by
  simp [hyU]

/-- `hyU hA n (s + t)` equals `hyU hA n s * hyU hA n t`. -/
private theorem hyU_add (n : ℕ) (s t : ℝ) : hyU hA n (s + t) = hyU hA n s * hyU hA n t := by
  rw [hyU, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

/-- The derivative of `fun s ↦ hyU hA n s` at `t` is `hyU hA n t * hyY hA n`. -/
private theorem hasDerivAt_hyU (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ hyU hA n s) (hyU hA n t * hyY hA n) t :=
  hasDerivAt_exp_smul_const (hyY hA n) t

/-- The derivative of `fun s ↦ hyU hA n s y` at `t` is `hyU hA n t (hyY hA n y)`. -/
private theorem hasDerivAt_hyU_apply (n : ℕ) (y : X) (t : ℝ) :
    HasDerivAt (fun s ↦ hyU hA n s y) (hyU hA n t (hyY hA n y)) t := by
  simpa using (hasDerivAt_hyU hA n t).clm_apply (hasDerivAt_const t y)

/-- The map `fun s ↦ hyU hA n s y` is continuous. -/
private theorem continuous_hyU_apply (n : ℕ) (y : X) : Continuous fun s ↦ hyU hA n s y :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_hyU_apply hA n y t).continuousAt

omit [CompleteSpace X] in
/-- `hyY hA m` commutes with `hyU hA n s`. -/
private theorem hyY_hyU_commute (m n : ℕ) (s : ℝ) : Commute (hyY hA m) (hyU hA n s) :=
  ((hyY_commute hA m n).smul_right s).exp_right

/-- `‖exp (t • hyY n)‖ ≤ M e^{rₙ t}` for `t ≥ 0`. -/
private theorem norm_hyU_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖hyU hA n t‖ ≤ M * Real.exp (hyRate ω n * t) := by
  set μ := hyMu ω n
  have hd : 0 < μ - ω := sub_pos.2 (hyMu_gt ω n)
  have hμ : 0 < μ := hyMu_pos ω n
  have hsplit : t • hyY hA n = (t * μ ^ 2) • hyRn hA n + (-(t * μ)) • (1 : X →L[ℝ] X) := by
    simp only [hyY, μ]; module
  have hc : Commute ((t * μ ^ 2) • hyRn hA n) ((-(t * μ)) • (1 : X →L[ℝ] X)) :=
    ((Commute.one_right _).smul_left _).smul_right _
  have hexp1 : exp ((-(t * μ)) • (1 : X →L[ℝ] X)) = Real.exp (-(t * μ)) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, Real.exp_eq_exp_ℝ,
      Algebra.algebraMap_eq_smul_one]
  rw [hyU, hsplit, exp_add_of_commute hc, hexp1, mul_smul_comm, mul_one, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(t * μ)) * ‖exp ((t * μ ^ 2) • hyRn hA n)‖
      ≤ Real.exp (-(t * μ)) * (M * Real.exp (t * μ ^ 2 * (μ - ω)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hy_norm_exp_smul_le (by positivity) (norm_hyRn_pow_le hA n))
          (Real.exp_pos _).le
    _ = M * Real.exp (hyRate ω n * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        unfold hyRate
        rw [show hyMu ω n = μ from rfl]
        field_simp
        ring

/-- If `0 ≤ t`, then the norm of `hyU hA n t` is bounded above by `M * Real.exp (2 * |ω| * t)`. -/
private theorem norm_hyU_le' (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖hyU hA n t‖ ≤ M * Real.exp (2 * |ω| * t) :=
  (norm_hyU_le hA n ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hyRate_le ω n) ht)) hA.nonneg)

/-- If `0 ≤ t`, then the norm of `hyU hA n t y` is bounded above by `M * Real.exp (2 * |ω| * t) *
‖y‖`. -/
private theorem norm_hyU_apply_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (y : X) :
    ‖hyU hA n t y‖ ≤ M * Real.exp (2 * |ω| * t) * ‖y‖ :=
  (hyU hA n t).le_of_opNorm_le (norm_hyU_le' hA n ht) y

/-- **Key estimate.** `‖hyU n t z − hyU m t z‖ ≤ M² e^{2|ω| t} ‖hyY n z − hyY m z‖ t`. -/
private theorem norm_hyU_sub_le (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : X) :
    ‖hyU hA n t z - hyU hA m t z‖ ≤
      M ^ 2 * Real.exp (2 * |ω| * t) * ‖hyY hA n z - hyY hA m z‖ * t := by
  set d := hyY hA n z - hyY hA m z
  set g : ℝ → X := fun s ↦ hyU hA m (t - s) (hyU hA n s z)
  have hderiv : ∀ s, HasDerivAt g (hyU hA m (t - s) (hyU hA n s d)) s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ hyU hA m (t - s)) (-(hyU hA m (t - s) * hyY hA m)) s :=
      (hasDerivAt_hyU hA m (t - s)).comp_const_sub t s
    have h3 := h1.clm_apply (hasDerivAt_hyU_apply hA n z s)
    convert h3 using 1
    have hc : hyY hA m (hyU hA n s z) = hyU hA n s (hyY hA m z) :=
      DFunLike.congr_fun (hyY_hyU_commute hA m n s).eq z
    simp only [d, neg_apply, mul_apply_eq_comp, hc, map_sub]
    abel
  have hbound : ∀ s ∈ Ico 0 t, ‖hyU hA m (t - s) (hyU hA n s d)‖ ≤
      M ^ 2 * Real.exp (2 * |ω| * t) * ‖d‖ := by
    rintro s ⟨hs0, hst⟩
    calc ‖hyU hA m (t - s) (hyU hA n s d)‖
        ≤ M * Real.exp (2 * |ω| * (t - s)) * (M * Real.exp (2 * |ω| * s) * ‖d‖) :=
          (norm_hyU_apply_le hA m (by linarith) _).trans
            (mul_le_mul_of_nonneg_left (norm_hyU_apply_le hA n hs0 d)
              (mul_nonneg hA.nonneg (Real.exp_pos _).le))
      _ = M ^ 2 * (Real.exp (2 * |ω| * (t - s)) * Real.exp (2 * |ω| * s)) * ‖d‖ := by ring
      _ = M ^ 2 * Real.exp (2 * |ω| * t) * ‖d‖ := by
          rw [← Real.exp_add]; ring_nf
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := t)
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound t ⟨ht, le_rfl⟩
  simpa [g, hyU_zero] using h

/-- On `D(A)` the approximating orbits are Cauchy. -/
private theorem cauchySeq_hyU_dom {t : ℝ} (ht : 0 ≤ t) (z : A.domain) :
    CauchySeq fun n ↦ hyU hA n t z := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set K := M ^ 2 * Real.exp (2 * |ω| * t) * t + 1
  have hK : 0 < K := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tendsto_hyY hA z).cauchySeq (ε / K) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmn := hN m hm n hn
  rw [dist_eq_norm] at hmn ⊢
  calc ‖hyU hA m t z - hyU hA n t z‖
      ≤ M ^ 2 * Real.exp (2 * |ω| * t) * ‖hyY hA m z - hyY hA n z‖ * t :=
        norm_hyU_sub_le hA m n ht z
    _ = (M ^ 2 * Real.exp (2 * |ω| * t) * t) * ‖hyY hA m z - hyY hA n z‖ := by ring
    _ ≤ K * ‖hyY hA m z - hyY hA n z‖ :=
        mul_le_mul_of_nonneg_right (by simp only [K]; linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hmn hK
    _ = ε := by field_simp

/-- If `0 ≤ t`, then the map `fun n ↦ hyU hA n t y` is a Cauchy sequence. -/
private theorem cauchySeq_hyU {t : ℝ} (ht : 0 ≤ t) (y : X) :
    CauchySeq fun n ↦ hyU hA n t y :=
  hy_cauchySeq_apply_of_dense (fun n ↦ norm_hyU_le' hA n ht) hA.dense
    (fun z hz ↦ cauchySeq_hyU_dom hA ht ⟨z, hz⟩) y

omit [CompleteSpace X] in
/-- `hyU n t` is `𝕜`-linear. -/
private theorem hyU_smul (n : ℕ) (t : ℝ) (c : 𝕜) (y : X) :
    hyU hA n t (c • y) = c • hyU hA n t y := by
  set L : X →L[ℝ] X := (c • (1 : X →L[𝕜] X)).restrictScalars ℝ
  have hL : ∀ v, L v = c • v := fun v ↦ rfl
  have hcomm : Commute (hyY hA n) L := by
    ext v
    simp only [mul_apply_eq_comp, hL, hyY_apply, map_smul, smul_sub]
    rw [smul_comm (hyMu ω n ^ 2) c, smul_comm (hyMu ω n) c]
  have h := DFunLike.congr_fun ((hcomm.smul_left t).exp_left).eq y
  simpa only [mul_apply_eq_comp, hL, hyU] using h

/-- `hyU n t` as a `𝕜`-linear operator. -/
private def hyUk (n : ℕ) (t : ℝ) : X →L[𝕜] X where
  toFun := hyU hA n t
  map_add' x y := _root_.map_add (hyU hA n t) x y
  map_smul' := hyU_smul hA n t
  cont := (hyU hA n t).continuous

/-- If `0 ≤ t`, then `fun n y ↦ hyUk hA n t y` converges to `fun y ↦ limUnder atTop fun n ↦ hyU
hA n t y` at infinity. -/
private theorem tendsto_hyUk {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n y ↦ hyUk hA n t y) atTop
      (𝓝 fun y ↦ limUnder atTop fun n ↦ hyU hA n t y) :=
  tendsto_pi_nhds.2 fun y ↦ (cauchySeq_hyU hA ht y).tendsto_limUnder

/-- The limit semigroup (set to `1` for `t < 0`). -/
private def hyS (t : ℝ) : X →L[𝕜] X :=
  if ht : 0 ≤ t then continuousLinearMapOfTendsto (fun n ↦ hyUk hA n t) (tendsto_hyUk hA ht)
  else 1

/-- If `0 ≤ t`, then the map `fun n ↦ hyU hA n t y` converges to `hyS hA t y` at infinity. -/
private theorem tendsto_hyS {t : ℝ} (ht : 0 ≤ t) (y : X) :
    Tendsto (fun n ↦ hyU hA n t y) atTop (𝓝 (hyS hA t y)) := by
  have h : hyS hA t y = limUnder atTop fun n ↦ hyU hA n t y := by
    rw [hyS, dite_eq_left ht]; rfl
  rw [h]; exact (cauchySeq_hyU hA ht y).tendsto_limUnder

/-- The auxiliary family is the identity for negative times. -/
private theorem hyS_of_neg {t : ℝ} (ht : t < 0) : hyS hA t = 1 := by
  rw [hyS, dite_eq_right (not_le.2 ht)]

/-- If `0 ≤ t`, then the norm of `hyS hA t y` is bounded above by `M * Real.exp (ω * t) * ‖y‖`. -/
private theorem norm_hyS_apply_le {t : ℝ} (ht : 0 ≤ t) (y : X) :
    ‖hyS hA t y‖ ≤ M * Real.exp (ω * t) * ‖y‖ := by
  refine le_of_tendsto_of_tendsto' (tendsto_hyS hA ht y).norm
    ((((Real.continuous_exp.tendsto _).comp ((tendsto_hyRate ω).mul_const t)).const_mul
      M).mul_const ‖y‖) fun n ↦ ?_
  exact (hyU hA n t).le_of_opNorm_le (norm_hyU_le hA n ht) y

/-- If `0 ≤ t` and `t ≤ τ`, then the norm of `hyS hA t y` is bounded above by `M * Real.exp (2 *
|ω| * τ) * ‖y‖`. -/
private theorem norm_hyS_apply_le' {t τ : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) (y : X) :
    ‖hyS hA t y‖ ≤ M * Real.exp (2 * |ω| * τ) * ‖y‖ := by
  refine (norm_hyS_apply_le hA ht y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.nonneg) (norm_nonneg _))
  have h1 : ω * t ≤ |ω| * t := mul_le_mul_of_nonneg_right (le_abs_self ω) ht
  have h2 : |ω| * t ≤ 2 * |ω| * τ := by nlinarith [abs_nonneg ω]
  linarith

/-- `‖hyU n t w − S t w‖ ≤ M² e^{2|ω| t} ‖hyY n w − A w‖ t` on `D(A)`. -/
private theorem norm_hyU_sub_hyS_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : A.domain) :
    ‖hyU hA n t w - hyS hA t w‖ ≤ M ^ 2 * Real.exp (2 * |ω| * t) * ‖hyY hA n w - A w‖ * t :=
  le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub (tendsto_hyS hA ht w)).norm)
    ((((tendsto_const_nhds.sub (tendsto_hyY hA w)).norm).const_mul _).mul_const t)
    fun m ↦ norm_hyU_sub_le hA n m ht w

/-- `fun n t ↦ hyU hA n t y` converges uniformly to the map `fun t ↦ hyS hA t y` on `Icc 0 τ`
along `atTop`. -/
private theorem tendstoUniformlyOn_hyU (y : X) (τ : ℝ) :
    TendstoUniformlyOn (fun n t ↦ hyU hA n t y) (fun t ↦ hyS hA t y) atTop (Icc 0 τ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set E := Real.exp (2 * |ω| * τ)
  set K := (M + 1) ^ 2 * E
  have hM := hA.nonneg
  have hK : 0 < K := by positivity
  have hME : M * E ≤ K := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hM2E : M ^ 2 * E ≤ K := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  obtain ⟨w, hw, hyw⟩ := hA.dense.exists_dist_lt y (by positivity : (0 : ℝ) < ε / (4 * K))
  rw [dist_eq_norm] at hyw
  have hlim : Tendsto (fun n ↦ K * ‖hyY hA n w - A ⟨w, hw⟩‖ * |τ|) atTop (𝓝 0) := by
    have := (((tendsto_sub_nhds_zero_iff.2 (tendsto_hyY hA ⟨w, hw⟩)).norm).const_mul K).mul_const
      |τ|
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with n hn t ht
  obtain ⟨ht0, htτ⟩ := ht
  have hEt : Real.exp (2 * |ω| * t) ≤ E :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htτ (by positivity))
  have hyw' : K * ‖y - w‖ < ε / 4 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * K)] at hyw; nlinarith
  have e1 : ‖hyS hA t (y - w)‖ ≤ K * ‖y - w‖ :=
    (norm_hyS_apply_le' hA ht0 htτ _).trans (mul_le_mul_of_nonneg_right hME (norm_nonneg _))
  have e2 : ‖hyU hA n t (w - y)‖ ≤ K * ‖y - w‖ := by
    refine (norm_hyU_apply_le hA n ht0 _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hEt hM).trans hME)
      (norm_nonneg _)
  have e3 : ‖hyS hA t w - hyU hA n t w‖ ≤ K * ‖hyY hA n w - A ⟨w, hw⟩‖ * |τ| := by
    rw [norm_sub_rev]
    refine (norm_hyU_sub_hyS_le hA n ht0 ⟨w, hw⟩).trans ?_
    have h1 : M ^ 2 * Real.exp (2 * |ω| * t) ≤ K :=
      (mul_le_mul_of_nonneg_left hEt (sq_nonneg M)).trans hM2E
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (htτ.trans (le_abs_self τ)) ht0 (mul_nonneg hK.le (norm_nonneg _))
  rw [dist_eq_norm]
  calc ‖hyS hA t y - hyU hA n t y‖
      = ‖hyS hA t (y - w) + (hyS hA t w - hyU hA n t w) + hyU hA n t (w - y)‖ := by
        congr 1; simp only [map_sub]; abel
    _ ≤ ‖hyS hA t (y - w)‖ + ‖hyS hA t w - hyU hA n t w‖ + ‖hyU hA n t (w - y)‖ :=
        norm_add₃_le
    _ < ε := by linarith

/-- `fun t ↦ hyS hA t y` is continuous on `Ici 0`. -/
private theorem continuousOn_hyS (y : X) : ContinuousOn (fun t ↦ hyS hA t y) (Ici 0) := by
  intro t ht
  have hc : ContinuousOn (fun t ↦ hyS hA t y) (Icc 0 (t + 1)) :=
    (tendstoUniformlyOn_hyU hA y (t + 1)).continuousOn
      (Frequently.of_forall fun n ↦ (continuous_hyU_apply hA n y).continuousOn)
  refine (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

/-- The semigroup generated by `A`. -/
private def hyT : C0Semigroup 𝕜 X where
  toFun := hyS hA
  map_zero' := by
    ext y
    refine tendsto_nhds_unique (tendsto_hyS hA le_rfl y) ?_
    simp only [hyU_zero, one_apply_eq_self]
    exact tendsto_const_nhds
  map_add' s t hs ht := by
    ext y
    rw [mul_apply_eq_comp]
    refine tendsto_nhds_unique (tendsto_hyS hA (add_nonneg hs ht) y) ?_
    have h1 : ∀ n, hyU hA n (s + t) y
        = hyU hA n s (hyU hA n t y - hyS hA t y) + hyU hA n s (hyS hA t y) := by
      intro n
      rw [hyU_add, mul_apply_eq_comp, map_sub, sub_add_cancel]
    have h2 : Tendsto (fun n ↦ hyU hA n s (hyU hA n t y - hyS hA t y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ norm_hyU_apply_le hA n hs _) ?_
      have := ((tendsto_sub_nhds_zero_iff.2 (tendsto_hyS hA ht y)).norm).const_mul
        (M * Real.exp (2 * |ω| * s))
      simpa using this
    have h4 := h2.add (tendsto_hyS hA hs (hyS hA t y))
    rw [zero_add] at h4
    exact h4.congr fun n ↦ (h1 n).symm
  continuousOn_apply' y := continuousOn_hyS hA y

/-- The constructed semigroup has the values of the auxiliary family. -/
private theorem hyT_apply (t : ℝ) (y : X) : hyT hA t y = hyS hA t y := rfl

/-- The Hille–Yosida semigroup satisfies the exponential bound with constants `M` and `ω`. -/
private theorem hyT_isBound : (hyT hA).IsBound M ω := fun _ ht ↦
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA.nonneg (Real.exp_pos _).le) fun y ↦
    norm_hyS_apply_le hA ht y

/-- `T t z − z = ∫₀ᵗ T s (A z) ds` for `z ∈ D(A)`. -/
private theorem hyT_sub_eq_integral (z : A.domain) {t : ℝ} (ht : 0 ≤ t) :
    hyT hA t z - z = ∫ s in (0 : ℝ)..t, hyT hA s (A z) := by
  have hFTC : ∀ n, ∫ s in (0 : ℝ)..t, hyU hA n s (hyY hA n z) = hyU hA n t z - z := by
    intro n
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_hyU_apply hA n z s)
      ((continuous_hyU_apply hA n _).intervalIntegrable _ _), hyU_zero,
      one_apply_eq_self]
  have hL : Tendsto (fun n ↦ hyU hA n t z - z) atTop (𝓝 (hyT hA t z - z)) :=
    (tendsto_hyS hA ht z).sub tendsto_const_nhds
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto _ (tendsto_hyY hA z))
  have hR : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, hyU hA n s (hyY hA n z)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, hyT hA s (A z))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M * Real.exp (2 * |ω| * t) * B)
      (Eventually.of_forall fun n ↦ (continuous_hyU_apply hA n _).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun s hs ↦ ?_)
    · rw [uIoc_of_le ht] at hs
      calc ‖hyU hA n s (hyY hA n z)‖ ≤ M * Real.exp (2 * |ω| * s) * ‖hyY hA n z‖ :=
            norm_hyU_apply_le hA n hs.1.le _
        _ ≤ M * Real.exp (2 * |ω| * t) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_left hs.2 (by positivity))) hA.nonneg) (hB _ ⟨n, rfl⟩)
              (norm_nonneg _) (mul_nonneg hA.nonneg (Real.exp_pos _).le)
    · rw [uIoc_of_le ht] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have h1 : Tendsto (fun n ↦ hyU hA n s (hyY hA n z - A z)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ norm_hyU_apply_le hA n hs0 _) ?_
        have := ((tendsto_sub_nhds_zero_iff.2 (tendsto_hyY hA z)).norm).const_mul
          (M * Real.exp (2 * |ω| * s))
        simpa using this
      have h2 := h1.add (tendsto_hyS hA hs0 (A z))
      rw [zero_add] at h2
      refine h2.congr fun n ↦ ?_
      rw [map_sub, sub_add_cancel]
  exact tendsto_nhds_unique (hR.congr hFTC) hL |>.symm

/-- `A ⊆` the generator of `T`. -/
private theorem hyT_hasGenAt (z : A.domain) : (hyT hA).HasGenAt z (A z) := by
  set T := hyT hA
  set g : ℝ → X := fun s ↦ T s (A z)
  have hgc : ContinuousOn g (Ici 0) := T.continuousOn_apply (A z)
  have hI : HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (g 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
      IntervalIntegrable.refl
      ((hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hgc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
  have hF : HasDerivWithinAt (fun u ↦ T u z) (g 0) (Ici 0) 0 := by
    refine (hI.const_add (z : X)).congr (fun u hu ↦ ?_) ?_
    · rw [← hyT_sub_eq_integral hA z hu]; abel
    · simp
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := Set.ext fun u ↦
    ⟨fun h ↦ lt_of_le_of_ne (mem_Ici.1 h.1) (Ne.symm h.2),
      fun h ↦ ⟨mem_Ici.2 (le_of_lt h), (ne_of_gt h)⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hset] at hF
  have hg0 : g 0 = A z := T.map_zero_apply _
  rw [hg0] at hF
  unfold HasGenAt
  refine hF.congr fun h ↦ ?_
  rw [slope_def_module, sub_zero, T.map_zero_apply]

/-- `(hyT hA).generator` equals `A`. -/
private theorem hyT_generator : (hyT hA).generator = A := by
  set T := hyT hA
  have hT : T.IsBound M ω := hyT_isBound hA
  have hsub : ∀ z : A.domain, ∃ h : (z : X) ∈ T.generator.domain, T.generator ⟨z, h⟩ = A z :=
    fun z ↦ ⟨T.mem_domain_of_hasGenAt (hyT_hasGenAt hA z),
      T.generator_eq_of_hasGenAt _ (hyT_hasGenAt hA z)⟩
  have hdom : T.generator.domain = A.domain := by
    apply le_antisymm
    · intro x hx
      set lam : ℝ := |ω| + 1
      have hlam : ω < lam := by have := le_abs_self ω; linarith
      obtain ⟨z, hz⟩ : ∃ z : A.domain, lam • (z : X) - A z = lam • x - T.generator ⟨x, hx⟩ :=
        ⟨⟨_, hyRes_mem hA hlam _⟩, hyShift_hyRes hA hlam _⟩
      obtain ⟨hzD, hzA⟩ := hsub z
      have hd : x - z ∈ T.generator.domain := sub_mem hx hzD
      have hdiff : T.generator ⟨x - z, hd⟩ = T.generator ⟨x, hx⟩ - T.generator ⟨z, hzD⟩ := by
        rw [← LinearPMap.map_sub]; rfl
      have h0 : lam • ((⟨x - z, hd⟩ : T.generator.domain) : X) - T.generator ⟨x - z, hd⟩ = 0 := by
        rw [hdiff, hzA]
        simp only [smul_sub]
        rw [show lam • x - lam • (z : X) - (T.generator ⟨x, hx⟩ - A z)
            = (lam • x - T.generator ⟨x, hx⟩) - (lam • (z : X) - A z) by abel, hz, sub_self]
      have h1 := T.resolvent_smul_sub_generator hT hlam ⟨x - z, hd⟩
      rw [h0] at h1
      have hr0 : T.resolvent lam 0 = 0 := by simp [C0Semigroup.resolvent]
      rw [hr0, Submodule.coe_mk] at h1
      rw [sub_eq_zero.mp h1.symm]
      exact z.property
    · intro x hx; exact (hsub ⟨x, hx⟩).1
  exact LinearPMap.ext hdom fun x hx hA' ↦ (hsub ⟨x, hA'⟩).2

end Yosida

/-- **Hille–Yosida theorem, sufficiency** (general constant `M`). If `D(A)` is dense and
`‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n` for all real `λ > ω` and all `n`, then `A` generates a
`C₀`-semigroup with `‖T t‖ ≤ M e^{ωt}`. -/
theorem exists_of_hyPowerConditions {A : X →ₗ.[𝕜] X} {M ω : ℝ} (hA : HYPowerConditions A M ω) :
    ∃ T : C0Semigroup 𝕜 X, T.generator = A ∧ T.IsBound M ω :=
  ⟨hyT hA, hyT_generator hA, hyT_isBound hA⟩

/-- **Hille–Yosida theorem, necessity** (general constant `M`): the generator of a
`C₀`-semigroup with `‖T t‖ ≤ M e^{ωt}` satisfies the power conditions. -/
theorem hyPowerConditions_generator (T : C0Semigroup 𝕜 X) {M ω : ℝ} (hT : T.IsBound M ω) :
    HYPowerConditions T.generator M ω where
  dense := T.dense_domain
  exists_resolvent _ hlam := ⟨T.resolventCLM hT hlam,
    ⟨fun y ↦ ⟨resolvent_mem_domain hT hlam y, smul_sub_generator_resolvent hT hlam y⟩,
      fun x ↦ resolvent_smul_sub_generator hT hlam x⟩, norm_resolventCLM_pow_le hT hlam⟩

/-- **Hille–Yosida theorem** (general constant `M`). `A` generates a `C₀`-semigroup with
`‖T t‖ ≤ M e^{ωt}` iff `D(A)` is dense and `‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n` for all `λ > ω`. -/
theorem generates_iff_hyPowerConditions (A : X →ₗ.[𝕜] X) (M ω : ℝ) :
    (∃ T : C0Semigroup 𝕜 X, T.generator = A ∧ T.IsBound M ω) ↔ HYPowerConditions A M ω := by
  refine ⟨?_, exists_of_hyPowerConditions⟩
  rintro ⟨T, rfl, hT⟩
  exact hyPowerConditions_generator T hT

/-- **Hille–Yosida, sufficiency.** -/
theorem exists_of_resolvent {A : X →ₗ.[𝕜] X} {ω : ℝ} (hA : HYConditions A ω) :
    ∃ T : C0Semigroup 𝕜 X, T.generator = A ∧ T.IsBound 1 ω :=
  exists_of_hyPowerConditions hA.hyPowerConditions

/-- **Hille–Yosida, necessity.** -/
theorem resolvent_conditions (T : C0Semigroup 𝕜 X) {ω : ℝ} (hT : T.IsBound 1 ω) :
    HYConditions T.generator ω where
  dense := T.dense_domain
  lower lam hlam x := by simpa using norm_le_norm_smul_sub_generator hT hlam x
  surj lam hlam y := ⟨⟨_, resolvent_mem_domain hT hlam y⟩, smul_sub_generator_resolvent hT hlam y⟩

/-- **Hille–Yosida.** `A` generates a `C₀`-semigroup with `‖T t‖ ≤ e^{ωt}` iff the resolvent
conditions hold. -/
theorem generates_iff (A : X →ₗ.[𝕜] X) (ω : ℝ) :
    (∃ T : C0Semigroup 𝕜 X, T.generator = A ∧ T.IsBound 1 ω) ↔ HYConditions A ω := by
  refine ⟨?_, exists_of_resolvent⟩
  rintro ⟨T, rfl, hT⟩
  exact resolvent_conditions T hT

end C0Semigroup
