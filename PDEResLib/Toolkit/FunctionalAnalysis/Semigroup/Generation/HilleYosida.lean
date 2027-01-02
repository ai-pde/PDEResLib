import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.PseudoResolvent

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

The resolvents `R(λ)` given by the conditions satisfy the resolvent identity, and
`D(A) = range R(λ)` is dense. By `exists_resolvent_eq_of_pseudoResolvent` (the Yosida approximation)
they are the resolvents of a `C₀`-semigroup `T` with `‖T t‖ ≤ M e^{ωt}`. Its generator and `A` have
the same resolvent, hence they are equal.

## References

* K.-J. Engel, R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer 2000,
  Theorem II.3.8.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer 1983, Theorem 1.5.3.
-/

open Set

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

omit [CompleteSpace X] in
/-- The `M = 1` conditions are the power conditions with `M = 1`. -/
theorem HYConditions.hyPowerConditions {A : X →ₗ.[𝕜] X} {ω : ℝ} (hA : HYConditions A ω) :
    HYPowerConditions A 1 ω where
  dense := hA.dense
  exists_resolvent lam hlam := by
    let S : A.domain →ₗ[𝕜] X := (lam : 𝕜) • A.domain.subtype - A.toFun
    have hS (x : A.domain) : S x = lam • (x : X) - A x := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; rfl
    have hb (x : A.domain) : ‖(x : X)‖ ≤ (lam - ω)⁻¹ * ‖S x‖ := by
      rw [hS, inv_mul_eq_div, le_div_iff₀ (sub_pos.2 hlam), mul_comm]
      exact hA.lower lam hlam x
    let e := LinearEquiv.ofBijective S ⟨(injective_iff_map_eq_zero S).2 fun x hx ↦
      Subtype.ext (norm_le_zero_iff.1 (by simpa [hx] using hb x)),
      fun y ↦ (hA.surj lam hlam y).imp fun x hx ↦ (hS x).trans hx⟩
    have he (y : X) : S (e.symm y) = y := e.apply_symm_apply y
    refine ⟨(A.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous (lam - ω)⁻¹ fun y ↦ by
      simpa [he] using hb (e.symm y), ⟨fun y ↦ ⟨(e.symm y).2, (hS _).symm.trans (he y)⟩,
      fun x ↦ ?_⟩, fun n ↦ ?_⟩
    · exact congrArg Subtype.val ((congrArg e.symm (hS x).symm).trans (e.symm_apply_apply x))
    · rcases n with _ | n
      · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
      · rw [one_div, ← inv_pow]
        exact (norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _)
          (LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 (sub_pos.2 hlam).le) _) _)

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- The constant in the power conditions is nonnegative (take `n = 0`). -/
theorem HYPowerConditions.nonneg {A : X →ₗ.[𝕜] X} {M ω : ℝ} (hA : HYPowerConditions A M ω) :
    0 ≤ M := by
  obtain ⟨R, -, hR⟩ := hA.exists_resolvent (ω + 1) (lt_add_one ω)
  simpa using (norm_nonneg _).trans (hR 0)

/-- **Hille–Yosida theorem, sufficiency** (general constant `M`). If `D(A)` is dense and
`‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n` for all real `λ > ω` and all `n`, then `A` generates a
`C₀`-semigroup with `‖T t‖ ≤ M e^{ωt}`. -/
theorem exists_of_hyPowerConditions {A : X →ₗ.[𝕜] X} {M ω : ℝ} (hA : HYPowerConditions A M ω) :
    ∃ T : C0Semigroup 𝕜 X, T.generator = A ∧ T.IsBound M ω := by
  choose! R hR using hA.exists_resolvent
  have hlam := lt_add_one ω
  have hinv (z : A.domain) : R (ω + 1) ((ω + 1) • (z : X) - A z) = z := (hR _ hlam).1.2 z
  have hid (lam mu : ℝ) (hlam : ω < lam) (hmu : ω < mu) (x : X) :
      R lam x - R mu x = (mu - lam) • R lam (R mu x) := by
    obtain ⟨hD, hmuA⟩ := (hR mu hmu).1.1 x
    have h := (hR lam hlam).1.2 ⟨R mu x, hD⟩
    rw [show lam • R mu x - A ⟨R mu x, hD⟩ = x - (mu - lam) • R mu x by
      linear_combination (norm := module) hmuA, map_sub, ContinuousLinearMap.map_smul_of_tower] at h
    linear_combination (norm := module) h
  obtain ⟨T, hT, hres⟩ := exists_resolvent_eq_of_pseudoResolvent hid
    (fun lam hlam ↦ (hR lam hlam).2) hlam (hA.dense.mono fun z hz ↦ ⟨_, hinv ⟨z, hz⟩⟩)
  refine ⟨T, generator_eq_of_forall_hasGenAt hT hlam (fun z ↦ ?_)
    fun y ↦ ⟨⟨_, ((hR _ hlam).1.1 y).1⟩, ((hR _ hlam).1.1 y).2⟩, hT⟩
  have h := smul_sub_generator_resolvent hT hlam ((ω + 1) • (z : X) - A z)
  simp only [hres _ hlam, hinv] at h
  exact sub_right_injective h ▸ T.hasGenAt_generator ⟨z, _⟩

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
