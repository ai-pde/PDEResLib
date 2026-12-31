import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.Generation.HilleYosida

/-!
# Pseudo-resolvents with power bounds are resolvents of generators

Let `R : ℝ → X →L[𝕜] X` satisfy, for real `λ, μ > ω`,

* the resolvent identity `R(λ) − R(μ) = (μ − λ) R(λ) R(μ)` (a *pseudo-resolvent*),
* the power bounds `‖R(λ) ^ n‖ ≤ M / (λ − ω) ^ n`,

and let `R(λ₀)` have dense range for one `λ₀ > ω`. Then `R` is the resolvent of the generator of a
`C₀`-semigroup `T` with `‖T t‖ ≤ M e^{ωt}`.

## Main results

* `C0Semigroup.exists_resolvent_eq_of_pseudoResolvent`: the statement above.

## Implementation notes

The generator is `A = λ₀ − R(λ₀)⁻¹` on `D(A) = range R(λ₀)`. The range of `R(λ)` does not depend
on `λ`, and `R(λ₀)` is injective because `μ R(μ) y → y` as `μ → ∞` (first on the dense range,
then everywhere by the uniform bound `‖μ R(μ)‖ ≤ 2M`). The general-`M` Hille–Yosida theorem
(`exists_of_hyPowerConditions`) then gives the semigroup.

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
  · have h1 := hid lam mu hlam hmu x
    have h2 := hid mu lam hmu hlam x
    have hne : mu - lam ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    refine smul_right_injective X hne ?_
    simp only
    rw [← h1, show (mu - lam) • R mu (R lam x) = -((lam - mu) • R mu (R lam x)) by
      rw [← neg_smul, neg_sub], ← h2, neg_sub]

/-- The sequence `μₙ = n + 2|ω| + 1`, with `ω < μₙ ≤ 2 (μₙ − ω)` and `μₙ → ∞`. -/
private def prMu (ω : ℝ) (n : ℕ) : ℝ := n + (2 * |ω| + 1)

/-- The approximation points lie to the right of `ω`. -/
private theorem prMu_gt (ω : ℝ) (n : ℕ) : ω < prMu ω n := by
  have := le_abs_self ω; have := abs_nonneg ω; have : (0 : ℝ) ≤ n := n.cast_nonneg
  unfold prMu; linarith

/-- The approximation points are at most twice their distance to `ω`. -/
private theorem prMu_le (ω : ℝ) (n : ℕ) : prMu ω n ≤ 2 * (prMu ω n - ω) := by
  have := le_abs_self ω; have : (0 : ℝ) ≤ n := n.cast_nonneg; unfold prMu; linarith

/-- The distance of the approximation points to `ω` tends to infinity. -/
private theorem tendsto_prMu_sub (ω : ℝ) : Tendsto (fun n ↦ prMu ω n - ω) atTop atTop := by
  unfold prMu
  exact tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `‖R(λ)‖ ≤ M / (λ − ω)`. -/
private theorem pr_norm_le
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam : ℝ} (hlam : ω < lam) : ‖R lam‖ ≤ M / (lam - ω) := by
  simpa using hpow lam hlam 1

omit [CompleteSpace X] in
/-- `μₙ R(μₙ) y → y` for every `y`. -/
private theorem pr_tendsto_smul
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hdense : Dense (range (R lam₀))) (y : X) :
    Tendsto (fun n ↦ prMu ω n • R (prMu ω n) y) atTop (𝓝 y) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hpow lam₀ hlam₀ 0)
  have hT : ∀ n, ‖prMu ω n • R (prMu ω n)‖ ≤ 2 * M := fun n ↦ by
    have hd := sub_pos.2 (prMu_gt ω n)
    have hμ : 0 < prMu ω n := by unfold prMu; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    calc prMu ω n * ‖R (prMu ω n)‖ ≤ prMu ω n * (M / (prMu ω n - ω)) :=
          mul_le_mul_of_nonneg_left (pr_norm_le hpow (prMu_gt ω n)) hμ.le
      _ = M * (prMu ω n / (prMu ω n - ω)) := by ring
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hd]; exact prMu_le ω n) hM
      _ = 2 * M := mul_comm _ _
  have key : ∀ w ∈ range (R lam₀), Tendsto (fun n ↦ (prMu ω n • R (prMu ω n)) w) atTop
      (𝓝 ((1 : X →L[𝕜] X) w)) := by
    rintro _ ⟨z, rfl⟩
    have heq : ∀ n, (prMu ω n • R (prMu ω n)) (R lam₀ z) - R lam₀ z =
        R (prMu ω n) (lam₀ • R lam₀ z - z) := fun n ↦ by
      have h := hid (prMu ω n) lam₀ (prMu_gt ω n) hlam₀ z
      rw [show (prMu ω n • R (prMu ω n)) (R lam₀ z) = prMu ω n • R (prMu ω n) (R lam₀ z) from rfl,
        _root_.map_sub, ContinuousLinearMap.map_smul_of_tower]
      rw [show R (prMu ω n) z = R lam₀ z + (lam₀ - prMu ω n) • R (prMu ω n) (R lam₀ z) by
        rw [← h]; abel]
      module
    have h0 : Tendsto (fun n ↦ R (prMu ω n) (lam₀ • R lam₀ z - z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ (R (prMu ω n)).le_of_opNorm_le
        (pr_norm_le hpow (prMu_gt ω n)) _) ?_
      simpa using (tendsto_const_nhds.div_atTop (tendsto_prMu_sub ω)).mul_const
        ‖lam₀ • R lam₀ z - z‖
    rw [one_apply_eq_self, ← tendsto_sub_nhds_zero_iff]
    exact h0.congr fun n ↦ (heq n).symm
  simpa using ContinuousLinearMap.tendsto_apply_of_dense hT hdense key y

omit [CompleteSpace X] in
/-- A pseudo-resolvent with power bounds and one dense range is injective. -/
private theorem pr_injective
    (hid : ∀ lam mu, ω < lam → ω < mu → ∀ x, R lam x - R mu x = (mu - lam) • R lam (R mu x))
    (hpow : ∀ lam, ω < lam → ∀ n : ℕ, ‖R lam ^ n‖ ≤ M / (lam - ω) ^ n)
    {lam₀ : ℝ} (hlam₀ : ω < lam₀) (hdense : Dense (range (R lam₀))) :
    Function.Injective (R lam₀) := by
  refine (injective_iff_map_eq_zero (R lam₀)).2 fun x hx ↦ ?_
  have h0 : ∀ n, prMu ω n • R (prMu ω n) x = 0 := fun n ↦ by
    have h := hid (prMu ω n) lam₀ (prMu_gt ω n) hlam₀ x
    rw [hx, _root_.map_zero, smul_zero, sub_zero] at h
    rw [h, smul_zero]
  exact tendsto_nhds_unique (pr_tendsto_smul hid hpow hlam₀ hdense x)
    (by simpa only [h0] using tendsto_const_nhds)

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
  set R₀ : X →ₗ[𝕜] X := (R lam₀ : X →ₗ[𝕜] X)
  have hinj : Function.Injective R₀ := pr_injective hid hpow hlam₀ hdense
  set e := LinearEquiv.ofInjective R₀ hinj
  have he : ∀ (z w : X) (h : w ∈ LinearMap.range R₀), R lam₀ z = w → (e.symm ⟨w, h⟩ : X) = z :=
    fun z w h hzw ↦ by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext ((LinearEquiv.ofInjective_apply _ _).trans hzw).symm
  have hRe : ∀ y : LinearMap.range R₀, R lam₀ (e.symm y) = y := fun y ↦ by
    have h1 : ((e (e.symm y) : LinearMap.range R₀) : X) = R₀ (e.symm y) :=
      LinearEquiv.ofInjective_apply _ _
    rw [e.apply_symm_apply] at h1
    exact h1.symm
  let A : X →ₗ.[𝕜] X :=
    { domain := LinearMap.range R₀
      toFun := (lam₀ : 𝕜) • (LinearMap.range R₀).subtype - e.symm.toLinearMap.comp
        (LinearMap.id) }
  have hA : ∀ y : A.domain, A y = lam₀ • (y : X) - (e.symm y : X) := fun y ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; rfl
  have hmem : ∀ lam, ω < lam → ∀ y, R lam y ∈ A.domain := fun lam hlam y ↦
    ⟨y + (lam₀ - lam) • R lam y, (pr_eq_apply hid hlam hlam₀ y).symm⟩
  have hres : ∀ lam (hlam : ω < lam), HasRealResolventAt A lam (R lam) := by
    intro lam hlam
    refine ⟨fun y ↦ ⟨hmem lam hlam y, ?_⟩, fun x ↦ ?_⟩
    · rw [hA, he (y + (lam₀ - lam) • R lam y) _ _ (pr_eq_apply hid hlam hlam₀ y).symm]
      module
    · set z := (e.symm x : X)
      have hx : (x : X) = R lam₀ z := (hRe x).symm
      have h := hid lam lam₀ hlam hlam₀ z
      rw [hA, hx, show (e.symm x : X) = z from rfl,
        show lam • R lam₀ z - (lam₀ • R lam₀ z - z) = (lam - lam₀) • R lam₀ z + z by module,
        _root_.map_add, ContinuousLinearMap.map_smul_of_tower,
        show R lam z = R lam₀ z + (lam₀ - lam) • R lam (R lam₀ z) by rw [← h]; abel]
      module
  obtain ⟨T, hTA, hT⟩ := exists_of_hyPowerConditions (A := A) (M := M) (ω := ω)
    ⟨hdense.mono fun _ hy ↦ by obtain ⟨z, rfl⟩ := hy; exact LinearMap.mem_range_self _ z,
      fun lam hlam ↦
      ⟨R lam, hres lam hlam, hpow lam hlam⟩⟩
  have key : ∀ (u : X) (hu : u ∈ A.domain), ∃ hu' : u ∈ T.generator.domain,
      T.generator ⟨u, hu'⟩ = A ⟨u, hu⟩ := by
    rw [hTA]; exact fun u hu ↦ ⟨hu, rfl⟩
  refine ⟨T, hT, fun lam hlam x ↦ ?_⟩
  obtain ⟨hu', hgen⟩ := key (R lam x) (hmem lam hlam x)
  have h1 := resolvent_smul_sub_generator hT hlam ⟨R lam x, hu'⟩
  rw [hgen, ((hres lam hlam).1 x).2] at h1
  exact h1

end C0Semigroup
