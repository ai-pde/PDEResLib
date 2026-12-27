import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Differentiating a tempered functional along a Schwartz-valued family

Source: the "Schwartz-space parameter lemma" used in the heat-kernel representation
`u(x,t) = ⟨f, G(x − ·, t)⟩` of solutions with tempered-distribution data (UT Austin prelims,
Problem 1): if a family `Φ : P → 𝓢(E, F)` of Schwartz functions depends differentiably on the
parameter **in the Schwartz topology**, then `x ↦ ⟨T, Φ x⟩` is differentiable for every continuous
linear functional `T` on `𝓢(E, F)`, with derivative `⟨T, Φ'(x) h⟩`.

Since `𝓢(E, F)` is a Fréchet space (not normed), Mathlib's `HasFDerivAt` does not apply to
`Φ` itself; we encode differentiability in the Schwartz topology by the little-o condition in
**every** Schwartz seminorm (`HasSchwartzFDerivAt`).

## Main declarations

* `SchwartzMap.exists_finset_seminorm_bound`: a continuous linear map `T : 𝓢(E, F) →L[ℝ] G` is
  bounded by a constant times a finite sum of Schwartz seminorms.
* `SchwartzMap.HasSchwartzFDerivAt Φ Φ' x₀`: `p_{k,n}(Φ(x₀ + h) − Φ x₀ − Φ' h) = o(‖h‖)` for all
  `k n`.
* `SchwartzMap.HasSchwartzFDerivAt.hasFDerivAt_clm_apply`: `HasFDerivAt (fun x => T (Φ x))
  (T.comp Φ') x₀`.
* `SchwartzMap.HasSchwartzFDerivAt.comp_clm`: stability under continuous linear maps
  `A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')` of the Schwartz space (e.g. derivatives, multiplication by
  polynomials, Fourier transform).
-/

open Filter Asymptotics Topology
open scoped SchwartzMap

namespace SchwartzMap

variable {E F G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A continuous linear map out of the Schwartz space is controlled by finitely many Schwartz
seminorms: `‖T φ‖ ≤ C ∑_{(k,n) ∈ s} p_{k,n}(φ)`. -/
theorem exists_finset_seminorm_bound (T : 𝓢(E, F) →L[ℝ] G) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(E, F), ‖T φ‖ ≤ C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ := by
  set q : Seminorm ℝ 𝓢(E, F) := (normSeminorm ℝ G).comp (T : 𝓢(E, F) →ₗ[ℝ] G) with hq
  have hq_apply : ∀ φ, q φ = ‖T φ‖ := fun φ => rfl
  have hqc : Continuous q := by
    have : (q : 𝓢(E, F) → ℝ) = fun φ => ‖T φ‖ := funext hq_apply
    rw [this]
    exact T.continuous.norm
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E F) q hqc
  refine ⟨s, C, C.coe_nonneg, fun φ => ?_⟩
  have h1 : q φ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℝ E F)) φ := by
    have := hC φ
    rwa [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at this
  have h2 : (s.sup (schwartzSeminormFamily ℝ E F)) φ ≤
      ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ :=
    Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun i _ => apply_nonneg _ _) fun i hi =>
      Finset.single_le_sum (f := fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2 φ)
        (fun j _ => apply_nonneg _ _) hi
  rw [← hq_apply]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)

/-- `Φ : P → 𝓢(E, F)` is differentiable at `x₀` **in the Schwartz topology**, with derivative
`Φ'`: the remainder `Φ(x₀ + h) − Φ x₀ − Φ' h` is `o(‖h‖)` in every Schwartz seminorm. -/
def HasSchwartzFDerivAt (Φ : P → 𝓢(E, F)) (Φ' : P →L[ℝ] 𝓢(E, F)) (x₀ : P) : Prop :=
  ∀ k n : ℕ,
    (fun h : P => SchwartzMap.seminorm ℝ k n (Φ (x₀ + h) - Φ x₀ - Φ' h)) =o[𝓝 0] fun h => ‖h‖

/-- **Differentiating a tempered functional along a Schwartz-differentiable family.** -/
theorem HasSchwartzFDerivAt.hasFDerivAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    HasFDerivAt (fun x => T (Φ x)) (T.comp Φ') x₀ := by
  obtain ⟨s, C, hC0, hC⟩ := exists_finset_seminorm_bound T
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsum : (fun h : P => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h))
      =o[𝓝 0] fun h => ‖h‖ :=
    IsLittleO.fun_sum fun (i : ℕ × ℕ) _ => hΦ i.1 i.2
  have hbound : (fun h : P => T (Φ (x₀ + h)) - T (Φ x₀) - (T.comp Φ') h)
      =O[𝓝 0] fun h => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
    rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_sub, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => apply_nonneg _ _)]
    exact hC _
  exact (hbound.trans_isLittleO hsum).of_norm_right

/-- The scalar function `x ↦ ⟨T, Φ x⟩` is continuous at `x₀`. -/
theorem HasSchwartzFDerivAt.continuousAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    ContinuousAt (fun x => T (Φ x)) x₀ :=
  (hΦ.hasFDerivAt_clm_apply T).continuousAt

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **Stability under continuous linear maps of Schwartz space**: if `Φ` is Schwartz-differentiable
with derivative `Φ'` and `A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')` (a derivative, a multiplication by a
polynomial, the Fourier transform, …), then `A ∘ Φ` is Schwartz-differentiable with derivative
`A ∘ Φ'`. -/
theorem HasSchwartzFDerivAt.comp_clm {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)} {x₀ : P}
    (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')) :
    HasSchwartzFDerivAt (fun x => A (Φ x)) (A.comp Φ') x₀ := by
  intro k n
  -- `p_{k,n} ∘ A` is a continuous seminorm, hence bounded by finitely many seminorms of `𝓢(E, F)`
  set q : Seminorm ℝ 𝓢(E, F) := (SchwartzMap.seminorm ℝ k n).comp (A : 𝓢(E, F) →ₗ[ℝ] 𝓢(E', F'))
    with hq
  have hq_apply : ∀ φ, q φ = SchwartzMap.seminorm ℝ k n (A φ) := fun φ => rfl
  have hqc : Continuous q := by
    have : (q : 𝓢(E, F) → ℝ) = fun φ => SchwartzMap.seminorm ℝ k n (A φ) := funext hq_apply
    rw [this]
    exact ((schwartz_withSeminorms ℝ E' F').continuous_seminorm (k, n)).comp A.continuous
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E F) q hqc
  have hsum : (fun h : P => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h))
      =o[𝓝 0] fun h => ‖h‖ :=
    IsLittleO.fun_sum fun (i : ℕ × ℕ) _ => hΦ i.1 i.2
  have hbound : (fun h : P => SchwartzMap.seminorm ℝ k n (A (Φ (x₀ + h)) - A (Φ x₀) - (A.comp Φ') h))
      =O[𝓝 0] fun h => ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 (Φ (x₀ + h) - Φ x₀ - Φ' h) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
    set ψ := Φ (x₀ + h) - Φ x₀ - Φ' h with hψ
    have e1 : ‖SchwartzMap.seminorm ℝ k n (A (Φ (x₀ + h)) - A (Φ x₀) - (A.comp Φ') h)‖ = q ψ := by
      rw [ContinuousLinearMap.comp_apply, ← map_sub, ← map_sub, Real.norm_of_nonneg (apply_nonneg _ _)]
      rfl
    have e2 : ‖∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 ψ‖ =
        ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 ψ :=
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => apply_nonneg _ _)
    rw [e1, e2]
    have h1 : q ψ ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℝ E F)) ψ := by
      have := hC ψ
      rwa [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at this
    have h2 : (s.sup (schwartzSeminormFamily ℝ E F)) ψ ≤
        ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 ψ :=
      Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun i _ => apply_nonneg _ _) fun i hi =>
        Finset.single_le_sum (f := fun j : ℕ × ℕ => SchwartzMap.seminorm ℝ j.1 j.2 ψ)
          (fun j _ => apply_nonneg _ _) hi
    exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
  exact hbound.trans_isLittleO hsum

/-- **Tempered-distribution form**: for `T ∈ 𝓢'(E, ℂ)` and a Schwartz-differentiable family `Φ`,
`x ↦ ⟨T, Φ x⟩` is differentiable with derivative `h ↦ ⟨T, Φ' h⟩`. -/
theorem HasSchwartzFDerivAt.hasFDerivAt_temperedDistribution {Φ : P → 𝓢(E, ℂ)}
    {Φ' : P →L[ℝ] 𝓢(E, ℂ)} {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢'(E, ℂ)) :
    HasFDerivAt (fun x => T (Φ x))
      (((T : 𝓢(E, ℂ) →L[ℂ] ℂ).restrictScalars ℝ).comp Φ') x₀ :=
  hΦ.hasFDerivAt_clm_apply ((T : 𝓢(E, ℂ) →L[ℂ] ℂ).restrictScalars ℝ)

end SchwartzMap
