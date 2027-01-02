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
* `SchwartzMap.HasSchwartzFDerivAt.hasFDerivAt_clm_apply`: `HasFDerivAt (fun x ↦ T (Φ x))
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

/-- A continuous seminorm on the Schwartz space is controlled by finitely many Schwartz seminorms:
`q φ ≤ C ∑_{(k,n) ∈ s} p_{k,n}(φ)`. -/
theorem exists_finset_seminorm_bound_of_continuous {q : Seminorm ℝ 𝓢(E, F)} (hq : Continuous q) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(E, F), q φ ≤ C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ E F) q hq
  refine ⟨s, C, C.coe_nonneg, fun φ ↦ (hC φ).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_le_sum _ s φ) C.coe_nonneg).trans_eq ?_
  rw [sum_apply]
  rfl

/-- A continuous linear map out of the Schwartz space is controlled by finitely many Schwartz
seminorms: `‖T φ‖ ≤ C ∑_{(k,n) ∈ s} p_{k,n}(φ)`. -/
theorem exists_finset_seminorm_bound (T : 𝓢(E, F) →L[ℝ] G) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(E, F), ‖T φ‖ ≤ C * ∑ i ∈ s, SchwartzMap.seminorm ℝ i.1 i.2 φ := by
  exact exists_finset_seminorm_bound_of_continuous
    (q := (normSeminorm ℝ G).comp (T : 𝓢(E, F) →ₗ[ℝ] G)) T.continuous.norm

/-- `Φ : P → 𝓢(E, F)` is differentiable at `x₀` **in the Schwartz topology**, with derivative
`Φ'`: the remainder `Φ(x₀ + h) − Φ x₀ − Φ' h` is `o(‖h‖)` in every Schwartz seminorm. -/
def HasSchwartzFDerivAt (Φ : P → 𝓢(E, F)) (Φ' : P →L[ℝ] 𝓢(E, F)) (x₀ : P) : Prop :=
  ∀ k n : ℕ,
    (fun h : P ↦ SchwartzMap.seminorm ℝ k n (Φ (x₀ + h) - Φ x₀ - Φ' h)) =o[𝓝 0] fun h ↦ ‖h‖

/-- The remainder of a Schwartz-differentiable family is `o(‖h‖)` in every continuous seminorm. -/
theorem HasSchwartzFDerivAt.isLittleO_seminorm {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)} {x₀ : P}
    (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) {q : Seminorm ℝ 𝓢(E, F)} (hq : Continuous q) :
    (fun h : P ↦ q (Φ (x₀ + h) - Φ x₀ - Φ' h)) =o[𝓝 0] fun h ↦ ‖h‖ := by
  obtain ⟨s, C, -, hC⟩ := exists_finset_seminorm_bound_of_continuous hq
  refine (IsBigO.of_bound C (.of_forall fun h ↦ ?_)).trans_isLittleO
    (IsLittleO.fun_sum fun (i : ℕ × ℕ) (_ : i ∈ s) ↦ hΦ i.1 i.2)
  rw [Real.norm_of_nonneg (apply_nonneg _ _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _)]
  exact hC _

/-- **Differentiating a tempered functional along a Schwartz-differentiable family.** -/
theorem HasSchwartzFDerivAt.hasFDerivAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    HasFDerivAt (fun x ↦ T (Φ x)) (T.comp Φ') x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine ((hΦ.isLittleO_seminorm (q := (normSeminorm ℝ G).comp (T : 𝓢(E, F) →ₗ[ℝ] G))
    T.continuous.norm).of_norm_right.congr_left fun h ↦ ?_).of_norm_left
  simp

/-- The scalar function `x ↦ ⟨T, Φ x⟩` is continuous at `x₀`. -/
theorem HasSchwartzFDerivAt.continuousAt_clm_apply {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)}
    {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢(E, F) →L[ℝ] G) :
    ContinuousAt (fun x ↦ T (Φ x)) x₀ :=
  (hΦ.hasFDerivAt_clm_apply T).continuousAt

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **Stability under continuous linear maps of Schwartz space**: if `Φ` is Schwartz-differentiable
with derivative `Φ'` and `A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')` (a derivative, a multiplication by a
polynomial, the Fourier transform, …), then `A ∘ Φ` is Schwartz-differentiable with derivative
`A ∘ Φ'`. -/
theorem HasSchwartzFDerivAt.comp_clm {Φ : P → 𝓢(E, F)} {Φ' : P →L[ℝ] 𝓢(E, F)} {x₀ : P}
    (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (A : 𝓢(E, F) →L[ℝ] 𝓢(E', F')) :
    HasSchwartzFDerivAt (fun x ↦ A (Φ x)) (A.comp Φ') x₀ := by
  intro k n
  refine (hΦ.isLittleO_seminorm (q := (SchwartzMap.seminorm ℝ k n).comp
    (A : 𝓢(E, F) →ₗ[ℝ] 𝓢(E', F'))) ?_).congr_left fun h ↦ by simp
  exact ((schwartz_withSeminorms ℝ E' F').continuous_seminorm (k, n)).comp A.continuous

/-- **Tempered-distribution form**: for `T ∈ 𝓢'(E, ℂ)` and a Schwartz-differentiable family `Φ`,
`x ↦ ⟨T, Φ x⟩` is differentiable with derivative `h ↦ ⟨T, Φ' h⟩`. -/
theorem HasSchwartzFDerivAt.hasFDerivAt_temperedDistribution {Φ : P → 𝓢(E, ℂ)}
    {Φ' : P →L[ℝ] 𝓢(E, ℂ)} {x₀ : P} (hΦ : HasSchwartzFDerivAt Φ Φ' x₀) (T : 𝓢'(E, ℂ)) :
    HasFDerivAt (fun x ↦ T (Φ x))
      (((T : 𝓢(E, ℂ) →L[ℂ] ℂ).restrictScalars ℝ).comp Φ') x₀ :=
  hΦ.hasFDerivAt_clm_apply ((T : 𝓢(E, ℂ) →L[ℂ] ℂ).restrictScalars ℝ)

end SchwartzMap
