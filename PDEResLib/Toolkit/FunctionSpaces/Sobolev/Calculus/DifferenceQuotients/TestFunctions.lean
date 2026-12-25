import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero

/-!
# Difference quotients of test functions and invariance of `W₀^{k,p}`

Ingredients of the boundary `H²`-regularity argument (Evans §6.3.2), stated for an arbitrary open
set `Ω` of a finite-dimensional real normed space `E` and an arbitrary direction `v`, instead of a
flattened boundary chart and a coordinate direction.

## Main results

* Difference quotients of test functions: `PDEResLib.exists_testFunction_comp_add` (translates),
  `PDEResLib.exists_testFunction_slope` (`t⁻¹ (φ (· + t • v) - φ)`), with the support bound
  `PDEResLib.tsupport_slope_subset`; they are test functions on `Ω` as soon as the translated
  support of `φ` stays in `Ω`.
* `PDEResLib.exists_testFunction_neg_slope_mul_slope`: **the test function of the boundary
  regularity proof**, `-D^{-t}_v (ζ² D^t_v φ)` for `ζ` smooth on `Ω`, is a test function on `Ω` if
  `tsupport φ ± t • v ⊆ Ω`; `PDEResLib.exists_testFunction_neg_slope_mul_slope_halfSpace`: in
  particular for the half-space `{x_n > 0}` of `ℝᵈ` and a tangential direction `e_k`, `k ≠ n`.
* `PDEResLib.WkpZero.mem_of_continuousOn`: **the closure argument**: a map of `W^{k,p}(Ω; F)` which
  is continuous on `W₀^{k,p}(Ω; F)` and sends test functions into `W₀^{k,p}(Ω; F)` preserves
  `W₀^{k,p}(Ω; F)`.

## Implementation notes

The hypotheses only ask that the translated supports stay in `Ω`, which is weaker than invariance
of `Ω` under the translations (as for tangential directions of a half-space).
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ContDiff Distributions

noncomputable section

namespace PDEResLib

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The topological support of a translate: `tsupport (φ (· + h)) ⊆ tsupport φ - h`. -/
theorem tsupport_comp_add_subset (φ : E → F) (h : E) :
    tsupport (fun x => φ (x + h)) ⊆ {x | x + h ∈ tsupport φ} :=
  closure_minimal (fun _ hx => subset_tsupport φ hx)
    ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))

/-- The topological support of a difference quotient:
`tsupport (t⁻¹ (φ (· + t • v) - φ)) ⊆ tsupport φ ∪ (tsupport φ - t • v)`. -/
theorem tsupport_slope_subset (φ : E → F) (t : ℝ) (v : E) :
    tsupport (fun x => t⁻¹ • (φ (x + t • v) - φ x)) ⊆
      tsupport φ ∪ {x | x + t • v ∈ tsupport φ} := by
  refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport φ).union
    ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const)))
  by_contra hx'
  simp only [mem_union, mem_setOf_eq, not_or] at hx'
  apply hx
  simp [image_eq_zero_of_notMem_tsupport hx'.1, image_eq_zero_of_notMem_tsupport hx'.2]

/-- **Translates of test functions**: if `x - h ∈ Ω` for every `x ∈ tsupport φ`, then `φ (· + h)`
is a test function on `Ω`. -/
theorem exists_testFunction_comp_add (φ : 𝓓(Ω, F)) {h : E}
    (hh : ∀ x ∈ tsupport φ, x - h ∈ Ω) : ∃ ψ : 𝓓(Ω, F), ∀ x, ψ x = φ (x + h) :=
  ⟨⟨fun x => φ (x + h), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight h), fun x hx => by
      simpa using hh _ (tsupport_comp_add_subset φ h hx)⟩, fun _ => rfl⟩

/-- **Difference quotients of test functions**: if `x - t • v ∈ Ω` for every `x ∈ tsupport φ`,
then `t⁻¹ (φ (· + t • v) - φ)` is a test function on `Ω`. -/
theorem exists_testFunction_slope (φ : 𝓓(Ω, F)) (t : ℝ) {v : E}
    (hv : ∀ x ∈ tsupport φ, x - t • v ∈ Ω) :
    ∃ ψ : 𝓓(Ω, F), ∀ x, ψ x = t⁻¹ • (φ (x + t • v) - φ x) := by
  obtain ⟨ψ, hψ⟩ := exists_testFunction_comp_add φ hv
  exact ⟨t⁻¹ • (ψ - φ), fun x => by simp [hψ]⟩

/-- **The test function of the boundary regularity proof**: for a test function `φ` on `Ω`, a
function `ζ` smooth on `Ω`, `t ∈ ℝ` and `v ∈ E` with `tsupport φ ± t • v ⊆ Ω`, the function
`-D^{-t}_v (ζ² D^t_v φ)` is a test function on `Ω`, where `D^t_v g = t⁻¹ (g (· + t • v) - g)`. -/
theorem exists_testFunction_neg_slope_mul_slope (φ : 𝓓(Ω, ℝ)) {ζ : E → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ Ω) (t : ℝ) {v : E} (h₁ : ∀ x ∈ tsupport φ, x - t • v ∈ Ω)
    (h₂ : ∀ x ∈ tsupport φ, x + t • v ∈ Ω) :
    ∃ ψ : 𝓓(Ω, ℝ), ∀ x, ψ x = -((-t)⁻¹ * (ζ (x + (-t) • v) ^ 2 *
      (t⁻¹ * (φ (x + (-t) • v + t • v) - φ (x + (-t) • v))) -
        ζ x ^ 2 * (t⁻¹ * (φ (x + t • v) - φ x)))) := by
  obtain ⟨ψ₁, hψ₁⟩ := exists_testFunction_slope φ t h₁
  set ψ₂ : 𝓓(Ω, ℝ) := testFunctionMul ψ₁ (hζ.pow 2)
  have hsupp : ∀ x ∈ tsupport ψ₂, x - (-t) • v ∈ Ω := by
    intro x hx
    have hx₁ : x ∈ tsupport ψ₁ := tsupport_mul_subset_left hx
    rw [show (ψ₁ : E → ℝ) = fun x => t⁻¹ • (φ (x + t • v) - φ x) from funext hψ₁] at hx₁
    rw [neg_smul, sub_neg_eq_add]
    rcases tsupport_slope_subset φ t v hx₁ with hx₂ | hx₂
    · exact h₂ x hx₂
    · exact φ.tsupport_subset hx₂
  obtain ⟨ψ₃, hψ₃⟩ := exists_testFunction_slope ψ₂ (-t) hsupp
  refine ⟨-ψ₃, fun x => ?_⟩
  have hneg : (-ψ₃) x = -(ψ₃ x) := by simp
  rw [hneg, hψ₃]
  simp only [ψ₂, testFunctionMul_apply, hψ₁, smul_eq_mul]
  ring

end TestFunction

/-! ### The half-space of `ℝᵈ` and tangential directions -/

section HalfSpace

variable {d : ℕ}

/-- **The test function of the boundary regularity proof in a flattened chart**: for the
half-space `{x_n > 0}` of `ℝᵈ`, a tangential direction `e_k` (`k ≠ n`), `ζ` smooth on the
half-space and `t ∈ ℝ`, the function `-D^{-t}_k (ζ² D^t_k φ)` is a test function on the
half-space for every test function `φ` on it. -/
theorem exists_testFunction_neg_slope_mul_slope_halfSpace {n k : Fin d} (hk : k ≠ n)
    (φ : 𝓓((⟨{x : EuclideanSpace ℝ (Fin d) | 0 < x n},
      isOpen_lt continuous_const ((EuclideanSpace.proj n).continuous)⟩ :
        Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ : ContDiffOn ℝ ∞ ζ {x | 0 < x n}) (t : ℝ) :
    ∃ ψ : 𝓓((⟨{x : EuclideanSpace ℝ (Fin d) | 0 < x n},
      isOpen_lt continuous_const ((EuclideanSpace.proj n).continuous)⟩ :
        Opens (EuclideanSpace ℝ (Fin d))), ℝ), ∀ x,
      ψ x = -((-t)⁻¹ * (ζ (x + (-t) • EuclideanSpace.single k 1) ^ 2 *
        (t⁻¹ * (φ (x + (-t) • EuclideanSpace.single k 1 + t • EuclideanSpace.single k 1) -
          φ (x + (-t) • EuclideanSpace.single k 1))) -
        ζ x ^ 2 * (t⁻¹ * (φ (x + t • EuclideanSpace.single k 1) - φ x)))) := by
  have hn : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      (x + s • EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d)) n = x n :=
    fun s x => by simp [hk.symm]
  refine exists_testFunction_neg_slope_mul_slope φ hζ t (fun x hx => ?_) fun x hx => ?_
  · have := φ.tsupport_subset hx
    change 0 < (x - t • EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d)) n
    rw [sub_eq_add_neg, ← neg_smul, hn]
    exact this
  · have := φ.tsupport_subset hx
    change 0 < (x + t • EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin d)) n
    rw [hn]
    exact this

end HalfSpace

/-! ### Invariance of `W₀^{k,p}(Ω; F)` -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The closure argument**: if `T : W^{k,p}(Ω; F) → W^{k,p}(Ω; F)` is continuous on
`W₀^{k,p}(Ω; F)` and maps every test function into `W₀^{k,p}(Ω; F)`, then `T` maps
`W₀^{k,p}(Ω; F)` (the closure of the test functions) into itself. -/
theorem WkpZero.mem_of_continuousOn {T : WkpSpace μ Ω p k F → WkpSpace μ Ω p k F}
    (hT : ContinuousOn T (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)))
    (hbase : ∀ φ : 𝓓(Ω, F), T (testFunctionToWkpSpace μ Ω p k F φ) ∈ WkpZero μ Ω p k F)
    {u : WkpSpace μ Ω p k F} (hu : u ∈ WkpZero μ Ω p k F) : T u ∈ WkpZero μ Ω p k F := by
  have hcl : (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)) =
      closure (range (testFunctionToWkpSpace μ Ω p k F)) := by
    rw [WkpZero_eq_topologicalClosure, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  have hu' : u ∈ (WkpZero μ Ω p k F : Set (WkpSpace μ Ω p k F)) := hu
  rw [hcl] at hT hu'
  have h₁ := hT.image_closure (mem_image_of_mem T hu')
  refine closure_minimal ?_ isClosed_WkpZero h₁
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact hbase φ

end Closure

end PDEResLib
