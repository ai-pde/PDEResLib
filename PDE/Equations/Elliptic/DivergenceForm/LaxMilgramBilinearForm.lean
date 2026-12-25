import PDE.Equations.Elliptic.DivergenceForm.LaxMilgramVariants

/-!
# Lax–Milgram for bilinear forms given with an explicit bound, and the a priori estimate

The textbook statement of the Lax–Milgram theorem starts from a *bilinear* map
`a : V × V → ℝ` together with constants `M < ∞`, `α > 0` such that
`|a(u,v)| ≤ M ‖u‖ ‖v‖` and `a(v,v) ≥ α ‖v‖²`, and concludes that every `ℓ ∈ V*` has a unique
`u ∈ V` with `a(u, v) = ℓ(v)` for all `v`, together with `‖u‖ ≤ α⁻¹ ‖ℓ‖_{V*}`.

* `Elliptic.laxMilgram_of_bilin_bound` — existence and uniqueness from a bilinear map
  `a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` with explicit boundedness and coercivity constants (the bounded
  bilinear form is `LinearMap.mkContinuous₂ a M _`, and `Elliptic.laxMilgram_of_coercive` applies).
* `Elliptic.norm_le_of_coercive_solution` — the **a priori bound** `‖u‖ ≤ α⁻¹ ‖ℓ‖` for any
  solution of `a(u, ·) = ℓ` of a coercive form (`α ‖u‖² ≤ a(u,u) = ℓ(u) ≤ ‖ℓ‖ ‖u‖`; completeness
  is not needed).
* `Elliptic.laxMilgram_of_bilin_bound_with_estimate` — both statements together.
-/

namespace Elliptic

/-- **Lax–Milgram theorem, textbook form.** Let `V` be a real Hilbert space, `a : V × V → ℝ`
bilinear with `|a(u,v)| ≤ M ‖u‖ ‖v‖` and `a(v,v) ≥ α ‖v‖²` for some `α > 0`. Then for every bounded
linear functional `ℓ ∈ V*` there is a unique `u ∈ V` with `a(u, v) = ℓ(v)` for all `v ∈ V`. -/
theorem laxMilgram_of_bilin_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {M α : ℝ} (hα : 0 < α)
    (hbdd : ∀ u v : V, |a u v| ≤ M * ‖u‖ * ‖v‖) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (ℓ : V →L[ℝ] ℝ) : ∃! u : V, ∀ v : V, a u v = ℓ v :=
  laxMilgram_of_coercive (LinearMap.mkContinuous₂ a M fun u v => by
    rw [Real.norm_eq_abs]; exact hbdd u v) hα (fun v => hcoer v) ℓ

/-- **A priori bound in Lax–Milgram**: if `a(v,v) ≥ α ‖v‖²` with `α > 0` and `a(u, v) = ℓ(v)` for
all `v`, then `‖u‖ ≤ α⁻¹ ‖ℓ‖_{V*}` (`α ‖u‖² ≤ a(u,u) = ℓ(u) ≤ ‖ℓ‖ ‖u‖`). -/
theorem norm_le_of_coercive_solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (ℓ : V →L[ℝ] ℝ) {u : V} (hu : ∀ v : V, a u v = ℓ v) : ‖u‖ ≤ α⁻¹ * ‖ℓ‖ := by
  have h1 : α * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ := by
    calc α * ‖u‖ ^ 2 ≤ a u u := hcoer u
      _ = ℓ u := hu u
      _ ≤ |ℓ u| := le_abs_self _
      _ = ‖ℓ u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
  rcases (norm_nonneg u).lt_or_eq with hpos | hzero
  · have : α * ‖u‖ ≤ ‖ℓ‖ := by
      refine le_of_mul_le_mul_right ?_ hpos
      calc α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ ‖ℓ‖ * ‖u‖ := h1
    rw [le_inv_mul_iff₀ hα]; exact this
  · rw [← hzero]; positivity

/-- **Lax–Milgram with the stability estimate**: unique solvability of `a(u, ·) = ℓ` and the bound
`‖u‖ ≤ α⁻¹ ‖ℓ‖` for every solution. -/
theorem laxMilgram_of_bilin_bound_with_estimate {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {M α : ℝ} (hα : 0 < α)
    (hbdd : ∀ u v : V, |a u v| ≤ M * ‖u‖ * ‖v‖) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (ℓ : V →L[ℝ] ℝ) :
    (∃! u : V, ∀ v : V, a u v = ℓ v) ∧ ∀ u : V, (∀ v : V, a u v = ℓ v) → ‖u‖ ≤ α⁻¹ * ‖ℓ‖ :=
  ⟨laxMilgram_of_bilin_bound a hα hbdd hcoer ℓ,
    fun _ hu => norm_le_of_coercive_solution a hα hcoer ℓ hu⟩

end Elliptic
