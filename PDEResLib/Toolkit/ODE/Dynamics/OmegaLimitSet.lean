import PDEResLib.Toolkit.Calculus.Domains.UnitCircleGeometry

/-!
# Omega-limit sets of forward trajectories

For a trajectory `γ : ℝ → E` (a forward solution of an ODE, say) the **ω-limit set** is

  `ω(γ) = {q : ∃ tⱼ → ∞ with γ(tⱼ) → q}`,

the set of all subsequential limits as `t → ∞` (the sequential definition of the dynamical-systems
texts; it is the same as Mathlib's `omegaLimit atTop` of the singleton orbit in metric spaces, but
we work with the sequential form directly).

Contents (namespace `ODE`):

* `omegaLimitSet γ` — the definition, `mem_omegaLimitSet`, `mem_omegaLimitSet_of_tendsto`;
* `omegaLimitSet_congr` — only the forward trajectory `t ≥ 0` matters;
* `omegaLimitSet_subset_of_tendsto` — if `g ∘ γ → c` then `ω(γ) ⊆ {g = c}` (e.g. radial
  convergence confines the limit set to a circle);
* `omegaLimitSet_eq_singleton_of_tendsto`, `omegaLimitSet_eq_singleton_of_eq_const` — a convergent
  trajectory (in particular an equilibrium) has ω-limit set `{c}`;
* `omegaLimitSet_spiral` — the ω-limit set of a planar spiral
  `γ(t) = λ(t) · R(−ωt)(x₀, y₀)` with `λ(t) → L > 0`, `ω ≠ 0`, `(x₀, y₀) ≠ 0` is the whole circle of
  radius `L √(x₀² + y₀²)` (uniform rotation passes through every angle infinitely often).
-/

open Filter Topology Set

namespace ODE

variable {E : Type*} [TopologicalSpace E]

/-- The ω-limit set of the trajectory `γ` as `t → ∞`: the points `q` for which there is a sequence
of times `τ j → ∞` with `γ (τ j) → q`. -/
def omegaLimitSet (γ : ℝ → E) : Set E :=
  {q | ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j ↦ γ (τ j)) atTop (𝓝 q)}

/-- A point is in the `ω`-limit set exactly when it is a limit along times tending to infinity. -/
theorem mem_omegaLimitSet {γ : ℝ → E} {q : E} :
    q ∈ omegaLimitSet γ ↔
      ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ Tendsto (fun j ↦ γ (τ j)) atTop (𝓝 q) := Iff.rfl

/-- A limit along times tending to infinity is in the `ω`-limit set. -/
theorem mem_omegaLimitSet_of_tendsto {γ : ℝ → E} {q : E} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (h : Tendsto (fun j ↦ γ (τ j)) atTop (𝓝 q)) : q ∈ omegaLimitSet γ := ⟨τ, hτ, h⟩

/-- The ω-limit set only depends on the forward trajectory `t ≥ 0`. -/
theorem omegaLimitSet_congr {γ γ' : ℝ → E} (h : ∀ t, 0 ≤ t → γ t = γ' t) :
    omegaLimitSet γ = omegaLimitSet γ' := by
  have key : ∀ {γ γ' : ℝ → E}, (∀ t, 0 ≤ t → γ t = γ' t) →
      omegaLimitSet γ ⊆ omegaLimitSet γ' := by
    intro γ γ' h q ⟨τ, hτ, hq⟩
    refine ⟨τ, hτ, hq.congr' ?_⟩
    filter_upwards [hτ.eventually_ge_atTop 0] with j hj
    exact h _ hj
  exact Subset.antisymm (key h) (key fun t ht ↦ (h t ht).symm)

/-- If `g ∘ γ → c` along the trajectory then the ω-limit set lies in the level set `{g = c}`. -/
theorem omegaLimitSet_subset_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → E} {g : E → X} (hg : Continuous g) {c : X}
    (h : Tendsto (fun t ↦ g (γ t)) atTop (𝓝 c)) : omegaLimitSet γ ⊆ {q | g q = c} := by
  rintro q ⟨τ, hτ, hq⟩
  have h1 : Tendsto (fun j ↦ g (γ (τ j))) atTop (𝓝 (g q)) := (hg.tendsto q).comp hq
  have h2 : Tendsto (fun j ↦ g (γ (τ j))) atTop (𝓝 c) := h.comp hτ
  exact tendsto_nhds_unique h1 h2

/-- A limit `γ t → c` belongs to the ω-limit set (take `τ j = j`). -/
theorem mem_omegaLimitSet_of_tendsto_atTop {γ : ℝ → E} {c : E} (h : Tendsto γ atTop (𝓝 c)) :
    c ∈ omegaLimitSet γ :=
  ⟨fun j ↦ (j : ℝ), tendsto_natCast_atTop_atTop, h.comp tendsto_natCast_atTop_atTop⟩

/-- A convergent trajectory `γ t → c` has ω-limit set `{c}`. -/
theorem omegaLimitSet_eq_singleton_of_tendsto [T2Space E] {γ : ℝ → E} {c : E}
    (h : Tendsto γ atTop (𝓝 c)) : omegaLimitSet γ = {c} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_omegaLimitSet_of_tendsto_atTop h))
  intro q hq
  have := omegaLimitSet_subset_of_tendsto continuous_id h hq
  simpa using this

/-- A trajectory that is constant for `t ≥ 0` (an equilibrium) has ω-limit set `{c}`. -/
theorem omegaLimitSet_eq_singleton_of_eq_const [T2Space E] {γ : ℝ → E} {c : E}
    (h : ∀ t, 0 ≤ t → γ t = c) : omegaLimitSet γ = {c} := by
  apply omegaLimitSet_eq_singleton_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (h t ht).symm

/-! ### Planar spirals -/

/-- **Rotation through every angle.** For `ω ≠ 0` and any angles `θ₀ φ`, the times
`τ j = (θ₀ − φ ± 2πj)/ω` (sign chosen so that `τ j → ∞`) satisfy `ω τ j = θ₀ − (φ − k 2π)`,
so `cos (θ₀ − ω τ j) = cos φ` and `sin (θ₀ − ω τ j) = sin φ`. -/
theorem exists_tendsto_atTop_cos_sin_eq {ω : ℝ} (hω : ω ≠ 0) (θ₀ φ : ℝ) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ j, Real.cos (θ₀ - ω * τ j) = Real.cos φ ∧ Real.sin (θ₀ - ω * τ j) = Real.sin φ := by
  let k : ℕ → ℤ := fun j ↦ if 0 < ω then (j : ℤ) else -(j : ℤ)
  refine ⟨fun j ↦ (θ₀ - φ + k j * (2 * Real.pi)) / ω, ?_, fun j ↦ ?_⟩
  · have hτ : ∀ j : ℕ, (θ₀ - φ + k j * (2 * Real.pi)) / ω
        = (θ₀ - φ) / ω + (2 * Real.pi / |ω|) * (j : ℝ) := by
      intro j
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · simp only [k, ite_eq_right (not_lt.2 hneg.le), abs_of_neg hneg, Int.cast_neg,
          Int.cast_natCast]
        field_simp
      · simp only [k, ite_eq_left hpos, abs_of_pos hpos, Int.cast_natCast]
        field_simp
    simp_rw [hτ]
    exact tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop
        (div_pos (by positivity) (abs_pos.2 hω)))
  · have hωτ : θ₀ - ω * ((θ₀ - φ + k j * (2 * Real.pi)) / ω) = φ - k j * (2 * Real.pi) := by
      field_simp
      ring
    rw [hωτ, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-- **ω-limit set of a planar spiral.** If for `t ≥ 0`
`γ(t) = λ(t) · (x₀ cos ωt + y₀ sin ωt, −x₀ sin ωt + y₀ cos ωt)` (uniform rotation at angular
speed `−ω` of the initial point `(x₀, y₀) ≠ 0`, with a positive radial factor) and
`λ(t) → L > 0`, then `ω(γ)` is the whole circle of radius `L √(x₀² + y₀²)`:
`ω(γ) = {q : q₁² + q₂² = L² (x₀² + y₀²)}`. -/
theorem omegaLimitSet_spiral {γ : ℝ → ℝ × ℝ} {lam : ℝ → ℝ} {ω x₀ y₀ L : ℝ} (hω : ω ≠ 0)
    (hγ : ∀ t, 0 ≤ t → γ t = (lam t * (x₀ * Real.cos (ω * t) + y₀ * Real.sin (ω * t)),
      lam t * (-(x₀ * Real.sin (ω * t)) + y₀ * Real.cos (ω * t))))
    (hlam : Tendsto lam atTop (𝓝 L)) (hL : 0 < L) (h0 : 0 < x₀ ^ 2 + y₀ ^ 2) :
    omegaLimitSet γ = {q | q.1 ^ 2 + q.2 ^ 2 = L ^ 2 * (x₀ ^ 2 + y₀ ^ 2)} := by
  apply Subset.antisymm
  · -- radial convergence: every limit point lies on the circle
    refine omegaLimitSet_subset_of_tendsto (g := fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      (by fun_prop) ?_
    have : Tendsto (fun t ↦ lam t ^ 2 * (x₀ ^ 2 + y₀ ^ 2)) atTop
        (𝓝 (L ^ 2 * (x₀ ^ 2 + y₀ ^ 2))) := (hlam.pow 2).mul_const _
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hγ t ht]
    simp only
    linear_combination (-(lam t ^ 2 * (x₀ ^ 2 + y₀ ^ 2))) * Real.cos_sq_add_sin_sq (ω * t)
  · -- uniform rotation: every point of the circle is a subsequential limit
    intro q hq
    simp only [mem_ofPred_eq] at hq
    set r₀ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2) with hr₀
    have hr₀pos : 0 < r₀ := Real.sqrt_pos.2 h0
    have hr₀sq : r₀ ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt h0.le
    obtain ⟨θ₀, hcθ, hsθ⟩ := Real.exists_cos_eq_and_sin_eq (a := x₀ / r₀) (b := y₀ / r₀)
      (by field_simp; linarith)
    set R := L * r₀ with hR
    have hRpos : 0 < R := mul_pos hL hr₀pos
    have hRsq : R ^ 2 = L ^ 2 * (x₀ ^ 2 + y₀ ^ 2) := by rw [hR, mul_pow, hr₀sq]
    obtain ⟨φ, hcφ, hsφ⟩ := Real.exists_cos_eq_and_sin_eq (a := q.1 / R) (b := q.2 / R)
      (by field_simp; linarith)
    obtain ⟨τ, hτ, hτcs⟩ := exists_tendsto_atTop_cos_sin_eq hω θ₀ φ
    refine ⟨τ, hτ, ?_⟩
    have hx₀ : x₀ = r₀ * Real.cos θ₀ := by rw [hcθ]; field_simp
    have hy₀ : y₀ = r₀ * Real.sin θ₀ := by rw [hsθ]; field_simp
    have hval : ∀ j, 0 ≤ τ j →
        γ (τ j) = (lam (τ j) * (r₀ * Real.cos φ), lam (τ j) * (r₀ * Real.sin φ)) := by
      intro j hj
      rw [hγ _ hj]
      obtain ⟨hc, hs⟩ := hτcs j
      rw [Real.cos_sub] at hc
      rw [Real.sin_sub] at hs
      rw [← hc, ← hs, hx₀, hy₀]
      ext <;> simp only <;> ring
    have hlim : Tendsto (fun j ↦ (lam (τ j) * (r₀ * Real.cos φ), lam (τ j) * (r₀ * Real.sin φ)))
        atTop (𝓝 (L * (r₀ * Real.cos φ), L * (r₀ * Real.sin φ))) :=
      ((hlam.comp hτ).mul_const _).prodMk_nhds ((hlam.comp hτ).mul_const _)
    have hqeq : q = (L * (r₀ * Real.cos φ), L * (r₀ * Real.sin φ)) := by
      ext
      · simp only; rw [hcφ, hR]; field_simp
      · simp only; rw [hsφ, hR]; field_simp
    rw [hqeq]
    refine hlim.congr' ?_
    filter_upwards [hτ.eventually_ge_atTop 0] with j hj
    exact (hval j hj).symm

end ODE
