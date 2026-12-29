import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Examples.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Examples of Lipschitz and smooth domains

## Main results

* Locality and gluing: `IsLocalSupergraph.of_inter_eq` (only `Ω` near the point matters) and
  `HasGraphBoundary.inter` (intersections of sets with disjoint frontiers). Corollaries:
  removing a ball, `HasLipschitzBoundary.diff_closedBall`, `HasCkBoundary.diff_closedBall` and
  the `diff_ball` versions.
* Half-spaces: `{c < ℓ x}`, `{c ≤ ℓ x}`, `{ℓ x < c}` and `{ℓ x ≤ c}` have `C^k` boundary for
  every `k` (the graph function is constant), e.g. `hasCkBoundary_setOf_lt_apply`, and hence
  Lipschitz boundary.
* Balls in a normed space: `hasLipschitzBoundary_ball`, `hasLipschitzBoundary_closedBall` and
  the exterior domains `hasLipschitzBoundary_compl_ball`, `hasLipschitzBoundary_compl_closedBall`.
* Euclidean balls (inner-product space): `hasCkBoundary_ball`, `hasCkBoundary_closedBall`,
  `hasCkBoundary_compl_ball`, `hasCkBoundary_compl_closedBall`, for every `k : ℕ∞`, in
  particular `HasCkBoundary ⊤` (`C^∞`). Near a sphere point the graph function is
  `y ↦ -√(r² - ‖y‖²)` over the tangent hyperplane, made global by a smooth modification of the
  square root away from the base point.
* Boxes in `ι → ℝ` (sup norm): `hasLipschitzBoundary_pi_Ioo`, `hasLipschitzBoundary_Icc`, and in
  coordinates given by a continuous linear map `e : E →L[ℝ] (ι → ℝ)`:
  `hasLipschitzBoundary_preimage_pi_Ioo`, `hasLipschitzBoundary_preimage_Icc`.

## Implementation notes

* `HasCkBoundary` takes `k : ℕ∞`, so `⊤` means `C^∞`. There is no analytic class: a graph
  function analytic on the whole hyperplane cannot describe the boundary of a ball.
-/

open Set Metric
open scoped ContDiff RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Locality and intersections -/

section Locality

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω Ω' W : Set E} {x₀ : E}

/-- **Locality.** Being a local supergraph at `x₀` only depends on the set near `x₀`: if
`Ω ∩ W = Ω' ∩ W` for an open `W ∋ x₀`, a local supergraph `Ω` gives one `Ω'`, with the same graph
data on a smaller neighbourhood. -/
theorem IsLocalSupergraph.of_inter_eq (hW : IsOpen W) (hx₀ : x₀ ∈ W) (hΩ : Ω ∩ W = Ω' ∩ W)
    (h : IsLocalSupergraph R Ω x₀) : IsLocalSupergraph R Ω' x₀ := by
  obtain ⟨ℓ, v, hv, g, U, hg, hgR, hU, hx₀U, hsub, hsup⟩ := h
  refine ⟨ℓ, v, hv, g, U ∩ W, hg, hgR, hU.inter hW, ⟨hx₀U, hx₀⟩,
    fun x ⟨⟨hxU, hxW⟩, hx⟩ ↦ ?_, fun x ⟨hxΩ, hxU, hxW⟩ ↦ ?_⟩
  · exact (hΩ.subset ⟨hsub ⟨hxU, hx⟩, hxW⟩).1
  · exact hsup ⟨(hΩ.superset ⟨hxΩ, hxW⟩).1, hxU⟩

/-- **Intersections.** If `Ω₁` and `Ω₂` have graph boundaries of class `R` with disjoint
frontiers, then so does `Ω₁ ∩ Ω₂`: near a frontier point of one set, the other set is a
neighbourhood. -/
theorem HasGraphBoundary.inter {Ω₁ Ω₂ : Set E} (h₁ : HasGraphBoundary R Ω₁)
    (h₂ : HasGraphBoundary R Ω₂) (hd : Disjoint (frontier Ω₁) (frontier Ω₂)) :
    HasGraphBoundary R (Ω₁ ∩ Ω₂) := by
  -- a point of `closure s` outside `frontier s` is interior
  have hint : ∀ {s : Set E} {x : E}, x ∈ _root_.closure s → x ∉ frontier s →
      x ∈ _root_.interior s :=
    fun hc hf ↦ by_contra fun hi ↦ hf ⟨hc, hi⟩
  intro x₀ hx₀
  rcases frontier_inter_subset Ω₁ Ω₂ hx₀ with ⟨hf₁, hc₂⟩ | ⟨hc₁, hf₂⟩
  · have hi := hint hc₂ (hd.notMem_of_mem_left hf₁)
    refine (h₁ x₀ hf₁).of_inter_eq isOpen_interior hi ?_
    rw [inter_assoc, inter_eq_right.2 interior_subset]
  · have hi := hint hc₁ (hd.notMem_of_mem_right hf₂)
    refine (h₂ x₀ hf₂).of_inter_eq isOpen_interior hi ?_
    rw [inter_comm Ω₁, inter_assoc, inter_eq_right.2 interior_subset]

end Locality

/-! ### Half-spaces -/

section HalfSpace

/-- A set squeezed between `{c < ℓ x}` and `{c ≤ ℓ x}`, with `ℓ ≠ 0`, has `C^k` boundary for
every `k`: the graph function is the constant `c`. -/
private theorem hasCkBoundary_of_subset_of_subset {Ω : Set E} {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {c : ℝ} (h₁ : {x | c < ℓ x} ⊆ Ω) (h₂ : Ω ⊆ {x | c ≤ ℓ x}) (k : ℕ∞) :
    HasCkBoundary k Ω := by
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  have hv : ℓ ((ℓ u)⁻¹ • u) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  intro x₀ _
  exact ⟨ℓ, _, hv, fun _ ↦ c, univ, continuous_const, contDiff_const, isOpen_univ, mem_univ _,
    fun x hx ↦ h₁ hx.2, fun x hx ↦ h₂ hx.1⟩

/-- Sets squeezed between `{c < ℓ x}` and `{c ≤ ℓ x}`, also for `ℓ = 0`, when they are one of
these two. -/
private theorem hasCkBoundary_setOf_apply (ℓ : E →L[ℝ] ℝ) (c : ℝ) (k : ℕ∞)
    {Ω : Set E} (hΩ : Ω = {x | c < ℓ x} ∨ Ω = {x | c ≤ ℓ x}) : HasCkBoundary k Ω := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    refine hasGraphBoundary_of_isClopen ?_
    rcases hΩ with rfl | rfl
    · by_cases hc : c < 0 <;> simp [hc, isClopen_univ, isClopen_empty]
    · by_cases hc : c ≤ 0 <;> simp [hc, isClopen_univ, isClopen_empty]
  · rcases hΩ with rfl | rfl
    · exact hasCkBoundary_of_subset_of_subset hℓ (fun _ hx ↦ hx)
        (fun x hx ↦ show c ≤ ℓ x from le_of_lt hx) k
    · exact hasCkBoundary_of_subset_of_subset hℓ (fun x hx ↦ show c ≤ ℓ x from le_of_lt hx)
        (fun _ hx ↦ hx) k

/-- The open half-space `{c < ℓ x}` has `C^k` boundary for every `k`. -/
theorem hasCkBoundary_setOf_lt_apply (ℓ : E →L[ℝ] ℝ) (c : ℝ) (k : ℕ∞) :
    HasCkBoundary k {x | c < ℓ x} :=
  hasCkBoundary_setOf_apply ℓ c k (Or.inl rfl)

/-- The closed half-space `{c ≤ ℓ x}` has `C^k` boundary for every `k`. -/
theorem hasCkBoundary_setOf_le_apply (ℓ : E →L[ℝ] ℝ) (c : ℝ) (k : ℕ∞) :
    HasCkBoundary k {x | c ≤ ℓ x} :=
  hasCkBoundary_setOf_apply ℓ c k (Or.inr rfl)

/-- The open half-space `{ℓ x < c}` has `C^k` boundary for every `k`. -/
theorem hasCkBoundary_setOf_apply_lt (ℓ : E →L[ℝ] ℝ) (c : ℝ) (k : ℕ∞) :
    HasCkBoundary k {x | ℓ x < c} := by
  have : {x | ℓ x < c} = {x | c ≤ ℓ x}ᶜ := by ext; simp
  rw [this]
  exact (hasCkBoundary_setOf_le_apply ℓ c k).compl

/-- The closed half-space `{ℓ x ≤ c}` has `C^k` boundary for every `k`. -/
theorem hasCkBoundary_setOf_apply_le (ℓ : E →L[ℝ] ℝ) (c : ℝ) (k : ℕ∞) :
    HasCkBoundary k {x | ℓ x ≤ c} := by
  have : {x | ℓ x ≤ c} = {x | c < ℓ x}ᶜ := by ext; simp
  rw [this]
  exact (hasCkBoundary_setOf_lt_apply ℓ c k).compl

/-- The open half-space `{c < ℓ x}` has Lipschitz boundary. -/
theorem hasLipschitzBoundary_setOf_lt_apply (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    HasLipschitzBoundary {x | c < ℓ x} :=
  (hasCkBoundary_setOf_lt_apply ℓ c 1).hasLipschitzBoundary le_rfl

/-- The closed half-space `{c ≤ ℓ x}` has Lipschitz boundary. -/
theorem hasLipschitzBoundary_setOf_le_apply (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    HasLipschitzBoundary {x | c ≤ ℓ x} :=
  (hasCkBoundary_setOf_le_apply ℓ c 1).hasLipschitzBoundary le_rfl

/-- The open half-space `{ℓ x < c}` has Lipschitz boundary. -/
theorem hasLipschitzBoundary_setOf_apply_lt (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    HasLipschitzBoundary {x | ℓ x < c} :=
  (hasCkBoundary_setOf_apply_lt ℓ c 1).hasLipschitzBoundary le_rfl

/-- The closed half-space `{ℓ x ≤ c}` has Lipschitz boundary. -/
theorem hasLipschitzBoundary_setOf_apply_le (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    HasLipschitzBoundary {x | ℓ x ≤ c} :=
  (hasCkBoundary_setOf_apply_le ℓ c 1).hasLipschitzBoundary le_rfl

end HalfSpace

/-! ### Balls in a normed space -/

section NormedBall

/-- **Balls have Lipschitz boundary**, in every real normed space and for every norm. -/
theorem hasLipschitzBoundary_ball (c : E) (r : ℝ) : HasLipschitzBoundary (ball c r) :=
  Convex.hasLipschitzBoundary_of_isOpen (convex_ball c r) isOpen_ball

/-- **Closed balls have Lipschitz boundary** (`r ≠ 0`; for `r = 0` this is a point). -/
theorem hasLipschitzBoundary_closedBall (c : E) {r : ℝ} (hr : r ≠ 0) :
    HasLipschitzBoundary (closedBall c r) := by
  rw [← closure_ball c hr]
  exact HasGraphBoundary.closure (hasLipschitzBoundary_ball c r)

/-- **Exterior domains**: the complement of a ball has Lipschitz boundary. -/
theorem hasLipschitzBoundary_compl_ball (c : E) (r : ℝ) :
    HasLipschitzBoundary (ball c r)ᶜ :=
  (hasLipschitzBoundary_ball c r).compl

/-- **Exterior domains**: the complement of a closed ball (`r ≠ 0`) has Lipschitz boundary. -/
theorem hasLipschitzBoundary_compl_closedBall (c : E) {r : ℝ} (hr : r ≠ 0) :
    HasLipschitzBoundary (closedBall c r)ᶜ :=
  (hasLipschitzBoundary_closedBall c hr).compl

/-- Removing a closed ball whose sphere avoids the frontier preserves a Lipschitz boundary. -/
theorem HasLipschitzBoundary.diff_closedBall {Ω : Set E} (h : HasLipschitzBoundary Ω) (c : E)
    {r : ℝ} (hr : r ≠ 0) (hd : Disjoint (frontier Ω) (sphere c r)) :
    HasLipschitzBoundary (Ω \ closedBall c r) := by
  rw [sdiff_eq]
  exact HasGraphBoundary.inter h (hasLipschitzBoundary_compl_closedBall c hr)
    (by rwa [frontier_compl, frontier_closedBall c hr])

/-- Removing an open ball whose sphere avoids the frontier preserves a Lipschitz boundary. -/
theorem HasLipschitzBoundary.diff_ball {Ω : Set E} (h : HasLipschitzBoundary Ω) (c : E)
    {r : ℝ} (hr : r ≠ 0) (hd : Disjoint (frontier Ω) (sphere c r)) :
    HasLipschitzBoundary (Ω \ ball c r) := by
  rw [sdiff_eq]
  exact HasGraphBoundary.inter h (hasLipschitzBoundary_compl_ball c r)
    (by rwa [frontier_compl, frontier_ball c hr])

end NormedBall

/-! ### Boxes -/

section Box

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **Open boxes have Lipschitz boundary**, in coordinates given by any continuous linear map
`e : E →L[ℝ] (ι → ℝ)`. -/
theorem hasLipschitzBoundary_preimage_pi_Ioo [Finite ι] (e : E →L[ℝ] (ι → ℝ)) (a b : ι → ℝ) :
    HasLipschitzBoundary (e ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i)) := by
  have := Fintype.ofFinite ι
  exact Convex.hasLipschitzBoundary_of_isOpen
      ((convex_pi fun i _ ↦ convex_Ioo (a i) (b i)).linear_preimage (e : E →ₗ[ℝ] ι → ℝ))
      ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous)

/-- **Open boxes have Lipschitz boundary.** -/
theorem hasLipschitzBoundary_pi_Ioo (a b : ι → ℝ) :
    HasLipschitzBoundary (univ.pi fun i ↦ Ioo (a i) (b i)) :=
  hasLipschitzBoundary_preimage_pi_Ioo (ContinuousLinearMap.id ℝ (ι → ℝ)) a b

/-- **Closed boxes have Lipschitz boundary** (nondegenerate: `a i < b i` for all `i`). -/
theorem hasLipschitzBoundary_Icc {a b : ι → ℝ} (h : ∀ i, a i < b i) :
    HasLipschitzBoundary (Icc a b) := by
  refine Convex.hasLipschitzBoundary (convex_Icc a b) ⟨fun i ↦ (a i + b i) / 2, ?_⟩
  refine interior_maximal (t := univ.pi fun i ↦ Ioo (a i) (b i)) (fun x hx ↦ mem_Icc.2
    ⟨fun i ↦ (hx i (mem_univ i)).1.le, fun i ↦ (hx i (mem_univ i)).2.le⟩)
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
    fun i _ ↦ ⟨by linarith [h i], by linarith [h i]⟩

omit [Fintype ι] in
/-- **Closed boxes have Lipschitz boundary**, in coordinates given by any continuous linear
equivalence `e : E ≃L[ℝ] (ι → ℝ)`. -/
theorem hasLipschitzBoundary_preimage_Icc [Finite ι] (e : E ≃L[ℝ] (ι → ℝ)) {a b : ι → ℝ}
    (h : ∀ i, a i < b i) : HasLipschitzBoundary (e ⁻¹' Icc a b) := by
  have := Fintype.ofFinite ι
  rw [← e.image_symm_eq_preimage]
  exact (hasLipschitzBoundary_Icc h).image_continuousLinearEquiv e.symm

end Box

/-! ### Euclidean balls -/

section EuclideanBall

/-- A smooth function on `ℝ` equal to `√s` for `s ≥ a > 0`: the square root of
`s₀ + (s - s₀) τ((s - s₀) / s₀)`, `s₀ = a / 2`, where `τ` is a smooth transition. -/
private theorem exists_contDiff_eq_sqrt {a : ℝ} (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ s, a ≤ s → φ s = √s := by
  set s₀ := a / 2 with hs₀_def
  have hs₀ : 0 < s₀ := half_pos ha
  set h : ℝ → ℝ := fun s ↦ s₀ + (s - s₀) * Real.smoothTransition ((s - s₀) / s₀)
  have hpos : ∀ s, 0 < h s := fun s ↦ by
    rcases le_or_gt s s₀ with hs | hs
    · rw [show h s = s₀ by simp [h, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hs₀.le)]]
      exact hs₀
    · exact add_pos_of_pos_of_nonneg hs₀
        (mul_nonneg (sub_pos.2 hs).le (Real.smoothTransition.nonneg _))
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  refine ⟨fun s ↦ √(h s), hh.sqrt fun s ↦ (hpos s).ne', fun s hs ↦ ?_⟩
  have h1 : 1 ≤ (s - s₀) / s₀ := by rw [le_div_iff₀ hs₀]; linarith
  simp only [h, Real.smoothTransition.one_of_one_le h1, mul_one, add_sub_cancel]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Balls centred at `0` have `C^∞` boundary. -/
private theorem hasCkBoundary_ball_zero (r : ℝ) : HasCkBoundary ⊤ (ball (0 : F) r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact hasGraphBoundary_empty
  obtain ⟨φ, hφ, hφeq⟩ := exists_contDiff_eq_sqrt (a := r ^ 2 / 2) (by positivity)
  intro z hz
  rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
  -- the inward unit normal `ν = -z / r`, with `ℓ = ⟪ν, ·⟫` and `v = ν`
  set ν : F := -(r⁻¹ • z) with hν_def
  have hνν : ⟪ν, ν⟫ = 1 := by
    rw [hν_def, inner_neg_neg, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hz]
    field_simp
  set ℓ : F →L[ℝ] ℝ := innerSL ℝ ν with hℓ_def
  have hℓ : ∀ x, ℓ x = ⟪ν, x⟫ := fun x ↦ innerSL_apply_apply ℝ ν x
  have hv : ℓ ν = 1 := by rw [hℓ, hνν]
  set π := kerProjAlong ℓ hv with hπ_def
  -- Pythagoras: `‖x‖² = ‖π x‖² + (ℓ x)²`
  have hpyth : ∀ x, ‖x‖ ^ 2 = ‖π x‖ ^ 2 + ℓ x ^ 2 := fun x ↦ by
    have hx := coe_kerProjAlong_add_smul ℓ hv x
    have h0 : ⟪(π x : F), ν⟫ = 0 := by
      rw [real_inner_comm, ← hℓ]
      exact apply_coe_kerProjAlong ℓ hv x
    have hn : ‖ℓ x • ν‖ ^ 2 = ℓ x ^ 2 := by
      rw [norm_smul, mul_pow, ← real_inner_self_eq_norm_sq ν, hνν, Real.norm_eq_abs, sq_abs,
        mul_one]
    conv_lhs => rw [← hx]
    rw [norm_add_sq_real, real_inner_smul_right, h0, mul_zero, mul_zero, add_zero, hn,
      ← Submodule.norm_coe]
  have hℓz : ℓ z = -r := by
    rw [hℓ, hν_def, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz]
    field_simp
  have hπz : π z = 0 := by
    ext1
    rw [hπ_def, coe_kerProjAlong, hℓz, hν_def, smul_neg, neg_smul, neg_neg, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul, sub_self, ZeroMemClass.coe_zero]
  -- the graph function `y ↦ -√(r² - ‖y‖²)` near `0`, made global
  refine ⟨ℓ, ν, hv, fun y ↦ -φ (r ^ 2 - ‖y‖ ^ 2), {x | ℓ x < 0} ∩ π ⁻¹' ball 0 (r / 2),
    (hφ.continuous.comp (continuous_const.sub (continuous_norm.pow 2))).neg,
    (hφ.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).neg,
    (isOpen_lt ℓ.continuous continuous_const).inter (isOpen_ball.preimage π.continuous),
    ⟨by simp only [mem_ofPred_eq, hℓz]; linarith, by
      rw [mem_preimage, hπz]; exact mem_ball_self (half_pos hr)⟩, ?_, ?_⟩
  all_goals
    have key : ∀ x ∈ {x | ℓ x < 0} ∩ π ⁻¹' ball 0 (r / 2),
        φ (r ^ 2 - ‖π x‖ ^ 2) = √(r ^ 2 - ‖π x‖ ^ 2) := fun x ⟨_, hxB⟩ ↦ by
      refine hφeq _ ?_
      have h1 : ‖π x‖ < r / 2 := mem_ball_zero_iff.1 hxB
      nlinarith [norm_nonneg (π x)]
  · rintro x ⟨hxU, hx⟩
    change -φ (r ^ 2 - ‖π x‖ ^ 2) < ℓ x at hx
    rw [key x hxU] at hx
    have hlt : -ℓ x < √(r ^ 2 - ‖π x‖ ^ 2) := by linarith
    rw [Real.lt_sqrt (by linarith [hxU.1.out])] at hlt
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) hr.le, hpyth]
    nlinarith
  · rintro x ⟨hxΩ, hxU⟩
    change -φ (r ^ 2 - ‖π x‖ ^ 2) ≤ ℓ x
    rw [key x hxU]
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) hr.le, hpyth] at hxΩ
    have : -ℓ x < √(r ^ 2 - ‖π x‖ ^ 2) :=
      (Real.lt_sqrt (by linarith [hxU.1.out])).2 (by nlinarith)
    linarith

/-- **Euclidean balls have `C^∞` boundary**: `HasCkBoundary k (ball c r)` for every `k : ℕ∞`,
in every real inner-product space. -/
theorem hasCkBoundary_ball (c : F) (r : ℝ) (k : ℕ∞) : HasCkBoundary k (ball c r) := by
  have : ball c r = (· + c) '' ball (0 : F) r := by
    ext x
    simp [Set.image_add_right, mem_ball, dist_eq_norm, sub_eq_add_neg]
  rw [this]
  exact ((hasCkBoundary_ball_zero r).mono le_top).image_add_right c

/-- **Closed Euclidean balls have `C^∞` boundary** (`r ≠ 0`). -/
theorem hasCkBoundary_closedBall (c : F) {r : ℝ} (hr : r ≠ 0) (k : ℕ∞) :
    HasCkBoundary k (closedBall c r) := by
  rw [← closure_ball c hr]
  exact HasGraphBoundary.closure (hasCkBoundary_ball c r k)

/-- **Exterior domains**: the complement of a Euclidean ball has `C^∞` boundary. -/
theorem hasCkBoundary_compl_ball (c : F) (r : ℝ) (k : ℕ∞) : HasCkBoundary k (ball c r)ᶜ :=
  (hasCkBoundary_ball c r k).compl

/-- **Exterior domains**: the complement of a closed Euclidean ball (`r ≠ 0`) has `C^∞`
boundary. -/
theorem hasCkBoundary_compl_closedBall (c : F) {r : ℝ} (hr : r ≠ 0) (k : ℕ∞) :
    HasCkBoundary k (closedBall c r)ᶜ :=
  (hasCkBoundary_closedBall c hr k).compl

/-- Removing a closed Euclidean ball whose sphere avoids the frontier preserves a `C^k`
boundary (`k ≤ ∞`). -/
theorem HasCkBoundary.diff_closedBall {k : ℕ∞} {Ω : Set F} (h : HasCkBoundary k Ω) (c : F)
    {r : ℝ} (hr : r ≠ 0) (hd : Disjoint (frontier Ω) (sphere c r)) :
    HasCkBoundary k (Ω \ closedBall c r) := by
  rw [sdiff_eq]
  exact HasGraphBoundary.inter h (hasCkBoundary_compl_closedBall c hr k)
    (by rwa [frontier_compl, frontier_closedBall c hr])

/-- Removing an open Euclidean ball whose sphere avoids the frontier preserves a `C^k`
boundary (`k ≤ ∞`). -/
theorem HasCkBoundary.diff_ball {k : ℕ∞} {Ω : Set F} (h : HasCkBoundary k Ω) (c : F)
    {r : ℝ} (hr : r ≠ 0) (hd : Disjoint (frontier Ω) (sphere c r)) :
    HasCkBoundary k (Ω \ ball c r) := by
  rw [sdiff_eq]
  exact HasGraphBoundary.inter h (hasCkBoundary_compl_ball c r k)
    (by rwa [frontier_compl, frontier_ball c hr])

end EuclideanBall

end PDEResLib
