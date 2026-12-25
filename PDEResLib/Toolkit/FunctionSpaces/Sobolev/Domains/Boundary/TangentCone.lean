import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Normal
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-!
# The outward normal and the tangent cone of the frontier

The outward unit normal `n` of `Ω` at `x` (`IsOutwardNormal`) is orthogonal to the tangent cone
of `frontier Ω` at `x`. On a set with `C¹` boundary the tangent cone of the frontier at a frontier
point is exactly the hyperplane orthogonal to `outwardNormal Ω x`, and the outward normal is
characterised geometrically (as in the old layer's `IsOutwardNormalAt`): it is the unique unit
vector orthogonal to that tangent cone such that `x + t n` leaves `closure Ω` and `x - t n`
lies in `Ω` for small `t > 0`.

## Main results

* `IsOutwardNormal.inner_eq_zero_of_mem_tangentConeAt`: `⟪n, y⟫ = 0` for `y` tangent to
  `frontier Ω` at `x` (any set `Ω`).
* `HasCkBoundary.tangentConeAt_frontier`: on a `C¹` domain,
  `tangentConeAt ℝ (frontier Ω) x = {y | ⟪ν x, y⟫ = 0}`.
* `HasCkBoundary.eq_outwardNormal_iff`: the geometric characterisation of `outwardNormal Ω x`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3c (the tangent-cone clause
  of the old `IsOutwardNormalAt`).
* Orthogonality: a tangent vector `y` is a limit of `c k • d k` with `x + d k ∈ frontier Ω` and
  `‖c k‖ → ∞`; according to the sign of `c k`, the points `x + d k` approach `x` in directions
  near `y` or near `-y`, and by the locally uniform definition of `IsOutwardNormal` such points
  lie in `interior Ω` or outside `closure Ω` if `⟪y, n⟫ ≠ 0`.
* The reverse inclusion uses a chart: the derivative `h ↦ h + Dg h • v` of the graph map maps
  the (full) tangent cone of a ball onto the kernel of `Dg ∘ π - ℓ`, which is `ν⊥`
  (`HasFDerivWithinAt.mapsTo_tangent_cone`).
* Only `CompleteSpace E` is assumed for the `C¹` results (no finite dimension).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {x n : E}

/-! ### The normal is orthogonal to the tangent cone of the frontier -/

section Orthogonal

/-- Short steps from `x` in directions near `w`, with `⟪w, n⟫ ≠ 0`, avoid the frontier. -/
private theorem IsOutwardNormal.eventually_notMem_frontier (h : IsOutwardNormal Ω x n) {w : E}
    (hw : ⟪w, n⟫ ≠ 0) : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 w, x + p.1 • p.2 ∉ frontier Ω := by
  rcases hw.lt_or_gt with hw | hw
  · exact ((h.2 w).1 hw).mono fun _ hp hf => hf.2 hp
  · exact ((h.2 w).2 hw).mono fun _ hp hf => hp hf.1

/-- Points `x + tᵢ wᵢ` with `tᵢ → 0+`, `wᵢ → w₀`, `⟪w₀, n⟫ ≠ 0` are eventually off the
frontier. -/
private theorem IsOutwardNormal.false_of_tendsto (h : IsOutwardNormal Ω x n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {t : ι → ℝ} {w : ι → E} {w₀ : E} (ht : Tendsto t l (𝓝[>] 0))
    (hw : Tendsto w l (𝓝 w₀)) (hw₀ : ⟪w₀, n⟫ ≠ 0)
    (hmem : ∀ᶠ i in l, x + t i • w i ∈ frontier Ω) : False := by
  obtain ⟨i, hi⟩ := (((ht.prodMk hw).eventually (h.eventually_notMem_frontier hw₀)).and
    hmem).exists
  exact hi.1 hi.2

/-- **The outward normal is orthogonal to the tangent cone of the frontier**: if `n` is the
outward unit normal of `Ω` at `x`, then `⟪n, y⟫ = 0` for every `y` in the tangent cone of
`frontier Ω` at `x`. -/
theorem IsOutwardNormal.inner_eq_zero_of_mem_tangentConeAt (h : IsOutwardNormal Ω x n) {y : E}
    (hy : y ∈ tangentConeAt ℝ (frontier Ω) x) : ⟪n, y⟫ = 0 := by
  rw [real_inner_comm]
  by_contra hne
  obtain ⟨c, d, hc, hd, hcd⟩ := mem_tangentConeAt_iff_exists_seq_norm_tendsto_atTop.1 hy
  have hinv : Tendsto (fun k => (c k)⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (by simpa [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hc)
  have hc0 : ∀ᶠ k in atTop, c k ≠ 0 :=
    (hc.eventually (eventually_gt_atTop 0)).mono fun k hk => norm_pos_iff.1 hk
  have heq : ∀ᶠ k in atTop, x + (c k)⁻¹ • (c k • d k) ∈ frontier Ω :=
    (hd.and hc0).mono fun k hk => by rw [inv_smul_smul₀ hk.2]; exact hk.1
  by_cases hpos : ∃ᶠ k in atTop, 0 < c k
  · haveI := frequently_iff_neBot.1 hpos
    refine h.false_of_tendsto (l := atTop ⊓ 𝓟 {k | 0 < c k}) (t := fun k => (c k)⁻¹)
      (w := fun k => c k • d k) ?_ (hcd.mono_left inf_le_left) hne
      (heq.filter_mono inf_le_left)
    exact tendsto_nhdsWithin_iff.2 ⟨hinv.mono_left inf_le_left,
      eventually_inf_principal.2 (Eventually.of_forall fun k hk =>
        mem_Ioi.2 (inv_pos.2 (show 0 < c k from hk)))⟩
  · have hneg : ∀ᶠ k in atTop, c k < 0 :=
      ((not_frequently.1 hpos).and hc0).mono fun k hk => lt_of_le_of_ne (not_lt.1 hk.1) hk.2
    refine h.false_of_tendsto (t := fun k => -(c k)⁻¹) (w := fun k => -(c k • d k)) ?_ hcd.neg
      (by rwa [inner_neg_left, neg_ne_zero]) (heq.mono fun k hk => by rwa [neg_smul_neg])
    exact tendsto_nhdsWithin_iff.2 ⟨by simpa using hinv.neg,
      hneg.mono fun k hk => by simpa using hk⟩

end Orthogonal

/-! ### `C¹` domains: the tangent cone of the frontier is the tangent hyperplane -/

section Ck

variable [CompleteSpace E]

/-- **The tangent cone of a `C¹` boundary** is the hyperplane orthogonal to the outward normal:
`tangentConeAt ℝ (frontier Ω) x = {y | ⟪ν x, y⟫ = 0}` at every frontier point `x`. -/
theorem HasCkBoundary.tangentConeAt_frontier (h : HasCkBoundary 1 Ω) (hx : x ∈ frontier Ω) :
    tangentConeAt ℝ (frontier Ω) x = {y | ⟪outwardNormal Ω x, y⟫ = 0} := by
  refine Subset.antisymm (fun y hy =>
    (h.isOutwardNormal_outwardNormal le_rfl hx).inner_eq_zero_of_mem_tangentConeAt hy) ?_
  intro τ hτ
  obtain ⟨c, rfl, -⟩ := HasGraphBoundary.exists_chart h hx univ_mem
  set π := kerProjAlong c.ℓ c.hv
  set L := fderiv ℝ c.g (π c.center)
  have hgk : ContDiff ℝ 1 c.g := by exact_mod_cast c.mem_class
  have hgd : HasFDerivAt c.g L (π c.center) :=
    ((hgk.differentiable one_ne_zero) _).hasFDerivAt
  -- `τ` is tangent to the graph: `ψ τ = 0` with `ψ = L ∘ π - ℓ`
  have hψ : (L ∘L π - c.ℓ) τ = 0 := by
    have h1 := c.inner_outwardNormal hx (c.center_mem_cylinder c.r_pos c.h_pos) hgd τ
    rw [real_inner_comm, show ⟪outwardNormal Ω c.center, τ⟫ = 0 from hτ, eq_comm,
      div_eq_zero_iff] at h1
    exact h1.resolve_right (norm_ne_zero_iff.2 (c.sub_ne_zero L))
  have hτ' : ((LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight c.v) (π τ) = τ := by
    have h2 : L (π τ) = c.ℓ τ := by simpa [sub_eq_zero] using hψ
    simp only [_root_.add_apply, Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply,
      h2]
    exact coe_kerProjAlong_add_smul c.ℓ c.hv τ
  -- the graph map sends tangent vectors of the ball to tangent vectors of the frontier
  have hΦ : HasFDerivWithinAt (graphAlong c.ℓ c.v c.g)
      ((LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)).subtypeL + L.smulRight c.v)
      (ball (π c.center) c.r) (π c.center) :=
    ((LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ)).subtypeL.hasFDerivAt.add
      (hgd.smul_const c.v)).hasFDerivWithinAt
  have hmaps := hΦ.mapsTo_tangent_cone
  rw [tangentConeAt_of_mem_nhds (ball_mem_nhds _ c.r_pos)] at hmaps
  have hc : graphAlong c.ℓ c.v c.g (π c.center) = c.center := by
    rw [graphAlong_apply, c.graph_center]
    exact coe_kerProjAlong_add_smul c.ℓ c.hv c.center
  have := hmaps (mem_univ (π τ))
  rw [hc, hτ'] at this
  exact tangentConeAt_mono (c.image_ball_subset_frontier le_rfl c.h_pos le_rfl) this

/-- **Geometric characterisation of the outward normal of a `C¹` domain**: at a frontier point
`x`, a vector `n` is the outward normal `outwardNormal Ω x` if and only if it is a unit vector,
orthogonal to the tangent cone of `frontier Ω` at `x`, with `x + t n ∉ closure Ω` and
`x - t n ∈ Ω` for all small `t > 0`. -/
theorem HasCkBoundary.eq_outwardNormal_iff (h : HasCkBoundary 1 Ω) (hx : x ∈ frontier Ω) :
    n = outwardNormal Ω x ↔ ‖n‖ = 1 ∧ (∀ y ∈ tangentConeAt ℝ (frontier Ω) x, ⟪n, y⟫ = 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • n ∉ closure Ω) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • n ∈ Ω) := by
  have hν := h.isOutwardNormal_outwardNormal le_rfl hx
  set ν := outwardNormal Ω x
  have hν1 := hν.norm_eq_one
  constructor
  · rintro rfl
    refine ⟨hν1, fun y hy => hν.inner_eq_zero_of_mem_tangentConeAt hy,
      hν.eventually_notMem_closure (by rw [real_inner_self_eq_norm_sq, hν1]; norm_num), ?_⟩
    have hneg : ⟪-ν, ν⟫ < 0 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hν1]; norm_num
    exact (hν.eventually_mem_interior hneg).mono fun t ht => by
      rw [sub_eq_add_neg, ← smul_neg]; exact interior_subset ht
  · rintro ⟨hn, htan, hout, -⟩
    set a := ⟪n, ν⟫
    -- `n - a ν` is tangent, hence orthogonal to `n`, hence zero
    have hτ : n - a • ν ∈ tangentConeAt ℝ (frontier Ω) x := by
      rw [h.tangentConeAt_frontier hx]
      change ⟪ν, n - a • ν⟫ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν1, real_inner_comm]
      ring
    have h0 : n - a • ν = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      have h1 := htan _ hτ
      have h2 : ⟪ν, n - a • ν⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν1, real_inner_comm]
        ring
      rw [inner_sub_left, real_inner_smul_left, h1, h2]
      simp
    have hna : n = a • ν := sub_eq_zero.1 h0
    have ha : |a| = 1 := by
      have := congrArg norm hna
      rwa [norm_smul, hν1, hn, mul_one, Real.norm_eq_abs, eq_comm] at this
    -- the sign: `a < 0` would send `x + t n` into the interior
    have hapos : 0 ≤ a := by
      by_contra ha'
      have hlt : ⟪n, ν⟫ < 0 := lt_of_not_ge ha'
      obtain ⟨t, ht1, ht2⟩ := ((hν.eventually_mem_interior hlt).and hout).exists
      exact ht2 (interior_subset_closure ht1)
    rw [hna, show a = 1 by rwa [abs_of_nonneg hapos] at ha, one_smul]

end Ck

end PDEResLib
