import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Normal
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.PartitionOfUnity

/-!
# Transversal vector fields

On a bounded set `Ω` with `C¹` boundary in a finite-dimensional real inner product space there is
a smooth, compactly supported vector field `X` with `⟪X, ν⟫ ≥ 1` on `∂Ω`, `ν` the outward unit
normal. It is the input of the trace inequality with explicit constants
(`HasCkBoundary.integral_abs_rpow_le_of_transversal`, `Traces/ExplicitConstants.lean`).

## Main results

* `HasCkBoundary.exists_transversal_field`: the field `X`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d.
* `X = Σᵢ Mᵢ ψᵢ (-vᵢ)` for a smooth partition of unity `ψᵢ` subordinate to the half-size
  cylinders of a `C¹` atlas, the transversal directions `vᵢ` of the charts (which point into `Ω`)
  and `Mᵢ` bounding `‖Dgᵢ(π x) ∘ π - ℓᵢ‖` on the half-size cylinder: by the chart formula for the
  normal, `⟪-vᵢ, ν⟫ = 1 / ‖Dgᵢ(π x) ∘ π - ℓᵢ‖ ≥ 1 / Mᵢ` there.
-/

open Set Metric Bornology
open scoped RealInnerProductSpace ContDiff

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- On the half-size cylinder of a `C¹` chart, `⟪-v, ν⟫` is bounded below by a positive
constant. -/
private theorem GraphChart.exists_inner_neg_v_outwardNormal_ge
    (c : GraphChart (fun _ g ↦ ContDiff ℝ 1 g) Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ frontier Ω, x ∈ c.cylinder (c.r / 2) c.h →
      1 ≤ M * ⟪-c.v, outwardNormal Ω x⟫ := by
  set π := kerProjAlong c.ℓ c.hv
  have hg : ContDiff ℝ 1 c.g := c.mem_class
  obtain ⟨K, hK⟩ := (isCompact_closedBall (π c.center) (c.r / 2)).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨K * ‖(π : E →L[ℝ] LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))‖ + ‖c.ℓ‖ + 1, by
    have := (norm_nonneg _).trans (hK _ (mem_closedBall_self (by linarith [c.r_pos])))
    positivity, fun x hx hxc ↦ ?_⟩
  have hπx : π x ∈ closedBall (π c.center) (c.r / 2) := by
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    exact ((c.mem_cylinder.1 hxc).1).le
  have hxc' : x ∈ c.cylinder c.r c.h :=
    c.cylinder_mono (by linarith [c.r_pos]) le_rfl hxc
  set L := fderiv ℝ c.g (π x)
  have hL : HasFDerivAt c.g L (π x) := (hg.differentiable one_ne_zero _).hasFDerivAt
  have hψ : 0 < ‖L ∘L π - c.ℓ‖ := norm_pos_iff.2 (c.sub_ne_zero L)
  have hinner : ⟪-c.v, outwardNormal Ω x⟫ = 1 / ‖L ∘L π - c.ℓ‖ := by
    rw [inner_neg_left, c.inner_outwardNormal hx hxc' hL, c.apply_v_eq]
    ring
  rw [hinner, mul_one_div, one_le_div hψ]
  calc ‖L ∘L π - c.ℓ‖ ≤ ‖L ∘L π‖ + ‖c.ℓ‖ := norm_sub_le _ _
    _ ≤ ‖L‖ * ‖(π : E →L[ℝ] LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))‖ + ‖c.ℓ‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * ‖(π : E →L[ℝ] LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))‖ + ‖c.ℓ‖ := by
        gcongr
        exact hK _ hπx
    _ ≤ _ := by linarith

/-- A partition of unity turns functions `m i` into a compactly supported vector field
`X = ∑ᵢ ψᵢ mᵢ (-vᵢ)`, whose normal component at a frontier point is an average of the values
`m i x ⟪-vᵢ, ν x⟫`, taken over the charts whose half-size cylinder contains `x`. -/
private theorem GraphAtlas.exists_field {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
    (A : GraphAtlas R Ω) {k : ℕ∞} {m : A.ι → E → ℝ} (hm : ∀ i, ContDiff ℝ k (m i)) :
    ∃ X : E → E, ContDiff ℝ k X ∧ HasCompactSupport X ∧ ∀ x ∈ frontier Ω, ∃ t : A.ι → ℝ,
      (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      (∀ i, t i ≠ 0 → x ∈ (A.chart i).cylinder (A.r / 2) (A.h / 2)) ∧
      ⟪X x, outwardNormal Ω x⟫ = ∑ i, t i * (m i x * ⟪-(A.chart i).v, outwardNormal Ω x⟫) := by
  obtain ⟨ψ, hψ, hψc, hψ01, hsum, hnone, hsome⟩ := A.exists_smooth_partition isOpen_univ
    (subset_univ _)
  refine ⟨fun x ↦ ∑ i, (ψ (some i) x * m i x) • -(A.chart i).v,
    ContDiff.sum fun i _ ↦ (((hψ _).of_le (by exact_mod_cast le_top)).mul (hm i)).smul
      contDiff_const,
    HasCompactSupport.intro (isCompact_iUnion fun i ↦ hψc (some i)) fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ ?_,
    fun x hx ↦ ⟨fun i ↦ ψ (some i) x, fun i ↦ (hψ01 _ x).1, ?_,
      fun i hi ↦ (hsome i (subset_tsupport _ hi)).1, ?_⟩⟩
  · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (mem_iUnion.2 ⟨i, h'⟩), zero_mul, zero_smul]
  · rw [← hsum x (frontier_subset_closure hx), Fintype.sum_option,
      image_eq_zero_of_notMem_tsupport fun h' ↦ hx.2 (hnone h'), zero_add]
  · simp only [sum_inner, real_inner_smul_left, mul_assoc]

/-- **A transversal vector field**: on a bounded set with `C¹` boundary there is a smooth,
compactly supported vector field `X` with `1 ≤ ⟪X x, ν x⟫` at every frontier point. -/
theorem HasCkBoundary.exists_transversal_field (h : HasCkBoundary 1 Ω) (hb : IsBounded Ω) :
    ∃ X : E → E, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      ∀ x ∈ frontier Ω, 1 ≤ ⟪X x, outwardNormal Ω x⟫ := by
  obtain ⟨A⟩ := HasGraphBoundary.nonempty_graphAtlas h hb.isCompact_closure
  choose M hM0 hM using fun i ↦ (A.chart i).exists_inner_neg_v_outwardNormal_ge
  obtain ⟨X, hX, hXc, hXν⟩ := A.exists_field (k := ⊤) (m := fun i _ ↦ M i) fun _ ↦ contDiff_const
  refine ⟨X, hX, hXc, fun x hx ↦ ?_⟩
  obtain ⟨t, ht0, ht1, htx, htν⟩ := hXν x hx
  rw [htν, ← ht1]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_ne (t i) 0 with h0 | h0
  · simp [h0]
  exact le_mul_of_one_le_right (ht0 i) (hM i x hx ((A.chart i).cylinder_mono (by rw [A.chart_r])
    (by rw [A.chart_h]; linarith [A.h_pos]) (htx i h0)))

/-! ### Unit transversal fields on `C²` domains -/

/-- On the cylinder of a chart where `g` is differentiable, `⟪-v, ν⟫ = 1 / ‖Dg(π x) ∘ π - ℓ‖`. -/
private theorem GraphChart.inner_neg_v_outwardNormal {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop}
    (c : GraphChart R Ω) {x : E} (hx : x ∈ frontier Ω) (hxc : x ∈ c.cylinder c.r c.h)
    (hg : DifferentiableAt ℝ c.g (kerProjAlong c.ℓ c.hv x)) :
    ⟪-c.v, outwardNormal Ω x⟫ =
      1 / ‖fderiv ℝ c.g (kerProjAlong c.ℓ c.hv x) ∘L kerProjAlong c.ℓ c.hv - c.ℓ‖ := by
  rw [inner_neg_left, c.inner_outwardNormal hx hxc hg.hasFDerivAt, c.apply_v_eq]
  ring

/-- **A unit transversal vector field** on a bounded set with `C²` boundary: a compactly supported
vector field `α` of class `C¹` with `⟪α x, ν x⟫ = 1` at every frontier point. -/
theorem HasCkBoundary.exists_unit_transversal_field (h : HasCkBoundary 2 Ω) (hb : IsBounded Ω) :
    ∃ α : E → E, ContDiff ℝ 1 α ∧ HasCompactSupport α ∧
      ∀ x ∈ frontier Ω, ⟪α x, outwardNormal Ω x⟫ = 1 := by
  obtain ⟨A⟩ := HasGraphBoundary.nonempty_graphAtlas h hb.isCompact_closure
  have hg2 i : ContDiff ℝ 2 (A.chart i).g := by exact_mod_cast (A.chart i).mem_class
  -- the functions `‖Dgᵢ(πᵢ x) ∘ πᵢ - ℓᵢ‖` are of class `C¹`
  obtain ⟨X, hX, hXc, hXν⟩ := A.exists_field (k := 1) (m := fun i x ↦
    ‖fderiv ℝ (A.chart i).g (kerProjAlong (A.chart i).ℓ (A.chart i).hv x) ∘L
      kerProjAlong (A.chart i).ℓ (A.chart i).hv - (A.chart i).ℓ‖) fun i ↦ by
    have hF := ((((hg2 i).fderiv_right (m := 1) (by norm_num)).comp
      (kerProjAlong (A.chart i).ℓ (A.chart i).hv).contDiff).clm_comp
        (contDiff_const (c := kerProjAlong (A.chart i).ℓ (A.chart i).hv))).sub
          (contDiff_const (c := (A.chart i).ℓ))
    let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
    simpa only [Function.comp_def, LinearIsometryEquiv.norm_map, WithTop.coe_one] using
      (e.symm.contDiff.comp hF).norm ℝ fun x ↦
        e.symm.map_eq_zero_iff.not.2 ((A.chart i).sub_ne_zero _)
  refine ⟨X, hX, hXc, fun x hx ↦ ?_⟩
  obtain ⟨t, -, ht1, htx, htν⟩ := hXν x hx
  rw [htν, ← ht1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne (t i) 0 with h0 | h0
  · simp [h0]
  rw [(A.chart i).inner_neg_v_outwardNormal hx ((A.chart i).cylinder_mono
    (by rw [A.chart_r]; linarith [A.r_pos]) (by rw [A.chart_h]; linarith [A.h_pos]) (htx i h0))
    ((hg2 i).differentiable two_ne_zero _), mul_one_div_cancel
      (norm_ne_zero_iff.2 ((A.chart i).sub_ne_zero _)), mul_one]

end PDEResLib
