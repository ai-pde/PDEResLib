import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Normal
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.PartitionOfUnity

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
    (c : GraphChart (fun _ g => ContDiff ℝ 1 g) Ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ frontier Ω, x ∈ c.cylinder (c.r / 2) c.h →
      1 ≤ M * ⟪-c.v, outwardNormal Ω x⟫ := by
  set π := kerProjAlong c.ℓ c.hv
  have hg : ContDiff ℝ 1 c.g := c.mem_class
  obtain ⟨K, hK⟩ := (isCompact_closedBall (π c.center) (c.r / 2)).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨K * ‖(π : E →L[ℝ] LinearMap.ker (c.ℓ : E →ₗ[ℝ] ℝ))‖ + ‖c.ℓ‖ + 1, by
    have := (norm_nonneg _).trans (hK _ (mem_closedBall_self (by linarith [c.r_pos])))
    positivity, fun x hx hxc => ?_⟩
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

/-- **A transversal vector field**: on a bounded set with `C¹` boundary there is a smooth,
compactly supported vector field `X` with `1 ≤ ⟪X x, ν x⟫` at every frontier point. -/
theorem HasCkBoundary.exists_transversal_field (h : HasCkBoundary 1 Ω) (hb : IsBounded Ω) :
    ∃ X : E → E, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      ∀ x ∈ frontier Ω, 1 ≤ ⟪X x, outwardNormal Ω x⟫ := by
  obtain ⟨A⟩ := HasGraphBoundary.nonempty_graphAtlas h hb.isCompact_closure
  obtain ⟨ψ, hψ, hψc, hψ01, hsum, hnone, hsome⟩ := A.exists_smooth_partition isOpen_univ
    (subset_univ _)
  choose M hM0 hM using fun i => (A.chart i).exists_inner_neg_v_outwardNormal_ge
  refine ⟨fun x => ∑ i, (M i * ψ (some i) x) • -(A.chart i).v,
    ContDiff.sum fun i _ => (contDiff_const.mul (hψ _)).smul contDiff_const,
    HasCompactSupport.intro (isCompact_iUnion fun i => hψc (some i)) fun x hx => ?_,
    fun x hx => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h' => hx (mem_iUnion.2 ⟨i, h'⟩), mul_zero,
      zero_smul]
  have hnone0 : ψ none x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => hx.2 (hnone h')
  have hs := hsum x (frontier_subset_closure hx)
  rw [Fintype.sum_option, hnone0, zero_add] at hs
  rw [sum_inner, ← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_left]
  by_cases h0 : ψ (some i) x = 0
  · simp [h0]
  have hxc := (hsome i (subset_tsupport _ h0)).1
  have hxc' : x ∈ (A.chart i).cylinder ((A.chart i).r / 2) (A.chart i).h := by
    rw [A.chart_r, A.chart_h]
    exact (A.chart i).cylinder_mono le_rfl (by linarith [A.h_pos]) hxc
  have h1 := hM i x hx hxc'
  have h2 := (hψ01 (some i) x).1
  nlinarith

/-! ### Unit transversal fields on `C²` domains -/

omit [FiniteDimensional ℝ E] in
/-- The norm of a linear functional in an orthonormal basis: `‖L‖ = √(Σⱼ (L bⱼ)²)`. -/
private theorem norm_eq_sqrt_sum_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    [CompleteSpace E] (L : E →L[ℝ] ℝ) : ‖L‖ = √(∑ j, L (b j) ^ 2) := by
  rw [← (InnerProductSpace.toDual ℝ E).symm.norm_map L, eq_comm, Real.sqrt_eq_iff_mul_self_eq
    (Finset.sum_nonneg fun j _ => sq_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_mul_norm,
    ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ⟪(InnerProductSpace.toDual ℝ E).symm L, b j⟫ = L (b j) :=
    InnerProductSpace.toDual_symm_apply
  rw [e, real_inner_comm, e, sq]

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
  obtain ⟨ψ, hψ, hψc, -, hsum, hnone, hsome⟩ := A.exists_smooth_partition isOpen_univ
    (subset_univ _)
  set b := stdOrthonormalBasis ℝ E
  -- `N i x = ‖Dgᵢ(πᵢ x) ∘ πᵢ - ℓᵢ‖`, of class `C¹`
  set N : A.ι → E → ℝ := fun i x =>
    √(∑ j, (fderiv ℝ (A.chart i).g (kerProjAlong (A.chart i).ℓ (A.chart i).hv x)
      (kerProjAlong (A.chart i).ℓ (A.chart i).hv (b j)) - (A.chart i).ℓ (b j)) ^ 2)
  have hN : ∀ i x, N i x = ‖fderiv ℝ (A.chart i).g (kerProjAlong (A.chart i).ℓ (A.chart i).hv x)
      ∘L kerProjAlong (A.chart i).ℓ (A.chart i).hv - (A.chart i).ℓ‖ :=
    fun i x => by rw [norm_eq_sqrt_sum_sq b]; rfl
  have hg2 : ∀ i, ContDiff ℝ 2 (A.chart i).g := fun i => by exact_mod_cast (A.chart i).mem_class
  have hNC : ∀ i, ContDiff ℝ 1 (N i) := fun i => by
    refine ContDiff.sqrt (ContDiff.sum fun j _ => ?_) fun x => ?_
    · exact ((((hg2 i).fderiv_right (m := 1) (by norm_num)).comp
        (kerProjAlong (A.chart i).ℓ (A.chart i).hv).contDiff).clm_apply
        contDiff_const |>.sub contDiff_const).pow 2
    · have h0 := norm_pos_iff.2 ((A.chart i).sub_ne_zero (fderiv ℝ (A.chart i).g
        (kerProjAlong (A.chart i).ℓ (A.chart i).hv x)))
      rw [norm_eq_sqrt_sum_sq b, Real.sqrt_pos] at h0
      exact h0.ne'
  refine ⟨fun x => ∑ i, (ψ (some i) x * N i x) • -(A.chart i).v,
    ContDiff.sum fun i _ => (((hψ _).of_le (by exact_mod_cast le_top)).mul (hNC i)).smul
      contDiff_const,
    HasCompactSupport.intro (isCompact_iUnion fun i => hψc (some i)) fun x hx => ?_,
    fun x hx => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h' => hx (mem_iUnion.2 ⟨i, h'⟩), zero_mul,
      zero_smul]
  have hnone0 : ψ none x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => hx.2 (hnone h')
  have hs := hsum x (frontier_subset_closure hx)
  rw [Fintype.sum_option, hnone0, zero_add] at hs
  rw [sum_inner, ← hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  by_cases h0 : ψ (some i) x = 0
  · simp [h0]
  have hxc := (hsome i (subset_tsupport _ h0)).1
  have hxc' : x ∈ (A.chart i).cylinder (A.chart i).r (A.chart i).h := by
    rw [A.chart_r, A.chart_h]
    exact (A.chart i).cylinder_mono (by linarith [A.r_pos]) (by linarith [A.h_pos]) hxc
  rw [(A.chart i).inner_neg_v_outwardNormal hx hxc'
    (((hg2 i).differentiable (by norm_num)) _), hN]
  have hpos := norm_pos_iff.2 ((A.chart i).sub_ne_zero (fderiv ℝ (A.chart i).g
    (kerProjAlong (A.chart i).ℓ (A.chart i).hv x)))
  field_simp

end PDEResLib
