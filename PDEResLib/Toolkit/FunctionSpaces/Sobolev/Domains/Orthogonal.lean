import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The orthogonal form of graph boundaries

In a real inner-product space, the oblique graphs of `IsLocalSupergraph` (over `ker ℓ`, along
`v` with `ℓ v = 1`) can always be taken orthogonal: over the hyperplane `(ℝ ∙ ν)ᗮ` along a unit
normal `ν`, with `ℓ = ⟪·, ν⟫` and the orthogonal projection onto `(ℝ ∙ ν)ᗮ`. The direction does
not change: `ν = v / ‖v‖`, and the new graph function is
`g̃ y = ‖v‖ (g (π y) - ℓ y)` on `(ℝ ∙ ν)ᗮ`, which keeps the class (Lipschitz, `C^k`).

## Main results

* `ker_innerSL_eq`: `ker ⟪ν, ·⟫ = (ℝ ∙ ν)ᗮ`.
* `coe_orthogonalProjectionOnto_orthogonal_singleton`: for `‖ν‖ = 1`, the orthogonal
  projection onto `(ℝ ∙ ν)ᗮ` is `x ↦ x - ⟪x, ν⟫ • ν`.
* `coe_kerProjAlong_innerSL`: the projection along `ν` onto `ker ⟪ν, ·⟫` is that orthogonal
  projection.
* `isLocalSupergraph_iff_orthogonal`, `hasGraphBoundary_iff_orthogonal`: the orthogonal form,
  for classes stable under `g ↦ c (g ∘ φ - f)` (`c > 0`, `φ`, `f` continuous linear).
* `hasLipschitzBoundary_iff_orthogonal`, `hasCkBoundary_iff_orthogonal`: the Lipschitz and `C^k`
  cases.
-/

open Set
open scoped RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kernel of `⟪ν, ·⟫` is the orthogonal complement of `ℝ ∙ ν`. -/
theorem ker_innerSL_eq (ν : E) :
    LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) = (ℝ ∙ ν)ᗮ := by
  ext x
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- For a unit vector `ν`, the orthogonal projection onto `(ℝ ∙ ν)ᗮ` is `x ↦ x - ⟪x, ν⟫ • ν`. -/
theorem coe_orthogonalProjectionOnto_orthogonal_singleton {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x : E) = x - ⟪x, ν⟫ • ν := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hν, real_inner_comm]

/-- For a unit vector `ν`, the projection along `ν` onto `ker ⟪ν, ·⟫` is the orthogonal
projection onto `(ℝ ∙ ν)ᗮ`. -/
theorem coe_kerProjAlong_innerSL {ν : E} (hν : innerSL ℝ ν ν = 1) (x : E) :
    (kerProjAlong (innerSL ℝ ν) hν x : E) = ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x : E) := by
  have h1 : ‖ν‖ = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hν
    nlinarith [norm_nonneg ν]
  rw [coe_orthogonalProjectionOnto_orthogonal_singleton h1, coe_kerProjAlong,
    innerSL_apply_apply, real_inner_comm]

variable {R : ∀ H : Submodule ℝ E, (H → ℝ) → Prop} {Ω : Set E} {x₀ : E}

/-- **Orthogonal form of a local supergraph.** In an inner-product space, `Ω` is a local
supergraph of class `R` at `x₀` if and only if, for some unit vector `ν`, it is the region above
the graph of a function of class `R` over `(ℝ ∙ ν)ᗮ`, in the direction `ν`. The class must be
stable under `g ↦ c (g ∘ φ - f)` with `c > 0` and continuous linear `φ`, `f` on hyperplanes. -/
theorem isLocalSupergraph_iff_orthogonal
    (hR : ∀ (H H' : Submodule ℝ E) (φ : H' →L[ℝ] H) (f : H' →L[ℝ] ℝ) (c : ℝ), 0 < c →
      ∀ g : H → ℝ, R H g → R H' fun y => c * (g (φ y) - f y)) :
    IsLocalSupergraph R Ω x₀ ↔ ∃ ν : E, ‖ν‖ = 1 ∧ ∃ (g : (ℝ ∙ ν)ᗮ → ℝ) (U : Set E),
      Continuous g ∧ R _ g ∧ IsOpen U ∧ x₀ ∈ U ∧
      {x ∈ U | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) < ⟪x, ν⟫} ⊆ Ω ∧
      Ω ∩ U ⊆ {x | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ν⟫} := by
  constructor
  · rintro ⟨ℓ, v, hv, g, U, hg, hgR, hU, hx₀, hsub, hsup⟩
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 (ne_zero_of_apply_eq_one hv)
    set ν := ‖v‖⁻¹ • v with hν_def
    have hν : ‖ν‖ = 1 := by
      rw [hν_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    set φ := (kerProjAlong ℓ hv).comp (ℝ ∙ ν)ᗮ.subtypeL
    set f := ℓ.comp (ℝ ∙ ν)ᗮ.subtypeL
    -- the new graph function, and the identity relating the two graph conditions
    have key : ∀ x, ‖v‖ * (g (φ ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x)) -
        f ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x)) - ⟪x, ν⟫ =
          ‖v‖ * (g (kerProjAlong ℓ hv x) - ℓ x) := by
      intro x
      have hP := coe_orthogonalProjectionOnto_orthogonal_singleton hν x
      have hs : ⟪x, ν⟫ • ν = (⟪x, ν⟫ * ‖v‖⁻¹) • v := by rw [hν_def, smul_smul]
      have h1 : φ ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) = kerProjAlong ℓ hv x := by
        simp only [φ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hP, hs,
          kerProjAlong_sub_smul]
      have h2 : f ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) = ℓ x - ⟪x, ν⟫ * ‖v‖⁻¹ := by
        simp only [f, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hP, hs, map_sub,
          map_smul, hv, smul_eq_mul, mul_one]
      rw [h1, h2]
      field_simp
      ring
    refine ⟨ν, hν, fun y => ‖v‖ * (g (φ y) - f y), U,
      continuous_const.mul ((hg.comp φ.continuous).sub f.continuous), hR _ _ φ f _ hnv g hgR, hU,
      hx₀, fun x ⟨hxU, hx⟩ => hsub ⟨hxU, ?_⟩, fun x hx => ?_⟩
    · by_contra hle
      have := mul_nonneg hnv.le (sub_nonneg.2 (not_lt.1 hle))
      linarith [key x]
    · have := mul_nonpos_of_nonneg_of_nonpos hnv.le (sub_nonpos.2 (hsup hx))
      simp only [mem_setOf_eq]
      linarith [key x]
  · rintro ⟨ν, hν, g, U, hg, hgR, hU, hx₀, hsub, hsup⟩
    have hv : innerSL ℝ ν ν = 1 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hν, one_pow]
    set φ := (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto.comp
      (LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ)).subtypeL
    have key : ∀ x, 1 * (g (φ (kerProjAlong (innerSL ℝ ν) hv x)) -
        (0 : LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) (kerProjAlong (innerSL ℝ ν) hv x))
        = g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) := by
      intro x
      have : φ (kerProjAlong (innerSL ℝ ν) hv x) = (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x := by
        ext1
        simp only [φ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
        rw [coe_kerProjAlong_innerSL, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      rw [this, zero_apply, sub_zero, one_mul]
    have hℓ : ∀ x, innerSL ℝ ν x = ⟪x, ν⟫ := fun x => by
      rw [innerSL_apply_apply, real_inner_comm]
    refine ⟨innerSL ℝ ν, ν, hv, fun y => 1 * (g (φ y) -
      (0 : LinearMap.ker (innerSL ℝ ν : E →ₗ[ℝ] ℝ) →L[ℝ] ℝ) y), U, ?_,
      hR _ _ φ 0 1 one_pos g hgR, hU, hx₀, fun x ⟨hxU, hx⟩ => hsub ⟨hxU, ?_⟩, fun x hx => ?_⟩
    · exact continuous_const.mul ((hg.comp φ.continuous).sub continuous_const)
    · simp only [key, hℓ] at hx
      exact hx
    · simp only [mem_setOf_eq, key, hℓ]
      exact hsup hx

/-- **Orthogonal form of a graph boundary**, for classes stable under `g ↦ c (g ∘ φ - f)`. -/
theorem hasGraphBoundary_iff_orthogonal
    (hR : ∀ (H H' : Submodule ℝ E) (φ : H' →L[ℝ] H) (f : H' →L[ℝ] ℝ) (c : ℝ), 0 < c →
      ∀ g : H → ℝ, R H g → R H' fun y => c * (g (φ y) - f y)) :
    HasGraphBoundary R Ω ↔ ∀ x₀ ∈ frontier Ω, ∃ ν : E, ‖ν‖ = 1 ∧
      ∃ (g : (ℝ ∙ ν)ᗮ → ℝ) (U : Set E), Continuous g ∧ R _ g ∧ IsOpen U ∧ x₀ ∈ U ∧
      {x ∈ U | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) < ⟪x, ν⟫} ⊆ Ω ∧
      Ω ∩ U ⊆ {x | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ν⟫} :=
  forall₂_congr fun _ _ => isLocalSupergraph_iff_orthogonal hR

/-- **Orthogonal form of a Lipschitz boundary.** Near every frontier point, `Ω` is the region
above the graph of a Lipschitz function over `(ℝ ∙ ν)ᗮ`, for a unit vector `ν`. -/
theorem hasLipschitzBoundary_iff_orthogonal :
    HasLipschitzBoundary Ω ↔ ∀ x₀ ∈ frontier Ω, ∃ ν : E, ‖ν‖ = 1 ∧
      ∃ (g : (ℝ ∙ ν)ᗮ → ℝ) (U : Set E), (∃ L, LipschitzWith L g) ∧ IsOpen U ∧ x₀ ∈ U ∧
      {x ∈ U | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) < ⟪x, ν⟫} ⊆ Ω ∧
      Ω ∩ U ⊆ {x | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ν⟫} := by
  rw [HasLipschitzBoundary, hasGraphBoundary_iff_orthogonal fun _ _ φ f c _ g ⟨L, hL⟩ =>
    ⟨‖c‖₊ * (L * ‖φ‖₊ + ‖f‖₊),
      (lipschitzWith_smul c).comp ((hL.comp φ.lipschitz).sub f.lipschitz)⟩]
  refine forall₂_congr fun _ _ => exists_congr fun ν => and_congr_right fun _ => ?_
  refine exists₂_congr fun g U => ⟨fun ⟨_, hL, h⟩ => ⟨hL, h⟩, fun ⟨hL, h⟩ => ?_⟩
  obtain ⟨L, hL'⟩ := hL
  exact ⟨hL'.continuous, ⟨L, hL'⟩, h⟩

/-- **Orthogonal form of a `C^k` boundary.** Near every frontier point, `Ω` is the region above
the graph of a `C^k` function over `(ℝ ∙ ν)ᗮ`, for a unit vector `ν`. -/
theorem hasCkBoundary_iff_orthogonal {k : ℕ∞} :
    HasCkBoundary k Ω ↔ ∀ x₀ ∈ frontier Ω, ∃ ν : E, ‖ν‖ = 1 ∧
      ∃ (g : (ℝ ∙ ν)ᗮ → ℝ) (U : Set E), ContDiff ℝ k g ∧ IsOpen U ∧ x₀ ∈ U ∧
      {x ∈ U | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) < ⟪x, ν⟫} ⊆ Ω ∧
      Ω ∩ U ⊆ {x | g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪x, ν⟫} := by
  rw [HasCkBoundary, hasGraphBoundary_iff_orthogonal (R := fun _ g => ContDiff ℝ k g)
    fun _ _ φ f _ _ _ hg => contDiff_const.mul ((ContDiff.comp hg φ.contDiff).sub f.contDiff)]
  refine forall₂_congr fun _ _ => exists_congr fun ν => and_congr_right fun _ => ?_
  exact exists₂_congr fun g U => ⟨fun ⟨_, hg, h⟩ => ⟨hg, h⟩, fun ⟨hg, h⟩ => ⟨hg.continuous, hg, h⟩⟩

end PDEResLib
