import PDEResLib.Toolkit.FunctionSpaces.Holder.LocalHolder

/-!
# Composition in the local Hölder classes
 The composition `g ∘ f` of functions in `C^{k,α}_loc` is in `C^{k,α}_loc` if the inner function is
of class `C¹`. For `k ≥ 1` this condition is part of the assumption; for `k = 0` it guarantees that
the Hölder exponent does not decrease.

## Main results

* `LocHolderOn.comp_contDiffOn`: the case `k = 0`.
* `ContDiffHolderOn.comp`: the composition in `C^{k,α}_loc`.
* `ContDiffHolderOn.prodMk`: pairs of functions in `C^{k,α}_loc`.
-/

open Set Metric Filter
open scoped Topology

universe u

namespace PDEResLib

variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ} {U : Set E} {V : Set F}
  {f : E → F} {g : F → G} {k : ℕ}

omit [NormedSpace ℝ G] in
/-- The composition of a locally Hölder function with a `C¹` function is locally Hölder with the
same exponent. -/
theorem LocHolderOn.comp_contDiffOn (hg : LocHolderOn α g V) (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hα : 0 < α) (hfV : MapsTo f U V) : LocHolderOn α (fun x ↦ g (f x)) U := by
  intro x hx
  obtain ⟨C, hC, N, hN, hgN⟩ := hg (f x) (hfV hx)
  obtain ⟨L, hL, N', hN', hfN⟩ := hf.locHolderOn hU le_rfl x hx
  have hfc : ContinuousAt f x := (hf.contDiffAt (hU.mem_nhds hx)).continuousAt
  refine ⟨C * L ^ α, by positivity, N' ∩ f ⁻¹' N, inter_mem hN' (hfc.preimage_mem_nhds hN),
    fun y hy z hz ↦ ?_⟩
  have h1 := hfN y hy.1 z hz.1
  rw [Real.rpow_one] at h1
  refine (hgN _ hy.2 _ hz.2).trans ?_
  rw [mul_assoc, ← Real.mul_rpow hL dist_nonneg, dist_eq_norm (f y)]
  gcongr

/-- **Composition in `C^{k,α}_loc`.** -/
theorem ContDiffHolderOn.comp (hU : IsOpen U) (hV : IsOpen V) (hα : 0 < α) (hα1 : α ≤ 1)
    (hf1 : ContDiffOn ℝ 1 f U) (hfV : MapsTo f U V) : ∀ (k : ℕ) {G : Type u}
      [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}, ContDiffHolderOn k α g V →
      ContDiffHolderOn k α f U → ContDiffHolderOn k α (fun x ↦ g (f x)) U
  | 0, _, _, _, _, hg, _ => (contDiffHolderOn_zero_iff hα).2
      (((contDiffHolderOn_zero_iff hα).1 hg).comp_contDiffOn hf1 hU hα hfV)
  | k + 1, G, _, _, g, hg, hf => by
    obtain ⟨hgd, hg'⟩ := (contDiffHolderOn_succ_iff hV).1 hg
    obtain ⟨hfd, hf'⟩ := (contDiffHolderOn_succ_iff hU).1 hf
    have hD : ∀ x ∈ U, HasFDerivAt (fun x ↦ g (f x)) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
      fun x hx ↦ ((hgd.differentiableAt (hV.mem_nhds (hfV hx))).hasFDerivAt).comp x
        (hfd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    refine (contDiffHolderOn_succ_iff hU).2
      ⟨fun x hx ↦ (hD x hx).differentiableAt.differentiableWithinAt, ?_⟩
    have h1 := ContDiffHolderOn.comp hU hV hα hα1 hf1 hfV k hg' (hf.of_succ hU hα1)
    exact (ContDiffHolderOn.bilin hU hα hα1 k (ContinuousLinearMap.compL ℝ E F G) h1 hf').congr hU
      fun x hx ↦ (hD x hx).fderiv

/-- Pairs of functions in `C^{k,α}_loc`. -/
theorem ContDiffHolderOn.prodMk {h : E → G} (hf : ContDiffHolderOn k α f U)
    (hh : ContDiffHolderOn k α h U) (hU : IsOpen U) :
    ContDiffHolderOn k α (fun x ↦ (f x, h x)) U :=
  ((hf.clm_comp (ContinuousLinearMap.inl ℝ F G) hU).add
    (hh.clm_comp (ContinuousLinearMap.inr ℝ F G) hU) hU).congr hU fun x _ ↦ by simp

end PDEResLib
