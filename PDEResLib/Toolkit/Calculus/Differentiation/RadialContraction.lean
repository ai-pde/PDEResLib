import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mean value bounds along radial contractions
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative bound on the radial interval from `c • x` to `x` controls the
difference under contraction. -/
theorem norm_sub_smul_le_mul_of_norm_fderiv_le {f : E → F} {x : E} {c M : ℝ}
    (hc : c ≤ 1) (hf : ∀ t ∈ Set.Icc c 1, DifferentiableAt ℝ f (t • x))
    (hM : ∀ t ∈ Set.Icc c 1, ‖fderiv ℝ f (t • x)‖ ≤ M) :
    ‖f (c • x) - f x‖ ≤ M * ((1 - c) * ‖x‖) := by
  let L : ℝ →ₗ[ℝ] E := LinearMap.id.smulRight x
  have hS : Convex ℝ (L '' Set.Icc c 1) := (convex_Icc c 1).linear_image L
  have hx : x ∈ L '' Set.Icc c 1 := ⟨1, ⟨hc, le_rfl⟩, one_smul ℝ x⟩
  have hcx : c • x ∈ L '' Set.Icc c 1 := ⟨c, ⟨le_rfl, hc⟩, rfl⟩
  have hdist : ‖c • x - x‖ = (1 - c) * ‖x‖ := by
    rw [← neg_sub, norm_neg, show x - c • x = (1 - c) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc)]
  simpa only [hdist] using hS.norm_image_sub_le_of_norm_fderiv_le
    (Set.forall_mem_image.2 hf) (Set.forall_mem_image.2 hM) hx hcx

end

