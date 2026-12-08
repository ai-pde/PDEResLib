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
  let S := L '' Set.Icc c 1
  have hS : Convex ℝ S := (convex_Icc c 1).linear_image L
  have hL (t : ℝ) : L t = t • x := rfl
  have hx : x ∈ S := ⟨1, ⟨hc, le_rfl⟩, by rw [hL, one_smul]⟩
  have hcx : c • x ∈ S := ⟨c, ⟨le_rfl, hc⟩, hL c⟩
  have hd (y : E) (hy : y ∈ S) : DifferentiableAt ℝ f y := by
    obtain ⟨t, ht, rfl⟩ := hy
    exact hf t ht
  have hb (y : E) (hy : y ∈ S) : ‖fderiv ℝ f y‖ ≤ M := by
    obtain ⟨t, ht, rfl⟩ := hy
    exact hM t ht
  have hdist : ‖c • x - x‖ = (1 - c) * ‖x‖ := by
    rw [← neg_sub, norm_neg, show x - c • x = (1 - c) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc)]
  simpa only [hdist] using hS.norm_image_sub_le_of_norm_fderiv_le hd hb hx hcx

end

