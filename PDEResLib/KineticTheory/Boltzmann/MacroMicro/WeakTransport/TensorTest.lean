import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! # Tensor products of Schwartz tests on phase variables -/

open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Composing on the right by a contraction cannot enlarge an iterated
derivative at the corresponding point. -/
private theorem norm_iteratedFDeriv_comp_le (p : G →L[ℝ] E) (hp : ‖p‖ ≤ 1)
    (f : 𝓢(E, ℝ)) (n : ℕ) (z : G) :
    ‖iteratedFDeriv ℝ n (f ∘ p) z‖ ≤ ‖iteratedFDeriv ℝ n f (p z)‖ := by
  rw [p.iteratedFDeriv_comp_right (f.smooth n) z (i := n) le_rfl]
  refine ((iteratedFDeriv ℝ n f (p z)).norm_compContinuousLinearMap_le
    (fun _ ↦ p)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)

/-- The weighted derivatives of a tensor product are bounded by products of Schwartz seminorms. -/
private theorem weighted_product_derivative_le (f : 𝓢(E, ℝ)) (g : 𝓢(F, ℝ))
    (k i j : ℕ) (z : E × F) :
    ‖z‖ ^ k * (‖iteratedFDeriv ℝ i (fun z : E × F ↦ f z.1) z‖ *
      ‖iteratedFDeriv ℝ j (fun z : E × F ↦ g z.2) z‖) ≤
      SchwartzMap.seminorm ℝ k i f * SchwartzMap.seminorm ℝ 0 j g +
        SchwartzMap.seminorm ℝ 0 i f * SchwartzMap.seminorm ℝ k j g := by
  have hf := norm_iteratedFDeriv_comp_le (ContinuousLinearMap.fst ℝ E F)
    (ContinuousLinearMap.norm_fst_le ..) f i z
  have hg := norm_iteratedFDeriv_comp_le (ContinuousLinearMap.snd ℝ E F)
    (ContinuousLinearMap.norm_snd_le ..) g j z
  have h₀f := SchwartzMap.le_seminorm ℝ 0 i f z.1
  have h₀g := SchwartzMap.le_seminorm ℝ 0 j g z.2
  simp only [pow_zero, one_mul] at h₀f h₀g
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) _)).trans ?_
  change ‖z‖ ^ k * (‖iteratedFDeriv ℝ i f z.1‖ * ‖iteratedFDeriv ℝ j g z.2‖) ≤ _
  rw [Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h, mul_left_comm]
    exact (mul_le_mul h₀f (SchwartzMap.le_seminorm ℝ k j g z.2) (by positivity)
      (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h, ← mul_assoc]
    exact (mul_le_mul (SchwartzMap.le_seminorm ℝ k i f z.1) h₀g (norm_nonneg _)
      (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- The tensor product of two Schwartz tests on the product space. -/
def schwartzTensor (f : 𝓢(E, ℝ)) (g : 𝓢(F, ℝ)) : 𝓢(E × F, ℝ) where
  toFun z := f z.1 * g z.2
  smooth' := ((f.smooth ⊤).comp contDiff_fst).mul ((g.smooth ⊤).comp contDiff_snd)
  decay' k n := by
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (SchwartzMap.seminorm ℝ k i f * SchwartzMap.seminorm ℝ 0 (n - i) g +
        SchwartzMap.seminorm ℝ 0 i f * SchwartzMap.seminorm ℝ k (n - i) g), fun z ↦ ?_⟩
    have h := norm_iteratedFDeriv_mul_le ((f.smooth n).comp (contDiff_fst : ContDiff ℝ n
      (Prod.fst : E × F → E))) ((g.smooth n).comp contDiff_snd) z (n := n) le_rfl
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc (n.choose i : ℝ), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (weighted_product_derivative_le f g k i (n - i) z)
      (by positivity)

/-- The tensor product of two Schwartz functions has the values `f x * g y`. -/
@[simp] theorem schwartzTensor_apply (f : 𝓢(E, ℝ)) (g : 𝓢(F, ℝ)) (z : E × F) :
    schwartzTensor f g z = f z.1 * g z.2 := rfl

/-- The derivative of a tensor test differentiates each factor in its
own coordinate group. -/
theorem fderiv_schwartzTensor (f : 𝓢(E, ℝ)) (g : 𝓢(F, ℝ))
    (z m : E × F) :
    fderiv ℝ (schwartzTensor f g) z m =
      fderiv ℝ f z.1 m.1 * g z.2 + f z.1 * fderiv ℝ g z.2 m.2 := by
  have hf := (f.differentiable z.1).hasFDerivAt.comp z
    ((ContinuousLinearMap.fst ℝ E F).hasFDerivAt (x := z))
  have hg := (g.differentiable z.2).hasFDerivAt.comp z
    ((ContinuousLinearMap.snd ℝ E F).hasFDerivAt (x := z))
  exact congrArg (fun D : E × F →L[ℝ] ℝ ↦ D m) (hf.mul hg).fderiv |>.trans (by
    simp [mul_comm, add_comm])

end KineticTheory.Boltzmann
