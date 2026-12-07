import PDEResearchLib.ConvexIntegration.Operators.BilinearAntidivergence

/-!
# Algebra of the divergence on `𝕋^d`

Linearity of `Torus.div` for differentiable fields (`div_add`, `div_const_smul`, `div_sum`, and the
pointwise forms `div_add_apply`, `div_sub_apply`, `div_neg_apply`), its behaviour under dilations
(`div_comp_const_smul`), and `∇f · (c eⱼ) = c ∂ⱼ f` (`dotProduct_grad_smul_unitVec`).

(These lemmas used to live in the paper-specific files `ModenaSzekelyhidi/PerturbationDiv.lean`
and `ModenaSzekelyhidi/DefectEquation.lean`; they are used by both formalized papers.)
-/

open MeasureTheory Set

namespace Torus

variable {d : ℕ}

/-- If `F` is differentiable and `G` is differentiable, then `div` preserves addition. -/
theorem div_add {F G : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) : div (F + G) = div F + div G := by
  funext x
  simp only [div, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => F y i + G y i) = (fun y => F y i) + fun y => G y i := rfl
  rw [this, pd_add (differentiable_coord hF i) (differentiable_coord hG i)]
  rfl

/-- If `F` is differentiable, then `div` preserves scalar multiplication. -/
theorem div_const_smul {F : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F) (c : ℝ) :
    div (c • F) = c • div F := by
  funext x
  simp only [div, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => c * F y i) = c • fun y => F y i := rfl
  rw [this, pd_const_smul (differentiable_coord hF i)]
  rfl

/-- If `∀ j ∈ s, Differentiable ℝ (F j)`, then the divergence of `(fun x => ∑ j ∈ s, F j x)` is
given pointwise by `fun x => ∑ j ∈ s, div (F j) x`. -/
theorem div_sum {δ : Type*} (s : Finset δ) {F : δ → (Fin d → ℝ) → Fin d → ℝ}
    (hF : ∀ j ∈ s, Differentiable ℝ (F j)) :
    div (fun x => ∑ j ∈ s, F j x) = fun x => ∑ j ∈ s, div (F j) x := by
  funext x
  simp only [div, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum s (fun j hj => differentiable_coord (hF j hj) i) i]

/-- `div (F(c ·))(x) = c · (div F)(c x)`. -/
theorem div_comp_const_smul {F : (Fin d → ℝ) → Fin d → ℝ} (c : ℝ) (x : Fin d → ℝ) :
    div (fun y => F (c • y)) x = c * div F (c • x) := by
  simp only [div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_comp_const_smul (f := fun y => F y i) c i]
  simp

/-- `dotProduct (grad f x) (c • unitVec j)` equals `c * pd j f x`. -/
theorem dotProduct_grad_smul_unitVec (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (c : ℝ) (j : Fin d) :
    dotProduct (grad f x) (c • unitVec j) = c * pd j f x := by
  simp [dotProduct, grad_apply, unitVec_apply, Finset.sum_ite_eq', mul_comm]

/-- If `F` is differentiable and `G` is differentiable, then `div (fun y => F y + G y) x` equals
`div F x + div G x`. -/
theorem div_add_apply {F G : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (x : Fin d → ℝ) :
    div (fun y => F y + G y) x = div F x + div G x :=
  congrFun (div_add hF hG) x

/-- If `F` is differentiable and `G` is differentiable, then `div (fun y => F y - G y) x` equals
`div F x - div G x`. -/
theorem div_sub_apply {F G : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (x : Fin d → ℝ) :
    div (fun y => F y - G y) x = div F x - div G x :=
  congrFun (div_sub hF hG) x

/-- `div (fun y => -F y) x` equals `-div F x`. -/
theorem div_neg_apply (F : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    div (fun y => -F y) x = -div F x := by
  simp only [div]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => (-F y) i) = -fun y => F y i := rfl
  rw [this, pd_neg]
  rfl

/-- The divergence of `-F` equals `-div F`. -/
theorem div_neg' (F : (Fin d → ℝ) → Fin d → ℝ) : div (-F) = -div F := by
  funext x
  simp only [div, Pi.neg_apply]
  have : ∀ i, (fun y => -F y i) = -(fun y => F y i) := fun i => rfl
  simp_rw [this, pd_neg, Pi.neg_apply, Finset.sum_neg_distrib]

/-- `div (fun _ : Fin d → ℝ => (0 : Fin d → ℝ)) x` vanishes. -/
theorem div_zero_fun (x : Fin d → ℝ) : div (fun _ : Fin d → ℝ => (0 : Fin d → ℝ)) x = 0 := by
  simp only [div]
  have : ∀ i : Fin d, (fun _ : Fin d → ℝ => (0 : Fin d → ℝ) i) = fun _ => (0 : ℝ) := fun i => rfl
  simp_rw [this, pd_const, Pi.zero_apply, Finset.sum_const_zero]

end Torus
