import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # A Hilbert space renormed by a coercive form

A real Banach space `E` with a bounded, symmetric bilinear form `b` and
`c ‖x‖² ≤ b(x, x)` becomes an inner product space with `⟪x, y⟫ = b(x, y)`, complete
when `E` is. The identity of the underlying type is a continuous linear equivalence.
-/

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- A bounded symmetric bilinear form with a coercivity constant. -/
structure CoerciveForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The bilinear form. -/
  form : E →L[ℝ] E →L[ℝ] ℝ
  symm : ∀ x y, form x y = form y x
  /-- The coercivity constant. -/
  const : ℝ
  const_pos : 0 < const
  coercive : ∀ x, const * ‖x‖ ^ 2 ≤ form x x

namespace CoerciveForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : CoerciveForm E)

/-- The underlying vector space of `E`, with the inner product `B.form`. -/
def Space (_B : CoerciveForm E) : Type _ := E

/-- The additive group of the renormed space is that of `E`. -/
instance instAddCommGroup : AddCommGroup B.Space := inferInstanceAs (AddCommGroup E)

/-- The real module structure of the renormed space is that of `E`. -/
instance instModule : Module ℝ B.Space := inferInstanceAs (Module ℝ E)

/-- The identity, as a linear equivalence onto the renormed space. -/
def toSpaceₗ : E ≃ₗ[ℝ] B.Space := LinearEquiv.refl ℝ E

/-- A coercive form is nonnegative on the diagonal. -/
theorem form_self_nonneg (x : E) : 0 ≤ B.form x x :=
  (mul_nonneg B.const_pos.le (sq_nonneg ‖x‖)).trans (B.coercive x)

/-- The inner product structure of the renormed space. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ B.Space where
  inner x y := B.form (B.toSpaceₗ.symm x) (B.toSpaceₗ.symm y)
  conj_inner_symm x y := by
    simp only [conj_trivial]
    exact B.symm _ _
  re_inner_nonneg x := B.form_self_nonneg _
  add_left x y z := by
    simp only [map_add, add_apply]
  smul_left x y r := by
    simp only [map_smul, smul_apply, smul_eq_mul, conj_trivial]
  definite x hx := by
    have h := B.coercive (B.toSpaceₗ.symm x)
    rw [hx] at h
    have h₀ : ‖B.toSpaceₗ.symm x‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h B.const_pos) (sq_nonneg _)
    exact B.toSpaceₗ.symm.injective ((norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₀)).trans
      (map_zero _).symm)

/-- The norm of the renormed space comes from the form. -/
instance instNormedAddCommGroup : NormedAddCommGroup B.Space :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ B.Space _ _ _ B.core

/-- The inner product of the renormed space is the form. -/
instance instInnerProductSpace : InnerProductSpace ℝ B.Space :=
  InnerProductSpace.ofCore B.core.toCore

/-- The squared norm of the renormed space is the form on the diagonal. -/
theorem norm_sq_toSpaceₗ (x : E) : ‖B.toSpaceₗ x‖ ^ 2 = B.form x x := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

/-- The renormed norm is bounded by the original norm. -/
theorem norm_toSpaceₗ_le (x : E) : ‖B.toSpaceₗ x‖ ≤ √‖B.form‖ * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (B.toSpaceₗ x)), norm_sq_toSpaceₗ,
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (norm_nonneg B.form)]
  refine Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact (B.form.le_opNorm₂ x x).trans_eq (by ring)

/-- The original norm is bounded by the renormed norm. -/
theorem norm_le_toSpaceₗ (x : E) : ‖x‖ ≤ √(1 / B.const) * ‖B.toSpaceₗ x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg (B.toSpaceₗ x)),
    ← Real.sqrt_mul (by have := B.const_pos; positivity), norm_sq_toSpaceₗ]
  refine Real.sqrt_le_sqrt ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀ B.const_pos, mul_comm]
  exact B.coercive x

/-- The identity of the underlying type, as a continuous linear equivalence. -/
def toSpace : E ≃L[ℝ] B.Space :=
  B.toSpaceₗ.toContinuousLinearEquivOfBounds (√‖B.form‖) (√(1 / B.const))
    B.norm_toSpaceₗ_le B.norm_le_toSpaceₗ

/-- The continuous identification agrees with the linear one. -/
@[simp]
theorem toSpace_apply (x : E) : B.toSpace x = B.toSpaceₗ x :=
  rfl

/-- The squared norm of the renormed space is the form on the diagonal. -/
theorem norm_sq_toSpace (x : E) : ‖B.toSpace x‖ ^ 2 = B.form x x :=
  B.norm_sq_toSpaceₗ x

/-- The renormed space of a complete space is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace B.Space :=
  (completeSpace_congr (e := B.toSpace.toLinearEquiv.toEquiv)
    B.toSpace.isUniformEmbedding).mp ‹_›

end CoerciveForm

/-- The bilinear form `(x, y) ↦ ⟪P x, P y⟫`. -/
def pulledInner {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (P : X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip P).comp ((innerSL ℝ).comp P)

/-- The pulled back inner product evaluated at two points. -/
theorem pulledInner_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (P : X →L[ℝ] Y) (x y : X) :
    pulledInner P x y = ⟪P x, P y⟫_ℝ :=
  rfl

/-- The diagonal of `a ⟪P₁ ·, P₁ ·⟫ + b ⟪P₂ ·, P₂ ·⟫`. -/
theorem pulledInner_add_apply_self {X Y₁ Y₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [NormedAddCommGroup Y₂]
    [InnerProductSpace ℝ Y₂] (P₁ : X →L[ℝ] Y₁) (P₂ : X →L[ℝ] Y₂) (a b : ℝ) (x : X)
    {e₁ e₂ : ℝ} (h₁ : ‖P₁ x‖ ^ 2 = e₁) (h₂ : ‖P₂ x‖ ^ 2 = e₂) :
    (a • pulledInner P₁ + b • pulledInner P₂) x x = a * e₁ + b * e₂ := by
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, pulledInner_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul, h₁, h₂]

namespace CoerciveForm

variable {E Y₁ Y₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]

/-- The form `a ‖P₁ x‖² + b ‖P₂ x‖²`, coercive through its second part. -/
def ofTwo (P₁ : E →L[ℝ] Y₁) (P₂ : E →L[ℝ] Y₂) (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hP : ∀ x, c * ‖x‖ ^ 2 ≤ b * ‖P₂ x‖ ^ 2) : CoerciveForm E where
  form := a • pulledInner P₁ + b • pulledInner P₂
  symm x y := by
    simp only [add_apply, smul_apply, pulledInner_apply, real_inner_comm]
  const := c
  const_pos := hc
  coercive x := by
    simp only [add_apply, smul_apply, pulledInner_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    nlinarith [hP x, mul_nonneg ha (sq_nonneg ‖P₁ x‖)]

/-- A dense range stays dense in the renormed space. -/
theorem denseRange_toSpace_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : CoerciveForm E) (I : V →L[ℝ] E) (hI : DenseRange I) :
    DenseRange (B.toSpace.toContinuousLinearMap.comp I) :=
  B.toSpace.surjective.denseRange.comp hI B.toSpace.continuous

end CoerciveForm

end KineticTheory.Boltzmann.AMSY
