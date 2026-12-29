import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The interaction functional for bounded moment maps -/

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {E L I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [Fintype I]

/-- Pair a finite family of moments and coefficient gradients obtained
from an energy space. The constants allow different weights on the
density, momentum and temperature rows. -/
def momentInteractionBilin (c : I → ℝ) (P Q : I → E →L[ℝ] L) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, c i • (innerSL ℝ : L →L[ℝ] L →L[ℝ] ℝ).bilinearComp (P i) (Q i)

/-- The interaction form is the weighted sum of the inner products of the moments. -/
theorem momentInteractionBilin_apply (c : I → ℝ) (P Q : I → E →L[ℝ] L) (u v : E) :
    momentInteractionBilin c P Q u v = ∑ i, c i * ⟪P i u, Q i v⟫ := by
  simp only [momentInteractionBilin, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

/-- The interaction functional is quadratic and bounded in the energy norm. -/
theorem abs_momentInteraction_le (c : I → ℝ) (P Q : I → E →L[ℝ] L) (u : E) :
    |∑ i, c i * ⟪P i u, Q i u⟫| ≤ ‖momentInteractionBilin c P Q‖ * ‖u‖ ^ 2 := by
  rw [← momentInteractionBilin_apply, ← Real.norm_eq_abs, pow_two, ← mul_assoc]
  exact (momentInteractionBilin c P Q).le_opNorm₂ u u

/-- Pull back a macroscopic interaction through the bounded restriction
from a stronger energy space. Both arguments use the same physical field. -/
def momentInteractionPullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : F →L[ℝ] E) (I₀ : E →L[ℝ] E →L[ℝ] ℝ) : F →L[ℝ] F →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ F E ℝ).flip R).comp (I₀.comp R)

/-- The pullback of an interaction form along `R` is the form applied to `R u` and `R v`. -/
@[simp]
theorem momentInteractionPullback_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : F →L[ℝ] E) (I₀ : E →L[ℝ] E →L[ℝ] ℝ) (u v : F) :
    momentInteractionPullback R I₀ u v = I₀ (R u) (R v) := rfl

end KineticTheory.Boltzmann
