import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalPolynomialDualExtension

/-! # Extension of the mixed forward source to the dissipation dual -/

open PDEResLib Set

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The mixed estimate in (E1) on a smooth trial core, with the low energy
norm and the stronger dissipation norm kept in separate input profiles. -/
def ForwardMixedCoreBound {E F V W E₀ F₀ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (Q : E →L[ℝ] F →L[ℝ] V →L[ℝ] ℝ) (I : V →L[ℝ] W) (D : Set V)
    (L : E →L[ℝ] E₀) (R : F →L[ℝ] F₀) (C : ℝ) : Prop :=
  ∀ e f v, v ∈ D → |Q e f v| ≤ C * (‖L e‖ * ‖f‖ + ‖e‖ * ‖R f‖) * ‖I v‖

set_option maxHeartbeats 550000 in
/-- Extend the mixed phase form to the dissipation dual using its sharper bound
on the smooth trial core. The bound retains the two input profiles. -/
theorem exists_forwardMixedForce_of_core {E F V W E₀ F₀ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (Q : E →L[ℝ] F →L[ℝ] V →L[ℝ] ℝ)
    (I : V →L[ℝ] W) (hI : DenseRange I) {D : Set V} (hD : Dense D)
    (L : E →L[ℝ] E₀) (R : F →L[ℝ] F₀) {C : ℝ} (hC : 0 ≤ C)
    (hQ : ForwardMixedCoreBound Q I D L R C) :
    ∃ S : E →L[ℝ] F →L[ℝ] StrongDual ℝ W,
      (∀ e f v, S e f (I v) = Q e f v) ∧
      ∀ e f w, |S e f w| ≤ C * (‖L e‖ * ‖f‖ + ‖e‖ * ‖R f‖) * ‖w‖ := by
  have h (e : E) (f : F) (v : V) :
      |Q e f v| ≤ C * (‖L e‖ * ‖f‖ + ‖e‖ * ‖R f‖) * ‖I v‖ := by
    have hl := (Q e f).continuous.abs
    have hr := I.continuous.norm.const_mul (C * (‖L e‖ * ‖f‖ + ‖e‖ * ‖R f‖))
    exact closure_minimal (fun z hz => hQ e f z hz) (isClosed_le hl hr) (hD v)
  let q₁ (e : E) : F →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun f => (Q e f).toLinearMap
      map_add' := fun f g => by
        ext v
        change Q e (f + g) v = Q e f v + Q e g v
        rw [map_add, add_apply]
      map_smul' := fun r f => by
        ext v
        change Q e (r • f) v = r • Q e f v
        rw [map_smul, smul_apply] }
  let q : E →ₗ[ℝ] F →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := q₁
      map_add' := fun e e' => by
        ext f v
        change Q (e + e') f v = Q e f v + Q e' f v
        rw [map_add, add_apply, add_apply]
      map_smul' := fun r e => by
        ext f v
        change Q (r • e) f v = r • Q e f v
        rw [map_smul, smul_apply, smul_apply] }
  exact exists_projectedMixedForce_of_core I.toLinearMap hI (ContinuousLinearMap.id ℝ W) L R q hC h

/-- A bound on a dense core of each collision input suffices, with the test
remaining in the smaller core used for the dissipation-dual extension. -/
theorem ForwardMixedCoreBound.of_dense_inputs {E F V W E₀ F₀ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (Q : E →L[ℝ] F →L[ℝ] V →L[ℝ] ℝ) (I : V →L[ℝ] W) (D : Set V)
    (L : E →L[ℝ] E₀) (R : F →L[ℝ] F₀) (C : ℝ)
    {S : Set E} {T : Set F} (hS : Dense S) (hT : Dense T)
    (h : ∀ e ∈ S, ∀ f ∈ T, ∀ v ∈ D,
      |Q e f v| ≤ C * (‖L e‖ * ‖f‖ + ‖e‖ * ‖R f‖) * ‖I v‖) :
    ForwardMixedCoreBound Q I D L R C := by
  intro e f v hv
  let left (f : F) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) f).comp Q)
  let right : F →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp (Q e)
  have extendLeft (f : F) (hf : f ∈ T) :
      |Q e f v| ≤ C * (‖L e‖ * ‖f‖ + ‖e‖ * ‖R f‖) * ‖I v‖ := by
    have hc := ((L.continuous.norm.mul_const ‖f‖).add
      (continuous_norm.mul_const ‖R f‖)).const_mul C |>.mul_const ‖I v‖
    exact closure_minimal (fun x hx => h x hx f hf v hv)
      (isClosed_le (left f).continuous.abs hc) (hS e)
  have hc := ((continuous_norm.const_mul ‖L e‖).add
    (R.continuous.norm.const_mul ‖e‖)).const_mul C |>.mul_const ‖I v‖
  have hc' : Continuous (fun y : F => C * (‖L e‖ * ‖y‖ + ‖e‖ * ‖R y‖) * ‖I v‖) := by
    simpa only [Pi.add_apply] using hc
  exact closure_minimal (fun y hy => extendLeft y hy)
    (isClosed_le right.continuous.abs hc') (hT f)

end KineticTheory.Boltzmann.AMSY
