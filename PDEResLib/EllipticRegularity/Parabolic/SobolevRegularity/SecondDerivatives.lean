import PDEResLib.EllipticRegularity.Elliptic.SobolevRegularity.WeakHessian
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Operations
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Translation
import PDEResLib.EllipticRegularity.Parabolic.Schauder.ClassicalSolutions

/-!
# Functions with two derivatives in space and one in time

The class `W^{2,1}_2` on a cylinder consists of the functions with `u, ∇u, D²u, ∂ₜu ∈ L²`. For a
constant matrix `A₀`, such a function is a weak solution of `∂ₜu − ∇·(A₀ ∇u) = g`, where
`g = ∂ₜu − tr(A₀ D²u)`, and `∂_e u` is a weak solution of `∂ₜv − ∇·(A₀ ∇v) = ∇·(g e)`.

## Main definitions

* `MemW21 T₀ T₁ Ω u Du H ut`: the class `W^{2,1}_2`, with the derivatives `Du`, `H` and `ut`.

## Main results

* `MemW21.ae_hessian_symm`: the second derivatives are symmetric.
* `MemW21.isWeakSolution`: the equation of `u`.
* `MemW21.isWeakSolution_deriv`: the equation of `∂_e u`.
-/

open MeasureTheory TopologicalSpace Set Module
open scoped ENNReal NNReal Distributions LineDeriv

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T₀ T₁ S₀ S₁ : ℝ} {Ω Ω' : Opens E} {u ut : ℝ × E → ℝ}
  {Du : ℝ × E → E →L[ℝ] ℝ} {H : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **The class `W^{2,1}_2((T₀, T₁) × Ω)`**: the function `u` has the weak derivatives `Du` and `H`
in space, where `H z v w = ∂_v ∂_w u (z)`, and the weak derivative `ut` in time, and all of them are
square integrable. -/
structure MemW21 (T₀ T₁ : ℝ) (Ω : Opens E) (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ)
    (H : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (ut : ℝ × E → ℝ) : Prop where
  /-- The first derivatives in space. -/
  memL2H1 : MemL2H1 T₀ T₁ Ω u Du
  /-- The second derivatives in space. -/
  memL2H1_deriv : ∀ e, MemL2H1 T₀ T₁ Ω (fun z ↦ Du z e) (fun z ↦ (H z).flip e)
  /-- The second derivatives are square integrable. -/
  memLp_hessian : MemLp H 2 (volume.restrict (timeCylinder T₀ T₁ Ω))
  /-- The derivative in time is square integrable. -/
  memLp_timeDeriv : MemLp ut 2 (volume.restrict (timeCylinder T₀ T₁ Ω))
  /-- The derivative in time. -/
  hasWeakLineDeriv_time : HasWeakLineDeriv volume (timeCylinder T₀ T₁ Ω) u (1, 0) ut

/-- Restriction to smaller cylinders. -/
theorem MemW21.mono (h : MemW21 T₀ T₁ Ω u Du H ut) (h₀ : T₀ ≤ S₀) (h₁ : S₁ ≤ T₁) (hΩ : Ω' ≤ Ω) :
    MemW21 S₀ S₁ Ω' u Du H ut where
  memL2H1 := h.memL2H1.mono h₀ h₁ hΩ
  memL2H1_deriv e := (h.memL2H1_deriv e).mono h₀ h₁ hΩ
  memLp_hessian := h.memLp_hessian.mono_measure
    (Measure.restrict_mono (timeCylinder_mono h₀ h₁ hΩ) le_rfl)
  memLp_timeDeriv := h.memLp_timeDeriv.mono_measure
    (Measure.restrict_mono (timeCylinder_mono h₀ h₁ hΩ) le_rfl)
  hasWeakLineDeriv_time := h.hasWeakLineDeriv_time.mono (timeCylinder_mono h₀ h₁ hΩ)

/-- The second derivatives as weak derivatives on the cylinder: `∂_v ∂_w u = H · v w`. -/
theorem MemW21.hasWeakLineDeriv_deriv (h : MemW21 T₀ T₁ Ω u Du H ut) (v w : E) :
    HasWeakLineDeriv volume (timeCylinder T₀ T₁ Ω) (fun z ↦ Du z w) (0, v) (fun z ↦ H z v w) :=
  (h.memL2H1_deriv w).hasWeakLineDeriv v

/-- **The second derivatives are symmetric.** -/
theorem MemW21.ae_hessian_symm (h : MemW21 T₀ T₁ Ω u Du H ut) (v w : E) :
    ∀ᵐ z ∂volume.restrict (timeCylinder T₀ T₁ Ω : Set (ℝ × E)), H z v w = H z w v :=
  (h.memL2H1.hasWeakLineDeriv w).ae_eq_swap (h.hasWeakLineDeriv_deriv v w)
    (h.memL2H1.hasWeakLineDeriv v) (h.hasWeakLineDeriv_deriv w v)

/-- The function `∂ₜu − tr(A₀ D²u)` is square integrable. -/
theorem MemW21.memLp_sub_hessianTrace (h : MemW21 T₀ T₁ Ω u Du H ut) (A₀ : E →L[ℝ] E) :
    MemLp (fun z ↦ ut z - hessianTrace A₀ (H z)) 2 (volume.restrict (timeCylinder T₀ T₁ Ω)) :=
  h.memLp_timeDeriv.sub (memLp_hessianTrace A₀ h.memLp_hessian)

/-- **The equation of `u ∈ W^{2,1}_2`** for a constant matrix:
`∂ₜu − ∇·(A₀ ∇u) = ∂ₜu − tr(A₀ D²u)`. -/
theorem MemW21.isWeakSolution (h : MemW21 T₀ T₁ Ω u Du H ut) (A₀ : E →L[ℝ] E) :
    IsWeakSolution T₀ T₁ Ω (fun _ ↦ A₀) 0 (fun z ↦ ut z - hessianTrace A₀ (H z)) 0 u Du := by
  refine ⟨h.memL2H1, ?_⟩
  set b := stdOrthonormalBasis ℝ E with hb
  set Q := timeCylinder T₀ T₁ Ω with hQ
  intro φ
  have hut := h.hasWeakLineDeriv_time
  have iu := (integrable_fderiv_testFunction_smul φ (1, 0) hut.1).integrableOn (s := (Q : Set _))
  have iut := (integrable_testFunction_smul φ hut.2.1).integrableOn (s := (Q : Set _))
  have iD := fun i ↦ (integrable_fderiv_testFunction_smul φ (0, A₀ (b i))
    (h.memL2H1.hasWeakLineDeriv (b i)).2.1).integrableOn (s := (Q : Set _))
  have iH := fun i ↦ (integrable_testFunction_smul φ
    (h.hasWeakLineDeriv_deriv (b i) (A₀ (b i))).2.1).integrableOn (s := (Q : Set _))
  have h1 : ∀ i, ∫ z in Q, fderiv ℝ φ z (0, A₀ (b i)) • Du z (b i) =
      -∫ z in Q, φ z • H z (b i) (A₀ (b i)) := fun i ↦ by
    rw [(h.hasWeakLineDeriv_deriv (A₀ (b i)) (b i)).2.2 φ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h.ae_hessian_symm (A₀ (b i)) (b i)] with z hz
    rw [hz]
  calc weakForm Q (fun _ ↦ A₀) 0 u Du φ
      = ∫ z in Q, (-(fderiv ℝ φ z (1, 0) • u z) +
          ∑ i, fderiv ℝ φ z (0, A₀ (b i)) • Du z (b i)) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, smul_eq_mul]
        rw [apply_gradOf_eq_sum, mul_comm (u z)]
        simp only [mul_comm (Du z _), hb]
    _ = -(∫ z in Q, fderiv ℝ φ z (1, 0) • u z) +
          ∑ i, ∫ z in Q, fderiv ℝ φ z (0, A₀ (b i)) • Du z (b i) := by
        rw [integral_add (f := fun z ↦ -(fderiv ℝ φ z (1, 0) • u z)) iu.neg
          (integrable_finsetSum _ fun i _ ↦ iD i), integral_neg,
          integral_finsetSum _ fun i _ ↦ iD i]
    _ = (∫ z in Q, φ z • ut z) - ∑ i, ∫ z in Q, φ z • H z (b i) (A₀ (b i)) := by
        rw [hut.2.2 φ, neg_neg, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_neg_distrib,
          ← sub_eq_add_neg]
    _ = dataForm Q (fun z ↦ ut z - hessianTrace A₀ (H z)) 0 φ := by
        rw [← integral_finsetSum _ fun i _ ↦ iH i,
          ← integral_sub iut (integrable_finsetSum _ fun i _ ↦ iH i)]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.zero_apply, Prod.mk_zero_zero, map_zero, add_zero, hessianTrace, smul_eq_mul,
          ← Finset.mul_sum, hb]
        ring

/-- **The equation of `∂_e u`** for `u ∈ W^{2,1}_2` and a constant matrix:
`∂ₜ∂_e u − ∇·(A₀ ∇∂_e u) = ∇·((∂ₜu − tr(A₀ D²u)) e)`. -/
theorem MemW21.isWeakSolution_deriv (h : MemW21 T₀ T₁ Ω u Du H ut) (A₀ : E →L[ℝ] E) (e : E) :
    IsWeakSolution T₀ T₁ Ω (fun _ ↦ A₀) 0 0 (fun z ↦ -((ut z - hessianTrace A₀ (H z)) • e))
      (fun z ↦ Du z e) (fun z ↦ (H z).flip e) := by
  refine ⟨h.memL2H1_deriv e, ?_⟩
  set b := stdOrthonormalBasis ℝ E with hb
  set Q := timeCylinder T₀ T₁ Ω with hQ
  intro φ
  have hut := h.hasWeakLineDeriv_time
  have hDe := h.memL2H1.hasWeakLineDeriv e
  have iu := (integrable_fderiv_testFunction_smul φ (1, 0) hDe.2.1).integrableOn (s := (Q : Set _))
  have iut := (integrable_fderiv_testFunction_smul φ (0, e) hut.2.1).integrableOn
    (s := (Q : Set _))
  have iD := fun i ↦ (integrable_fderiv_testFunction_smul φ (0, A₀ (b i))
    (h.hasWeakLineDeriv_deriv (b i) e).2.1).integrableOn (s := (Q : Set _))
  have iH := fun i ↦ (integrable_fderiv_testFunction_smul φ (0, e)
    (h.hasWeakLineDeriv_deriv (b i) (A₀ (b i))).2.1).integrableOn (s := (Q : Set _))
  have h1 : ∀ i, ∫ z in Q, fderiv ℝ φ z (0, A₀ (b i)) • H z (b i) e =
      ∫ z in Q, fderiv ℝ φ z (0, e) • H z (b i) (A₀ (b i)) := fun i ↦ by
    have h2 : ∀ v w : E, ∫ z in Q, fderiv ℝ φ z (0, v) • H z (b i) w =
        ∫ z in Q, fderiv ℝ φ z (0, v) • H z w (b i) := fun v w ↦ by
      refine integral_congr_ae ?_
      filter_upwards [h.ae_hessian_symm (b i) w] with z hz
      rw [hz]
    rw [h2, h2]
    exact integral_fderiv_smul_weakLineDeriv_comm (h.hasWeakLineDeriv_deriv e (b i))
      (h.hasWeakLineDeriv_deriv (A₀ (b i)) (b i)) φ
  calc weakForm Q (fun _ ↦ A₀) 0 (fun z ↦ Du z e) (fun z ↦ (H z).flip e) φ
      = ∫ z in Q, (-(fderiv ℝ φ z (1, 0) • Du z e) +
          ∑ i, fderiv ℝ φ z (0, A₀ (b i)) • H z (b i) e) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, smul_eq_mul]
        rw [apply_gradOf_eq_sum, mul_comm (Du z e)]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    _ = -(∫ z in Q, fderiv ℝ φ z (1, 0) • Du z e) +
          ∑ i, ∫ z in Q, fderiv ℝ φ z (0, A₀ (b i)) • H z (b i) e := by
        rw [integral_add (f := fun z ↦ -(fderiv ℝ φ z (1, 0) • Du z e)) iu.neg
          (integrable_finsetSum _ fun i _ ↦ iD i), integral_neg,
          integral_finsetSum _ fun i _ ↦ iD i]
    _ = -((∫ z in Q, fderiv ℝ φ z (0, e) • ut z) -
          ∑ i, ∫ z in Q, fderiv ℝ φ z (0, e) • H z (b i) (A₀ (b i))) := by
        rw [integral_fderiv_smul_weakLineDeriv_comm hDe hut φ,
          Finset.sum_congr rfl fun i _ ↦ h1 i]
        ring
    _ = dataForm Q 0 (fun z ↦ -((ut z - hessianTrace A₀ (H z)) • e)) φ := by
        rw [← integral_finsetSum _ fun i _ ↦ iH i,
          ← integral_sub iut (integrable_finsetSum _ fun i _ ↦ iH i), ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have h3 : ((0 : ℝ), -((ut z - hessianTrace A₀ (H z)) • e)) =
            -(ut z - hessianTrace A₀ (H z)) • ((0 : ℝ), e) := by
          rw [Prod.smul_mk, smul_zero, neg_smul]
        simp only [Pi.zero_apply, zero_mul, zero_add]
        rw [h3, map_smul]
        simp only [hessianTrace, smul_eq_mul, ← Finset.mul_sum, hb]
        ring

end EllipticRegularity.Parabolic
