import PDEResearchLib.KineticTheory.Landau.KernelHessian
import PDEResearchLib.KineticTheory.Landau.Trilinear.Kernel

/-!
# The non-divergence form of the Landau operator

For `γ ≥ 0`, `f` differentiable with `(1 + |w|)^{γ+2}(|f| + |∇f|) ∈ L¹` and `g ∈ C²`,

  `Q(f, g)(v) = Σⱼ ⟪A[f](v) ∇(∂ⱼ g)(v), eⱼ⟫ − g(v) (∇ · b[f])(v)`

(`collision_eq_nondiv`), i.e. `Q(f, g) = A[f] : ∇²g − (∇ · ∇ · A[f]) g`, since
`∇ · A[f] = b[f]` (`sum_fderiv_diffMatrix_inner`, `drift_eq_sum_fderiv`). Moreover
`|∇ · b[f](v)| ≤ d Σⱼ |∇²(A[f](·) eⱼ)(v)|` (`abs_divergence_drift_le`), so that bounds on second
derivatives of `A[f]` (BCGJVY (5.3), `i = 2`) bound the zeroth-order coefficient.

These are used for the barrier computation of BCGJVY §10.5 (arXiv 2602.05981).
-/

open MeasureTheory Real Filter
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ} {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin d) ℝ

/-! ### Symmetry of the derivative of the kernel -/

/-- `DΦ(z)[h]` is symmetric: `⟪DΦ(z)[h] u, u'⟫ = ⟪u, DΦ(z)[h] u'⟫`. -/
theorem inner_kernelDeriv_comm (γ : ℝ) (z u h u' : Vel d) :
    ⟪kernelDeriv γ z u h, u'⟫ = ⟪u, kernelDeriv γ z u' h⟫ := by
  simp only [kernelDeriv_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm z u, real_inner_comm h u']
  ring

/-- `Σⱼ ⟪DΦ(z)[eⱼ] u, eⱼ⟫ = ⟪u, (∇ · Φ)(z)⟫`. -/
theorem sum_inner_kernelDeriv (γ : ℝ) (z u : Vel d) :
    ∑ j, ⟪kernelDeriv γ z u (𝔟 j), 𝔟 j⟫ = ⟪u, kernelDiv γ z⟫ := by
  simp_rw [inner_kernelDeriv_comm]
  rw [← inner_sum, sum_kernelDeriv]

/-! ### `∇ · A[f] = b[f]` -/

section Div

variable {f : Vel d → ℝ}

/-- The trace functional `L ↦ Σⱼ ⟪eⱼ, L eⱼ⟫` on `ℒ(ℝᵈ)`. -/
def traceCLM : (Vel d →L[ℝ] Vel d) →L[ℝ] ℝ :=
  ∑ j, (innerSL ℝ (𝔟 j)).comp
    (ContinuousLinearMap.apply ℝ (Vel d) (𝔟 j) : (Vel d →L[ℝ] Vel d) →L[ℝ] Vel d)

/-- `traceCLM (d := d) L` expands as the sum `∑ j, ⟪𝔟 j, L (𝔟 j)⟫`. -/
theorem traceCLM_apply (L : Vel d →L[ℝ] Vel d) :
    traceCLM (d := d) L = ∑ j, ⟪𝔟 j, L (𝔟 j)⟫ := by
  simp [traceCLM]

/-- The derivative of `x ↦ A[f](x) u`, from `hasFDerivAt_integral_smul_kernel`. -/
theorem fderiv_diffMatrix_apply (hγ : 0 ≤ γ) (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (u v : Vel d) :
    fderiv ℝ (fun x => diffMatrix γ f x u) v = ∫ w, f w • kernelDeriv γ (v - w) u :=
  (hasFDerivAt_integral_smul_kernel (by linarith) hf hfi u v).fderiv

/-- **`∇ · A[f] = b[f]`, weak form**: `Σⱼ ⟪∂ⱼ(A[f] u)(v), eⱼ⟫ = ⟪u, b[f](v)⟫`. -/
theorem sum_fderiv_diffMatrix_inner (hγ : 0 ≤ γ) (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (u v : Vel d) :
    ∑ j, ⟪fderiv ℝ (fun x => diffMatrix γ f x u) v (𝔟 j), 𝔟 j⟫ = ⟪u, drift γ f v⟫ := by
  have hT := integrable_smul_kernelDeriv_clm hγ hf hfi v u
  have e1 : ∑ j, ⟪fderiv ℝ (fun x => diffMatrix γ f x u) v (𝔟 j), 𝔟 j⟫ =
      traceCLM (d := d) (∫ w, f w • kernelDeriv γ (v - w) u) := by
    rw [traceCLM_apply, fderiv_diffMatrix_apply hγ hf hfi]
    exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  rw [e1, ← ContinuousLinearMap.integral_comp_comm _ hT, drift,
    ← integral_inner (integrable_smul_kernelDiv (by linarith) hf hfi v) u]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [traceCLM_apply, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right,
    ← Finset.mul_sum]
  congr 1
  rw [← sum_inner_kernelDeriv γ (v - w) u]
  exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _

/-- **`b[f] = ∇ · A[f]`**: `b[f](v) = Σⱼ ∂ⱼ(A[f] eⱼ)(v)`. -/
theorem drift_eq_sum_fderiv (hγ : 0 ≤ γ) (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (v : Vel d) :
    drift γ f v = ∑ j, fderiv ℝ (fun x => diffMatrix γ f x (𝔟 j)) v (𝔟 j) := by
  simp_rw [fderiv_diffMatrix_apply hγ hf hfi]
  have hint : ∀ j, Integrable fun w => (f w • kernelDeriv γ (v - w) (𝔟 j)) (𝔟 j) := fun j =>
    (ContinuousLinearMap.apply ℝ (Vel d) (𝔟 j)).integrable_comp
      (integrable_smul_kernelDeriv_clm hγ hf hfi v (𝔟 j))
  simp_rw [ContinuousLinearMap.integral_apply (integrable_smul_kernelDeriv_clm hγ hf hfi v _)]
  rw [← integral_finsetSum _ fun j _ => hint j, drift]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, ← Finset.smul_sum]
  rw [sum_kernelDeriv]

end Div

/-! ### Divergence calculus -/

/-- `∇ · (φ Ψ) = φ ∇ · Ψ + ⟪∇φ, Ψ⟫`. -/
theorem divergence_smul {φ : Vel d → ℝ} {Ψ : Vel d → Vel d} {v : Vel d}
    (hφ : DifferentiableAt ℝ φ v) (hΨ : DifferentiableAt ℝ Ψ v) :
    divergence (fun x => φ x • Ψ x) v = φ v * divergence Ψ v + ⟪gradient φ v, Ψ v⟫ := by
  have h : fderiv ℝ (fun x => φ x • Ψ x) v =
      φ v • fderiv ℝ Ψ v + (fderiv ℝ φ v).smulRight (Ψ v) :=
    (hφ.hasFDerivAt.smul hΨ.hasFDerivAt).fderiv
  rw [divergence, h, divergence, inner_gradient_left]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, smul_eq_mul]
  congr 1
  exact LinearMap.trace_smulRight (fderiv ℝ φ v : Vel d →ₗ[ℝ] ℝ) (Ψ v)

/-- If `F` is differentiable at `v` and `G` is differentiable at `v`, then `divergence (fun x => F
x - G x) v` equals `divergence F v - divergence G v`. -/
theorem divergence_sub' {F G : Vel d → Vel d} {v : Vel d} (hF : DifferentiableAt ℝ F v)
    (hG : DifferentiableAt ℝ G v) :
    divergence (fun x => F x - G x) v = divergence F v - divergence G v := by
  simp only [divergence, fderiv_fun_sub hF hG, ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- If `∀ i ∈ S, DifferentiableAt ℝ (F i) v`, then `divergence (fun x => ∑ i ∈ S, F i x) v`
expands as the sum `∑ i ∈ S, divergence (F i) v`. -/
theorem divergence_finsetSum {ι : Type*} (S : Finset ι) {F : ι → Vel d → Vel d} {v : Vel d}
    (hF : ∀ i ∈ S, DifferentiableAt ℝ (F i) v) :
    divergence (fun x => ∑ i ∈ S, F i x) v = ∑ i ∈ S, divergence (F i) v := by
  simp only [divergence, fderiv_fun_sum hF, ContinuousLinearMap.toLinearMap_sum, map_sum]

/-- `|∇ · H(v)| ≤ d ‖DH(v)‖`. -/
theorem abs_divergence_le (H : Vel d → Vel d) (v : Vel d) :
    |divergence H v| ≤ d * ‖fderiv ℝ H v‖ := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ 𝔟]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |⟪𝔟 j, (fderiv ℝ H v : Vel d →ₗ[ℝ] Vel d) (𝔟 j)⟫| ≤ ∑ _j : Fin d, ‖fderiv ℝ H v‖ := by
        refine Finset.sum_le_sum fun j _ => (abs_real_inner_le_norm _ _).trans ?_
        have h1 : ‖𝔟 j‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j
        rw [h1, one_mul]
        refine ((fderiv ℝ H v).le_opNorm _).trans ?_
        rw [h1, mul_one]
    _ = d * ‖fderiv ℝ H v‖ := by simp

/-! ### The non-divergence form -/

section NonDiv

variable {f g : Vel d → ℝ}

/-- **The non-divergence form of `Q`**: for `γ ≥ 0`, `f` differentiable with
`(1 + |w|)^{γ+2}(|f| + |∇f|) ∈ L¹`, and `g ∈ C²`,
`Q(f, g)(v) = Σⱼ ⟪A[f](v) ∇(∂ⱼg)(v), eⱼ⟫ − g(v) ∇ · b[f](v)`. -/
theorem collision_eq_nondiv (hγ : 0 ≤ γ) (hf : Differentiable ℝ f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖) (hg : ContDiff ℝ 2 g)
    (v : Vel d) :
    collision γ f g v = ∑ j, ⟪diffMatrix γ f v (gradient (fun x => fderiv ℝ g x (𝔟 j)) v), 𝔟 j⟫ -
      g v * divergence (drift γ f) v := by
  have hγ' : -1 < γ := by linarith
  have hfm : AEStronglyMeasurable f := hf.continuous.aestronglyMeasurable
  have hA : ∀ j, Differentiable ℝ fun x => diffMatrix γ f x (𝔟 j) := fun j =>
    (contDiff_diffMatrix hγ' hfm hfi _).differentiable one_ne_zero
  have hdg : ∀ j, Differentiable ℝ fun x => fderiv ℝ g x (𝔟 j) := fun j =>
    ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiff_const).differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hb : Differentiable ℝ (drift γ f) :=
    (contDiff_drift hγ' hf hfi hgi).differentiable one_ne_zero
  have e : landauFlux γ f g = fun x =>
      (∑ j, fderiv ℝ g x (𝔟 j) • diffMatrix γ f x (𝔟 j)) - g x • drift γ f x := by
    funext x
    rw [landauFlux, diffMatrix_gradient_eq_sum hγ' hfm hfi]
  have hS : DifferentiableAt ℝ (fun x => ∑ j, fderiv ℝ g x (𝔟 j) • diffMatrix γ f x (𝔟 j)) v :=
    (Differentiable.fun_sum fun j _ => (hdg j).smul (hA j)) v
  rw [collision_eq_divergence, e,
    divergence_sub' (F := fun x => ∑ j, fderiv ℝ g x (𝔟 j) • diffMatrix γ f x (𝔟 j))
      (G := fun x => g x • drift γ f x) hS ((hgd.smul hb) v),
    divergence_finsetSum (F := fun j x => fderiv ℝ g x (𝔟 j) • diffMatrix γ f x (𝔟 j)) _
      fun j _ => ((hdg j).smul (hA j)) v, divergence_smul (hgd v) (hb v)]
  simp_rw [divergence_smul ((hdg _) v) ((hA _) v)]
  -- `∇ · (A eⱼ) = ⟪eⱼ, b⟫`
  have hdivA : ∀ j, divergence (fun x => diffMatrix γ f x (𝔟 j)) v = ⟪𝔟 j, drift γ f v⟫ := by
    intro j
    rw [divergence, LinearMap.trace_eq_sum_inner _ 𝔟, ← sum_fderiv_diffMatrix_inner hγ hfm hfi]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  simp_rw [hdivA]
  have hpars : ∑ j, fderiv ℝ g v (𝔟 j) * ⟪𝔟 j, drift γ f v⟫ = ⟪gradient g v, drift γ f v⟫ := by
    simp_rw [← inner_gradient_left]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner _ _
  have hsym : ∀ j, ⟪gradient (fun x => fderiv ℝ g x (𝔟 j)) v, diffMatrix γ f v (𝔟 j)⟫ =
      ⟪diffMatrix γ f v (gradient (fun x => fderiv ℝ g x (𝔟 j)) v), 𝔟 j⟫ := by
    intro j
    have hfi' : Integrable fun w => (1 + ‖w - 0‖) ^ (γ + 2) * f w := by simpa using hfi
    rw [inner_diffMatrix_comm (by linarith) hfm hfi', real_inner_comm]
  simp_rw [Finset.sum_add_distrib, hpars, hsym]
  ring

end NonDiv

/-! ### The zeroth-order coefficient `∇ · b[f]` -/

/-- `|∇ · b[f](v)| ≤ d Σⱼ |∇²(A[f](·) eⱼ)(v)|`. -/
theorem abs_divergence_drift_le (hγ : 0 ≤ γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (hA : ∀ j, ContDiff ℝ 2 fun x => diffMatrix γ f x (𝔟 j)) (v : Vel d) :
    |divergence (drift γ f) v| ≤
      d * ∑ j, ‖iteratedFDeriv ℝ 2 (fun x => diffMatrix γ f x (𝔟 j)) v‖ := by
  set G : Fin d → Vel d → Vel d := fun j x => diffMatrix γ f x (𝔟 j) with hG
  have hG1 : ∀ j, ContDiff ℝ 1 (fderiv ℝ (G j)) := fun j =>
    (hA j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hH : ∀ j, Differentiable ℝ fun x => fderiv ℝ (G j) x (𝔟 j) := fun j =>
    ((hG1 j).clm_apply contDiff_const).differentiable one_ne_zero
  have e : drift γ f = fun x => ∑ j, fderiv ℝ (G j) x (𝔟 j) :=
    funext (drift_eq_sum_fderiv hγ hf hfi)
  rw [e, divergence_finsetSum _ fun j _ => (hH j) v]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (abs_divergence_le _ v).trans ?_
  gcongr
  have hd : DifferentiableAt ℝ (fderiv ℝ (G j)) v :=
    ((hG1 j).differentiable one_ne_zero) v
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add]
  have h2 : ‖fderiv ℝ (fderiv ℝ (G j)) v‖ = ‖iteratedFDeriv ℝ 2 (G j) v‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  rw [← h2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [ContinuousLinearMap.flip_apply]
  refine ((fderiv ℝ (fderiv ℝ (G j)) v h).le_opNorm _).trans ?_
  have h1 : ‖𝔟 j‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j
  rw [h1, mul_one]
  exact (fderiv ℝ (fderiv ℝ (G j)) v).le_opNorm h

end KineticTheory.Landau

end
