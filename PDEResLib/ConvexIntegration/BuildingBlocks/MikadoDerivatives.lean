import PDEResLib.ConvexIntegration.BuildingBlocks.MikadoIntegrals

/-!
# Mikado densities and fields, III: first derivatives

The pipe is a product of one-dimensional factors, so its partial derivatives are again products
(`pd_pipe`): `∂ₗ pipe = (∏_{k ≠ l} factorₖ(xₖ)) · factorₗ'(xₗ)`, with
`factorₗ' = μ · pbump μ φ'(· − j/d)` for `l ≠ j` and `0` for `l = j`. Consequently

  `∫_𝕋 |∂ₗ pipe|^r = μ^r (μ⁻¹ ‖φ'‖_{L^r}^r) (μ⁻¹ ‖φ‖_{L^r}^r)^{d−2}`   (`l ≠ j`)

(`integral_abs_pd_pipe_rpow`), which is the derivative part of Proposition 4.1(b):
`‖D Θ^j_μ‖_{L^r} ≲ μ^{a + 1 − (d−1)/r}` and `‖D W^j_μ‖_{L^r} ≲ μ^{b + 1 − (d−1)/r}`.
-/

open MeasureTheory Set Torus
open scoped ContDiff ENNReal

namespace ConvexIntegration

variable {d : ℕ} (P : Profile) {μ : ℝ}

/-! ### Derivatives of the factors and of the pipe -/

/-- If `2 ≤ μ`, then the derivative of `pipeFactor P μ j i` is given pointwise by `fun t ↦ if i =
j then 0 else μ * pbump μ (deriv P.φ) (t - (j : ℝ) / d)`. -/
theorem deriv_pipeFactor (hμ : 2 ≤ μ) (j i : Fin d) :
    deriv (pipeFactor P μ j i)
      = fun t ↦ if i = j then 0 else μ * pbump μ (deriv P.φ) (t - (j : ℝ) / d) := by
  funext t
  by_cases hij : i = j
  · subst hij
    have : pipeFactor P μ i i = fun _ ↦ 1 := funext (pipeFactor_self P μ i)
    simp [this]
  · simp only [ite_eq_right hij]
    have hfun : pipeFactor P μ j i = pbump μ P.φ ∘ fun t ↦ t - (j : ℝ) / d := by
      funext s; exact pipeFactor_of_ne P μ hij s
    have hd : HasDerivAt (pbump μ P.φ) (deriv (pbump μ P.φ) (t - (j : ℝ) / d)) (t - (j : ℝ) / d) :=
      ((pbump.contDiff P.smooth P.support_subset hμ).differentiable (by simp) _).hasDerivAt
    rw [hfun, (hd.comp t ((hasDerivAt_id' t).sub_const _)).deriv, mul_one,
      pbump.deriv_eq (P.smooth.differentiable (by simp)) P.support_subset hμ]

/-- If `2 ≤ μ`, then the derivative of `pipeFactor P μ j i` is continuous. -/
theorem pipeFactor_deriv_continuous (hμ : 2 ≤ μ) (j i : Fin d) :
    Continuous (deriv (pipeFactor P μ j i)) :=
  (pipeFactor_contDiff P hμ j i).continuous_deriv (WithTop.coe_le_coe.2 le_top)

/-- `∂ₗ pipe = (∏_{k ≠ l} factorₖ(xₖ)) · factorₗ'(xₗ)`. -/
theorem pd_pipe (hμ : 2 ≤ μ) (j l : Fin d) :
    pd l (pipe P μ j) = fun x ↦
      (∏ k ∈ Finset.univ.erase l, pipeFactor P μ j k (x k)) * deriv (pipeFactor P μ j l) (x l) := by
  funext x
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ pipeFactor P μ j i (x i)) x := fun i _ ↦
    ((pipeFactor_contDiff P hμ j i).comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)).differentiable (by simp)
      x
  change fderiv ℝ (fun x ↦ ∏ i, pipeFactor P μ j i (x i)) x (Pi.single l 1) = _
  rw [fderiv_finsetProd hg]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hfd : ∀ i, fderiv ℝ (fun x : Fin d → ℝ ↦ pipeFactor P μ j i (x i)) x (Pi.single l 1)
      = if i = l then deriv (pipeFactor P μ j i) (x i) else 0 := by
    intro i
    have h1 : HasDerivAt (pipeFactor P μ j i) (deriv (pipeFactor P μ j i) (x i)) (x i) :=
      ((pipeFactor_contDiff P hμ j i).differentiable (by simp) _).hasDerivAt
    have h2 : HasFDerivAt (fun x : Fin d → ℝ ↦ x i)
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply i x
    have := (h1.comp_hasFDerivAt x h2).fderiv
    rw [show (fun x : Fin d → ℝ ↦ pipeFactor P μ j i (x i)) = pipeFactor P μ j i ∘ fun x ↦ x i
      from rfl, this]
    simp [Pi.single_apply]
  simp_rw [hfd, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l]
  simp

/-- If `2 ≤ μ` and `l ≠ j`, then `pd l (pipe P μ j) x` equals `(∏ k ∈ Finset.univ.erase l,
pipeFactor P μ j k (x k)) * (μ * pbump μ (deriv P.φ) (x l - (j : ℝ) / d))`. -/
theorem pd_pipe_apply_of_ne (hμ : 2 ≤ μ) {j l : Fin d} (hlj : l ≠ j) (x : Fin d → ℝ) :
    pd l (pipe P μ j) x = (∏ k ∈ Finset.univ.erase l, pipeFactor P μ j k (x k))
      * (μ * pbump μ (deriv P.φ) (x l - (j : ℝ) / d)) := by
  rw [pd_pipe P hμ j l, deriv_pipeFactor P hμ j l]
  simp [hlj]

/-! ### `L^r` norms of the derivatives -/

/-- `∏ᵢ (if i = l then A else if i = j then 1 else c) = A c^{d−2}` for `l ≠ j`. -/
theorem prod_two_ite (A c : ℝ) {j l : Fin d} (hlj : l ≠ j) :
    (∏ i : Fin d, if i = l then A else if i = j then 1 else c) = A * c ^ (d - 2) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  simp only [ite_true]
  congr 1
  have hj : j ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨hlj.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj]
  simp only [ite_eq_right hlj.symm, ite_true, one_mul]
  rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, Finset.card_erase_of_mem hj,
    Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  · rfl
  · have hi' := Finset.mem_erase.1 hi
    have hi'' := Finset.mem_erase.1 hi'.2
    simp [hi'.1, hi''.1]

/-- `∫_𝕋 |∂ₗ pipe|^r = μ^r (μ⁻¹ ∫|φ'|^r) (μ⁻¹ ∫|φ|^r)^{d−2}` for `l ≠ j`, `r > 0`. -/
theorem integral_abs_pd_pipe_rpow (hμ : 2 ≤ μ) {j l : Fin d} (hlj : l ≠ j) {r : ℝ} (hr : 0 < r) :
    ∫ x, |pd l (pipe P μ j) x| ^ r ∂(vol (Fin d))
      = (μ ^ r * (μ⁻¹ * ∫ s, |deriv P.φ s| ^ r)) * (μ⁻¹ * ∫ s, |P.φ s| ^ r) ^ (d - 2) := by
  have hμ0 : 0 < μ := by linarith
  set g : Fin d → ℝ → ℝ := fun i t ↦
    if i = l then |μ * pbump μ (deriv P.φ) (t - (j : ℝ) / d)| ^ r else |pipeFactor P μ j i t| ^ r
    with hgdef
  -- the integrand as a product over the coordinates
  have hprod : ∀ x : Fin d → ℝ, |pd l (pipe P μ j) x| ^ r = ∏ i, g i (x i) := by
    intro x
    rw [pd_pipe_apply_of_ne P hμ hlj x, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun i _ ↦ abs_nonneg _,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (x i)) (Finset.mem_univ l), mul_comm]
    congr 1
    · simp [hgdef]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hgdef, Finset.ne_of_mem_erase hi]
  simp_rw [hprod]
  rw [integral_cube_prod g]
  have hG : Continuous fun t : ℝ ↦ |t| ^ r := continuous_abs.rpow_const fun _ ↦ Or.inr hr.le
  have hG0 : |(0 : ℝ)| ^ r = 0 := by simp [Real.zero_rpow hr.ne']
  have hval : ∀ i, (∫ t in Ico (0 : ℝ) 1, g i t)
      = if i = l then μ ^ r * (μ⁻¹ * ∫ s, |deriv P.φ s| ^ r)
        else if i = j then 1 else μ⁻¹ * ∫ s, |P.φ s| ^ r := by
    intro i
    by_cases hil : i = l
    · subst hil
      simp only [hgdef, ite_true]
      have : ∀ t, |μ * pbump μ (deriv P.φ) (t - (j : ℝ) / d)| ^ r
          = μ ^ r * |pbump μ (deriv P.φ) (t - (j : ℝ) / d)| ^ r := by
        intro t
        rw [abs_mul, abs_of_pos hμ0, Real.mul_rpow hμ0.le (abs_nonneg _)]
      simp_rw [this]
      rw [integral_const_mul, integral_Ico_eq_integral_Icc,
        integral_Icc_comp_pbump_sub (deriv P.φ) ((j : ℝ) / d) (fun t ↦ |t| ^ r),
        pbump.integral_Icc_comp (G := fun t ↦ |t| ^ r) P.deriv_support_subset (by linarith) hG0]
    · simp only [hgdef, ite_eq_right hil]
      rw [integral_Ico_pipeFactor P hμ j i (G := fun t ↦ |t| ^ r) hG0]
      by_cases hij : i = j <;> simp [hij, Real.one_rpow]
  simp_rw [hval]
  exact prod_two_ite _ _ hlj

end ConvexIntegration
