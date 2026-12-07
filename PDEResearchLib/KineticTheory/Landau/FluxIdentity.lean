import PDEResearchLib.KineticTheory.Landau.Scaling
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The kernel derivative and the flux identity for the Landau operator

For `γ > −1` the Landau kernel `Φ(z) = |z|^{γ+2}(I − ẑ ⊗ ẑ)` is `C¹` on all of `ℝᵈ` (it is
`O(|z|^{γ+2}) = o(|z|)` at the origin), and its row-wise divergence is
`∑ⱼ ∂ⱼ Φ(z) eⱼ = (∇ · Φ)(z) = −(d − 1)|z|^γ z` (`kernelDiv`). Integrating by parts in
`b[f](v) = ∫ f(w) (∇ · Φ)(v − w) dw` therefore gives

  `b[f](v) = ∫ Φ(v − w) ∇f(w) dw`,

and the Landau flux takes the symmetric form used throughout the kinetic literature:

  `A[f] ∇g − g b[f] = ∫ Φ(v − w) (f(w) ∇g(v) − g(v) ∇f(w)) dw`.

## Hypotheses

We assume `γ > −1` (the implosion paper uses `γ ∈ (√3, 2]`), so that `Φ` is differentiable at
`0` and its derivative is `O(|z|^{γ+1})`, bounded on compacts. The function `f` must be
differentiable with `(1 + |w|)^{γ+2} f` and `(1 + |w|)^{γ+2} |∇f|` integrable; these are exactly
the weights making every integral in the integration by parts absolutely convergent
(`|Φ(z)| ≲ |z|^{γ+2}`, `|DΦ(z)| ≲ |z|^{γ+1}`). No assumption on `g` is needed.

## Main definitions

* `kernelLin γ z`: `Φ(z)` as a linear map;
* `kernelDeriv γ z e`: the derivative of `z ↦ Φ(z) e`.

## Main statements

* `kernel_eq`: `Φ(z) w = |z|^{γ+2} w − |z|^γ ⟪z, w⟫ z`;
* `hasFDerivAt_kernel`: `Φ(·) e` is differentiable everywhere when `γ > −1`;
* `sum_kernelDeriv`: `∑ⱼ (DΦ(z) eⱼ) eⱼ = (∇ · Φ)(z)` for any orthonormal basis `(eⱼ)`;
* `norm_kernel_le`, `norm_kernelDeriv_apply_le`: `|Φ(z)| ≤ 2|z|^{γ+2}`,
  `|DΦ(z)| ≤ (|γ + 2| + |γ| + 2)|z|^{γ+1}`;
* `drift_eq_integral_kernel_gradient`: `b[f](v) = ∫ Φ(v − w) ∇f(w) dw`;
* `flux_eq_integral`: `A[f]∇g − g b[f] = ∫ Φ(v − w)(f(w)∇g(v) − g(v)∇f(w)) dw`.
-/

open MeasureTheory Real Filter Asymptotics Topology

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Algebra of the kernel -/

/-- Explicit form of the kernel: `Φ(z) w = |z|^{γ+2} w − |z|^γ ⟪z, w⟫ z` (valid for all `γ`,
including at `z = 0`). -/
theorem kernel_eq (γ : ℝ) (z w : Vel d) :
    kernel γ z w = ‖z‖ ^ (γ + 2) • w - (‖z‖ ^ γ * ⟪z, w⟫) • z := by
  by_cases hz : z = 0
  · subst hz; simp [kernel, perpProj]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp only [kernel, perpProj, smul_sub, smul_smul]
  congr 2
  rw [rpow_add hpos, rpow_two]
  field_simp

/-- The kernel `Φ(z)` as a linear map. -/
def kernelLin (γ : ℝ) (z : Vel d) : Vel d →ₗ[ℝ] Vel d where
  toFun := kernel γ z
  map_add' w w' := by
    simp only [kernel_eq, inner_add_right, smul_add, mul_add, add_smul]; abel
  map_smul' a w := kernel_smul_right γ a z w

/-- `kernelLin γ z w` equals `kernel γ z w`. -/
@[simp] theorem kernelLin_apply (γ : ℝ) (z w : Vel d) : kernelLin γ z w = kernel γ z w := rfl

/-- If `γ ≠ -2`, then `kernel γ 0 w` vanishes. -/
theorem kernel_zero_left {γ : ℝ} (hγ : γ ≠ -2) (w : Vel d) : kernel γ 0 w = 0 := by
  simp [kernel, zero_rpow (show γ + 2 ≠ 0 by contrapose! hγ; linarith)]

/-- `|Φ(z) w| ≤ 2 |z|^{γ+2} |w|`. -/
theorem norm_kernel_le (γ : ℝ) (z w : Vel d) : ‖kernel γ z w‖ ≤ 2 * ‖z‖ ^ (γ + 2) * ‖w‖ := by
  rw [kernel_eq]
  by_cases hz : z = 0
  · subst hz
    simp only [norm_zero, inner_zero_left, mul_zero, zero_smul, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg le_rfl _)]
    nlinarith [rpow_nonneg (le_refl (0 : ℝ)) (γ + 2), norm_nonneg w]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2 : ‖z‖ ^ (γ + 2) = ‖z‖ ^ γ * ‖z‖ ^ 2 := by rw [rpow_add hpos, rpow_two]
  have hγ0 : 0 ≤ ‖z‖ ^ γ := rpow_nonneg hpos.le _
  calc ‖‖z‖ ^ (γ + 2) • w - (‖z‖ ^ γ * ⟪z, w⟫) • z‖
      ≤ ‖‖z‖ ^ (γ + 2) • w‖ + ‖(‖z‖ ^ γ * ⟪z, w⟫) • z‖ := norm_sub_le _ _
    _ = ‖z‖ ^ (γ + 2) * ‖w‖ + ‖z‖ ^ γ * |⟪z, w⟫| * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (rpow_nonneg hpos.le _), abs_of_nonneg hγ0]
    _ ≤ ‖z‖ ^ (γ + 2) * ‖w‖ + ‖z‖ ^ γ * (‖z‖ * ‖w‖) * ‖z‖ := by
        gcongr; exact abs_real_inner_le_norm z w
    _ = 2 * ‖z‖ ^ (γ + 2) * ‖w‖ := by rw [h2]; ring

/-! ### The derivative of the kernel -/

/-- The derivative of `z ↦ Φ(z) e`:
`h ↦ (γ+2)|z|^γ ⟪z,h⟫ e − (γ|z|^{γ−2}⟪z,e⟫⟪z,h⟫ + |z|^γ⟪e,h⟫) z − |z|^γ⟪z,e⟫ h`. -/
def kernelDeriv (γ : ℝ) (z e : Vel d) : Vel d →L[ℝ] Vel d :=
  ((γ + 2) * ‖z‖ ^ γ) • (innerSL ℝ z).smulRight e
    - (γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫) • (innerSL ℝ z).smulRight z
    - ‖z‖ ^ γ • (innerSL ℝ e).smulRight z
    - (‖z‖ ^ γ * ⟪z, e⟫) • ContinuousLinearMap.id ℝ (Vel d)

/-- `kernelDeriv γ z e h` equals `((γ + 2) * ‖z‖ ^ γ * ⟪z, h⟫) • e - (γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫ *
⟪z, h⟫ + ‖z‖ ^ γ * ⟪e, h⟫) • z - (‖z‖ ^ γ * ⟪z, e⟫) • h`. -/
theorem kernelDeriv_apply (γ : ℝ) (z e h : Vel d) :
    kernelDeriv γ z e h = ((γ + 2) * ‖z‖ ^ γ * ⟪z, h⟫) • e
      - (γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫ * ⟪z, h⟫ + ‖z‖ ^ γ * ⟪e, h⟫) • z
      - (‖z‖ ^ γ * ⟪z, e⟫) • h := by
  simp only [kernelDeriv, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply]
  module

/-- `kernelDeriv γ 0 e` vanishes. -/
theorem kernelDeriv_zero (γ : ℝ) (e : Vel d) : kernelDeriv γ 0 e = 0 := by
  ext1 h; simp [kernelDeriv_apply]

/-- For `γ > −1`, `z ↦ Φ(z) e` is differentiable everywhere, with derivative `kernelDeriv`. -/
theorem hasFDerivAt_kernel {γ : ℝ} (hγ : -1 < γ) (z e : Vel d) :
    HasFDerivAt (fun x => kernel γ x e) (kernelDeriv γ z e) z := by
  have hp : 1 < γ + 2 := by linarith
  by_cases hz : z = 0
  · subst hz
    rw [kernelDeriv_zero]
    have h0 := (hasFDerivAt_norm_rpow (0 : Vel d) hp).isLittleO
    simp only [norm_zero, map_zero, smul_zero, zero_apply, sub_zero,
      zero_rpow (by linarith : γ + 2 ≠ 0)] at h0
    refine .of_isLittleO ?_
    simp only [kernel_zero_left (by linarith : γ ≠ -2), sub_zero,
      zero_apply]
    refine IsBigO.trans_isLittleO ?_ h0
    refine IsBigO.of_bound (2 * ‖e‖) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg x) _)]
    linarith [norm_kernel_le γ x e]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := (hasFDerivAt_norm_rpow z hp).smul_const e
  have hsq := ((hasFDerivAt_id z).norm_sq).rpow_const (p := γ / 2)
    (Or.inl (by simp [hz]))
  have hfun : (fun x : Vel d => (‖id x‖ ^ 2) ^ (γ / 2)) = fun x => ‖x‖ ^ γ := by
    funext x
    rw [id, ← rpow_natCast, ← rpow_mul (norm_nonneg x)]
    congr 1; push_cast; ring
  rw [hfun] at hsq
  have h2 := (hsq.mul (innerSL ℝ e).hasFDerivAt).smul (hasFDerivAt_id z)
  have hE : (fun x => kernel γ x e) =
      fun x => ‖x‖ ^ (γ + 2) • e - (‖x‖ ^ γ * innerSL ℝ e x) • id x := by
    funext x; rw [kernel_eq, innerSL_apply_apply, real_inner_comm, id]
  rw [hE]
  refine (h1.sub h2).congr_fderiv ?_
  ext1 h
  have hr : (‖z‖ ^ 2) ^ (γ / 2 - 1) = ‖z‖ ^ (γ - 2) := by
    rw [← rpow_natCast, ← rpow_mul (norm_nonneg z)]; congr 1; push_cast; ring
  simp only [kernelDeriv_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id,
    hr, show γ + 2 - 2 = γ by ring, smul_eq_mul, Pi.mul_apply]
  rw [real_inner_comm e z]
  module

/-- The row-wise divergence of `Φ`: `∑ⱼ (DΦ(z) eⱼ) eⱼ = (∇ · Φ)(z) = −(d − 1)|z|^γ z` for any
orthonormal basis `(eⱼ)` of `ℝᵈ`. -/
theorem sum_kernelDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Vel d)) (γ : ℝ)
    (z : Vel d) : ∑ j, kernelDeriv γ z (b j) (b j) = kernelDiv γ z := by
  by_cases hz : z = 0
  · subst hz; simp [kernelDeriv_zero, kernelDiv]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcard : (Fintype.card ι : ℝ) = d := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_euclideanSpace_fin]
  have hr : ‖z‖ ^ (γ - 2) * ‖z‖ ^ 2 = ‖z‖ ^ γ := by
    rw [← rpow_two, ← rpow_add hpos]; ring_nf
  have hterm : ∀ j, kernelDeriv γ z (b j) (b j) =
      ((γ + 1) * ‖z‖ ^ γ) • (⟪b j, z⟫ • b j)
        - (γ * ‖z‖ ^ (γ - 2) * (⟪z, b j⟫ * ⟪b j, z⟫) + ‖z‖ ^ γ) • z := by
    intro j
    rw [kernelDeriv_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 j, real_inner_comm z]
    module
  have hsum : ∑ j, (γ * ‖z‖ ^ (γ - 2) * (⟪z, b j⟫ * ⟪b j, z⟫) + ‖z‖ ^ γ) =
      γ * ‖z‖ ^ (γ - 2) * ‖z‖ ^ 2 + Fintype.card ι * ‖z‖ ^ γ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner,
      real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, b.sum_repr', hsum, mul_assoc, hr, hcard, kernelDiv]
  module

/-- `|DΦ(z)[h] e| ≤ (|γ + 2| + |γ| + 2) |z|^{γ+1} |e| |h|`. -/
theorem norm_kernelDeriv_apply_le (γ : ℝ) (z e h : Vel d) :
    ‖kernelDeriv γ z e h‖ ≤ (|γ + 2| + |γ| + 2) * ‖z‖ ^ (γ + 1) * ‖e‖ * ‖h‖ := by
  by_cases hz : z = 0
  · subst hz
    rw [kernelDeriv_zero, zero_apply, norm_zero]
    have := rpow_nonneg (le_refl (0 : ℝ)) (γ + 1)
    have : 0 ≤ |γ + 2| + |γ| + 2 := by positivity
    positivity
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hA : ‖z‖ ^ (γ + 1) = ‖z‖ ^ γ * ‖z‖ := rpow_add_one hpos.ne' γ
  have hA2 : ‖z‖ ^ (γ - 2) * ‖z‖ ^ 3 = ‖z‖ ^ γ * ‖z‖ := by
    rw [← hA, ← rpow_natCast, ← rpow_add hpos]; congr 1; push_cast; ring
  have hg0 : 0 ≤ ‖z‖ ^ γ := rpow_nonneg hpos.le _
  have hg2 : 0 ≤ ‖z‖ ^ (γ - 2) := rpow_nonneg hpos.le _
  have hze := abs_real_inner_le_norm z e
  have hzh := abs_real_inner_le_norm z h
  have heh := abs_real_inner_le_norm e h
  rw [kernelDeriv_apply]
  calc _ ≤ ‖((γ + 2) * ‖z‖ ^ γ * ⟪z, h⟫) • e‖
        + ‖(γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫ * ⟪z, h⟫ + ‖z‖ ^ γ * ⟪e, h⟫) • z‖
        + ‖(‖z‖ ^ γ * ⟪z, e⟫) • h‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = |γ + 2| * ‖z‖ ^ γ * |⟪z, h⟫| * ‖e‖
        + |γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫ * ⟪z, h⟫ + ‖z‖ ^ γ * ⟪e, h⟫| * ‖z‖
        + ‖z‖ ^ γ * |⟪z, e⟫| * ‖h‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
    _ ≤ |γ + 2| * ‖z‖ ^ γ * (‖z‖ * ‖h‖) * ‖e‖
        + (|γ| * ‖z‖ ^ (γ - 2) * (‖z‖ * ‖e‖) * (‖z‖ * ‖h‖) + ‖z‖ ^ γ * (‖e‖ * ‖h‖)) * ‖z‖
        + ‖z‖ ^ γ * (‖z‖ * ‖e‖) * ‖h‖ := by
      gcongr
      calc |γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫ * ⟪z, h⟫ + ‖z‖ ^ γ * ⟪e, h⟫|
          ≤ |γ * ‖z‖ ^ (γ - 2) * ⟪z, e⟫ * ⟪z, h⟫| + |‖z‖ ^ γ * ⟪e, h⟫| := abs_add_le _ _
        _ = |γ| * ‖z‖ ^ (γ - 2) * |⟪z, e⟫| * |⟪z, h⟫| + ‖z‖ ^ γ * |⟪e, h⟫| := by
          simp only [abs_mul, abs_of_nonneg hg2, abs_of_nonneg hg0]
        _ ≤ _ := by gcongr
    _ = (|γ + 2| + |γ| + 2) * ‖z‖ ^ (γ + 1) * ‖e‖ * ‖h‖ := by
      rw [hA]; linear_combination (|γ| * ‖e‖ * ‖h‖) * hA2

/-- `|v − w|^q ≤ (1 + |v|)^p (1 + |w|)^p` for `0 ≤ q ≤ p`. -/
theorem norm_sub_rpow_le {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (v w : Vel d) :
    ‖v - w‖ ^ q ≤ (1 + ‖v‖) ^ p * (1 + ‖w‖) ^ p := by
  have h1 : 1 ≤ 1 + ‖v - w‖ := by linarith [norm_nonneg (v - w)]
  calc ‖v - w‖ ^ q ≤ (1 + ‖v - w‖) ^ q := by gcongr; linarith
    _ ≤ (1 + ‖v - w‖) ^ p := rpow_le_rpow_of_exponent_le h1 hqp
    _ ≤ ((1 + ‖v‖) * (1 + ‖w‖)) ^ p := by
        gcongr
        · linarith [hq.trans hqp]
        · nlinarith [norm_sub_le v w, norm_nonneg v, norm_nonneg w]
    _ = (1 + ‖v‖) ^ p * (1 + ‖w‖) ^ p := mul_rpow (by positivity) (by positivity)

/-! ### Integration by parts -/

section IBP

variable {γ : ℝ} {f : Vel d → ℝ}

/-- If `-1 < γ`, then `fun z : Vel d => kernel γ z e` is continuous. -/
theorem continuous_kernel (hγ : -1 < γ) (e : Vel d) : Continuous fun z : Vel d => kernel γ z e :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_kernel hγ z e).continuousAt

/-- If `-1 < γ`, then the Fréchet derivative of `fun x => kernel γ (v - x) e` at `w` is
`(kernelDeriv γ (v - w) e).comp (-ContinuousLinearMap.id ℝ (Vel d))`. -/
theorem hasFDerivAt_kernel_sub (hγ : -1 < γ) (v e w : Vel d) :
    HasFDerivAt (fun x => kernel γ (v - x) e)
      ((kernelDeriv γ (v - w) e).comp (-ContinuousLinearMap.id ℝ (Vel d))) w :=
  (hasFDerivAt_kernel hγ (v - w) e).comp w ((hasFDerivAt_id w).const_sub v)

/-- If `-1 < γ`, then `fderiv ℝ (fun x => kernel γ (v - x) e) w h` equals `-kernelDeriv γ (v - w)
e h`. -/
theorem fderiv_kernel_sub_apply (hγ : -1 < γ) (v e w h : Vel d) :
    fderiv ℝ (fun x => kernel γ (v - x) e) w h = -kernelDeriv γ (v - w) e h := by
  rw [(hasFDerivAt_kernel_sub hγ v e w).fderiv]; simp

/-- `w ↦ f(w) Φ(v − w) e` is integrable when `(1 + |w|)^{γ+2} f` is. -/
theorem integrable_smul_kernel (hγ : -1 < γ) (hf : AEStronglyMeasurable f)
    (hfi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * f w)) (v e : Vel d) :
    Integrable (fun w => f w • kernel γ (v - w) e) := by
  refine Integrable.mono' (hfi.norm.const_mul (2 * (1 + ‖v‖) ^ (γ + 2) * ‖e‖))
    (hf.smul ((continuous_kernel hγ e).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le (q := γ + 2) (p := γ + 2) (by linarith) le_rfl v w
  have hk := norm_kernel_le γ (v - w) e
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs ((1 + ‖w‖) ^ _),
    abs_of_nonneg hW, Real.norm_eq_abs]
  calc |f w| * ‖kernel γ (v - w) e‖
      ≤ |f w| * (2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖e‖) := by
        gcongr; exact hk.trans (by gcongr)
    _ = _ := by ring

/-- `w ↦ ∂ₑ f(w) Φ(v − w) e'` is integrable when `(1 + |w|)^{γ+2} |∇f|` is. -/
theorem integrable_fderiv_smul_kernel (hγ : -1 < γ)
    (hgi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖)) (v e e' : Vel d) :
    Integrable (fun w => fderiv ℝ f w e • kernel γ (v - w) e') := by
  refine Integrable.mono' (hgi.const_mul (2 * (1 + ‖v‖) ^ (γ + 2) * ‖e‖ * ‖e'‖))
    ((measurable_fderiv_apply_const ℝ f e).aestronglyMeasurable.smul
      ((continuous_kernel hγ e').comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le (q := γ + 2) (p := γ + 2) (by linarith) le_rfl v w
  have hk := norm_kernel_le γ (v - w) e'
  have hd : |fderiv ℝ f w e| ≤ ‖gradient f w‖ * ‖e‖ := by
    rw [← inner_gradient_left]; exact abs_real_inner_le_norm _ _
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  rw [norm_smul, Real.norm_eq_abs]
  calc |fderiv ℝ f w e| * ‖kernel γ (v - w) e'‖
      ≤ (‖gradient f w‖ * ‖e‖) * (2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖e'‖) := by
        gcongr; exact hk.trans (by gcongr)
    _ = _ := by ring

/-- `w ↦ f(w) DΦ(v − w)[h] e` is integrable when `(1 + |w|)^{γ+2} f` is. -/
theorem integrable_smul_kernelDeriv (hγ : -1 < γ) (hf : AEStronglyMeasurable f)
    (hfi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * f w)) (v e h : Vel d) :
    Integrable (fun w => f w • kernelDeriv γ (v - w) e h) := by
  have hmeas : Measurable fun w : Vel d => kernelDeriv γ (v - w) e h := by
    have : (fun w : Vel d => kernelDeriv γ (v - w) e h) =
        (fun z => fderiv ℝ (fun x => kernel γ x e) z h) ∘ (fun w => v - w) := by
      funext w; simp [(hasFDerivAt_kernel hγ (v - w) e).fderiv]
    rw [this]
    exact (measurable_fderiv_apply_const ℝ _ h).comp (measurable_const.sub measurable_id)
  refine Integrable.mono'
    (hfi.norm.const_mul ((|γ + 2| + |γ| + 2) * (1 + ‖v‖) ^ (γ + 2) * ‖e‖ * ‖h‖))
    (hf.smul hmeas.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le (q := γ + 1) (p := γ + 2) (by linarith) (by linarith) v w
  have hk := norm_kernelDeriv_apply_le γ (v - w) e h
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  have hC : 0 ≤ |γ + 2| + |γ| + 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs ((1 + ‖w‖) ^ _),
    abs_of_nonneg hW, Real.norm_eq_abs]
  calc |f w| * ‖kernelDeriv γ (v - w) e h‖
      ≤ |f w| * ((|γ + 2| + |γ| + 2) * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖e‖
          * ‖h‖) := by
        gcongr; exact hk.trans (by gcongr)
    _ = _ := by ring

/-- Expansion of `Φ(z) ∇f(w)` along an orthonormal basis. -/
theorem kernel_gradient_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Vel d))
    (γ : ℝ) (f : Vel d → ℝ) (z w : Vel d) :
    kernel γ z (gradient f w) = ∑ j, fderiv ℝ f w (b j) • kernel γ z (b j) := by
  conv_lhs => rw [← b.sum_repr' (gradient f w)]
  rw [← kernelLin_apply, map_sum]
  simp only [map_smul, kernelLin_apply, real_inner_comm, inner_gradient_left]

/-- If `-1 < γ` and `fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖` is integrable, then `fun w =>
kernel γ (v - w) (gradient f w)` is integrable. -/
theorem integrable_kernel_gradient (hγ : -1 < γ)
    (hgi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖)) (v : Vel d) :
    Integrable (fun w => kernel γ (v - w) (gradient f w)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  simp_rw [kernel_gradient_eq_sum b]
  exact integrable_finsetSum _ fun j _ => integrable_fderiv_smul_kernel hγ hgi v (b j) (b j)

/-- **Integration by parts for the drift.** For `γ > −1` and differentiable `f` with
`(1 + |w|)^{γ+2} f` and `(1 + |w|)^{γ+2} |∇f|` integrable,
`b[f](v) = ∫ Φ(v − w) ∇f(w) dw`. -/
theorem drift_eq_integral_kernel_gradient (hγ : -1 < γ) (hf : Differentiable ℝ f)
    (hfi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * f w))
    (hgi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖)) (v : Vel d) :
    drift γ f v = ∫ w, kernel γ (v - w) (gradient f w) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfm : AEStronglyMeasurable f := hf.continuous.aestronglyMeasurable
  have hibp : ∀ j, ∫ w, fderiv ℝ f w (b j) • kernel γ (v - w) (b j) =
      ∫ w, f w • kernelDeriv γ (v - w) (b j) (b j) := by
    intro j
    have hcongr : (fun w => f w • fderiv ℝ (fun x => kernel γ (v - x) (b j)) w (b j)) =
        fun w => -(f w • kernelDeriv γ (v - w) (b j) (b j)) := by
      funext w; rw [fderiv_kernel_sub_apply hγ, smul_neg]
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := f) (g := fun w => kernel γ (v - w) (b j)) (v := b j)
      (integrable_fderiv_smul_kernel hγ hgi v (b j) (b j))
      (by rw [hcongr]; exact (integrable_smul_kernelDeriv hγ hfm hfi v (b j) (b j)).neg)
      (integrable_smul_kernel hγ hfm hfi v (b j))
      (fun x _ => hf x) (fun x _ => (hasFDerivAt_kernel_sub hγ v (b j) x).differentiableAt)
    rw [hcongr, integral_neg, neg_inj] at h
    exact h.symm
  simp_rw [kernel_gradient_eq_sum b]
  rw [integral_finsetSum _ fun j _ => integrable_fderiv_smul_kernel hγ hgi v (b j) (b j),
    Finset.sum_congr rfl fun j _ => hibp j,
    ← integral_finsetSum _ fun j _ => integrable_smul_kernelDeriv hγ hfm hfi v (b j) (b j)]
  simp only [drift, ← Finset.smul_sum, sum_kernelDeriv]

/-- **The Landau flux identity.** For `γ > −1` and differentiable `f` with
`(1 + |w|)^{γ+2} f` and `(1 + |w|)^{γ+2} |∇f|` integrable, and any `g`,
`A[f](v)∇g(v) − g(v) b[f](v) = ∫ Φ(v − w)(f(w)∇g(v) − g(v)∇f(w)) dw`. -/
theorem flux_eq_integral (hγ : -1 < γ) (hf : Differentiable ℝ f)
    (hfi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * f w))
    (hgi : Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖))
    (g : Vel d → ℝ) (v : Vel d) :
    diffMatrix γ f v (gradient g v) - g v • drift γ f v =
      ∫ w, (f w • kernel γ (v - w) (gradient g v)
        - g v • kernel γ (v - w) (gradient f w)) := by
  have h2 : Integrable (fun w => g v • kernel γ (v - w) (gradient f w)) :=
    (integrable_kernel_gradient hγ hgi v).smul (g v)
  rw [integral_sub (integrable_smul_kernel hγ hf.continuous.aestronglyMeasurable hfi v _) h2,
    integral_smul,
    drift_eq_integral_kernel_gradient hγ hf hfi hgi]
  rfl

end IBP

end KineticTheory.Landau
