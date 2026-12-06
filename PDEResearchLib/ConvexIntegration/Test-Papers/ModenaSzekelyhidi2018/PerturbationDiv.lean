import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.Perturbation
import PDEResearchLib.ConvexIntegration.Library.BuildingBlocks.MikadoBlocks

/-!
# The perturbed field is divergence-free and the perturbed density has the right mean

* `Setup.div_u₁`: `div u₁ = 0`. Indeed `div w = η⁻¹ Σⱼ ∂ⱼ cWⱼ · (W^j_μ)ⱼ(λ·)` (the Mikado fields are
  divergence-free, also after dilation) and `w_c` was built with the bilinear antidivergence exactly
  to cancel this: `div w_c = −div w`. The two hypotheses of `div_bilinearAntidiv` are checked here:
  `∫ (W^j_μ)ⱼ(λ·) = 0` (dilation invariance and `∫ pipe = 0`) and
  `∫ ∂ⱼ cWⱼ · (W^j_μ)ⱼ(λ·) = ∫ div (cWⱼ W^j_μ(λ·)) = 0`.
* `Setup.integral_ϑ_add_ϑc`: `∫_𝕋 (ϑ(t) + ϑ_c(t)) = 0`, so `ρ₁(t)` and `ρ₀(t)` have the same mean.
-/

open MeasureTheory Set Torus Filter
open scoped ContDiff ENNReal


namespace ConvexIntegration.ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

/-! ### The Mikado fields stay divergence-free after dilation -/

theorem div_Wlam (j : Fin (n + 1)) : div (S.Wlam j) = 0 := by
  funext x
  show div (fun y => mikadoField S.P S.b S.μ j ((S.lam : ℝ) • y)) x = 0
  rw [div_comp_const_smul, div_mikadoField S.P S.two_le_μ S.b j]
  simp

/-! ### Mean-zero facts -/

theorem integral_gW (j : Fin (n + 1)) : ∫ x, S.gW j x ∂(vol (Fin (n + 1))) = 0 :=
  integral_density S.P S.two_le_d S.two_le_μ j

theorem integral_gWlam (j : Fin (n + 1)) :
    ∫ x, S.gW j ((S.lam : ℝ) • x) ∂(vol (Fin (n + 1))) = 0 :=
  integral_mikadoDensity_nsmul S.P S.two_le_d S.two_le_μ S.lam_ne j

/-- `Σᵢ ∂ᵢ f · (W^j_μ)ᵢ(λ·) = ∂ⱼ f · (W^j_μ)ⱼ(λ·)`. -/
theorem sum_pd_mul_Wlam (f : (Fin (n + 1) → ℝ) → ℝ) (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    ∑ i, pd i f x * S.Wlam j x i = pd j f x * S.gW j ((S.lam : ℝ) • x) := by
  simp only [Wlam_eq, Pi.smul_apply, smul_eq_mul, unitVec_apply]
  simp [Finset.sum_ite_eq', mul_comm]

/-- `∫ ∂ⱼ cWⱼ(t) · (W^j_μ)ⱼ(λ·) = 0` (it is the integral of a divergence). -/
theorem integral_pd_cW_mul_gWlam (t : ℝ) (j : Fin (n + 1)) :
    ∫ x, pd j (S.cW j t) x * S.gW j ((S.lam : ℝ) • x) ∂(vol (Fin (n + 1))) = 0 := by
  have hf : ContDiff ℝ 1 (S.cW j t) :=
    ((S.cW_smooth j).contDiff_slice t).of_le (by exact_mod_cast le_top)
  have hF : ContDiff ℝ 1 (S.Wlam j) := (S.Wlam_contDiff j).of_le (by exact_mod_cast le_top)
  have h := integral_mul_div hf hF ((S.cW_smooth j).periodic t) (S.Wlam_periodic j)
  rw [S.div_Wlam j] at h
  simp only [Pi.zero_apply, mul_zero, integral_zero] at h
  have h2 : ∫ x, ∑ i, pd i (S.cW j t) x * S.Wlam j x i ∂(vol (Fin (n + 1))) = 0 :=
    neg_eq_zero.1 h.symm
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (S.sum_pd_mul_Wlam (S.cW j t) j x).symm

/-! ### The divergence of `w` and `w_c` -/

theorem div_w (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (S.w t) x = S.η⁻¹ * ∑ j, pd j (S.cW j t) x * S.gW j ((S.lam : ℝ) • x) := by
  have hcW : ∀ j, Differentiable ℝ (S.cW j t) := fun j =>
    ((S.cW_smooth j).contDiff_slice t).differentiable (by simp)
  have hW : ∀ j, Differentiable ℝ (S.Wlam j) := fun j =>
    (S.Wlam_contDiff j).differentiable (by simp)
  have hterm : ∀ j, Differentiable ℝ fun y => S.cW j t y • S.Wlam j y := fun j =>
    (hcW j).smul (hW j)
  show div (S.η⁻¹ • fun x => ∑ j, S.cW j t x • S.Wlam j x) x = _
  have hsum : Differentiable ℝ fun x => ∑ j, S.cW j t x • S.Wlam j x :=
    Differentiable.fun_sum fun j _ => hterm j
  rw [div_const_smul (F := fun x => ∑ j, S.cW j t x • S.Wlam j x) hsum S.η⁻¹]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [div_sum Finset.univ (fun j _ => hterm j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_smul (hcW j) (hW j)]
  simp only
  rw [S.div_Wlam j, Pi.zero_apply, mul_zero, add_zero, Wlam_eq,
    dotProduct_grad_smul_unitVec, mul_comm]

theorem div_wc (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (S.wc t) x = -(S.η⁻¹ * ∑ j, pd j (S.cW j t) x * S.gW j ((S.lam : ℝ) • x)) := by
  have hf2 : ∀ j, ContDiff ℝ 2 (pd j (S.cW j t)) := fun j =>
    (contDiff_pd_smooth ((S.cW_smooth j).contDiff_slice t) j).of_le (WithTop.coe_le_coe.2 le_top)
  have hh1 : ∀ j, ContDiff ℝ 1 fun y => S.gW j ((S.lam : ℝ) • y) := fun j =>
    (S.gWlam_contDiff j).of_le (by exact_mod_cast le_top)
  have hterm : ∀ j, Differentiable ℝ
      (bilinearAntidiv (pd j (S.cW j t)) fun y => S.gW j ((S.lam : ℝ) • y)) := fun j =>
    (contDiff_bilinearAntidiv (n := 1)
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _ by norm_num; exact hf2 j) (hh1 j)).differentiable
      one_ne_zero
  show div ((-(S.η⁻¹)) • fun x =>
    ∑ j, bilinearAntidiv (pd j (S.cW j t)) (fun y => S.gW j ((S.lam : ℝ) • y)) x) x = _
  have hsum : Differentiable ℝ fun x =>
      ∑ j, bilinearAntidiv (pd j (S.cW j t)) (fun y => S.gW j ((S.lam : ℝ) • y)) x :=
    Differentiable.fun_sum fun j _ => hterm j
  rw [div_const_smul (F := fun x =>
    ∑ j, bilinearAntidiv (pd j (S.cW j t)) (fun y => S.gW j ((S.lam : ℝ) • y)) x) hsum (-(S.η⁻¹))]
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul]
  congr 1
  rw [div_sum Finset.univ (fun j _ => hterm j)]
  beta_reduce
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_bilinearAntidiv (((S.cW_smooth j).periodic t).pd j) (hf2 j) (S.gWlam_periodic j)
    (hh1 j) (S.integral_gWlam j) (S.integral_pd_cW_mul_gWlam t j)]

/-- **`u₁` is divergence-free.** -/
theorem div_u₁ (t : ℝ) (x : Fin (n + 1) → ℝ) : div (S.u₁ t) x = 0 := by
  have hu : Differentiable ℝ (S.u₀ t) := (S.sol.u_smooth.contDiff_slice t).differentiable (by simp)
  have hw : Differentiable ℝ (S.w t) := (S.w_smooth.contDiff_slice t).differentiable (by simp)
  have hwc : Differentiable ℝ (S.wc t) := (S.wc_smooth.contDiff_slice t).differentiable (by simp)
  have : S.u₁ t = (S.u₀ t + S.w t) + S.wc t := rfl
  rw [this, div_add (hu.add hw) hwc, div_add hu hw]
  simp only [Pi.add_apply]
  rw [S.sol.divFree t x, S.div_w t x, S.div_wc t x]
  ring

/-! ### The mean of the density perturbation -/

theorem integral_ϑ_add_ϑc (t : ℝ) : ∫ x, (S.ϑ t x + S.ϑc t) ∂(vol (Fin (n + 1))) = 0 := by
  rw [integral_add (integrable_vol_of_continuous (S.ϑ_smooth.continuous_slice t))
    (integrable_const _), integral_const]
  simp [ϑc, measureReal_def, vol]

theorem integral_ρ₁_sub_ρ₀ (t : ℝ) :
    ∫ x, (S.ρ₁ t x - S.ρ₀ t x) ∂(vol (Fin (n + 1))) = 0 := by
  have : (fun x => S.ρ₁ t x - S.ρ₀ t x) = fun x => S.ϑ t x + S.ϑc t := by
    funext x; simp [ρ₁]; ring
  rw [this]
  exact S.integral_ϑ_add_ϑc t

end ConvexIntegration.ModenaSzekelyhidi.Setup
