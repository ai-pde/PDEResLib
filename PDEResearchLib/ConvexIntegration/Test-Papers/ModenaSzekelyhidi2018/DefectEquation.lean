import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2018.Defect

/-!
# `(ρ₁, u₁, R₁)` solves the continuity-defect equation

This is the computation (44)–(49) of Modena–Székelyhidi:

  `∂ₜρ₁ + div (ρ₁ u₁) = div (ϑ w − R₀) + [∂ₜ(ϑ + ϑ_c) + div (ϑ u₀ + ρ₀ w)]
    + div (ρ₀ w_c + ϑ_c u₀ + …)`
  `                   = div (R_quadr + R_χ + R_ψ) + div R_linear + div R_corr = − div R₁`,

using the decomposition `ϑ w − R₀ = Σⱼ qⱼ(θwⱼ(λ·) − 1) eⱼ + R_χ + R_ψ`, the antidivergence
equations `div R_quadr = Σⱼ ∂ⱼ qⱼ (θwⱼ(λ·) − 1)` and `div (antidiv (∂ₜϑ + ϑ_c')) = ∂ₜϑ + ϑ_c'`, and
the
fact that `(ρ₀, u₀, R₀)` solves the equation. Together with `div u₁ = 0` this gives
`Setup.isClassicalDefectSolution : IsClassicalDefectSolution ρ₁ u₁ R₁`.
-/

open MeasureTheory Set Torus Filter
open scoped ContDiff


namespace ConvexIntegration.ModenaSzekelyhidi.Setup

variable {n : ℕ} (S : Setup n)

/-! ### Divergence of the quadratic term -/

theorem θwlam_sub_one_add_smul_unitVec (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (s : ℝ) :
    S.θw j ((S.lam : ℝ) • (y + s • unitVec j)) - 1 = S.θw j ((S.lam : ℝ) • y) - 1 := by
  rw [θw_eq_mikadoQuad, mikadoQuad_nsmul_add_smul_unitVec]

theorem div_θwlam_sub_one_smul_unitVec (j : Fin (n + 1)) :
    div (fun y => (S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j) = 0 :=
  div_mikadoQuad_nsmul_sub_one_smul S.P S.two_le_μ S.lam j

theorem integral_θw (j : Fin (n + 1)) : ∫ y, S.θw j y ∂(vol (Fin (n + 1))) = 1 :=
  integral_mikadoQuad S.P S.two_le_μ S.a_add_b S.one_le_d j

theorem integral_θwlam_sub_one (j : Fin (n + 1)) :
    ∫ y, (S.θw j ((S.lam : ℝ) • y) - 1) ∂(vol (Fin (n + 1))) = 0 :=
  integral_mikadoQuad_nsmul_sub_one S.P S.two_le_μ S.a_add_b S.one_le_d S.lam_ne j

theorem integral_pd_q_mul_θwlam_sub_one (t : ℝ) (j : Fin (n + 1)) :
    ∫ y, pd j (S.q j t) y * (S.θw j ((S.lam : ℝ) • y) - 1) ∂(vol (Fin (n + 1))) = 0 :=
  integral_pd_mul_mikadoQuad_nsmul_sub_one S.P S.two_le_μ S.lam ((S.q_smooth j).periodic t)
    (((S.q_smooth j).contDiff_slice t).of_le (by exact_mod_cast le_top)) j

/-- `div R_quadr = Σⱼ ∂ⱼ qⱼ (θwⱼ(λ·) − 1)`. -/
theorem div_Rquadr (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (S.Rquadr t) x = ∑ j, pd j (S.q j t) x * (S.θw j ((S.lam : ℝ) • x) - 1) := by
  have hf2 : ∀ j, ContDiff ℝ 2 (pd j (S.q j t)) := fun j =>
    (contDiff_pd_smooth ((S.q_smooth j).contDiff_slice t) j).of_le (WithTop.coe_le_coe.2 le_top)
  have hh1 : ∀ j, ContDiff ℝ 1 fun y => S.θw j ((S.lam : ℝ) • y) - 1 := fun j =>
    (S.θwlam_sub_one_contDiff j).of_le (by exact_mod_cast le_top)
  have hterm : ∀ j, Differentiable ℝ
      (bilinearAntidiv (pd j (S.q j t)) fun y => S.θw j ((S.lam : ℝ) • y) - 1) := fun j =>
    (contDiff_bilinearAntidiv (n := 1)
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _ by norm_num; exact hf2 j) (hh1 j)).differentiable
      one_ne_zero
  unfold Rquadr
  rw [div_sum Finset.univ (fun j _ => hterm j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_bilinearAntidiv (((S.q_smooth j).periodic t).pd j) (hf2 j) (S.θwlam_sub_one_periodic j)
    (hh1 j) (S.integral_θwlam_sub_one j) (S.integral_pd_q_mul_θwlam_sub_one t j)]

/-- `div (Σⱼ qⱼ (θwⱼ(λ·) − 1) eⱼ) = div R_quadr`. -/
theorem div_sum_q_smul (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (fun y => ∑ j, S.q j t y • ((S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j)) x
      = div (S.Rquadr t) x := by
  rw [S.div_Rquadr t x]
  have hq : ∀ j, Differentiable ℝ (S.q j t) := fun j =>
    ((S.q_smooth j).contDiff_slice t).differentiable (by simp)
  have hF : ∀ j, Differentiable ℝ fun y => (S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j := fun j =>
    ((S.θwlam_sub_one_contDiff j).differentiable (by simp)).smul_const _
  have hterm : ∀ j, Differentiable ℝ fun y =>
      S.q j t y • ((S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j) := fun j => (hq j).smul (hF j)
  rw [div_sum Finset.univ (fun j _ => hterm j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_smul (hq j) (hF j)]
  simp only
  rw [S.div_θwlam_sub_one_smul_unitVec j, Pi.zero_apply, mul_zero, add_zero,
    dotProduct_grad_smul_unitVec, mul_comm]

/-- `div (ϑ w − R₀) = div R_quadr + div R_χ + div R_ψ`. -/
theorem div_ϑ_smul_w_sub_R₀ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (fun y => S.ϑ t y • S.w t y - S.R₀ t y) x
      = div (S.Rquadr t) x + div (S.Rχ t) x + div (S.Rψ t) x := by
  have e : (fun y => S.ϑ t y • S.w t y - S.R₀ t y)
      = fun y => (∑ j, S.q j t y • ((S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j) + S.Rχ t y)
          + S.Rψ t y := by
    funext y; exact S.ϑ_smul_w_sub_R₀ t y
  have hq : ∀ j, Differentiable ℝ (S.q j t) := fun j =>
    ((S.q_smooth j).contDiff_slice t).differentiable (by simp)
  have hF : ∀ j, Differentiable ℝ fun y => (S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j := fun j =>
    ((S.θwlam_sub_one_contDiff j).differentiable (by simp)).smul_const _
  have hsum : Differentiable ℝ fun y =>
      ∑ j, S.q j t y • ((S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j) :=
    Differentiable.fun_sum fun j _ => (hq j).smul (hF j)
  have hχ : Differentiable ℝ (S.Rχ t) := (S.Rχ_smooth.contDiff_slice t).differentiable (by simp)
  have hψ : Differentiable ℝ (S.Rψ t) := (S.Rψ_smooth.contDiff_slice t).differentiable (by simp)
  have h12 : Differentiable ℝ fun y =>
      (∑ j, S.q j t y • ((S.θw j ((S.lam : ℝ) • y) - 1) • unitVec j)) + S.Rχ t y := hsum.add hχ
  rw [e, div_add_apply h12 hψ, div_add_apply hsum hχ, S.div_sum_q_smul t x]

/-! ### Divergence of the linear term -/

theorem integral_dt_ϑ_add_deriv_ϑc (t : ℝ) :
    ∫ y, (dt S.ϑ t y + deriv S.ϑc t) ∂(vol (Fin (n + 1))) = 0 := by
  rw [integral_add (integrable_vol_of_continuous (S.ϑ_smooth.dt.continuous_slice t))
    (integrable_const _), integral_const]
  have h : deriv S.ϑc t = -∫ y, dt S.ϑ t y ∂(vol (Fin (n + 1))) := by
    exact (S.ϑ_smooth.hasDerivAt_integral t).neg.deriv
  rw [h]
  simp [measureReal_def, vol]

theorem dt_ϑ_add_deriv_ϑc_smooth : IsSmoothPeriodic fun t y => dt S.ϑ t y + deriv S.ϑc t :=
  S.ϑ_smooth.dt.add (IsSmoothPeriodic.ofTime S.deriv_ϑc_contDiff)

theorem div_Rlinear (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (S.Rlinear t) x = dt S.ϑ t x + deriv S.ϑc t
      + div (fun y => S.ϑ t y • S.u₀ t y) x + div (fun y => S.ρ₀ t y • S.w t y) x := by
  have hH := S.dt_ϑ_add_deriv_ϑc_smooth
  have hH1 : ContDiff ℝ 1 fun y => dt S.ϑ t y + deriv S.ϑc t :=
    (hH.contDiff_slice t).of_le (by exact_mod_cast le_top)
  have h1 : Differentiable ℝ (antidiv fun y => dt S.ϑ t y + deriv S.ϑc t) :=
    (contDiff_antidiv (n := 1) hH1).differentiable one_ne_zero
  have h2 : Differentiable ℝ fun y => S.ϑ t y • S.u₀ t y :=
    ((S.ϑ_smooth.contDiff_slice t).differentiable (by simp)).smul
      ((S.sol.u_smooth.contDiff_slice t).differentiable (by simp))
  have h3 : Differentiable ℝ fun y => S.ρ₀ t y • S.w t y :=
    ((S.sol.ρ_smooth.contDiff_slice t).differentiable (by simp)).smul
      ((S.w_smooth.contDiff_slice t).differentiable (by simp))
  have h12 : Differentiable ℝ fun y =>
      (antidiv fun y => dt S.ϑ t y + deriv S.ϑc t) y + S.ϑ t y • S.u₀ t y := h1.add h2
  show div (fun y => ((antidiv fun y => dt S.ϑ t y + deriv S.ϑc t) y + S.ϑ t y • S.u₀ t y)
    + S.ρ₀ t y • S.w t y) x = _
  rw [div_add_apply h12 h3, div_add_apply h1 h2,
    div_antidiv_of_integral_eq_zero (hH.periodic t) hH1 (S.integral_dt_ϑ_add_deriv_ϑc t)]

/-! ### Divergence of the corrector term -/

theorem div_Rcorr (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (S.Rcorr t) x = div (fun y => S.ρ₀ t y • S.wc t y) x
      + div (fun y => S.ϑc t • S.u₀ t y) x + div (fun y => S.ϑ t y • S.wc t y) x
      + div (fun y => S.ϑc t • S.w t y) x + div (fun y => S.ϑc t • S.wc t y) x := by
  have hρ := (S.sol.ρ_smooth.contDiff_slice t).differentiable (by simp)
  have hu := (S.sol.u_smooth.contDiff_slice t).differentiable (by simp)
  have hϑ := (S.ϑ_smooth.contDiff_slice t).differentiable (by simp)
  have hw := (S.w_smooth.contDiff_slice t).differentiable (by simp)
  have hwc := (S.wc_smooth.contDiff_slice t).differentiable (by simp)
  have h1 : Differentiable ℝ fun y => S.ρ₀ t y • S.wc t y := hρ.smul hwc
  have h2 : Differentiable ℝ fun y => S.ϑc t • S.u₀ t y := hu.const_smul (S.ϑc t)
  have h3 : Differentiable ℝ fun y => S.ϑ t y • S.wc t y := hϑ.smul hwc
  have h4 : Differentiable ℝ fun y => S.ϑc t • S.w t y := hw.const_smul (S.ϑc t)
  have h5 : Differentiable ℝ fun y => S.ϑc t • S.wc t y := hwc.const_smul (S.ϑc t)
  have h12 : Differentiable ℝ fun y => S.ρ₀ t y • S.wc t y + S.ϑc t • S.u₀ t y := h1.add h2
  have h123 : Differentiable ℝ fun y =>
      (S.ρ₀ t y • S.wc t y + S.ϑc t • S.u₀ t y) + S.ϑ t y • S.wc t y := h12.add h3
  have h1234 : Differentiable ℝ fun y =>
      ((S.ρ₀ t y • S.wc t y + S.ϑc t • S.u₀ t y) + S.ϑ t y • S.wc t y) + S.ϑc t • S.w t y :=
    h123.add h4
  show div (fun y => (((S.ρ₀ t y • S.wc t y + S.ϑc t • S.u₀ t y) + S.ϑ t y • S.wc t y)
    + S.ϑc t • S.w t y) + S.ϑc t • S.wc t y) x = _
  rw [div_add_apply h1234 h5, div_add_apply h123 h4, div_add_apply h12 h3, div_add_apply h1 h2]

/-! ### The continuity-defect equation for `(ρ₁, u₁, R₁)` -/

theorem dt_ρ₁ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt S.ρ₁ t x = dt S.ρ₀ t x + dt S.ϑ t x + deriv S.ϑc t := by
  have h1 : dt (fun t x => (S.ρ₀ t x + S.ϑ t x) + S.ϑc t) t x
      = dt (fun t x => S.ρ₀ t x + S.ϑ t x) t x + dt (fun t (_ : Fin (n + 1) → ℝ) => S.ϑc t) t x :=
    IsSmoothPeriodic.dt_add (S.sol.ρ_smooth.add S.ϑ_smooth) S.ϑc_smooth t x
  have h2 : dt (fun t x => S.ρ₀ t x + S.ϑ t x) t x = dt S.ρ₀ t x + dt S.ϑ t x :=
    IsSmoothPeriodic.dt_add S.sol.ρ_smooth S.ϑ_smooth t x
  show dt (fun t x => (S.ρ₀ t x + S.ϑ t x) + S.ϑc t) t x = _
  rw [h1, h2]
  rfl

/-- The nine-term expansion of `div (ρ₁ u₁)`. -/
theorem div_ρ₁_smul_u₁ (t : ℝ) (x : Fin (n + 1) → ℝ) :
    div (fun y => S.ρ₁ t y • S.u₁ t y) x
      = div (fun y => S.ρ₀ t y • S.u₀ t y) x + div (fun y => S.ρ₀ t y • S.w t y) x
        + div (fun y => S.ρ₀ t y • S.wc t y) x + div (fun y => S.ϑ t y • S.u₀ t y) x
        + div (fun y => S.ϑ t y • S.w t y) x + div (fun y => S.ϑ t y • S.wc t y) x
        + div (fun y => S.ϑc t • S.u₀ t y) x + div (fun y => S.ϑc t • S.w t y) x
        + div (fun y => S.ϑc t • S.wc t y) x := by
  have hρ := (S.sol.ρ_smooth.contDiff_slice t).differentiable (by simp)
  have hu := (S.sol.u_smooth.contDiff_slice t).differentiable (by simp)
  have hϑ := (S.ϑ_smooth.contDiff_slice t).differentiable (by simp)
  have hw := (S.w_smooth.contDiff_slice t).differentiable (by simp)
  have hwc := (S.wc_smooth.contDiff_slice t).differentiable (by simp)
  have d1 : Differentiable ℝ fun y => S.ρ₀ t y • S.u₀ t y := hρ.smul hu
  have d2 : Differentiable ℝ fun y => S.ρ₀ t y • S.w t y := hρ.smul hw
  have d3 : Differentiable ℝ fun y => S.ρ₀ t y • S.wc t y := hρ.smul hwc
  have d4 : Differentiable ℝ fun y => S.ϑ t y • S.u₀ t y := hϑ.smul hu
  have d5 : Differentiable ℝ fun y => S.ϑ t y • S.w t y := hϑ.smul hw
  have d6 : Differentiable ℝ fun y => S.ϑ t y • S.wc t y := hϑ.smul hwc
  have d7 : Differentiable ℝ fun y => S.ϑc t • S.u₀ t y := hu.const_smul (S.ϑc t)
  have d8 : Differentiable ℝ fun y => S.ϑc t • S.w t y := hw.const_smul (S.ϑc t)
  have d9 : Differentiable ℝ fun y => S.ϑc t • S.wc t y := hwc.const_smul (S.ϑc t)
  have e : (fun y => S.ρ₁ t y • S.u₁ t y) = fun y =>
      (((((((S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y)
        + S.ϑ t y • S.u₀ t y) + S.ϑ t y • S.w t y) + S.ϑ t y • S.wc t y)
        + S.ϑc t • S.u₀ t y) + S.ϑc t • S.w t y) + S.ϑc t • S.wc t y := by
    funext y
    simp only [ρ₁, u₁, add_smul, smul_add]
    abel
  have e2 : Differentiable ℝ fun y => S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y := d1.add d2
  have e3 : Differentiable ℝ fun y =>
      (S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y := e2.add d3
  have e4 : Differentiable ℝ fun y =>
      ((S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y)
        + S.ϑ t y • S.u₀ t y := e3.add d4
  have e5 : Differentiable ℝ fun y =>
      (((S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y)
        + S.ϑ t y • S.u₀ t y) + S.ϑ t y • S.w t y := e4.add d5
  have e6 : Differentiable ℝ fun y =>
      ((((S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y)
        + S.ϑ t y • S.u₀ t y) + S.ϑ t y • S.w t y) + S.ϑ t y • S.wc t y := e5.add d6
  have e7 : Differentiable ℝ fun y =>
      (((((S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y)
        + S.ϑ t y • S.u₀ t y) + S.ϑ t y • S.w t y) + S.ϑ t y • S.wc t y)
        + S.ϑc t • S.u₀ t y := e6.add d7
  have e8 : Differentiable ℝ fun y =>
      ((((((S.ρ₀ t y • S.u₀ t y + S.ρ₀ t y • S.w t y) + S.ρ₀ t y • S.wc t y)
        + S.ϑ t y • S.u₀ t y) + S.ϑ t y • S.w t y) + S.ϑ t y • S.wc t y)
        + S.ϑc t • S.u₀ t y) + S.ϑc t • S.w t y := e7.add d8
  rw [e, div_add_apply e8 d9, div_add_apply e7 d8, div_add_apply e6 d7, div_add_apply e5 d6,
    div_add_apply e4 d5, div_add_apply e3 d4, div_add_apply e2 d3, div_add_apply d1 d2]

/-- **The continuity-defect equation** `∂ₜρ₁ + div (ρ₁ u₁) = − div R₁`. -/
theorem defect_equation (t : ℝ) (x : Fin (n + 1) → ℝ) :
    dt S.ρ₁ t x + div (fun y => S.ρ₁ t y • S.u₁ t y) x = -div (S.R₁ t) x := by
  have hq := (S.Rquadr_smooth.contDiff_slice t).differentiable (by simp)
  have hχ := (S.Rχ_smooth.contDiff_slice t).differentiable (by simp)
  have hψ := (S.Rψ_smooth.contDiff_slice t).differentiable (by simp)
  have hl := (S.Rlinear_smooth.contDiff_slice t).differentiable (by simp)
  have hc := (S.Rcorr_smooth.contDiff_slice t).differentiable (by simp)
  -- `− div R₁ = div R_quadr + div R_χ + div R_ψ + div R_linear + div R_corr`
  have hR₁ : -div (S.R₁ t) x
      = div (S.Rquadr t) x + div (S.Rχ t) x + div (S.Rψ t) x + div (S.Rlinear t) x
        + div (S.Rcorr t) x := by
    have this : S.R₁ t = fun y => -((((S.Rquadr t y + S.Rχ t y) + S.Rψ t y) + S.Rlinear t y)
      + S.Rcorr t y) := rfl
    have g2 : Differentiable ℝ fun y => S.Rquadr t y + S.Rχ t y := hq.add hχ
    have g3 : Differentiable ℝ fun y => (S.Rquadr t y + S.Rχ t y) + S.Rψ t y := g2.add hψ
    have g4 : Differentiable ℝ fun y => ((S.Rquadr t y + S.Rχ t y) + S.Rψ t y) + S.Rlinear t y :=
      g3.add hl
    rw [this, div_neg_apply (F := fun y => (((S.Rquadr t y + S.Rχ t y) + S.Rψ t y)
      + S.Rlinear t y) + S.Rcorr t y), div_add_apply g4 hc, div_add_apply g3 hl,
      div_add_apply g2 hψ, div_add_apply hq hχ, neg_neg]
  -- `div R_quadr + div R_χ + div R_ψ = div (ϑ w) − div R₀`
  have hϑw : div (S.Rquadr t) x + div (S.Rχ t) x + div (S.Rψ t) x
      = div (fun y => S.ϑ t y • S.w t y) x - div (S.R₀ t) x := by
    rw [← S.div_ϑ_smul_w_sub_R₀ t x]
    exact div_sub_apply (((S.ϑ_smooth.contDiff_slice t).differentiable (by simp)).smul
      ((S.w_smooth.contDiff_slice t).differentiable (by simp)))
      ((S.sol.R_smooth.contDiff_slice t).differentiable (by simp)) x
  have hsol := S.sol.eq t x
  rw [hR₁, hϑw, S.div_Rlinear t x, S.div_Rcorr t x, S.dt_ρ₁ t x, S.div_ρ₁_smul_u₁ t x]
  linarith

/-- **`(ρ₁, u₁, R₁)` is a classical solution of the continuity-defect equation.** -/
theorem isClassicalDefectSolution : IsClassicalDefectSolution S.ρ₁ S.u₁ S.R₁ where
  ρ_smooth := S.ρ₁_smooth
  u_smooth := S.u₁_smooth
  R_smooth := S.R₁_smooth
  eq := S.defect_equation
  divFree := S.div_u₁

end ConvexIntegration.ModenaSzekelyhidi.Setup
