import PDEResearchLib.ConvexIntegration.BuildingBlocks.MikadoDerivatives
import PDEResearchLib.ConvexIntegration.Operators.DivergenceAlgebra
import PDEResearchLib.ConvexIntegration.Torus.LpNorm

/-!
# Mikado building blocks: products, dilations, norms

Setup-free facts about the Mikado densities `Θʲ = μ^a pipeⱼ` and fields `Wʲ = μ^b pipeⱼ eⱼ`
(`BuildingBlocks/Mikado.lean`) at concentration `μ` and oscillation `λ ∈ ℕ`, used by the
perturbations of both formalized papers of Modena–Székelyhidi (any exponents `a, b`; the 2018
paper takes `a = (d−1)/p`, `b = (d−1)/p'`, the 2019 paper `a = d − 1`, `b = 0`).

* `mikadoQuad P a b μ j = μ^a μ^b pipeⱼ²`, with `Θʲ • Wʲ = mikadoQuad • eⱼ`
  (`mikadoDensity_smul_mikadoField`), `∫ mikadoQuad = 1` when `a + b = d − 1`
  (`integral_mikadoQuad`), the dilated versions, `‖mikadoQuad(λ·) − 1‖_{L¹} ≤ 2`, and the
  divergence structure `div ((f (mikadoQuad(λ·) − 1)) eⱼ) = ∂ⱼ f (mikadoQuad(λ·) − 1)` with
  `∫ ∂ⱼ f (mikadoQuad(λ·) − 1) = 0`;
* mean zero of the dilated densities (`integral_mikadoDensity_nsmul`);
* derivatives: `∂ᵢ Θʲ = μ^a ∂ᵢ pipeⱼ`, `∂ⱼ Θʲ = 0`, and
  `‖∂ᵢ pipeⱼ‖_{L^r} = μ^{1 − (d−1)/r} c'_r` for `i ≠ j` (`eLpNorm_pd_pipe`);
* the uniform bound `|pipeⱼ| ≤ max(1, ‖φ‖_∞)^d` (`abs_pipe_le`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

variable (P : Profile) {d : ℕ} {μ : ℝ}

/-! ### Sup bound of the pipes -/

/-! ### The product profile `mikadoQuad` -/

variable {a b : ℝ}

/-- `mikadoQuad P a b μ j = μ^a μ^b pipeⱼ²`, the profile of `Θʲ Wʲ`. -/
noncomputable def mikadoQuad (P : Profile) (a b μ : ℝ) (j : Fin d) (y : Fin d → ℝ) : ℝ :=
  μ ^ a * μ ^ b * pipe P μ j y ^ 2

/-- `mikadoDensity P a μ j y • mikadoField P b μ j y` equals `mikadoQuad P a b μ j y • unitVec j`.
-/
theorem mikadoDensity_smul_mikadoField (j : Fin d) (y : Fin d → ℝ) :
    mikadoDensity P a μ j y • mikadoField P b μ j y = mikadoQuad P a b μ j y • unitVec j := by
  simp only [mikadoDensity, mikadoField, mikadoQuad, smul_smul]
  ring_nf

/-- If `2 ≤ μ`, then `mikadoQuad P a b μ j` is smooth. -/
theorem contDiff_mikadoQuad (hμ : 2 ≤ μ) (j : Fin d) : ContDiff ℝ ∞ (mikadoQuad P a b μ j) :=
  contDiff_const.mul ((contDiff_pipe P hμ j).pow 2)

/-- `mikadoQuad P a b μ j` is periodic. -/
theorem isPeriodic_mikadoQuad (j : Fin d) : IsPeriodic (mikadoQuad P a b μ j) :=
  fun m x => by simp only [mikadoQuad, IsPeriodic.pipe P μ j m x]

/-- If `0 ≤ μ`, then `mikadoQuad P a b μ j y` is nonnegative. -/
theorem mikadoQuad_nonneg (hμ : 0 ≤ μ) (j : Fin d) (y : Fin d → ℝ) : 0 ≤ mikadoQuad P a b μ j y :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg hμ _) (Real.rpow_nonneg hμ _)) (sq_nonneg _)

/-- `mikadoQuad P a b μ j (y + s • unitVec j)` equals `mikadoQuad P a b μ j y`. -/
theorem mikadoQuad_add_smul_unitVec (j : Fin d) (y : Fin d → ℝ) (s : ℝ) :
    mikadoQuad P a b μ j (y + s • unitVec j) = mikadoQuad P a b μ j y := by
  simp only [mikadoQuad, pipe_add_smul_unitVec]

/-- The dilated profile is constant along `eⱼ`. -/
theorem mikadoQuad_nsmul_add_smul_unitVec (l : ℕ) (j : Fin d) (y : Fin d → ℝ) (s : ℝ) :
    mikadoQuad P a b μ j ((l : ℝ) • (y + s • unitVec j)) = mikadoQuad P a b μ j ((l : ℝ) • y) := by
  rw [smul_add, smul_smul, mikadoQuad_add_smul_unitVec]

/-- `∫ mikadoQuad = 1` when `a + b = d − 1`. -/
theorem integral_mikadoQuad (hμ : 2 ≤ μ) (hab : a + b = d - 1) (hd : 1 ≤ d) (j : Fin d) :
    ∫ y, mikadoQuad P a b μ j y ∂(vol (Fin d)) = 1 := by
  have h := integral_density_mul_field P hμ hab hd j j
  simp only [if_true] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 := congrFun (mikadoDensity_smul_mikadoField P (a := a) (b := b) (μ := μ) j y) j
  simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_true, mul_one] at h2
  exact h2.symm

/-- Assume `2 ≤ μ`, `a + b = d - 1`, `1 ≤ d`, and `l ≠ 0`. Then `∫ y, mikadoQuad P a b μ j ((l :
ℝ) • y) ∂(vol (Fin d))` equals one. -/
theorem integral_mikadoQuad_nsmul (hμ : 2 ≤ μ) (hab : a + b = d - 1) (hd : 1 ≤ d) {l : ℕ}
    (hl : l ≠ 0) (j : Fin d) :
    ∫ y, mikadoQuad P a b μ j ((l : ℝ) • y) ∂(vol (Fin d)) = 1 := by
  rw [show (∫ y, mikadoQuad P a b μ j ((l : ℝ) • y) ∂(vol (Fin d)))
      = ∫ y in cube (Fin d), mikadoQuad P a b μ j ((l : ℝ) • y) from rfl,
    setIntegral_cube_nsmul (isPeriodic_mikadoQuad P j)
      (contDiff_mikadoQuad P hμ j).continuous.aestronglyMeasurable hl]
  exact integral_mikadoQuad P hμ hab hd j

/-- Assume `2 ≤ μ`, `a + b = d - 1`, `1 ≤ d`, and `l ≠ 0`. Then `∫ y, (mikadoQuad P a b μ j ((l :
ℝ) • y) - 1) ∂(vol (Fin d))` vanishes. -/
theorem integral_mikadoQuad_nsmul_sub_one (hμ : 2 ≤ μ) (hab : a + b = d - 1) (hd : 1 ≤ d)
    {l : ℕ} (hl : l ≠ 0) (j : Fin d) :
    ∫ y, (mikadoQuad P a b μ j ((l : ℝ) • y) - 1) ∂(vol (Fin d)) = 0 := by
  have hi : Integrable (fun y => mikadoQuad P a b μ j ((l : ℝ) • y)) (vol (Fin d)) :=
    integrable_vol_of_continuous ((contDiff_mikadoQuad P hμ j).comp (contDiff_const_smul _)).continuous
  rw [integral_sub hi (integrable_const _), integral_const, integral_mikadoQuad_nsmul P hμ hab hd hl]
  simp [measureReal_def, vol]

/-- `‖mikadoQuad(λ·) − 1‖_{L¹} ≤ 2`. -/
theorem eLpNorm_mikadoQuad_nsmul_sub_one_le (hμ : 2 ≤ μ) (hab : a + b = d - 1) (hd : 1 ≤ d)
    {l : ℕ} (hl : l ≠ 0) (j : Fin d) :
    eLpNorm (fun y => mikadoQuad P a b μ j ((l : ℝ) • y) - 1) 1 (vol (Fin d)) ≤ 2 := by
  have hc : Continuous fun y => mikadoQuad P a b μ j ((l : ℝ) • y) :=
    (contDiff_mikadoQuad P hμ j).continuous.comp (continuous_const_smul _)
  have hi : Integrable (fun y => mikadoQuad P a b μ j ((l : ℝ) • y)) (vol (Fin d)) :=
    integrable_vol_of_continuous hc
  have h1 := eLpNorm_ofReal_eq (h := fun y => mikadoQuad P a b μ j ((l : ℝ) • y) - 1)
    (hc.sub continuous_const) le_rfl
  rw [ENNReal.ofReal_one] at h1
  rw [h1]
  simp only [Real.rpow_one, div_one, ENNReal.rpow_one]
  have h2 : ∫ y, |mikadoQuad P a b μ j ((l : ℝ) • y) - 1| ∂(vol (Fin d))
      ≤ ∫ y, (mikadoQuad P a b μ j ((l : ℝ) • y) + 1) ∂(vol (Fin d)) := by
    refine integral_mono (integrable_vol_of_continuous (hc.sub continuous_const).abs)
      (hi.add (integrable_const 1)) fun y => ?_
    have := mikadoQuad_nonneg P (a := a) (b := b) (by linarith : (0 : ℝ) ≤ μ) j ((l : ℝ) • y)
    rw [abs_le]; constructor <;> linarith
  rw [integral_add hi (integrable_const 1), integral_mikadoQuad_nsmul P hμ hab hd hl,
    integral_const] at h2
  simp only [measureReal_def, Measure.restrict_apply_univ, volume_cube, ENNReal.toReal_one,
    smul_eq_mul, mul_one] at h2
  calc ENNReal.ofReal (∫ y, |mikadoQuad P a b μ j ((l : ℝ) • y) - 1| ∂(vol (Fin d)))
      ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 := by simp

/-- `div ((mikadoQuad(λ·) − 1) eⱼ) = 0`. -/
theorem div_mikadoQuad_nsmul_sub_one_smul (hμ : 2 ≤ μ) (l : ℕ) (j : Fin d) :
    div (fun y => (mikadoQuad P a b μ j ((l : ℝ) • y) - 1) • unitVec j) = 0 :=
  div_smul_unitVec_eq_zero
    ((((contDiff_mikadoQuad P hμ j).comp (contDiff_const_smul _)).sub contDiff_const).differentiable
      (by simp)) j fun y s => by
    simp only [Function.comp_apply]
    rw [mikadoQuad_nsmul_add_smul_unitVec]

/-- `div ((f (mikadoQuad(λ·) − 1)) eⱼ) = ∂ⱼ f · (mikadoQuad(λ·) − 1)`. -/
theorem div_mul_mikadoQuad_nsmul_sub_one_smul (hμ : 2 ≤ μ) (l : ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (j : Fin d) :
    div (fun y => (f y * (mikadoQuad P a b μ j ((l : ℝ) • y) - 1)) • unitVec j)
      = fun y => pd j f y * (mikadoQuad P a b μ j ((l : ℝ) • y) - 1) := by
  set h : (Fin d → ℝ) → ℝ := fun y => mikadoQuad P a b μ j ((l : ℝ) • y) - 1 with hh
  have hhd : Differentiable ℝ h :=
    (((contDiff_mikadoQuad P hμ j).comp (contDiff_const_smul _)).sub contDiff_const).differentiable
      (by simp)
  have hd2 : Differentiable ℝ fun y => h y • unitVec j := hhd.smul_const _
  have e : (fun y => (f y * h y) • unitVec j) = fun y => f y • (h y • unitVec j) := by
    funext y; rw [smul_smul]
  rw [e, div_smul hf hd2, div_mikadoQuad_nsmul_sub_one_smul P hμ l j]
  funext y
  simp only [Pi.zero_apply, mul_zero, add_zero]
  rw [dotProduct_grad_smul_unitVec]
  ring

/-- `∫ ∂ⱼ f · (mikadoQuad(λ·) − 1) = 0` (the integral of a divergence). -/
theorem integral_pd_mul_mikadoQuad_nsmul_sub_one {n : ℕ} (hμ : 2 ≤ μ) (l : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) (j : Fin (n + 1)) :
    ∫ y, pd j f y * (mikadoQuad P a b μ j ((l : ℝ) • y) - 1) ∂(vol (Fin (n + 1))) = 0 := by
  have hF : ContDiff ℝ 1 fun y => (f y * (mikadoQuad P a b μ j ((l : ℝ) • y) - 1)) • unitVec j :=
    (hfc.mul ((((contDiff_mikadoQuad P hμ j).comp (contDiff_const_smul _)).sub
      contDiff_const).of_le (by exact_mod_cast le_top))).smul contDiff_const
  have hFp : IsPeriodic fun y => (f y * (mikadoQuad P a b μ j ((l : ℝ) • y) - 1)) • unitVec j :=
    fun m x => by simp only [hf m x, (isPeriodic_mikadoQuad P j).nsmul l m x]
  have h := integral_div_eq_zero hF hFp
  rw [div_mul_mikadoQuad_nsmul_sub_one_smul P hμ l (hfc.differentiable one_ne_zero) j] at h
  exact h

/-! ### Densities: mean zero and derivatives -/

/-- The dilated densities have mean zero. -/
theorem integral_mikadoDensity_nsmul (hd : 2 ≤ d) (hμ : 2 ≤ μ) {l : ℕ} (hl : l ≠ 0) (j : Fin d) :
    ∫ y, mikadoDensity P a μ j ((l : ℝ) • y) ∂(vol (Fin d)) = 0 := by
  rw [show (∫ y, mikadoDensity P a μ j ((l : ℝ) • y) ∂(vol (Fin d)))
      = ∫ y in cube (Fin d), mikadoDensity P a μ j ((l : ℝ) • y) from rfl,
    setIntegral_cube_nsmul (IsPeriodic.mikadoDensity P a μ j)
      (contDiff_mikadoDensity P hμ a j).continuous.aestronglyMeasurable hl]
  exact integral_density P hd hμ j

/-- If `2 ≤ μ`, then the partial derivative of `mikadoDensity P a μ j` in direction `i` equals `(μ
^ a) • pd i (pipe P μ j)`. -/
theorem pd_mikadoDensity (hμ : 2 ≤ μ) (i j : Fin d) :
    pd i (mikadoDensity P a μ j) = (μ ^ a) • pd i (pipe P μ j) := by
  have : mikadoDensity P a μ j = (μ ^ a) • pipe P μ j := by funext x; simp [mikadoDensity]
  rw [this, pd_const_smul ((contDiff_pipe P hμ j).differentiable (by simp))]

/-- If `2 ≤ μ`, then the partial derivative of `mikadoDensity P a μ j` in direction `j` vanishes.
-/
theorem pd_mikadoDensity_self (hμ : 2 ≤ μ) (j : Fin d) : pd j (mikadoDensity P a μ j) = 0 := by
  rw [pd_mikadoDensity P hμ j j, pd_pipe_self P hμ j, smul_zero]

/-- The constant `c'_r = ‖φ'‖_{L^r} ‖φ‖_{L^r}^{n−1}` of the derivative bound in dimension `n + 1`. -/
noncomputable def pipeDerivConst (n : ℕ) (r : ℝ) : ℝ :=
  (∫ s, |deriv P.φ s| ^ r) ^ (1 / r) * (∫ s, |P.φ s| ^ r) ^ (((n : ℝ) - 1) / r)

/-- `pipeDerivConst P n r` is nonnegative. -/
theorem pipeDerivConst_nonneg (n : ℕ) (r : ℝ) : 0 ≤ pipeDerivConst P n r :=
  mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)

/-- `‖∂ᵢ pipeⱼ‖_{L^r} = μ^{1 − n/r} c'_r` for `i ≠ j`, in dimension `n + 1`. -/
theorem eLpNorm_pd_pipe {n : ℕ} (hn : 1 ≤ n) (hμ : 2 ≤ μ) {i j : Fin (n + 1)} (hij : i ≠ j)
    {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (pd i (pipe P μ j)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (μ ^ (1 - (n : ℝ) / r) * pipeDerivConst P n r) := by
  have hr0 : 0 < r := by linarith
  have hμ0 : 0 < μ := by linarith
  have hcont : Continuous (pd i (pipe P μ j)) :=
    continuous_pd (contDiff_pipe P hμ j) (by exact_mod_cast le_top) i
  rw [eLpNorm_ofReal_eq hcont hr, integral_abs_pd_pipe_rpow P hμ hij hr0]
  set A := ∫ s, |deriv P.φ s| ^ r with hA
  set B := ∫ s, |P.φ s| ^ r with hB
  have hA0 : 0 ≤ A := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hd2 : n + 1 - 2 = n - 1 := by omega
  rw [hd2]
  have hpos : 0 ≤ μ ^ r * (μ⁻¹ * A) * (μ⁻¹ * B) ^ (n - 1) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hpos (by positivity)]
  congr 1
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  unfold pipeDerivConst
  rw [← hA, ← hB]
  have hμr : (μ ^ r) ^ (1 / r) = μ := by
    rw [← Real.rpow_mul hμ0.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    hμr, Real.mul_rpow (inv_nonneg.2 hμ0.le) hA0, ← Real.rpow_natCast (μ⁻¹ * B) (n - 1),
    ← Real.rpow_mul (by positivity), hn1, Real.mul_rpow (inv_nonneg.2 hμ0.le) hB0,
    Real.inv_rpow hμ0.le, Real.inv_rpow hμ0.le,
    show ((n : ℝ) - 1) / r = ((n : ℝ) - 1) * (1 / r) by ring]
  have key : μ * (μ ^ (1 / r))⁻¹ * (μ ^ (((n : ℝ) - 1) * (1 / r)))⁻¹ = μ ^ (1 - (n : ℝ) / r) := by
    rw [← Real.rpow_neg hμ0.le, ← Real.rpow_neg hμ0.le]
    nth_rewrite 1 [← Real.rpow_one μ]
    rw [← Real.rpow_add hμ0, ← Real.rpow_add hμ0]
    congr 1
    field_simp
    ring
  calc μ * ((μ ^ (1 / r))⁻¹ * A ^ (1 / r)) * ((μ ^ (((n : ℝ) - 1) * (1 / r)))⁻¹
        * B ^ (((n : ℝ) - 1) * (1 / r)))
      = (μ * (μ ^ (1 / r))⁻¹ * (μ ^ (((n : ℝ) - 1) * (1 / r)))⁻¹)
        * (A ^ (1 / r) * B ^ (((n : ℝ) - 1) * (1 / r))) := by ring
    _ = _ := by rw [key]

/-- `‖∂ᵢ Θʲ‖_{L^r} = μ^{a + 1 − n/r} c'_r` for `i ≠ j`, in dimension `n + 1`. -/
theorem eLpNorm_pd_mikadoDensity {n : ℕ} (hn : 1 ≤ n) (hμ : 2 ≤ μ) {i j : Fin (n + 1)}
    (hij : i ≠ j) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (pd i (mikadoDensity P a μ j)) (ENNReal.ofReal r) (vol (Fin (n + 1)))
      = ENNReal.ofReal (μ ^ (a + 1 - (n : ℝ) / r) * pipeDerivConst P n r) := by
  have hμ0 : 0 < μ := by linarith
  rw [pd_mikadoDensity P hμ i j, eLpNorm_const_smul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg hμ0.le _), eLpNorm_pd_pipe P hn hμ hij hr,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hμ0.le _), ← mul_assoc, ← Real.rpow_add hμ0]
  congr 3
  ring

end ConvexIntegration
