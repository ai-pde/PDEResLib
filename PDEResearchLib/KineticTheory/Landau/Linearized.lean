import PDEResearchLib.KineticTheory.Landau.MaxwellianEquilibrium
import PDEResearchLib.KineticTheory.Foundations.Hydrodynamics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The linearized Landau operator around a Maxwellian

Generic theory of the linearization of the Landau operator `Q` (`KineticTheory.Landau.collision`)
around a Maxwellian, in the normalization of Bedrossian–Chen–Gualdani–Ji–Vicol–Yang
(BCGJVY, arXiv 2602.05981, §2.3, (2.19)–(2.22)): with `M = M_{ρ,u,θ}` and the *unit-density*
Maxwellian `M₁ = M_{1,u,θ}` (so `M = ρ M₁`), the perturbation is written `F = M + M₁^{1/2} F̃` and

  `L_M g = M₁^{−1/2} [Q(M, M₁^{1/2} g) + Q(M₁^{1/2} g, M)]`,
  `N(f, g) = M₁^{−1/2} Q(M₁^{1/2} f, M₁^{1/2} g)`.

For `ρ = 1, u = 0, θ = 1` this is (minus) Guo's `L` (Guo, CMP 231 (2002)). Our kernel `Φ` omits the
paper's factor `1/(8π)`; this only rescales `L`, `N` and the σ-norm by constants.

## Function classes

Statements about `∫ (L_M g) g'` are for `g, g' ∈ C²_c(ℝᵈ)` (`ContDiff ℝ 2`, `HasCompactSupport`);
then every flux is `C¹` and all integrations by parts are justified. We assume `γ > −1` (the
standing assumption of `KineticTheory/Equations/Landau/FluxIdentity.lean`; BCGJVY use `γ ∈ (√3, 2]`).

## Main definitions

* `sqrtMaxwellian u θ = M₁^{1/2}`, `ratioM u θ g = g / M₁^{1/2}`;
* `landauFlux γ f g = A[f]∇g − g b[f]`, so `Q(f, g) = ∇ · landauFlux γ f g`;
* `linOp γ ρ u θ` (`L_M`, (2.22a)), `nonlinOp γ u θ` (`N`, (2.22b));
* `sigmaNormSq γ ρ u θ g = ∫ A[M]∇g·∇g + A[M]ℓ·ℓ g²`, `ℓ = (v − u)/(2θ) = −∇ log M₁^{1/2}`: the
  σ-norm (2.28) (Guo's `|g|²_σ` for `M = μ`);
* `dirichletForm γ ρ u θ g g' = (ρ/2) ∬ M₁(v)M₁(w)⟪Φ(v−w)(∇ψ(v)−∇ψ(w)), ∇ψ'(v)−∇ψ'(w)⟫`,
  `ψ = g/M₁^{1/2}`.

## Main statements

* Analysis of the coefficients: `continuous_kernelDeriv`, `hasFDerivAt_integral_smul_kernel`
  (differentiation under the integral), `contDiff_diffMatrix`, `contDiff_drift`,
  `contDiff_landauFlux` (the flux is `C¹` for `g ∈ C²`), `integral_divergence_mul`
  (`∫ (∇·F) φ = −∫ F·∇φ`), `integral_integral_eq_half_symm` (symmetrization).
* `landauFlux_add_landauFlux`: the flux of `Q(M, M₁ψ) + Q(M₁ψ, M)` is
  `ρ ∫ M₁(v)M₁(w) Φ(v − w)(∇ψ(v) − ∇ψ(w)) dw`.
* `integral_linOp_mul`: `∫ (L_M g) g' = −𝒟(g, g')`; hence `integral_linOp_mul_comm`
  (self-adjointness in `L²(dv)`), `dirichletForm_comm`, `dirichletForm_self_nonneg` and
  `integral_linOp_mul_self_nonpos` (`∫ (L_M g) g ≤ 0` for `ρ ≥ 0`).
* Null space: `linOp_sqrtMaxwellian_mul` (`L_M(M₁^{1/2} p) = 0` for every collision invariant
  `p`), `linOp_macroBasis` (`L_M Φᵢ = 0`, (2.20)), `linOp_macroProj` (`L_M P_M g = 0`). The converse
  inclusion is part of the coercivity hypothesis (`KineticTheory/Equations/Landau/Coercivity.lean`).
* Bilinearity: `landauFlux_add_left/right`, `linOp_add` (on `C²_c`), `linOp_const_mul`,
  `collision_const_mul_left/right` (unconditional).
-/

open MeasureTheory Real Filter Topology Metric

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-- The standard orthonormal basis of `ℝᵈ`. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin d) ℝ

/-! ### The square root of the unit-density Maxwellian -/

/-- `M₁^{1/2}` for the unit-density Maxwellian `M₁ = M_{1,u,θ}`. -/
def sqrtMaxwellian (u : Vel d) (θ : ℝ) (v : Vel d) : ℝ := √(maxwellian 1 u θ v)

variable {u : Vel d} {θ : ℝ}

/-- If `0 < θ`, then `sqrtMaxwellian u θ v` equals `(2 * π * θ) ^ (-(d : ℝ) / 4) * exp (-‖v - u‖ ^
2 / (4 * θ))`. -/
theorem sqrtMaxwellian_eq (hθ : 0 < θ) (v : Vel d) :
    sqrtMaxwellian u θ v = (2 * π * θ) ^ (-(d : ℝ) / 4) * exp (-‖v - u‖ ^ 2 / (4 * θ)) := by
  have hc : 0 < 2 * π * θ := by positivity
  rw [sqrtMaxwellian, maxwellian, one_mul, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  rw [show (2 * π * θ) ^ (-(d : ℝ) / 4) * exp (-‖v - u‖ ^ 2 / (4 * θ)) *
      ((2 * π * θ) ^ (-(d : ℝ) / 4) * exp (-‖v - u‖ ^ 2 / (4 * θ))) =
      ((2 * π * θ) ^ (-(d : ℝ) / 4) * (2 * π * θ) ^ (-(d : ℝ) / 4)) *
      (exp (-‖v - u‖ ^ 2 / (4 * θ)) * exp (-‖v - u‖ ^ 2 / (4 * θ))) by ring,
    ← rpow_add hc, ← exp_add]
  congr 2 <;> ring

/-- If `0 < θ`, then `sqrtMaxwellian u θ v` is positive. -/
theorem sqrtMaxwellian_pos (hθ : 0 < θ) (v : Vel d) : 0 < sqrtMaxwellian u θ v :=
  Real.sqrt_pos.2 (maxwellian_pos one_pos hθ v)

/-- If `0 < θ`, then `sqrtMaxwellian u θ v * sqrtMaxwellian u θ v` equals `maxwellian 1 u θ v`. -/
theorem sqrtMaxwellian_mul_self (hθ : 0 < θ) (v : Vel d) :
    sqrtMaxwellian u θ v * sqrtMaxwellian u θ v = maxwellian 1 u θ v :=
  Real.mul_self_sqrt (maxwellian_pos one_pos hθ v).le

/-- If `0 < θ`, then `sqrtMaxwellian (d := d) u θ` is of differentiability order `n`. -/
theorem contDiff_sqrtMaxwellian (hθ : 0 < θ) {n : ℕ∞} :
    ContDiff ℝ n (sqrtMaxwellian (d := d) u θ) := by
  have : sqrtMaxwellian (d := d) u θ =
      fun v => (2 * π * θ) ^ (-(d : ℝ) / 4) * exp (-‖v - u‖ ^ 2 / (4 * θ)) :=
    funext (sqrtMaxwellian_eq hθ)
  rw [this]
  exact contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const _).exp

/-- If `0 < θ`, then `(fun v : Vel d => (sqrtMaxwellian u θ v)⁻¹)` is of differentiability order
`n`. -/
theorem contDiff_inv_sqrtMaxwellian (hθ : 0 < θ) {n : ℕ∞} :
    ContDiff ℝ n (fun v : Vel d => (sqrtMaxwellian u θ v)⁻¹) :=
  (contDiff_sqrtMaxwellian hθ).inv fun v => (sqrtMaxwellian_pos hθ v).ne'

/-- `maxwellian (d := d) ρ u θ` is of differentiability order `n`. -/
theorem contDiff_maxwellian {ρ : ℝ} {n : ℕ∞} : ContDiff ℝ n (maxwellian (d := d) ρ u θ) := by
  have : maxwellian (d := d) ρ u θ =
      fun v => ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) * exp (-‖v - u‖ ^ 2 / (2 * θ)) := rfl
  rw [this]
  exact contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const _).exp

/-! ### Differentiability of the Landau coefficients -/

section Coefficients

variable {γ : ℝ}

/-- The operator norm of `DΦ(z) e` is at most `(|γ + 2| + |γ| + 2) |z|^{γ+1} |e|`. -/
theorem norm_kernelDeriv_le (γ : ℝ) (z e : Vel d) :
    ‖kernelDeriv γ z e‖ ≤ (|γ + 2| + |γ| + 2) * ‖z‖ ^ (γ + 1) * ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => norm_kernelDeriv_apply_le γ z e h

/-- For `γ > −1` the derivative of the kernel is continuous (it vanishes at `0`). -/
theorem continuous_kernelDeriv (hγ : -1 < γ) (e : Vel d) :
    Continuous fun z : Vel d => kernelDeriv γ z e := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, kernelDeriv_zero]
    refine squeeze_zero_norm (fun x => norm_kernelDeriv_le γ x e) ?_
    have h : Tendsto (fun x : Vel d => ‖x‖ ^ (γ + 1)) (𝓝 0) (𝓝 0) := by
      have := ((continuous_norm (E := Vel d)).rpow_const
        (fun _ => Or.inr (by linarith : (0 : ℝ) ≤ γ + 1))).tendsto 0
      simpa [zero_rpow (by linarith : γ + 1 ≠ 0)] using this
    simpa using (h.const_mul (|γ + 2| + |γ| + 2)).mul_const ‖e‖
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have h1 : ContinuousAt (fun x : Vel d => ‖x‖ ^ γ) z :=
      ContinuousAt.rpow_const (f := fun x : Vel d => ‖x‖) continuous_norm.continuousAt (Or.inl hn)
    have h2 : ContinuousAt (fun x : Vel d => ‖x‖ ^ (γ - 2)) z :=
      ContinuousAt.rpow_const (f := fun x : Vel d => ‖x‖) continuous_norm.continuousAt (Or.inl hn)
    rw [continuousAt_clm_apply]
    intro h
    simp only [kernelDeriv_apply]
    have hi : ∀ a : Vel d, ContinuousAt (fun x : Vel d => ⟪x, a⟫) z := fun a =>
      continuousAt_id.inner continuousAt_const
    exact ((((continuousAt_const.mul h1).mul (hi h)).smul continuousAt_const).sub
      (((continuousAt_const.mul h2 |>.mul (hi e)).mul (hi h) |>.add
        (h1.mul (continuousAt_const.inner continuousAt_const))).smul continuousAt_id)).sub
      ((h1.mul (hi e)).smul continuousAt_const)

/-- If `-1 < γ`, then `fun z : Vel d => kernelDeriv γ z e` is measurable. -/
theorem measurable_kernelDeriv (hγ : -1 < γ) (e : Vel d) :
    Measurable fun z : Vel d => kernelDeriv γ z e :=
  (continuous_kernelDeriv hγ e).measurable

/-- If `-1 < γ` and `x ∈ ball v 1`, then the norm of `f w • kernelDeriv γ (x - w) e` is bounded
above by `(|γ + 2| + |γ| + 2) * (2 + ‖v‖) ^ (γ + 2) * ‖e‖ * ‖(1 + ‖w‖) ^ (γ + 2) * f w‖`. -/
theorem norm_smul_kernelDeriv_le_of_mem_ball (hγ : -1 < γ) (f : Vel d → ℝ) {v x : Vel d}
    (hx : x ∈ ball v 1) (w e : Vel d) :
    ‖f w • kernelDeriv γ (x - w) e‖ ≤
      (|γ + 2| + |γ| + 2) * (2 + ‖v‖) ^ (γ + 2) * ‖e‖ * ‖(1 + ‖w‖) ^ (γ + 2) * f w‖ := by
  set K := |γ + 2| + |γ| + 2
  have hx' : ‖x‖ ≤ 1 + ‖v‖ := by
    have := mem_ball_iff_norm.1 hx
    linarith [norm_sub_norm_le x v]
  have hb := norm_sub_rpow_le (q := γ + 1) (p := γ + 2) (by linarith) (by linarith) x w
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  have hX : (1 + ‖x‖) ^ (γ + 2) ≤ (2 + ‖v‖) ^ (γ + 2) :=
    rpow_le_rpow (by positivity) (by linarith) (by linarith)
  rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs ((1 + ‖w‖) ^ _),
    abs_of_nonneg hW, Real.norm_eq_abs]
  calc |f w| * ‖kernelDeriv γ (x - w) e‖
      ≤ |f w| * (K * ((1 + ‖x‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖e‖) := by
        gcongr; exact (norm_kernelDeriv_le γ _ e).trans (by gcongr)
    _ ≤ |f w| * (K * ((2 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * ‖e‖) := by gcongr
    _ = _ := by ring

/-- **Differentiation under the integral.** For `γ > −1` and `(1 + |w|)^{γ+2} f ∈ L¹`, the map
`v ↦ ∫ f(w) Φ(v − w) e dw` is differentiable with derivative `∫ f(w) DΦ(v − w) e dw`. -/
theorem hasFDerivAt_integral_smul_kernel (hγ : -1 < γ) {f : Vel d → ℝ}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (e v : Vel d) :
    HasFDerivAt (fun x => ∫ w, f w • kernel γ (x - w) e)
      (∫ w, f w • kernelDeriv γ (v - w) e) v := by
  have hmeas : ∀ x, AEStronglyMeasurable fun w => f w • kernel γ (x - w) e := fun x =>
    hf.smul ((continuous_kernel hγ e).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable fun w => f w • kernelDeriv γ (v - w) e :=
    hf.smul ((continuous_kernelDeriv hγ e).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds v one_pos)
    (F' := fun x w => f w • kernelDeriv γ (x - w) e)
    (bound := fun w => (|γ + 2| + |γ| + 2) * (2 + ‖v‖) ^ (γ + 2) * ‖e‖ *
      ‖(1 + ‖w‖) ^ (γ + 2) * f w‖)
    (Eventually.of_forall hmeas) (integrable_smul_kernel hγ hf hfi v e) hmeas'
    (Eventually.of_forall fun w x hx => ?_) (hfi.norm.const_mul _)
    (Eventually.of_forall fun w x _ => ?_)
  · exact norm_smul_kernelDeriv_le_of_mem_ball hγ f hx w e
  · have h := ((hasFDerivAt_kernel hγ (x - w) e).comp x
      ((hasFDerivAt_id x).sub_const w)).const_smul (f w)
    simp only [ContinuousLinearMap.comp_id] at h
    exact h

/-- Assume `-1 < γ`, `f` is almost everywhere strongly measurable, and `fun w => (1 + ‖w‖) ^ (γ +
2) * f w` is integrable. Then the map `fun v => ∫ w, f w • kernelDeriv γ (v - w) e` is continuous.
-/
theorem continuous_integral_smul_kernelDeriv (hγ : -1 < γ) {f : Vel d → ℝ}
    (hf : AEStronglyMeasurable f) (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (e : Vel d) : Continuous fun v => ∫ w, f w • kernelDeriv γ (v - w) e := by
  rw [continuous_iff_continuousAt]
  intro v
  refine continuousAt_of_dominated
    (bound := fun w => (|γ + 2| + |γ| + 2) * (2 + ‖v‖) ^ (γ + 2) * ‖e‖ *
      ‖(1 + ‖w‖) ^ (γ + 2) * f w‖)
    (Eventually.of_forall fun x => hf.smul ((continuous_kernelDeriv hγ e).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.mem_of_superset (ball_mem_nhds v one_pos) fun x hx =>
      (Eventually.of_forall fun w => norm_smul_kernelDeriv_le_of_mem_ball hγ f hx w e :
        ∀ᵐ w, _))
    (hfi.norm.const_mul _) (Eventually.of_forall fun w => ?_)
  have hc : Continuous fun x => kernelDeriv γ (x - w) e :=
    (continuous_kernelDeriv hγ e).comp (continuous_sub_right w)
  exact (hc.const_smul (f w)).continuousAt

/-- `v ↦ A[f](v) e` is `C¹` for `γ > −1` and `(1 + |w|)^{γ+2} f ∈ L¹`. -/
theorem contDiff_diffMatrix (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (e : Vel d) :
    ContDiff ℝ 1 fun v => diffMatrix γ f v e :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_integral_smul_kernelDeriv hγ hf hfi e,
    fun v => hasFDerivAt_integral_smul_kernel hγ hf hfi e v⟩

/-- If `-1 < γ` and `fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖` is integrable, then `fun w =>
(1 + ‖w‖) ^ (γ + 2) * fderiv ℝ f w e` is integrable. -/
theorem integrable_weight_mul_fderiv_apply (hγ : -1 < γ) {f : Vel d → ℝ}
    (hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖) (e : Vel d) :
    Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * fderiv ℝ f w e := by
  refine (hgi.mul_const ‖e‖).mono'
    (((continuous_const.add continuous_norm).rpow_const fun _ =>
      Or.inr (by linarith)).aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ f e).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hW, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← inner_gradient_left]
  exact abs_real_inner_le_norm _ _

/-- The drift as a sum of `Φ`-convolutions: `b[f](v) = ∑ⱼ ∫ ∂ⱼ f(w) Φ(v − w) eⱼ dw`. -/
theorem drift_eq_sum (hγ : -1 < γ) {f : Vel d → ℝ} (hf : Differentiable ℝ f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖) (v : Vel d) :
    drift γ f v = ∑ j, ∫ w, fderiv ℝ f w (𝔟 j) • kernel γ (v - w) (𝔟 j) := by
  rw [drift_eq_integral_kernel_gradient hγ hf hfi hgi]
  simp_rw [kernel_gradient_eq_sum 𝔟]
  exact integral_finsetSum _ fun j _ => integrable_fderiv_smul_kernel hγ hgi v _ _

/-- `b[f]` is `C¹` for `γ > −1`, `f` differentiable, `(1 + |w|)^{γ+2} (|f| + |∇f|) ∈ L¹`. -/
theorem contDiff_drift (hγ : -1 < γ) {f : Vel d → ℝ} (hf : Differentiable ℝ f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖) :
    ContDiff ℝ 1 (drift γ f) := by
  rw [show drift γ f = fun v => ∑ j, ∫ w, fderiv ℝ f w (𝔟 j) • kernel γ (v - w) (𝔟 j) from
    funext (drift_eq_sum hγ hf hfi hgi)]
  exact ContDiff.sum fun j _ => contDiff_diffMatrix hγ
    (measurable_fderiv_apply_const ℝ f _).aestronglyMeasurable
    (integrable_weight_mul_fderiv_apply hγ hgi _) _

/-- `A[f](v)` is linear: `A[f](v) ∇g(v) = ∑ⱼ ∂ⱼ g(v) A[f](v) eⱼ`. -/
theorem diffMatrix_gradient_eq_sum (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (g : Vel d → ℝ) (v : Vel d) :
    diffMatrix γ f v (gradient g v) = ∑ j, fderiv ℝ g v (𝔟 j) • diffMatrix γ f v (𝔟 j) := by
  have hrep : gradient g v = ∑ j, fderiv ℝ g v (𝔟 j) • 𝔟 j := by
    conv_lhs => rw [← (𝔟).sum_repr' (gradient g v)]
    simp only [real_inner_comm, inner_gradient_left]
  have e : ∀ w, f w • kernel γ (v - w) (gradient g v) =
      ∑ j, fderiv ℝ g v (𝔟 j) • (f w • kernel γ (v - w) (𝔟 j)) := by
    intro w
    rw [hrep, ← kernelLin_apply, map_sum, Finset.smul_sum]
    simp only [map_smul, kernelLin_apply, smul_comm (f w)]
  simp only [diffMatrix, e]
  rw [integral_finsetSum _ fun j _ => ?_]
  · simp only [integral_smul]
  · exact (integrable_smul_kernel hγ hf hfi v (𝔟 j)).smul (fderiv ℝ g v (𝔟 j))

/-- The Landau flux `A[f]∇g − g b[f]`, so that `Q(f, g) = ∇ · (landauFlux γ f g)`. -/
def landauFlux (γ : ℝ) (f g : Vel d → ℝ) (v : Vel d) : Vel d :=
  diffMatrix γ f v (gradient g v) - g v • drift γ f v

/-- `collision γ f g` equals the divergence of `landauFlux γ f g`. -/
theorem collision_eq_divergence (γ : ℝ) (f g : Vel d → ℝ) :
    collision γ f g = divergence (landauFlux γ f g) := rfl

/-- The Landau flux `A[f]∇g − g b[f]` is `C¹` when `g ∈ C²`, `γ > −1`, `f` is differentiable and
`(1 + |w|)^{γ+2}(|f| + |∇f|) ∈ L¹`. -/
theorem contDiff_landauFlux (hγ : -1 < γ) {f g : Vel d → ℝ} (hf : Differentiable ℝ f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w)
    (hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient f w‖) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (landauFlux γ f g) := by
  have hfm : AEStronglyMeasurable f := hf.continuous.aestronglyMeasurable
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  unfold landauFlux
  simp_rw [diffMatrix_gradient_eq_sum hγ hfm hfi g]
  exact (ContDiff.sum fun j _ => (hdg.clm_apply contDiff_const).smul
    (contDiff_diffMatrix hγ hfm hfi _)).sub
    ((hg.of_le (by norm_num)).smul (contDiff_drift hγ hf hfi hgi))

end Coefficients

/-! ### Integration by parts for the divergence -/

section IBP

/-- `∇ · F = ∑ⱼ ∂ⱼ ⟪eⱼ, F⟫` for differentiable `F`. -/
theorem divergence_eq_sum {F : Vel d → Vel d} {v : Vel d} (hF : DifferentiableAt ℝ F v) :
    divergence F v = ∑ j, fderiv ℝ (fun x => ⟪𝔟 j, F x⟫) v (𝔟 j) := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ 𝔟]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : HasFDerivAt (fun x => ⟪𝔟 j, F x⟫) ((innerSL ℝ (𝔟 j)).comp (fderiv ℝ F v)) v :=
    (innerSL ℝ (𝔟 j)).hasFDerivAt.comp v hF.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- **Integration by parts**: `∫ (∇ · F) φ = −∫ ⟪F, ∇φ⟫` for `F ∈ C¹` and `φ ∈ C¹_c`. -/
theorem integral_divergence_mul {F : Vel d → Vel d} {φ : Vel d → ℝ} (hF : ContDiff ℝ 1 F)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ v, divergence F v * φ v = -∫ v, ⟪F v, gradient φ v⟫ := by
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  set Fj : Fin d → Vel d → ℝ := fun j x => ⟪𝔟 j, F x⟫ with hFj
  have hFjC : ∀ j, ContDiff ℝ 1 (Fj j) := fun j => contDiff_const.inner ℝ hF
  have hDj : ∀ j, Continuous fun x => fderiv ℝ (Fj j) x (𝔟 j) := fun j =>
    ((hFjC j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ : ∀ j, Continuous fun x => fderiv ℝ φ x (𝔟 j) := fun j =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : ∀ v, divergence F v * φ v = ∑ j, φ v * fderiv ℝ (Fj j) v (𝔟 j) := by
    intro v
    rw [divergence_eq_sum (hFd v), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hr : ∀ v, ⟪F v, gradient φ v⟫ = ∑ j, fderiv ℝ φ v (𝔟 j) * Fj j v := by
    intro v
    rw [← (𝔟).sum_inner_mul_inner (F v) (gradient φ v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (gradient φ v) (𝔟 j), inner_gradient_left, hFj]
    simp only [real_inner_comm (𝔟 j) (F v)]
    ring
  simp_rw [hl, hr]
  rw [integral_finsetSum _ fun j _ => ?_, integral_finsetSum _ fun j _ => ?_,
    ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => (hφd x)) (fun x _ => ((hFjC j).differentiable one_ne_zero x))
    · exact ((hdφ j).mul ((hFjC j).continuous)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) (𝔟 j)).mul_right
    · exact (hφ.continuous.mul (hDj j)).integrable_of_hasCompactSupport hφc.mul_right
    · exact (hφ.continuous.mul ((hFjC j).continuous)).integrable_of_hasCompactSupport
        hφc.mul_right
  · exact ((hdφ j).mul ((hFjC j).continuous)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (𝔟 j)).mul_right
  · exact (hφ.continuous.mul (hDj j)).integrable_of_hasCompactSupport hφc.mul_right

end IBP

/-! ### The linearized operator, the σ-norm and the Dirichlet form -/

section Operator

variable {γ ρ : ℝ}

/-- **The linearized Landau operator** around the local Maxwellian `M = M_{ρ,u,θ}`, in BCGJVY's
normalization (2.22a): with `M₁ = M_{1,u,θ}`,
`L_M g = M₁^{−1/2} [Q(M, M₁^{1/2} g) + Q(M₁^{1/2} g, M)]`. -/
def linOp (γ ρ : ℝ) (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) (v : Vel d) : ℝ :=
  (sqrtMaxwellian u θ v)⁻¹ *
    (collision γ (maxwellian ρ u θ) (fun w => sqrtMaxwellian u θ w * g w) v +
      collision γ (fun w => sqrtMaxwellian u θ w * g w) (maxwellian ρ u θ) v)

/-- The nonlinear collision operator (2.22b): `N(f, g) = M₁^{−1/2} Q(M₁^{1/2} f, M₁^{1/2} g)`. -/
def nonlinOp (γ : ℝ) (u : Vel d) (θ : ℝ) (f g : Vel d → ℝ) (v : Vel d) : ℝ :=
  (sqrtMaxwellian u θ v)⁻¹ *
    collision γ (fun w => sqrtMaxwellian u θ w * f w) (fun w => sqrtMaxwellian u θ w * g w) v

/-- `g / M₁^{1/2}`: the perturbation relative to the Maxwellian. -/
def ratioM (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) (v : Vel d) : ℝ := (sqrtMaxwellian u θ v)⁻¹ * g v

/-- **The σ-norm** (BCGJVY (2.28), generalizing Guo's `|·|_σ`): with `M = M_{ρ,u,θ}`,
`|g|²_σ = ∫ A[M]∇g·∇g + A[M](∇ log M₁^{1/2})·(∇ log M₁^{1/2}) g²`, where
`∇ log M₁^{1/2}(v) = −(v − u)/(2θ)`. -/
def sigmaNormSq (γ ρ : ℝ) (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) : ℝ :=
  ∫ v, (⟪diffMatrix γ (maxwellian ρ u θ) v (gradient g v), gradient g v⟫ +
    ⟪diffMatrix γ (maxwellian ρ u θ) v ((2 * θ)⁻¹ • (v - u)), (2 * θ)⁻¹ • (v - u)⟫ * g v ^ 2)

/-- **The Dirichlet form** of `−L_M`: with `ψ = g/M₁^{1/2}`, `ψ' = g'/M₁^{1/2}`,
`𝒟(g, g') = (ρ/2) ∬ M₁(v)M₁(w) ⟪Φ(v − w)(∇ψ(v) − ∇ψ(w)), ∇ψ'(v) − ∇ψ'(w)⟫ dw dv`. -/
def dirichletForm (γ ρ : ℝ) (u : Vel d) (θ : ℝ) (g g' : Vel d → ℝ) : ℝ :=
  ρ / 2 * ∫ v, ∫ w, maxwellian 1 u θ v * maxwellian 1 u θ w *
    ⟪kernel γ (v - w) (gradient (ratioM u θ g) v - gradient (ratioM u θ g) w),
      gradient (ratioM u θ g') v - gradient (ratioM u θ g') w⟫

/-- If `f` is differentiable at `x` and `g` is differentiable at `x`, then the gradient of `fun y
=> f y * g y` at `x` equals `f x • gradient g x + g x • gradient f x`. -/
theorem gradient_mul_eq {f g : Vel d → ℝ} {x : Vel d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  simp only [gradient, fderiv_fun_mul hf hg, map_add, map_smul]

/-- **Recombination of the two Landau fluxes.** For `h = M₁ ψ` (`ψ` differentiable,
`(1 + |w|)^{γ+2}(|h| + |∇h|) ∈ L¹`), the flux of `Q(M, h) + Q(h, M)` is
`ρ ∫ M₁(v)M₁(w) Φ(v − w)(∇ψ(v) − ∇ψ(w)) dw`: the terms involving `ψ` itself cancel because
`M₁(w)∇M₁(v) − M₁(v)∇M₁(w) ∥ v − w` is annihilated by `Φ(v − w)`. -/
theorem landauFlux_add_landauFlux (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) {ψ : Vel d → ℝ}
    (hψ : Differentiable ℝ ψ)
    (hhi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * (maxwellian 1 u θ w * ψ w))
    (hgi : Integrable fun w =>
      (1 + ‖w‖) ^ (γ + 2) * ‖gradient (fun x => maxwellian 1 u θ x * ψ x) w‖) (v : Vel d) :
    landauFlux γ (maxwellian ρ u θ) (fun x => maxwellian 1 u θ x * ψ x) v
      + landauFlux γ (fun x => maxwellian 1 u θ x * ψ x) (maxwellian ρ u θ) v =
      ∫ w, (ρ * (maxwellian 1 u θ v * maxwellian 1 u θ w)) •
        kernel γ (v - w) (gradient ψ v - gradient ψ w) := by
  set M1 : Vel d → ℝ := maxwellian 1 u θ with hM1
  set h : Vel d → ℝ := fun x => M1 x * ψ x with hh
  have hMd : Differentiable ℝ (maxwellian (d := d) ρ u θ) := maxwellian_differentiable hθ.ne'
  have hMi := integrable_weight_mul_maxwellian (ρ := ρ) (u := u) hθ (by linarith : 0 ≤ γ + 2)
  have hMg := integrable_weight_mul_norm_gradient_maxwellian (ρ := ρ) (u := u) hθ
    (by linarith : 0 ≤ γ + 2)
  have hhd : Differentiable ℝ h := (maxwellian_differentiable hθ.ne').mul hψ
  rw [landauFlux, landauFlux, flux_eq_integral hγ hMd hMi hMg, flux_eq_integral hγ hhd hhi hgi,
    ← integral_add]
  rotate_left
  · exact (integrable_smul_kernel hγ hMd.continuous.aestronglyMeasurable hMi v _).sub
      ((integrable_kernel_gradient hγ hMg v).smul (h v))
  · exact (integrable_smul_kernel hγ hhd.continuous.aestronglyMeasurable hhi v _).sub
      ((integrable_kernel_gradient hγ hgi v).smul (maxwellian ρ u θ v))
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hgh : ∀ x, gradient h x = M1 x • gradient ψ x + ψ x • (-(M1 x / θ) • (x - u)) := by
    intro x
    rw [hh, gradient_mul_eq (maxwellian_differentiable hθ.ne' x) (hψ x), hM1,
      gradient_maxwellian]
  have hgM : ∀ x, gradient (maxwellian ρ u θ) x = -((ρ * M1 x) / θ) • (x - u) := by
    intro x; rw [gradient_maxwellian, maxwellian_eq_mul]
  have hk : kernelLin γ (v - w) (v - u) = kernelLin γ (v - w) (w - u) := by
    rw [show v - u = (v - w) + (w - u) by abel, map_add, kernelLin_apply, kernel_apply_self,
      zero_add]
  simp only []
  rw [hgh v, hgh w, hgM v, hgM w, maxwellian_eq_mul ρ u θ v, maxwellian_eq_mul ρ u θ w]
  simp only [hh, ← kernelLin_apply, map_add, map_sub, map_smul, hk]
  module

end Operator

/-! ### Auxiliary facts for compactly supported perturbations -/

section Aux

/-- If `F` is continuously differentiable, then the divergence of `F` is continuous. -/
theorem continuous_divergence {F : Vel d → Vel d} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  have h : divergence F = fun v => ∑ j, fderiv ℝ (fun x => ⟪𝔟 j, F x⟫) v (𝔟 j) :=
    funext fun v => divergence_eq_sum ((hF.differentiable one_ne_zero) v)
  rw [h]
  exact continuous_finsetSum _ fun j _ =>
    ((contDiff_const.inner ℝ hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `φ` is continuously differentiable, then the gradient of `φ` is continuous. -/
theorem continuous_gradient {φ : Vel d → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Vel d)).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- If `φ` has compact support, then the gradient of `φ` has compact support. -/
theorem hasCompactSupport_gradient {φ : Vel d → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) :=
  (hφ.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ (Vel d)).symm) (map_zero _)

/-- Assume `0 ≤ k`, `φ` is continuous, and `φ` has compact support. Then `fun w => (1 + ‖w‖) ^ k *
φ w` is integrable. -/
theorem integrable_weight_mul_of_hasCompactSupport {k : ℝ} (hk : 0 ≤ k) {φ : Vel d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable fun w => (1 + ‖w‖) ^ k * φ w :=
  (((continuous_const.add continuous_norm).rpow_const fun _ => Or.inr hk).mul hφ
    ).integrable_of_hasCompactSupport hφc.mul_left

variable {γ : ℝ}

/-- `kernel γ (-z) e` equals `kernel γ z e`. -/
theorem kernel_neg_left (γ : ℝ) (z e : Vel d) : kernel γ (-z) e = kernel γ z e := by
  simp only [kernel_eq, norm_neg, inner_neg_left, mul_neg, neg_smul, smul_neg, neg_neg]

/-- `kernel` commutes with negation in its second argument. -/
theorem kernel_neg_right (γ : ℝ) (z e : Vel d) : kernel γ z (-e) = -kernel γ z e := by
  rw [← kernelLin_apply, map_neg, kernelLin_apply]

/-- `⟪kernel γ z a, b⟫` equals `⟪a, kernel γ z b⟫`. -/
theorem inner_kernel_comm (γ : ℝ) (z a b : Vel d) : ⟪kernel γ z a, b⟫ = ⟪a, kernel γ z b⟫ := by
  simp only [kernel, real_inner_smul_left, real_inner_smul_right, inner_perpProj_comm]

/-- `fun p : Vel d × Vel d => kernel γ p.1 p.2` is measurable. -/
theorem measurable_kernel_uncurry (γ : ℝ) :
    Measurable fun p : Vel d × Vel d => kernel γ p.1 p.2 := by
  simp only [kernel, perpProj]; fun_prop

/-- If `z` is measurable and `e` is measurable, then the map `fun x => kernel γ (z x) (e x)` is
measurable. -/
theorem measurable_kernel_comp {α : Type*} [MeasurableSpace α] (γ : ℝ) {z e : α → Vel d}
    (hz : Measurable z) (he : Measurable e) : Measurable fun x => kernel γ (z x) (e x) := by
  simp only [kernel, perpProj]; fun_prop

/-- **Symmetrization of a double integral**: `∬ k(v,w) = ½ ∬ (k(v,w) + k(w,v))`. -/
theorem integral_integral_eq_half_symm {k : Vel d → Vel d → ℝ}
    (hk : Integrable (Function.uncurry k) (volume.prod volume)) :
    ∫ v, ∫ w, k v w = 1 / 2 * ∫ v, ∫ w, (k v w + k w v) := by
  have hswap : ∫ v, ∫ w, k w v = ∫ v, ∫ w, k v w := (integral_integral_swap hk).symm
  have h1 : ∫ v, ∫ w, (k v w + k w v) = ∫ v, ((∫ w, k v w) + ∫ w, k w v) := by
    refine integral_congr_ae ?_
    filter_upwards [hk.prod_right_ae, hk.prod_left_ae] with v h1 h2
    exact integral_add h1 h2
  have i1 : Integrable fun v => ∫ w, k v w := hk.integral_prod_left
  have i2 : Integrable fun v => ∫ w, k w v := hk.integral_prod_right
  rw [h1, integral_add i1 i2, hswap]
  ring

end Aux

/-! ### The bilinear form of `L_M`: symmetry and nonpositivity -/

section Main

variable {γ : ℝ}

/-- If `0 < θ`, then the map `fun w => sqrtMaxwellian u θ w * g w` is given pointwise by `fun w =>
maxwellian 1 u θ w * ratioM u θ g w`. -/
theorem sqrtMaxwellian_mul_eq (hθ : 0 < θ) (g : Vel d → ℝ) :
    (fun w => sqrtMaxwellian u θ w * g w) = fun w => maxwellian 1 u θ w * ratioM u θ g w := by
  funext w
  have h := (sqrtMaxwellian_pos (u := u) hθ w).ne'
  rw [ratioM, ← sqrtMaxwellian_mul_self hθ w]
  field_simp

/-- If `0 < θ` and `g` is of differentiability order `n`, then `ratioM u θ g` is of
differentiability order `n`. -/
theorem contDiff_ratioM (hθ : 0 < θ) {n : ℕ∞} {g : Vel d → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (ratioM u θ g) :=
  (contDiff_inv_sqrtMaxwellian hθ).mul hg

/-- If `g` has compact support, then `ratioM u θ g` has compact support. -/
theorem hasCompactSupport_ratioM {g : Vel d → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (ratioM u θ g) :=
  hg.mul_left

/-- If `G` has compact support, then the map `fun v => ⟪F v, G v⟫` has compact support. -/
theorem hasCompactSupport_inner_right {F G : Vel d → Vel d} (hG : HasCompactSupport G) :
    HasCompactSupport fun v => ⟪F v, G v⟫ :=
  hG.mono fun v hv => by
    simp only [Function.mem_support] at hv ⊢
    contrapose! hv
    simp [hv]

/-- Pointwise bound on the symmetrized flux integrand. -/
theorem norm_smul_kernel_sub_le (hγ : -2 ≤ γ) (hθ : 0 < θ) {a : Vel d → Vel d} {C : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ C) (ρ : ℝ) (v w : Vel d) :
    ‖(ρ * (maxwellian 1 u θ v * maxwellian 1 u θ w)) • kernel γ (v - w) (a v - a w)‖ ≤
      4 * |ρ| * C * (((1 + ‖v‖) ^ (γ + 2) * maxwellian 1 u θ v) *
        ((1 + ‖w‖) ^ (γ + 2) * maxwellian 1 u θ w)) := by
  have hv := (maxwellian_pos (u := u) one_pos hθ v).le
  have hw := (maxwellian_pos (u := u) one_pos hθ w).le
  have hb := norm_sub_rpow_le (q := γ + 2) (p := γ + 2) (by linarith) le_rfl v w
  have hab : ‖a v - a w‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [ha v, ha w])
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hw]
  calc |ρ| * (maxwellian 1 u θ v * maxwellian 1 u θ w) * ‖kernel γ (v - w) (a v - a w)‖
      ≤ |ρ| * (maxwellian 1 u θ v * maxwellian 1 u θ w) *
          (2 * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2)) * (2 * C)) := by
        gcongr
        exact (norm_kernel_le γ _ _).trans (by gcongr)
    _ = _ := by ring

/-- **The bilinear form of the linearized Landau operator.** For `γ > −1`, `θ > 0`, any `ρ`, and
`g, g' ∈ C²_c(ℝᵈ)`: `∫ (L_M g) g' = −𝒟(g, g')`, where
`𝒟(g, g') = (ρ/2) ∬ M₁(v)M₁(w) ⟪Φ(v − w)(∇ψ(v) − ∇ψ(w)), ∇ψ'(v) − ∇ψ'(w)⟫`,
`ψ = g/M₁^{1/2}`, `ψ' = g'/M₁^{1/2}` (`dirichletForm`). -/
theorem integral_linOp_mul (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) {g g' : Vel d → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hg' : ContDiff ℝ 2 g')
    (hg'c : HasCompactSupport g') :
    ∫ v, linOp γ ρ u θ g v * g' v = -dirichletForm γ ρ u θ g g' := by
  set M := maxwellian (d := d) ρ u θ with hMdef
  set M1 := maxwellian (d := d) 1 u θ with hM1def
  set ψ := ratioM u θ g with hψdef
  set ψ' := ratioM u θ g' with hψ'def
  set h : Vel d → ℝ := fun x => M1 x * ψ x with hhdef
  have hψ : ContDiff ℝ 2 ψ := contDiff_ratioM hθ hg
  have hψc : HasCompactSupport ψ := hasCompactSupport_ratioM hgc
  have hψ' : ContDiff ℝ 2 ψ' := contDiff_ratioM hθ hg'
  have hψ'c : HasCompactSupport ψ' := hasCompactSupport_ratioM hg'c
  have hh : ContDiff ℝ 2 h := contDiff_maxwellian.mul hψ
  have hhc : HasCompactSupport h := hψc.mul_left
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hhi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * h w :=
    integrable_weight_mul_of_hasCompactSupport (by linarith) hh.continuous hhc
  have hgi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * ‖gradient h w‖ :=
    integrable_weight_mul_of_hasCompactSupport (by linarith)
      (continuous_gradient (hh.of_le (by norm_num))).norm (hasCompactSupport_gradient hhc).norm
  set F₁ := landauFlux γ M h with hF₁def
  set F₂ := landauFlux γ h M with hF₂def
  have hF₁ : ContDiff ℝ 1 F₁ := contDiff_landauFlux hγ (maxwellian_differentiable hθ.ne')
    (integrable_weight_mul_maxwellian hθ (by linarith))
    (integrable_weight_mul_norm_gradient_maxwellian hθ (by linarith)) hh
  have hF₂ : ContDiff ℝ 1 F₂ := contDiff_landauFlux hγ hhd hhi hgi contDiff_maxwellian
  have hψ'1 : ContDiff ℝ 1 ψ' := hψ'.of_le (by norm_num)
  have hgψ' : Continuous (gradient ψ') := continuous_gradient hψ'1
  have hgψ : Continuous (gradient ψ) := continuous_gradient (hψ.of_le (by norm_num))
  obtain ⟨C, hC⟩ := hgψ.bounded_above_of_compact_support (hasCompactSupport_gradient hψc)
  obtain ⟨C', hC'⟩ := hgψ'.bounded_above_of_compact_support (hasCompactSupport_gradient hψ'c)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  -- Step 1: `L_M g · g' = (∇ · F₁ + ∇ · F₂) ψ'`.
  have e1 : ∀ v, linOp γ ρ u θ g v * g' v =
      divergence F₁ v * ψ' v + divergence F₂ v * ψ' v := by
    intro v
    rw [linOp, sqrtMaxwellian_mul_eq hθ g]
    change (sqrtMaxwellian u θ v)⁻¹ * (divergence F₁ v + divergence F₂ v) * g' v = _
    rw [hψ'def, ratioM]
    ring
  -- Step 2: integrate by parts.
  have hi1 : Integrable fun v => divergence F₁ v * ψ' v :=
    ((continuous_divergence hF₁).mul hψ'.continuous).integrable_of_hasCompactSupport
      hψ'c.mul_left
  have hi2 : Integrable fun v => divergence F₂ v * ψ' v :=
    ((continuous_divergence hF₂).mul hψ'.continuous).integrable_of_hasCompactSupport
      hψ'c.mul_left
  have hj1 : Integrable fun v => ⟪F₁ v, gradient ψ' v⟫ :=
    (hF₁.continuous.inner hgψ').integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right (hasCompactSupport_gradient hψ'c))
  have hj2 : Integrable fun v => ⟪F₂ v, gradient ψ' v⟫ :=
    (hF₂.continuous.inner hgψ').integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right (hasCompactSupport_gradient hψ'c))
  have step2 : ∫ v, linOp γ ρ u θ g v * g' v = -∫ v, ⟪F₁ v + F₂ v, gradient ψ' v⟫ := by
    rw [show (fun v => linOp γ ρ u θ g v * g' v) =
        fun v => divergence F₁ v * ψ' v + divergence F₂ v * ψ' v from funext e1,
      integral_add hi1 hi2, integral_divergence_mul hF₁ hψ'1 hψ'c,
      integral_divergence_mul hF₂ hψ'1 hψ'c]
    simp_rw [inner_add_left]
    rw [integral_add hj1 hj2]
    ring
  rw [step2]
  -- Step 3: the recombined flux.
  obtain ⟨K, hKdef⟩ : ∃ K : Vel d → Vel d → Vel d, K = fun v w =>
      (ρ * (M1 v * M1 w)) • kernel γ (v - w) (gradient ψ v - gradient ψ w) := ⟨_, rfl⟩
  have hG := integrable_weight_mul_maxwellian (ρ := 1) (u := u) hθ (by linarith : 0 ≤ γ + 2)
  obtain ⟨G, hGdef⟩ : ∃ G : Vel d → ℝ, G = fun x => (1 + ‖x‖) ^ (γ + 2) * M1 x := ⟨_, rfl⟩
  replace hG : Integrable G := by rw [hGdef]; exact hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hGdef]; exact mul_nonneg (by positivity) (maxwellian_pos one_pos hθ x).le
  have hm1 : Measurable fun p : Vel d × Vel d => p.1 - p.2 := measurable_fst.sub measurable_snd
  have hm2 : Measurable fun p : Vel d × Vel d => gradient ψ p.1 - gradient ψ p.2 :=
    (hgψ.measurable.comp measurable_fst).sub (hgψ.measurable.comp measurable_snd)
  have hkm : Measurable fun p : Vel d × Vel d =>
      kernel γ (p.1 - p.2) (gradient ψ p.1 - gradient ψ p.2) := measurable_kernel_comp γ hm1 hm2
  have hKmeas : Measurable (Function.uncurry K) := by
    rw [hKdef]
    exact ((measurable_const.mul ((continuous_maxwellian.measurable.comp measurable_fst).mul
      (continuous_maxwellian.measurable.comp measurable_snd))).smul hkm)
  have hKb : ∀ v w, ‖K v w‖ ≤ 4 * |ρ| * C * (G v * G w) := by
    intro v w
    rw [hKdef, hGdef]
    exact norm_smul_kernel_sub_le (by linarith) hθ hC ρ v w
  have hKi : ∀ v, Integrable (K v) := fun v =>
    (hG.const_mul (4 * |ρ| * C * G v)).mono'
      (hKmeas.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun w => (hKb v w).trans (le_of_eq (by ring)))
  have hflux : ∀ v, F₁ v + F₂ v = ∫ w, K v w := by
    intro v
    rw [hKdef]
    exact landauFlux_add_landauFlux hγ hθ ρ (hψ.differentiable (by norm_num)) hhi hgi v
  -- Step 4: Fubini and symmetrization.
  obtain ⟨k, hkdef⟩ : ∃ k : Vel d → Vel d → ℝ, k = fun v w => ⟪K v w, gradient ψ' v⟫ :=
    ⟨_, rfl⟩
  have step4 : ∫ v, ⟪F₁ v + F₂ v, gradient ψ' v⟫ = ∫ v, ∫ w, k v w := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only []
    rw [hflux, hkdef, real_inner_comm, ← integral_inner (hKi v)]
    simp only [real_inner_comm]
  have hk : Integrable (Function.uncurry k) (volume.prod volume) := by
    rw [hkdef]
    refine (((hG.mul_prod hG).const_mul (4 * |ρ| * C * C'))).mono'
      (Measurable.inner hKmeas (hgψ'.measurable.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs]
    calc |⟪K p.1 p.2, gradient ψ' p.1⟫| ≤ ‖K p.1 p.2‖ * ‖gradient ψ' p.1‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (4 * |ρ| * C * (G p.1 * G p.2)) * C' :=
          mul_le_mul (hKb _ _) (hC' _) (norm_nonneg _)
            (by have := hG0 p.1; have := hG0 p.2; positivity)
      _ = _ := by ring
  have hsym : ∀ v w, k v w + k w v = ρ * (M1 v * M1 w *
      ⟪kernel γ (v - w) (gradient ψ v - gradient ψ w),
        gradient ψ' v - gradient ψ' w⟫) := by
    intro v w
    rw [hkdef, hKdef]
    simp only []
    rw [show w - v = -(v - w) by abel, kernel_neg_left,
      show gradient ψ w - gradient ψ v = -(gradient ψ v - gradient ψ w) by abel,
      kernel_neg_right, real_inner_smul_left, real_inner_smul_left,
      inner_neg_left, inner_sub_right]
    ring
  rw [step4, integral_integral_eq_half_symm hk]
  simp_rw [hsym, integral_const_mul]
  rw [dirichletForm]
  ring

/-- `𝒟` is symmetric. -/
theorem dirichletForm_comm (γ ρ : ℝ) (u : Vel d) (θ : ℝ) (g g' : Vel d → ℝ) :
    dirichletForm γ ρ u θ g g' = dirichletForm γ ρ u θ g' g := by
  simp only [dirichletForm, inner_kernel_comm γ _ _ (gradient (ratioM u θ g') _ - _),
    real_inner_comm (gradient (ratioM u θ g) _ - _)]

/-- `𝒟(g, g) ≥ 0` for `ρ ≥ 0`: `Φ` is positive semidefinite (`inner_kernel_self_nonneg`). -/
theorem dirichletForm_self_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 < θ) (γ : ℝ) (g : Vel d → ℝ) :
    0 ≤ dirichletForm γ ρ u θ g g := by
  refine mul_nonneg (by positivity) (integral_nonneg fun v => integral_nonneg fun w => ?_)
  exact mul_nonneg (mul_nonneg (maxwellian_pos one_pos hθ v).le
    (maxwellian_pos one_pos hθ w).le) (inner_kernel_self_nonneg γ _ _)

/-- **Self-adjointness** of `L_M` in `L²(dv)` on `C²_c`: `∫ (L_M g) g' = ∫ g (L_M g')`. -/
theorem integral_linOp_mul_comm (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) {g g' : Vel d → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hg' : ContDiff ℝ 2 g')
    (hg'c : HasCompactSupport g') :
    ∫ v, linOp γ ρ u θ g v * g' v = ∫ v, g v * linOp γ ρ u θ g' v := by
  rw [integral_linOp_mul hγ hθ ρ hg hgc hg' hg'c, dirichletForm_comm,
    ← integral_linOp_mul hγ hθ ρ hg' hg'c hg hgc]
  exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)

/-- **Nonpositivity** of `L_M` for `ρ ≥ 0`: `∫ (L_M g) g ≤ 0` for `g ∈ C²_c`. -/
theorem integral_linOp_mul_self_nonpos (hγ : -1 < γ) (hθ : 0 < θ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : Vel d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ v, linOp γ ρ u θ g v * g v ≤ 0 := by
  rw [integral_linOp_mul hγ hθ ρ hg hgc hg hgc, neg_nonpos]
  exact dirichletForm_self_nonneg hρ hθ γ g

end Main

/-! ### The null space: `L_M(M₁^{1/2} p) = 0` for collision invariants `p` -/

section NullSpace

variable {γ : ℝ}

/-- `divergence (fun x => -F x) v` equals `-divergence F v`. -/
theorem divergence_neg (F : Vel d → Vel d) (v : Vel d) :
    divergence (fun x => -F x) v = -divergence F v := by
  simp [divergence]

/-- A polynomially growing `F` is integrable against `(1 + |w|)^k M`. -/
theorem _root_.KineticTheory.PolyGrowth.integrable_weight_mul_maxwellian_mul {F : Vel d → ℝ}
    (hF : PolyGrowth F)
    {ρ k : ℝ} (hk : 0 ≤ k) (hθ : 0 < θ) :
    Integrable fun w => (1 + ‖w‖) ^ k * (maxwellian ρ u θ w * F w) := by
  set n := ⌈k⌉₊
  have hG : PolyGrowth fun w : Vel d => (1 + ‖w‖) ^ n * F w :=
    (((PolyGrowth.const 1).add PolyGrowth.id.norm).pow n).mul hF
  refine (hG.integrable_maxwellian_mul (ρ := ρ) (u := u) hθ).norm.mono'
    (((continuous_const.add continuous_norm).rpow_const fun _ => Or.inr hk).mul
      (continuous_maxwellian.mul hF.1)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  have h1 : (1 + ‖w‖) ^ k ≤ (1 + ‖w‖) ^ n := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) (Nat.le_ceil k)
  have h0 : 0 ≤ (1 + ‖w‖) ^ k := by positivity
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w‖) n)]
  calc (1 + ‖w‖) ^ k * (|maxwellian ρ u θ w| * |F w|)
      ≤ (1 + ‖w‖) ^ n * (|maxwellian ρ u θ w| * |F w|) := by gcongr
    _ = _ := by ring

/-- The gradient of a collision invariant `a + ⟪b, x⟫ + c|x|²` is `b + 2c x`. -/
theorem hasGradientAt_quadratic (a : ℝ) (b : Vel d) (c : ℝ) (v : Vel d) :
    HasGradientAt (fun x => a + ⟪b, x⟫ + c * ‖x‖ ^ 2) (b + (2 * c) • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_const a v).add (innerSL ℝ b).hasFDerivAt).add
    (((hasFDerivAt_id v).norm_sq).const_mul c)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext x
    simp
    ring
  · simp

/-- **The null space of `L_M`.** For a collision invariant `p` (`p = a + ⟪b, v⟫ + c|v|²`),
`L_M (M₁^{1/2} p) = 0` (`γ > −1`, `θ > 0`, any `ρ`). Indeed, with `h = M₁ p` the flux of
`Q(M, h) + Q(h, M)` is `ρ ∫ M₁M₁ Φ(v − w)(∇p(v) − ∇p(w)) dw` and `∇p(v) − ∇p(w) = 2c(v − w)`
is annihilated by `Φ(v − w)`. -/
theorem linOp_sqrtMaxwellian_mul (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) {p : Vel d → ℝ}
    (hp : IsCollisionInvariant p) :
    linOp γ ρ u θ (fun v => sqrtMaxwellian u θ v * p v) = 0 := by
  obtain ⟨a, b, c, hpabc⟩ := hp
  have hpfun : p = fun x => a + ⟪b, x⟫ + c * ‖x‖ ^ 2 := funext hpabc
  have hgp : ∀ x, HasGradientAt p (b + (2 * c) • x) x := by
    rw [hpfun]; exact hasGradientAt_quadratic a b c
  have hpd : Differentiable ℝ p := fun x => (hgp x).hasFDerivAt.differentiableAt
  have hpg : PolyGrowth p := by
    rw [hpfun]
    exact ((PolyGrowth.const a).add ((PolyGrowth.const b).inner PolyGrowth.id)).add
      ((PolyGrowth.const c).mul (PolyGrowth.id.norm.pow 2))
  have hfun : (fun w => sqrtMaxwellian u θ w * (sqrtMaxwellian u θ w * p w)) =
      fun w => maxwellian 1 u θ w * p w := by
    funext w; rw [← mul_assoc, sqrtMaxwellian_mul_self hθ]
  have hhi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * (maxwellian 1 u θ w * p w) :=
    hpg.integrable_weight_mul_maxwellian_mul (by linarith) hθ
  have hgradh : ∀ w, gradient (fun x => maxwellian 1 u θ x * p x) w =
      maxwellian 1 u θ w • (b + (2 * c) • w - (θ⁻¹ * p w) • (w - u)) := by
    intro w
    rw [gradient_mul_eq (maxwellian_differentiable hθ.ne' w) (hpd w), (hgp w).gradient,
      gradient_maxwellian]
    field_simp
    module
  have hVpg : PolyGrowth fun w => ‖b + (2 * c) • w - (θ⁻¹ * p w) • (w - u)‖ :=
    (((PolyGrowth.const b).add ((PolyGrowth.const (2 * c)).smul PolyGrowth.id)).sub
      (((PolyGrowth.const θ⁻¹).mul hpg).smul (PolyGrowth.id.sub (PolyGrowth.const u)))).norm
  have hgi : Integrable fun w =>
      (1 + ‖w‖) ^ (γ + 2) * ‖gradient (fun x => maxwellian 1 u θ x * p x) w‖ := by
    refine (hVpg.integrable_weight_mul_maxwellian_mul (ρ := 1) (u := u) (k := γ + 2)
      (by linarith) hθ).congr
      (Eventually.of_forall fun w => ?_)
    simp only [hgradh, norm_smul, Real.norm_eq_abs,
      abs_of_pos (maxwellian_pos (u := u) one_pos hθ w)]
  have hzero : ∀ v, landauFlux γ (maxwellian ρ u θ) (fun x => maxwellian 1 u θ x * p x) v +
      landauFlux γ (fun x => maxwellian 1 u θ x * p x) (maxwellian ρ u θ) v = 0 := by
    intro v
    rw [landauFlux_add_landauFlux hγ hθ ρ hpd hhi hgi v]
    have hd : ∀ w, gradient p v - gradient p w = (2 * c) • (v - w) := by
      intro w; rw [(hgp v).gradient, (hgp w).gradient]; module
    simp only [hd, kernel_smul_right, kernel_apply_self, smul_zero, integral_zero]
  have hF2 : landauFlux γ (fun x => maxwellian 1 u θ x * p x) (maxwellian ρ u θ) =
      fun x => -landauFlux γ (maxwellian ρ u θ) (fun x => maxwellian 1 u θ x * p x) x :=
    funext fun x => eq_neg_of_add_eq_zero_right (hzero x)
  funext v
  simp only [linOp, hfun, collision_eq_divergence, hF2, divergence_neg, add_neg_cancel,
    mul_zero, Pi.zero_apply]

/-- `L_M Φᵢ = 0` for BCGJVY's macroscopic basis `Φᵢ = pᵢ M₁^{1/2}` (2.20). -/
theorem linOp_macroBasis (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) (i : HydroIdx d) :
    linOp γ ρ u θ (macroBasis u θ i) = 0 := by
  have : macroBasis u θ i = fun v => sqrtMaxwellian u θ v * hydroPoly u θ i v :=
    funext fun v => mul_comm _ _
  rw [this]
  exact linOp_sqrtMaxwellian_mul hγ hθ ρ (isCollisionInvariant_hydroPoly i)

/-- `L_M P_M g = 0`: the macroscopic part is in the null space (BCGJVY (2.21)). -/
theorem linOp_macroProj (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) (g : Vel d → ℝ) :
    linOp γ ρ u θ (macroProj u θ g) = 0 := by
  have hmem : (fun v => ∑ i, (∫ w, g w * macroBasis u θ i w) * hydroPoly u θ i v) ∈
      collisionInvariants d := by
    have : (fun v => ∑ i, (∫ w, g w * macroBasis u θ i w) * hydroPoly u θ i v) =
        ∑ i, (∫ w, g w * macroBasis u θ i w) • hydroPoly u θ i := by
      funext v; simp
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (isCollisionInvariant_iff_mem.1 (isCollisionInvariant_hydroPoly i))
  have : macroProj u θ g =
      fun v => sqrtMaxwellian u θ v * ∑ i, (∫ w, g w * macroBasis u θ i w) * hydroPoly u θ i v := by
    funext v
    simp only [macroProj, macroBasis, Finset.mul_sum, sqrtMaxwellian]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact linOp_sqrtMaxwellian_mul hγ hθ ρ (isCollisionInvariant_iff_mem.2 hmem)

end NullSpace

/-! ### Bilinearity -/

section Bilinear

variable {γ : ℝ}

/-- If `F` is differentiable at `v` and `G` is differentiable at `v`, then `divergence (fun x => F
x + G x) v` equals `divergence F v + divergence G v`. -/
theorem divergence_add {F G : Vel d → Vel d} {v : Vel d} (hF : DifferentiableAt ℝ F v)
    (hG : DifferentiableAt ℝ G v) :
    divergence (fun x => F x + G x) v = divergence F v + divergence G v := by
  simp only [divergence, fderiv_fun_add hF hG, ContinuousLinearMap.toLinearMap_add, map_add]

/-- If `f` is differentiable at `v` and `g` is differentiable at `v`, then the gradient of `fun x
=> f x + g x` at `v` equals `gradient f v + gradient g v`. -/
theorem gradient_add_eq {f g : Vel d → ℝ} {v : Vel d} (hf : DifferentiableAt ℝ f v)
    (hg : DifferentiableAt ℝ g v) :
    gradient (fun x => f x + g x) v = gradient f v + gradient g v := by
  simp only [gradient, fderiv_fun_add hf hg, map_add]

/-- Assume `-1 < γ`, `f` is almost everywhere strongly measurable, and `fun w => (1 + ‖w‖) ^ (γ +
2) * f w` is integrable. Then `fun w => f w • kernelDiv γ (v - w)` is integrable. -/
theorem integrable_smul_kernelDiv (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (v : Vel d) :
    Integrable fun w => f w • kernelDiv γ (v - w) := by
  have hm : Measurable fun z : Vel d => kernelDiv γ z := by simp only [kernelDiv]; fun_prop
  refine (hfi.norm.const_mul (|(d : ℝ) - 1| * (1 + ‖v‖) ^ (γ + 2))).mono'
    (hf.smul (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hb := norm_sub_rpow_le (q := γ + 1) (p := γ + 2) (by linarith) (by linarith) v w
  have hW : 0 ≤ (1 + ‖w‖) ^ (γ + 2) := by positivity
  rw [norm_smul, kernelDiv, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (rpow_nonneg (norm_nonneg _) _), norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs (f w), abs_of_nonneg hW]
  have hz : ‖v - w‖ ^ γ * ‖v - w‖ = ‖v - w‖ ^ (γ + 1) := by
    rcases eq_or_ne ‖v - w‖ 0 with h0 | h0
    · rw [h0, mul_zero, zero_rpow (by linarith)]
    · rw [rpow_add_one h0]
  calc |f w| * (|(d : ℝ) - 1| * ‖v - w‖ ^ γ * ‖v - w‖)
      = |f w| * (|(d : ℝ) - 1| * ‖v - w‖ ^ (γ + 1)) := by rw [mul_assoc _ (‖v - w‖ ^ γ), hz]
    _ ≤ |f w| * (|(d : ℝ) - 1| * ((1 + ‖v‖) ^ (γ + 2) * (1 + ‖w‖) ^ (γ + 2))) := by gcongr
    _ = _ := by ring

/-- `A[f](v)` is additive (for `(1 + |w|)^{γ+2} f ∈ L¹`). -/
theorem diffMatrix_add_right (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (v e e' : Vel d) :
    diffMatrix γ f v (e + e') = diffMatrix γ f v e + diffMatrix γ f v e' := by
  simp only [diffMatrix, ← kernelLin_apply, map_add, smul_add]
  exact integral_add (integrable_smul_kernel hγ hf hfi v e)
    (integrable_smul_kernel hγ hf hfi v e')

/-- **`Q(f, ·)` is additive on the flux level**: `F(f, g + g') = F(f, g) + F(f, g')` for
differentiable `g, g'`. -/
theorem landauFlux_add_right (hγ : -1 < γ) {f : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) {g g' : Vel d → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ g') (v : Vel d) :
    landauFlux γ f (fun x => g x + g' x) v = landauFlux γ f g v + landauFlux γ f g' v := by
  simp only [landauFlux, gradient_add_eq (hg v) (hg' v), diffMatrix_add_right hγ hf hfi, add_smul]
  abel

/-- **`Q(·, g)` is additive on the flux level**: `F(f + f', g) = F(f, g) + F(f', g)`. -/
theorem landauFlux_add_left (hγ : -1 < γ) {f f' : Vel d → ℝ} (hf : AEStronglyMeasurable f)
    (hfi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f w) (hf' : AEStronglyMeasurable f')
    (hfi' : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * f' w) (g : Vel d → ℝ) (v : Vel d) :
    landauFlux γ (fun x => f x + f' x) g v = landauFlux γ f g v + landauFlux γ f' g v := by
  have hA : diffMatrix γ (fun x => f x + f' x) v (gradient g v) =
      diffMatrix γ f v (gradient g v) + diffMatrix γ f' v (gradient g v) := by
    simp only [diffMatrix, add_smul]
    exact integral_add (integrable_smul_kernel hγ hf hfi v _)
      (integrable_smul_kernel hγ hf' hfi' v _)
  have hb : drift γ (fun x => f x + f' x) v = drift γ f v + drift γ f' v := by
    simp only [drift, add_smul]
    exact integral_add (integrable_smul_kernelDiv hγ hf hfi v)
      (integrable_smul_kernelDiv hγ hf' hfi' v)
  simp only [landauFlux, hA, hb, smul_add]
  abel

/-- Regularity of `M₁^{1/2} g` for `g ∈ C²_c`. -/
theorem sqrtMaxwellian_mul_regular (hγ : -1 < γ) (hθ : 0 < θ) {g : Vel d → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ContDiff ℝ 2 (fun w => sqrtMaxwellian u θ w * g w) ∧
      (Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * (sqrtMaxwellian u θ w * g w)) ∧
      Integrable fun w =>
        (1 + ‖w‖) ^ (γ + 2) * ‖gradient (fun w => sqrtMaxwellian u θ w * g w) w‖ := by
  have hh : ContDiff ℝ 2 (fun w => sqrtMaxwellian u θ w * g w) :=
    (contDiff_sqrtMaxwellian hθ).mul hg
  have hhc : HasCompactSupport (fun w => sqrtMaxwellian u θ w * g w) := hgc.mul_left
  exact ⟨hh, integrable_weight_mul_of_hasCompactSupport (by linarith) hh.continuous hhc,
    integrable_weight_mul_of_hasCompactSupport (by linarith)
      (continuous_gradient (hh.of_le (by norm_num))).norm (hasCompactSupport_gradient hhc).norm⟩

/-- **Linearity of `L_M`** (from the bilinearity of `Q`) on `C²_c`. -/
theorem linOp_add (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) {g g' : Vel d → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hg' : ContDiff ℝ 2 g')
    (hg'c : HasCompactSupport g') (v : Vel d) :
    linOp γ ρ u θ (fun x => g x + g' x) v = linOp γ ρ u θ g v + linOp γ ρ u θ g' v := by
  obtain ⟨hh, hhi, hgi⟩ := sqrtMaxwellian_mul_regular (u := u) hγ hθ hg hgc
  obtain ⟨hh', hhi', hgi'⟩ := sqrtMaxwellian_mul_regular (u := u) hγ hθ hg' hg'c
  have hhd := hh.differentiable (by norm_num)
  have hhd' := hh'.differentiable (by norm_num)
  have hMd : Differentiable ℝ (maxwellian (d := d) ρ u θ) := maxwellian_differentiable hθ.ne'
  have hMi := integrable_weight_mul_maxwellian (ρ := ρ) (u := u) hθ (by linarith : 0 ≤ γ + 2)
  have hMg := integrable_weight_mul_norm_gradient_maxwellian (ρ := ρ) (u := u) hθ
    (by linarith : 0 ≤ γ + 2)
  have hfun : (fun w => sqrtMaxwellian u θ w * (g w + g' w)) =
      fun w => sqrtMaxwellian u θ w * g w + sqrtMaxwellian u θ w * g' w := by
    funext w; ring
  have h1 : landauFlux γ (maxwellian ρ u θ) (fun w => sqrtMaxwellian u θ w * (g w + g' w)) =
      fun x => landauFlux γ (maxwellian ρ u θ) (fun w => sqrtMaxwellian u θ w * g w) x +
        landauFlux γ (maxwellian ρ u θ) (fun w => sqrtMaxwellian u θ w * g' w) x := by
    funext x
    rw [hfun]
    exact landauFlux_add_right hγ hMd.continuous.aestronglyMeasurable hMi hhd hhd' x
  have h2 : landauFlux γ (fun w => sqrtMaxwellian u θ w * (g w + g' w)) (maxwellian ρ u θ) =
      fun x => landauFlux γ (fun w => sqrtMaxwellian u θ w * g w) (maxwellian ρ u θ) x +
        landauFlux γ (fun w => sqrtMaxwellian u θ w * g' w) (maxwellian ρ u θ) x := by
    funext x
    rw [hfun]
    exact landauFlux_add_left hγ hhd.continuous.aestronglyMeasurable hhi
      hhd'.continuous.aestronglyMeasurable hhi' _ x
  have c1 := contDiff_landauFlux hγ hMd hMi hMg hh
  have c1' := contDiff_landauFlux hγ hMd hMi hMg hh'
  have c2 := contDiff_landauFlux hγ hhd hhi hgi (contDiff_maxwellian (ρ := ρ) (u := u) (θ := θ))
  have c2' := contDiff_landauFlux hγ hhd' hhi' hgi'
    (contDiff_maxwellian (ρ := ρ) (u := u) (θ := θ))
  simp only [linOp, collision_eq_divergence, h1, h2,
    divergence_add ((c1.differentiable one_ne_zero) v) ((c1'.differentiable one_ne_zero) v),
    divergence_add ((c2.differentiable one_ne_zero) v) ((c2'.differentiable one_ne_zero) v)]
  ring

/-- `Q(f, c g) = c Q(f, g)` (no hypotheses). -/
theorem collision_const_mul_right (γ c : ℝ) (f g : Vel d → ℝ) (v : Vel d) :
    collision γ f (fun x => c * g x) v = c * collision γ f g v := by
  simpa using collision_const_mul γ 1 c f g v

/-- `Q(c f, g) = c Q(f, g)` (no hypotheses). -/
theorem collision_const_mul_left (γ c : ℝ) (f g : Vel d → ℝ) (v : Vel d) :
    collision γ (fun x => c * f x) g v = c * collision γ f g v := by
  simpa using collision_const_mul γ c 1 f g v

/-- **Homogeneity of `L_M`**: `L_M(c g) = c L_M g` (no hypotheses). -/
theorem linOp_const_mul (γ ρ c : ℝ) (u : Vel d) (θ : ℝ) (g : Vel d → ℝ) (v : Vel d) :
    linOp γ ρ u θ (fun x => c * g x) v = c * linOp γ ρ u θ g v := by
  have hfun : (fun w => sqrtMaxwellian u θ w * (c * g w)) =
      fun w => c * (sqrtMaxwellian u θ w * g w) := by funext w; ring
  simp only [linOp, hfun, collision_const_mul_right, collision_const_mul_left]
  ring

end Bilinear

end KineticTheory.Landau
