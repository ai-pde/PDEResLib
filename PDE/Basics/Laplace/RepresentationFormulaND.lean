import PDE.Basics.Laplace.MeanValuePropertyND
import PDE.Basics.Laplace.SubharmonicMeanValueND
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The fundamental solution and Green's representation formula in `ℝⁿ`, `n ≥ 3`

On the divergence-theorem model space `EN m = ℝᵐ × ℝ` (Euclidean `ℝⁿ`, `n = m + 1`, here
`m ≥ 2`, i.e. `n ≥ 3`) we study the fundamental solution of the Laplacian

  `Φ(x) = 1 / ((n − 2) σₙ ‖x‖^(n−2))`,  `σₙ = |∂B(0,1)| = sphereMeasure 0 1`,

normalised so that `∫_{∂B(0,r)} ∂_ν Φ dS = −1` for every `r > 0` (i.e. `−ΔΦ = δ₀`).

Main results (`laplacian = div ∘ gradient` is the Laplacian of
`GeneralizedDivergenceStandalone`, equal to Mathlib's `Δ`):

* `hasGradientAt_Phi_sub`, `gradient_Phi_sub`: `∇ₓ Φ(x − x₀) = −(x − x₀) / (σₙ ‖x − x₀‖ⁿ)`;
* `laplacian_Phi_sub_eq_zero`: `Δₓ Φ(x − x₀) = 0` for `x ≠ x₀`;
* `contDiffOn_Phi_sub`: `Φ(· − x₀) ∈ C^∞(ℝⁿ ∖ {x₀})`;
* `flux_Phi_sub`: `∫_{∂B(x₀,r)} ⟪∇Φ(x − x₀), ν⟫ dS = −1`;
* `integrableOn_Phi_sub_mul`: `Φ(· − x₀) · f` is integrable on `B(x₀,R)` for `f` continuous on
  the closed ball (local integrability of the kernel);
* `green_representation_ball` (**Green's representation formula on a ball**): for `u ∈ C²`
  near `B̄(x₀,R)`,
  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ∂_ν u − u ∂_ν Φ(x−x₀)) dS − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`;
* `representation_of_hasCompactSupport`: for `u ∈ C²_c(ℝⁿ)`,
  `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx`;
* `green_representation` (**Green's representation formula on a bounded `C¹` domain** `Ω`, via
  the divergence-theorem framework of `GeneralizedDivergence.lean`): for `x ∈ Ω`,
  `u(x) = ∫_{∂Ω} Φ(y−x) ∂_ν u dS − ∫_{∂Ω} u ∂_ν Φ(y−x) dS − ∫_Ω Φ(y−x) Δu(y) dy`;
* `hasFDerivAt_integral_Phi_smul_sub`, `gradient_integral_Phi_smul_sub`,
  `laplacian_newtonianPotential`, `neg_laplacian_newtonianPotential`: differentiation under the
  integral sign for the Newtonian potential `u = Φ ∗ f`, `f ∈ C²_c(ℝⁿ)`, and **Poisson's equation**
  `−Δ(Φ ∗ f) = f` (Evans, Thm 2.2.1).

## Route

The representation formula is proved without excising a small ball: writing
`ψ(ρ) = ∫_{S(0,1)} u(x₀ + ρω) dσ(ω)` (the unnormalised spherical mean, `ψ(0) = σₙ u(x₀)`) and
`D(ρ) = ψ'(ρ) = ρ^{-m} ∫_{B(x₀,ρ)} Δu`, polar coordinates turn `∫_{B_R} Φ(x−x₀) Δu` into
`(1/((m−1)σₙ)) ∫₀ᴿ ρ S(ρ) dρ` with `S(ρ) = ∫_{S(0,1)} Δu(x₀ + ρω) dσ(ω)`, and the identity
`ρ S(ρ) = (ρ D(ρ) + (m−1) ψ(ρ))'` on `(0,R)` plus the fundamental theorem of calculus on `[0,R]`
evaluates this integral as `R D(R) + (m−1)(ψ(R) − σₙ u(x₀))`; the boundary terms are then
matched through Gauss' theorem on the ball.
-/

namespace Laplace.RepresentationND

open MeasureTheory Set Filter Topology
open GeneralizedDivergenceStandalone GeneralizedDivergenceStandalone.MeanValueND
  GeneralizedDivergenceStandalone.SubharmonicND
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The fundamental solution -/

/-- The fundamental solution `Φ(x) = 1 / ((n−2) σₙ ‖x‖^(n−2))` of `−Δ` on `EN m = ℝⁿ`,
`n = m + 1 ≥ 3`, with `σₙ = sphereMeasure 0 1` the area of the unit sphere. Its value at `0` is
irrelevant to every statement below. -/
noncomputable def Phi (m : ℕ) (x : EN m) : ℝ :=
  1 / (((m : ℝ) - 1) * sphereMeasure (0 : EN m) 1 * ‖x‖ ^ (m - 1))

lemma Phi_def (x : EN m) :
    Phi m x = 1 / (((m : ℝ) - 1) * sphereMeasure (0 : EN m) 1 * ‖x‖ ^ (m - 1)) := rfl

/-- `Φ` is constant on spheres: `Φ(x − x₀) = 1/((n−2) σₙ ρ^(n−2))` for `x ∈ ∂B(x₀,ρ)`. -/
lemma Phi_sub_of_mem_sphere {x₀ x : EN m} {ρ : ℝ} (hx : x ∈ Metric.sphere x₀ ρ) :
    Phi m (x - x₀) = 1 / (((m : ℝ) - 1) * sphereMeasure (0 : EN m) 1 * ρ ^ (m - 1)) := by
  rw [Phi_def, mem_sphere_iff_norm.mp hx]

/-- `Φ` is positive off the origin (`m ≥ 2`). -/
lemma Phi_pos (hm : 2 ≤ m) {x : EN m} (hx : x ≠ 0) : 0 < Phi m x := by
  have hσ : 0 < sphereMeasure (0 : EN m) 1 := sphereMeasure_unit_pos (by omega)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Phi_def]
  positivity

/-! ### Calculus of the norm on `EN m` -/

/-- Fréchet derivative of the norm away from the origin: `D‖·‖(x) = ⟪x, ·⟫ / ‖x‖`. -/
lemma hasFDerivAt_norm_of_ne_zero {x : EN m} (hx : x ≠ 0) :
    HasFDerivAt (fun x' : EN m => ‖x'‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun x' : EN m => Real.sqrt (‖x'‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hfun : (fun x' : EN m => Real.sqrt (‖x'‖ ^ 2)) = fun x' : EN m => ‖x'‖ :=
    funext fun x' => by rw [Real.sqrt_sq (norm_nonneg x')]
  rw [hfun] at hsq
  apply hsq.congr_fderiv
  rw [Real.sqrt_sq (norm_nonneg x)]
  ext v
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [ContinuousLinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- Radial chain rule about `x₀` (gradient form): if `f : ℝ → ℝ` has derivative `f'` at
`r = ‖x − x₀‖` and `x ≠ x₀`, then `x' ↦ f ‖x' − x₀‖` has gradient `(f' / ‖x − x₀‖) • (x − x₀)`
at `x`. -/
lemma hasGradientAt_comp_norm_sub {x₀ x : EN m} (hx : x ≠ x₀) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' ‖x - x₀‖) :
    HasGradientAt (fun x' : EN m => f ‖x' - x₀‖) ((f' / ‖x - x₀‖) • (x - x₀)) x := by
  have hx' : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have h1 : HasFDerivAt (fun y : EN m => y - x₀) (ContinuousLinearMap.id ℝ (EN m)) x :=
    (hasFDerivAt_id x).sub_const x₀
  have h2 := (hasFDerivAt_norm_of_ne_zero hx').comp x h1
  have h := hf.comp_hasFDerivAt x h2
  rw [hasGradientAt_iff_hasFDerivAt]
  apply h.congr_fderiv
  ext v
  simp [InnerProductSpace.toDual_apply_apply, smul_smul, div_eq_mul_inv, mul_comm]

/-! ### Gradient, harmonicity and smoothness of `Φ(· − x₀)` -/

/-- **Gradient of the fundamental solution**:
`∇ₓ Φ(x − x₀) = −(x − x₀) / (σₙ ‖x − x₀‖ⁿ)`, `n = m + 1`. -/
theorem hasGradientAt_Phi_sub (hm : 2 ≤ m) {x₀ x : EN m} (hx : x ≠ x₀) :
    HasGradientAt (fun y => Phi m (y - x₀))
      (-(1 / (sphereMeasure (0 : EN m) 1 * ‖x - x₀‖ ^ (m + 1))) • (x - x₀)) x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  set σ := sphereMeasure (0 : EN (k + 2)) 1 with hσdef
  have hσ : 0 < σ := sphereMeasure_unit_pos (by omega)
  have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  set c : ℝ := (((k + 2 : ℕ) : ℝ) - 1) * σ with hc
  have hc' : c = ((k : ℝ) + 1) * σ := by rw [hc]; push_cast; ring
  have hcpos : 0 < c := by rw [hc']; positivity
  have hf : HasDerivAt (fun r : ℝ => (c * r ^ (k + 1))⁻¹)
      (-(c * (((k + 1 : ℕ) : ℝ) * ‖x - x₀‖ ^ k)) / (c * ‖x - x₀‖ ^ (k + 1)) ^ 2) ‖x - x₀‖ := by
    have h1 : HasDerivAt (fun r : ℝ => c * r ^ (k + 1))
        (c * (((k + 1 : ℕ) : ℝ) * ‖x - x₀‖ ^ (k + 1 - 1))) ‖x - x₀‖ :=
      (hasDerivAt_pow (k + 1) ‖x - x₀‖).const_mul c
    have h2 : HasDerivAt (fun r : ℝ => (c * r ^ (k + 1))⁻¹)
        (-(c * (((k + 1 : ℕ) : ℝ) * ‖x - x₀‖ ^ (k + 1 - 1))) / (c * ‖x - x₀‖ ^ (k + 1)) ^ 2)
        ‖x - x₀‖ := h1.inv (by positivity)
    simpa only [Nat.add_sub_cancel] using h2
  have h := hasGradientAt_comp_norm_sub hx hf
  have hfun : (fun x' : EN (k + 2) => (fun r : ℝ => (c * r ^ (k + 1))⁻¹) ‖x' - x₀‖)
      = fun y => Phi (k + 2) (y - x₀) := by
    funext y
    simp only [Phi_def, one_div]
    rfl
  rw [hfun] at h
  convert h using 2
  push_cast
  rw [hc']
  field_simp
  ring

/-- `∇ₓ Φ(x − x₀) = −(x − x₀) / (σₙ ‖x − x₀‖ⁿ)` for `x ≠ x₀`. -/
theorem gradient_Phi_sub (hm : 2 ≤ m) {x₀ x : EN m} (hx : x ≠ x₀) :
    gradient (fun y => Phi m (y - x₀)) x
      = -(1 / (sphereMeasure (0 : EN m) 1 * ‖x - x₀‖ ^ (m + 1))) • (x - x₀) :=
  (hasGradientAt_Phi_sub hm hx).gradient

/-- **Harmonicity of the fundamental solution off its pole**: `Δₓ Φ(x − x₀) = 0` for
`x ≠ x₀`. -/
theorem laplacian_Phi_sub_eq_zero (hm : 2 ≤ m) {x₀ x : EN m} (hx : x ≠ x₀) :
    laplacian (fun y : EN m => Phi m (y - x₀)) x = 0 := by
  set σ := sphereMeasure (0 : EN m) 1 with hσdef
  have hσ : 0 < σ := sphereMeasure_unit_pos (by omega)
  have hr : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  -- the radial coefficient of the gradient field
  set a : EN m → ℝ := fun y => -(1 / σ) * (‖y - x₀‖ ^ (m + 1))⁻¹ with ha
  have hge : (fun y => gradient (fun z : EN m => Phi m (z - x₀)) y) =ᶠ[𝓝 x]
      (fun y => a y • (y - x₀)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [gradient_Phi_sub hm hy, ha]
    congr 1
    ring
  have hfa : HasDerivAt (fun r : ℝ => -(1 / σ) * (r ^ (m + 1))⁻¹)
      (-(1 / σ) * (-(((m + 1 : ℕ) : ℝ) * ‖x - x₀‖ ^ (m + 1 - 1)) / (‖x - x₀‖ ^ (m + 1)) ^ 2))
      ‖x - x₀‖ :=
    ((hasDerivAt_pow (m + 1) ‖x - x₀‖).inv (by positivity)).const_mul (-(1 / σ))
  have hga := hasGradientAt_comp_norm_sub hx hfa
  have hda : DifferentiableAt ℝ a x := hga.differentiableAt
  have hdF : DifferentiableAt ℝ (fun y : EN m => y - x₀) x :=
    differentiableAt_id.sub_const x₀
  unfold GeneralizedDivergenceStandalone.laplacian
  rw [div_congr_of_eventuallyEq hge, div_smul_eq hda hdF, div_sub_const, hga.gradient,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Nat.add_sub_cancel, ha]
  push_cast
  field_simp
  ring

/-- `Φ(· − x₀)` is `C^∞` away from `x₀`. -/
theorem contDiffOn_Phi_sub (hm : 2 ≤ m) (x₀ : EN m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Phi m (y - x₀)) {y | y ≠ x₀} := by
  intro x hx
  have hx' : x - x₀ ≠ 0 := sub_ne_zero.mpr (hx : x ≠ x₀)
  apply ContDiffAt.contDiffWithinAt
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EN m => ‖y - x₀‖) x :=
    (contDiffAt_norm ℝ hx').comp x (contDiffAt_id.sub contDiffAt_const)
  have hden : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : EN m => ((m : ℝ) - 1) * sphereMeasure (0 : EN m) 1 * ‖y - x₀‖ ^ (m - 1)) x :=
    contDiffAt_const.mul (hnorm.pow _)
  have hne : ((m : ℝ) - 1) * sphereMeasure (0 : EN m) 1 * ‖x - x₀‖ ^ (m - 1) ≠ 0 := by
    have hσ : 0 < sphereMeasure (0 : EN m) 1 := sphereMeasure_unit_pos (by omega)
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hx'
    positivity
  exact contDiffAt_const.div hden hne

/-- `Φ(· − x₀)` is `C²` on the open set `{y | y ≠ x₀}` (the form consumed by Green's
identities). -/
theorem contDiffOn_Phi_sub_two (hm : 2 ≤ m) (x₀ : EN m) :
    ContDiffOn ℝ 2 (fun y => Phi m (y - x₀)) {y | y ≠ x₀} :=
  (contDiffOn_Phi_sub hm x₀).of_le (WithTop.coe_le_coe.mpr le_top)

/-! ### The flux normalisation -/

/-- On `∂B(x₀,r)`, `⟪∇Φ(x − x₀), (x − x₀)/r⟫ = −1/(σₙ rᵐ)`. -/
theorem inner_gradient_Phi_sub_normal (hm : 2 ≤ m) {x₀ x : EN m} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere x₀ r) :
    ⟪gradient (fun y => Phi m (y - x₀)) x, (1 / r) • (x - x₀)⟫
      = -(1 / (sphereMeasure (0 : EN m) 1 * r ^ m)) := by
  have hσ : 0 < sphereMeasure (0 : EN m) 1 := sphereMeasure_unit_pos (by omega)
  have hxr : ‖x - x₀‖ = r := mem_sphere_iff_norm.mp hx
  have hx' : x ≠ x₀ := by
    intro h
    rw [h, sub_self, norm_zero] at hxr
    exact hr.ne hxr
  rw [gradient_Phi_sub hm hx', real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hxr]
  field_simp
  ring

/-- **Flux of the fundamental solution through spheres**:
`∫_{∂B(x₀,r)} ⟪∇Φ(x − x₀), ν⟫ dS = −1` (so `−ΔΦ = δ₀`). -/
theorem flux_Phi_sub (hm : 2 ≤ m) (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    ∫ x in Metric.sphere x₀ r,
        ⟪gradient (fun y => Phi m (y - x₀)) x, (1 / r) • (x - x₀)⟫ ∂μHE[m] = -1 := by
  have hσ : 0 < sphereMeasure (0 : EN m) 1 := sphereMeasure_unit_pos (by omega)
  have hrm : 0 < r ^ m := pow_pos hr m
  rw [setIntegral_congr_fun (measurableSet_sphere' x₀ r)
    (fun x hx => inner_gradient_Phi_sub_normal hm hr hx), setIntegral_const, measureReal_def,
    smul_eq_mul]
  have h : (μHE[m] (Metric.sphere x₀ r)).toReal = sphereMeasure x₀ r := rfl
  rw [h, sphereMeasure_eq x₀ hr]
  field_simp

/-! ### Local integrability of the kernel -/

/-- `Φ` is integrable on balls about the origin (`‖x‖^(2−n)` is locally integrable in `ℝⁿ`). -/
theorem integrableOn_Phi_ball (hm : 2 ≤ m) (R : ℝ) :
    IntegrableOn (Phi m) (Metric.ball (0 : EN m) R) := by
  set c : ℝ := ((m : ℝ) - 1) * sphereMeasure (0 : EN m) 1 with hc
  have hfun : (fun x : EN m => (fun y : ℝ => 1 / (c * y ^ (m - 1))) ‖x‖) = Phi m := rfl
  rw [← hfun]
  refine (integrableOn_fun_norm_addHaar (E := EN m) volume
    (f := fun y : ℝ => 1 / (c * y ^ (m - 1)))).mpr ?_
  rw [finrank_EN, Nat.add_sub_cancel]
  have heq : EqOn (fun y : ℝ => y / c) (fun y : ℝ => y ^ m • (1 / (c * y ^ (m - 1))))
      (Ioo 0 R) := by
    intro y hy
    have hy0 : y ≠ 0 := hy.1.ne'
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp only [smul_eq_mul, show k + 2 - 1 = k + 1 from rfl]
    by_cases hc0 : c = 0
    · simp [hc0]
    · field_simp
      ring
  refine IntegrableOn.congr_fun ?_ heq measurableSet_Ioo
  exact ((continuous_id.div_const c).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- `Φ(· − x₀)` is integrable on `B(x₀,R)`. -/
theorem integrableOn_Phi_sub_ball (hm : 2 ≤ m) (x₀ : EN m) (R : ℝ) :
    IntegrableOn (fun x => Phi m (x - x₀)) (Metric.ball x₀ R) := by
  have h := (measurePreserving_sub_right volume x₀).integrableOn_comp_preimage
    (measurableEmbedding_subRight x₀) (f := Phi m) (s := Metric.ball (0 : EN m) R)
  have hpre : (fun x : EN m => x - x₀) ⁻¹' Metric.ball (0 : EN m) R = Metric.ball x₀ R := by
    ext y
    simp [dist_eq_norm]
  rw [hpre] at h
  exact h.mpr (integrableOn_Phi_ball hm R)

/-- **Local integrability of the kernel against bounded data**: `Φ(· − x₀) · f` is integrable
on `B(x₀,R)` whenever `f` is continuous on the closed ball. -/
theorem integrableOn_Phi_sub_mul (hm : 2 ≤ m) (x₀ : EN m) (R : ℝ)
    {f : EN m → ℝ} (hf : ContinuousOn f (Metric.closedBall x₀ R)) :
    IntegrableOn (fun x => Phi m (x - x₀) * f x) (Metric.ball x₀ R) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hf
  have hΦ := integrableOn_Phi_sub_ball hm x₀ R
  refine Integrable.mono' (hΦ.norm.mul_const M) ?_ ?_
  · exact hΦ.aestronglyMeasurable.mul
      ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM x (Metric.ball_subset_closedBall hx)) (norm_nonneg _)

/-! ### Two integration tools -/

/-- **Continuity of parametric sphere integrals**: if `F` is jointly continuous on
`[a,b] × S(0,1)`, then `ρ ↦ ∫_{S(0,1)} F ρ ω dσ(ω)` is continuous on `[a,b]`. -/
theorem continuousOn_integral_sphere_param (hm : 0 < m) {a b : ℝ} {F : ℝ → EN m → ℝ}
    (hF : ContinuousOn (fun p : ℝ × EN m => F p.1 p.2)
      (Icc a b ×ˢ Metric.sphere (0 : EN m) 1)) :
    ContinuousOn (fun ρ => ∫ ω in Metric.sphere (0 : EN m) 1, F ρ ω ∂μHE[m]) (Icc a b) := by
  haveI := isFiniteMeasure_restrict_sphere hm (0 : EN m) one_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : EN m) 1)).exists_bound_of_continuousOn hF
  refine continuousOn_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro ρ hρ
    have : ContinuousOn (F ρ) (Metric.sphere (0 : EN m) 1) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun ω hω => ⟨hρ, hω⟩
    exact this.aestronglyMeasurable (measurableSet_sphere' 0 1)
  · intro ρ hρ
    exact ae_restrict_of_forall_mem (measurableSet_sphere' 0 1) fun ω hω => hC (ρ, ω) ⟨hρ, hω⟩
  · refine ae_restrict_of_forall_mem (measurableSet_sphere' 0 1) fun ω hω => ?_
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn fun ρ hρ => ⟨hρ, hω⟩

/-- **Polar integration on a ball for integrable functions**:
`∫_{B(x₀,r)} f = ∫_0^r (∫_{S(x₀,ρ)} f dσ) dρ`. -/
theorem integral_ball_eq_polar_of_integrableOn (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {f : EN m → ℝ} (hf : IntegrableOn f (Metric.ball x₀ r)) :
    ∫ x in Metric.ball x₀ r, f x
      = ∫ ρ in Ioo 0 r, ∫ x in Metric.sphere x₀ ρ, f x ∂μHE[m] := by
  rw [HarmonicND.setIntegral_ball_translate]
  have h2 : IntegrableOn (fun y : EN m => f (x₀ + y)) (Metric.ball (0 : EN m) r) := by
    have h := (measurePreserving_add_left volume x₀).integrableOn_comp_preimage
      (measurableEmbedding_addLeft x₀) (f := f) (s := Metric.ball x₀ r)
    have hpre : (fun y : EN m => x₀ + y) ⁻¹' Metric.ball x₀ r = Metric.ball (0 : EN m) r := by
      ext y
      simp
    rw [hpre] at h
    exact h.mpr hf
  rw [integral_ball_polar_EN m r hr hm _ h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  show ∫ y in Metric.sphere (0 : EN m) ρ, f (x₀ + y) ∂μHE[m]
    = ∫ x in Metric.sphere x₀ ρ, f x ∂μHE[m]
  rw [integral_sphere_dil x₀ hρ.1 f, integral_sphere_dil (0 : EN m) hρ.1 (fun y => f (x₀ + y))]
  simp only [zero_add]

/-! ### Green's representation formula on a ball -/

/-- **Green's representation formula on a ball** (`n = m + 1 ≥ 3`). For `u ∈ C²(O)` with
`O ⊇ B̄(x₀,R)` open,

  `u(x₀) = ∫_{∂B(x₀,R)} (Φ(x−x₀) ⟪∇u, ν⟫ − u ⟪∇Φ(x−x₀), ν⟫) dS − ∫_{B(x₀,R)} Φ(x−x₀) Δu(x) dx`,

`ν(x) = (x − x₀)/R` the outward unit normal. -/
theorem green_representation_ball (hm : 2 ≤ m) {O : Set (EN m)} (hO : IsOpen O) {x₀ : EN m}
    {R : ℝ} (hR : 0 < R) (hO' : Metric.closedBall x₀ R ⊆ O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) :
    u x₀ = (∫ x in Metric.sphere x₀ R,
        (Phi m (x - x₀) * ⟪gradient u x, (1 / R) • (x - x₀)⟫
          - u x * ⟪gradient (fun y : EN m => Phi m (y - x₀)) x, (1 / R) • (x - x₀)⟫) ∂μHE[m])
      - ∫ x in Metric.ball x₀ R, Phi m (x - x₀) * laplacian u x := by
  have hm0 : 0 < m := by omega
  set σ := sphereMeasure (0 : EN m) 1 with hσdef
  have hσ : 0 < σ := sphereMeasure_unit_pos hm0
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO hR.le hO'
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hsph : Metric.sphere x₀ R ⊆ O := Metric.sphere_subset_closedBall.trans hO'
  -- continuity data
  have hu_cont : ContinuousOn u O := hu.continuousOn
  have hfd_cont : ContinuousOn (fderiv ℝ u) O :=
    hu.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hlap_cont : ContinuousOn (laplacian u) O := continuousOn_laplacian hO hu
  have hgrad_cont : ContinuousOn (fun y => gradient u y) O :=
    (contDiffOn_gradient hO hu).continuousOn
  -- the spherical means and the ball integral of `Δu`
  set ψ : ℝ → ℝ := sphericalMean u x₀ with hψdef
  set D : ℝ → ℝ := fun ρ =>
    ∫ ω in Metric.sphere (0 : EN m) 1, fderiv ℝ u (x₀ + ρ • ω) ω ∂μHE[m] with hDdef
  set S : ℝ → ℝ := fun ρ =>
    ∫ ω in Metric.sphere (0 : EN m) 1, laplacian u (x₀ + ρ • ω) ∂μHE[m] with hSdef
  set g : ℝ → ℝ := fun ρ => ∫ x in Metric.ball x₀ ρ, laplacian u x with hgdef
  have hψ' : ∀ ρ, |ρ| < R' → HasDerivAt ψ (D ρ) ρ := fun ρ hρ =>
    hasDerivAt_sphericalMean hm0 hO hO'' hu1 hρ
  have hD : ∀ ρ, 0 < ρ → ρ ≤ R → D ρ = (ρ ^ m)⁻¹ * g ρ := fun ρ hρ hρR =>
    deriv_sphericalMean_eq hm0 hO hO' hu hρ hρR
  -- the map `(ρ, ω) ↦ x₀ + ρ • ω` sends `[0,R] × S(0,1)` into the closed ball
  have hmap : ∀ ρ ∈ Icc (0 : ℝ) R, ∀ ω ∈ Metric.sphere (0 : EN m) 1,
      x₀ + ρ • ω ∈ Metric.closedBall x₀ R := fun ρ hρ ω hω =>
    add_smul_mem_closedBall x₀ hω (by rw [abs_of_nonneg hρ.1]; exact hρ.2)
  have hmap_cont : Continuous (fun p : ℝ × EN m => x₀ + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  -- `D` and `S` are continuous on `[0, R]`
  have hD_cont : ContinuousOn D (Icc 0 R) := by
    refine continuousOn_integral_sphere_param hm0
      (F := fun ρ ω => fderiv ℝ u (x₀ + ρ • ω) ω) ?_
    have h1 : ContinuousOn (fun p : ℝ × EN m => fderiv ℝ u (x₀ + p.1 • p.2))
        (Icc 0 R ×ˢ Metric.sphere (0 : EN m) 1) :=
      hfd_cont.comp hmap_cont.continuousOn (fun p hp => hO' (hmap p.1 hp.1 p.2 hp.2))
    exact h1.clm_apply continuousOn_snd
  have hS_cont : ContinuousOn S (Icc 0 R) := by
    refine continuousOn_integral_sphere_param hm0
      (F := fun ρ ω => laplacian u (x₀ + ρ • ω)) ?_
    exact hlap_cont.comp hmap_cont.continuousOn (fun p hp => hO' (hmap p.1 hp.1 p.2 hp.2))
  -- `g ρ = ∫_0^ρ s^m S(s) ds`
  set G : ℝ → ℝ := fun ρ => ∫ s in (0 : ℝ)..ρ, s ^ m * S s with hGdef
  have hgG : ∀ ρ, 0 < ρ → ρ ≤ R → g ρ = G ρ := by
    intro ρ hρ hρR
    have hcl' : Metric.closedBall x₀ ρ ⊆ O := (Metric.closedBall_subset_closedBall hρR).trans hO'
    show ∫ x in Metric.ball x₀ ρ, laplacian u x = ∫ s in (0 : ℝ)..ρ, s ^ m * S s
    rw [integral_ball_eq_polar hm0 x₀ hρ (hlap_cont.mono hcl'), intervalIntegral.integral_of_le hρ.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    exact integral_sphere_eq_sphericalMean (laplacian u) x₀ hs.1
  have hSm_cont : ContinuousOn (fun s : ℝ => s ^ m * S s) (Icc 0 R) :=
    (continuousOn_pow m).mul hS_cont
  have hG' : ∀ ρ ∈ Ioo (0 : ℝ) R, HasDerivAt G (ρ ^ m * S ρ) ρ := by
    intro ρ hρ
    have hint : IntervalIntegrable (fun s : ℝ => s ^ m * S s) volume 0 ρ :=
      (hSm_cont.mono (Icc_subset_Icc le_rfl hρ.2.le)).intervalIntegrable_of_Icc hρ.1.le
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => s ^ m * S s) (𝓝 ρ) volume :=
      (hSm_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ρ hρ
    have hcont : ContinuousAt (fun s : ℝ => s ^ m * S s) ρ :=
      hSm_cont.continuousAt (Icc_mem_nhds hρ.1 hρ.2)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  -- `(ρ D(ρ))' = (1 − m) D(ρ) + ρ S(ρ)` on `(0, R)`
  have hk' : ∀ ρ ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun ρ => ρ * D ρ) ((1 - (m : ℝ)) * D ρ + ρ * S ρ) ρ := by
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := hρ.1.ne'
    have hev : (fun ρ => ρ * D ρ) =ᶠ[𝓝 ρ] fun ρ => ρ * ((ρ ^ m)⁻¹ * G ρ) := by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with s hs
      rw [hD s hs.1 hs.2.le, hgG s hs.1 hs.2.le]
    have h1 : HasDerivAt (fun ρ : ℝ => (ρ ^ m)⁻¹) (-((m : ℝ) * ρ ^ (m - 1)) / (ρ ^ m) ^ 2) ρ :=
      (hasDerivAt_pow m ρ).inv (pow_ne_zero m hρ0)
    have h2 : HasDerivAt (fun ρ : ℝ => (ρ ^ m)⁻¹ * G ρ)
        (-((m : ℝ) * ρ ^ (m - 1)) / (ρ ^ m) ^ 2 * G ρ + (ρ ^ m)⁻¹ * (ρ ^ m * S ρ)) ρ :=
      h1.mul (hG' ρ hρ)
    have h3 : HasDerivAt (fun ρ : ℝ => ρ * ((ρ ^ m)⁻¹ * G ρ))
        (1 * ((ρ ^ m)⁻¹ * G ρ) + ρ * (-((m : ℝ) * ρ ^ (m - 1)) / (ρ ^ m) ^ 2 * G ρ
          + (ρ ^ m)⁻¹ * (ρ ^ m * S ρ))) ρ := (hasDerivAt_id ρ).mul h2
    refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hD ρ hρ.1 hρ.2.le, hgG ρ hρ.1 hρ.2.le]
    have hρm : ρ ^ m = ρ * ρ ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [hρm]
    have hρm1 : ρ ^ (m - 1) ≠ 0 := pow_ne_zero _ hρ0
    field_simp
    ring
  -- FTC on `[0, R]` for `f(ρ) = ρ D(ρ) + (m − 1) ψ(ρ)`, whose derivative is `ρ S(ρ)`
  have hf_cont : ContinuousOn (fun ρ => ρ * D ρ + ((m : ℝ) - 1) * ψ ρ) (Icc 0 R) := by
    refine (continuousOn_id.mul hD_cont).add (continuousOn_const.mul ?_)
    exact continuousOn_sphericalMean hm0 hO hO'' hu1 le_rfl hRR'
  have hf' : ∀ ρ ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun ρ => ρ * D ρ + ((m : ℝ) - 1) * ψ ρ) (ρ * S ρ) ρ := by
    intro ρ hρ
    have hρ' : |ρ| < R' := by rw [abs_of_pos hρ.1]; exact hρ.2.trans hRR'
    have h := (hk' ρ hρ).add ((hψ' ρ hρ').const_mul ((m : ℝ) - 1))
    refine h.congr_deriv ?_
    ring
  have hρS_int : IntervalIntegrable (fun ρ : ℝ => ρ * S ρ) volume 0 R :=
    (continuousOn_id.mul hS_cont).intervalIntegrable_of_Icc hR.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hf_cont hf' hρS_int
  have hψ0 : ψ 0 = u x₀ * σ := sphericalMean_zero u x₀
  -- the volume integral in polar coordinates
  have hI : ∫ x in Metric.ball x₀ R, Phi m (x - x₀) * laplacian u x
      = (1 / (((m : ℝ) - 1) * σ)) * ∫ ρ in (0 : ℝ)..R, ρ * S ρ := by
    rw [integral_ball_eq_polar_of_integrableOn hm0 x₀ hR
        (integrableOn_Phi_sub_mul hm x₀ R (hlap_cont.mono hO')),
      intervalIntegral.integral_of_le hR.le, ← integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ => ?_
    have hρ0 : ρ ≠ 0 := hρ.1.ne'
    have h1 : ∀ x ∈ Metric.sphere x₀ ρ, Phi m (x - x₀) * laplacian u x
        = (1 / (((m : ℝ) - 1) * σ * ρ ^ (m - 1))) * laplacian u x := fun x hx => by
      rw [Phi_sub_of_mem_sphere hx]
    rw [setIntegral_congr_fun (measurableSet_sphere' x₀ ρ) h1, integral_const_mul,
      integral_sphere_eq_sphericalMean (laplacian u) x₀ hρ.1]
    have hρm : ρ ^ m = ρ * ρ ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [hρm]
    have hρm1 : ρ ^ (m - 1) ≠ 0 := pow_ne_zero _ hρ0
    field_simp
    rfl
  -- the boundary terms
  have hbdry : ∫ x in Metric.sphere x₀ R,
        (Phi m (x - x₀) * ⟪gradient u x, (1 / R) • (x - x₀)⟫
          - u x * ⟪gradient (fun y : EN m => Phi m (y - x₀)) x, (1 / R) • (x - x₀)⟫) ∂μHE[m]
      = (1 / (((m : ℝ) - 1) * σ * R ^ (m - 1))) * g R + (1 / (σ * R ^ m)) * (R ^ m * ψ R) := by
    have h1 : ∀ x ∈ Metric.sphere x₀ R,
        Phi m (x - x₀) * ⟪gradient u x, (1 / R) • (x - x₀)⟫
          - u x * ⟪gradient (fun y : EN m => Phi m (y - x₀)) x, (1 / R) • (x - x₀)⟫
        = (1 / (((m : ℝ) - 1) * σ * R ^ (m - 1))) * ⟪gradient u x, (1 / R) • (x - x₀)⟫
          + (1 / (σ * R ^ m)) * u x := by
      intro x hx
      rw [Phi_sub_of_mem_sphere hx, inner_gradient_Phi_sub_normal hm hR hx]
      ring
    have hint1 : IntegrableOn (fun x => ⟪gradient u x, (1 / R) • (x - x₀)⟫)
        (Metric.sphere x₀ R) μHE[m] :=
      integrableOn_sphere_of_continuousOn hm0 x₀ hR
        ((hgrad_cont.mono hsph).inner
          (by fun_prop : Continuous fun x : EN m => (1 / R) • (x - x₀)).continuousOn)
    have hint2 : IntegrableOn u (Metric.sphere x₀ R) μHE[m] :=
      integrableOn_sphere_of_continuousOn hm0 x₀ hR (hu_cont.mono hsph)
    rw [setIntegral_congr_fun (measurableSet_sphere' x₀ R) h1,
      integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
      ← BallND.integral_laplacian_ball_eq_flux hm0 x₀ hR hO hO' hu, ← integral_sphere_eq_sphericalMean u x₀ hR]
  -- assemble
  rw [hbdry, hI, hFTC, hψ0, hD R hR le_rfl]
  have hRm : R ^ m = R * R ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hRm]
  have hRm1 : R ^ (m - 1) ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp
  ring

/-! ### Compactly supported functions -/

/-- **Representation of `C²_c` functions**: `u(x₀) = −∫ Φ(x − x₀) Δu(x) dx` for
`u ∈ C²(ℝⁿ)` with compact support (i.e. `u = Φ ∗ (−Δu)`). -/
theorem representation_of_hasCompactSupport (hm : 2 ≤ m) {u : EN m → ℝ} (hu : ContDiff ℝ 2 u)
    (hsupp : HasCompactSupport u) (x₀ : EN m) :
    u x₀ = -∫ x, Phi m (x - x₀) * laplacian u x := by
  obtain ⟨R, hR, hRsupp⟩ := hsupp.isCompact.isBounded.subset_ball_lt 0 x₀
  have hout : ∀ x, x ∉ Metric.ball x₀ R → x ∉ tsupport u := fun x hx h => hx (hRsupp h)
  have hgrad0 : ∀ x, x ∉ Metric.ball x₀ R → gradient u x = 0 := fun x hx =>
    gradient_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.mp (hout x hx))
  have hlap0 : ∀ x, x ∉ Metric.ball x₀ R → laplacian u x = 0 := by
    intro x hx
    have hev : (fun y => gradient u y) =ᶠ[𝓝 x] fun _ => (0 : EN m) := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds (hout x hx)] with y hy
      exact gradient_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.mp hy)
    unfold GeneralizedDivergenceStandalone.laplacian
    rw [div_congr_of_eventuallyEq hev]
    unfold GeneralizedDivergenceStandalone.div
    simp [fderiv_fun_const]
  have hrep := green_representation_ball hm isOpen_univ hR (subset_univ _) hu.contDiffOn (x₀ := x₀)
  rw [hrep]
  have hS : ∫ x in Metric.sphere x₀ R,
      (Phi m (x - x₀) * ⟪gradient u x, (1 / R) • (x - x₀)⟫
        - u x * ⟪gradient (fun y : EN m => Phi m (y - x₀)) x, (1 / R) • (x - x₀)⟫) ∂μHE[m] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx' : x ∉ Metric.ball x₀ R := fun h => by
      rw [Metric.mem_ball] at h
      rw [Metric.mem_sphere] at hx
      linarith
    rw [hgrad0 x hx', image_eq_zero_of_notMem_tsupport (hout x hx')]
    simp
  rw [hS, zero_sub, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [hlap0 x hx, mul_zero]

/-! ### Green's representation formula on a bounded `C¹` domain -/

/-- **Green's representation formula on a bounded `C¹` domain** (`n = m + 1 ≥ 3`). For `Ω` open,
bounded, with `C¹` boundary and outward unit normal `ν`, `u ∈ C²(O)` with `O ⊇ Ω̄` open, and
`x ∈ Ω`:

  `u(x) = ∫_{∂Ω} Φ(y−x) ⟪∇u, ν⟫ dS − ∫_{∂Ω} u ⟪∇Φ(y−x), ν⟫ dS − ∫_Ω Φ(y−x) Δu(y) dy`.

The proof cuts off the singularity: with a smooth bump `χ` equal to `1` near `x` and supported
in a small ball `B(x,δ/2) ⊆ Ω`, `w = (1 − χ) Φ(· − x)` is `C²` on `ℝⁿ`, Green's second identity
on `Ω` applies to `(u, w)`, and on `B(x,δ)` the identity for `(u, w)` is compared with the ball
representation formula for `u`. -/
theorem green_representation (hm : 2 ≤ m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hC1 : HasC1Boundary Ω) {ν : EN m → EN m}
    (hν : IsOutwardNormal Ω ν) {O : Set (EN m)} (hO : IsOpen O) (hΩO : closure Ω ⊆ O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : EN m} (hx : x ∈ Ω) :
    u x = (∫ y in frontier Ω, Phi m (y - x) * ⟪gradient u y, ν y⟫ ∂μHE[m])
      - (∫ y in frontier Ω, u y * ⟪gradient (fun z : EN m => Phi m (z - x)) y, ν y⟫ ∂μHE[m])
      - ∫ y in Ω, Phi m (y - x) * laplacian u y := by
  have hm0 : 0 < m := by omega
  -- a closed ball `B̄(x,δ) ⊆ Ω`
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hBΩ : Metric.closedBall x δ ⊆ Ω :=
    (Metric.closedBall_subset_ball (by rw [hδdef]; linarith)).trans hεΩ
  have hBO : Metric.closedBall x δ ⊆ O := hBΩ.trans (subset_closure.trans hΩO)
  have hΩO' : Ω ⊆ O := subset_closure.trans hΩO
  -- the cut-off `w = (1 − χ) Φ(· − x)`
  let χ : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set w : EN m → ℝ := fun y => (1 - χ y) * Phi m (y - x) with hwdef
  have hw : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = x
    · -- near `x`, `w ≡ 0`
      have h1 : χ =ᶠ[𝓝 y] 1 := by
        rw [hy]
        exact χ.eventuallyEq_one
      have h0 : w =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [h1] with z hz
        simp only [hwdef, hz, Pi.one_apply, sub_self, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact (contDiffAt_const.sub χ.contDiffAt).mul
        ((contDiffOn_Phi_sub_two hm x).contDiffAt (isOpen_ne.mem_nhds hy))
  have hw_eq : ∀ y : EN m, δ / 2 ≤ ‖y - x‖ → w y = Phi m (y - x) := by
    intro y hy
    have : χ y = 0 := χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hy)
    simp only [hwdef, this, sub_zero, one_mul]
  -- on the open set `U = {‖y − x‖ > δ/2}`, `w` coincides with `Φ(· − x)` near every point
  set U : Set (EN m) := {y | δ / 2 < ‖y - x‖} with hUdef
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hwU : ∀ y ∈ U, w =ᶠ[𝓝 y] fun z => Phi m (z - x) := fun y hy =>
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hw_eq z (le_of_lt hz)
  have hgradU : ∀ y ∈ U, gradient w y = gradient (fun z : EN m => Phi m (z - x)) y := by
    intro y hy
    unfold gradient
    rw [(hwU y hy).fderiv_eq]
  have hlapU : ∀ y ∈ U, laplacian w y = 0 := by
    intro y hy
    have hg : (fun z => gradient w z) =ᶠ[𝓝 y] fun z => gradient (fun z : EN m => Phi m (z - x)) z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hgradU z hz
    have hyx : y ≠ x := by
      intro h
      have : δ / 2 < ‖y - x‖ := hy
      rw [h, sub_self, norm_zero] at this
      linarith
    unfold GeneralizedDivergenceStandalone.laplacian
    rw [div_congr_of_eventuallyEq hg]
    exact laplacian_Phi_sub_eq_zero hm hyx
  have hfrU : frontier Ω ⊆ U := by
    intro y hy
    rw [hΩ.frontier_eq] at hy
    have hyB : y ∉ Metric.closedBall x δ := fun h => hy.2 (hBΩ h)
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyB
    show δ / 2 < ‖y - x‖
    linarith
  have hsphU : Metric.sphere x δ ⊆ U := by
    intro y hy
    show δ / 2 < ‖y - x‖
    rw [mem_sphere_iff_norm.mp hy]
    linarith
  have hdiffU : Ω \ Metric.ball x δ ⊆ U := by
    intro y hy
    have : ¬ ‖y - x‖ < δ := by
      intro h
      exact hy.2 (by rw [Metric.mem_ball, dist_eq_norm]; exact h)
    show δ / 2 < ‖y - x‖
    linarith [not_lt.mp this]
  -- Green's second identity on `Ω` for `(u, w)`
  have hG := green_second_identity hm0 hΩ hb hC1 hO hΩO hu hw.contDiffOn hν
  -- boundary integrands on `∂Ω`
  have hfr1 : ∫ y in frontier Ω, u y * ⟪gradient w y, ν y⟫ ∂μHE[m]
      = ∫ y in frontier Ω, u y * ⟪gradient (fun z : EN m => Phi m (z - x)) y, ν y⟫ ∂μHE[m] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => by
      rw [hgradU y (hfrU hy)]
  have hfr2 : ∫ y in frontier Ω, w y * ⟪gradient u y, ν y⟫ ∂μHE[m]
      = ∫ y in frontier Ω, Phi m (y - x) * ⟪gradient u y, ν y⟫ ∂μHE[m] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy => by
      rw [hw_eq y (le_of_lt (hfrU hy))]
  rw [hfr1, hfr2] at hG
  -- split `∫_Ω (u Δw − w Δu)` over `Ω ∖ B(x,δ)` and `B(x,δ)`
  have hlap_cont : ContinuousOn (laplacian u) O := continuousOn_laplacian hO hu
  have hint : IntegrableOn (fun y => u y * laplacian w y - w y * laplacian u y) Ω := by
    refine integrableOn_of_continuousOn hb hΩO ?_
    have hlw : ContinuousOn (laplacian w) O := continuousOn_laplacian hO hw.contDiffOn
    exact (hu.continuousOn.mul hlw).sub (hw.continuous.continuousOn.mul hlap_cont)
  have hsplit := integral_diff measurableSet_ball hint (Metric.ball_subset_closedBall.trans hBΩ)
  -- on `Ω ∖ B(x,δ)` the integrand is `−Φ(y−x) Δu`
  have hD : ∫ y in Ω \ Metric.ball x δ, (u y * laplacian w y - w y * laplacian u y)
      = -∫ y in Ω \ Metric.ball x δ, Phi m (y - x) * laplacian u y := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (hΩ.measurableSet.diff measurableSet_ball) fun y hy => ?_
    rw [hlapU y (hdiffU hy), hw_eq y (le_of_lt (hdiffU hy))]
    ring
  -- on `B(x,δ)`: Green's identity for `(u, w)` and the ball representation for `u`
  have hGB := BallND.green_second_identity_ball hm0 x hδ hO hBO hu hw.contDiffOn
  have hS1 : ∫ y in Metric.sphere x δ, u y * ⟪gradient w y, (1 / δ) • (y - x)⟫ ∂μHE[m]
      = ∫ y in Metric.sphere x δ,
          u y * ⟪gradient (fun z : EN m => Phi m (z - x)) y, (1 / δ) • (y - x)⟫ ∂μHE[m] :=
    setIntegral_congr_fun (measurableSet_sphere' x δ) fun y hy => by rw [hgradU y (hsphU hy)]
  have hS2 : ∫ y in Metric.sphere x δ, w y * ⟪gradient u y, (1 / δ) • (y - x)⟫ ∂μHE[m]
      = ∫ y in Metric.sphere x δ, Phi m (y - x) * ⟪gradient u y, (1 / δ) • (y - x)⟫ ∂μHE[m] :=
    setIntegral_congr_fun (measurableSet_sphere' x δ) fun y hy => by
      rw [hw_eq y (le_of_lt (hsphU hy))]
  rw [hS1, hS2] at hGB
  have hrep := green_representation_ball hm hO hδ hBO hu
  -- split the sphere integral of the representation formula
  have hsph : Metric.sphere x δ ⊆ O := Metric.sphere_subset_closedBall.trans hBO
  have hint1 : IntegrableOn (fun y => Phi m (y - x) * ⟪gradient u y, (1 / δ) • (y - x)⟫)
      (Metric.sphere x δ) μHE[m] := by
    refine integrableOn_sphere_of_continuousOn hm0 x hδ ?_
    refine ContinuousOn.mul ?_ (((contDiffOn_gradient hO hu).continuousOn.mono hsph).inner
      (by fun_prop : Continuous fun y : EN m => (1 / δ) • (y - x)).continuousOn)
    exact ((contDiffOn_Phi_sub_two hm x).continuousOn).mono fun y hy => by
      have : δ / 2 < ‖y - x‖ := hsphU hy
      intro h
      rw [h, sub_self, norm_zero] at this
      linarith
  have hint2 : IntegrableOn
      (fun y => u y * ⟪gradient (fun z : EN m => Phi m (z - x)) y, (1 / δ) • (y - x)⟫)
      (Metric.sphere x δ) μHE[m] := by
    refine integrableOn_sphere_of_continuousOn hm0 x hδ ?_
    refine (hu.continuousOn.mono hsph).mul (ContinuousOn.inner ?_
      (by fun_prop : Continuous fun y : EN m => (1 / δ) • (y - x)).continuousOn)
    have hne : Metric.sphere x δ ⊆ {y : EN m | y ≠ x} := fun y hy h => by
      have : δ / 2 < ‖y - x‖ := hsphU hy
      rw [h, sub_self, norm_zero] at this
      linarith
    exact (contDiffOn_gradient isOpen_ne (contDiffOn_Phi_sub_two hm x)).continuousOn.mono hne
  rw [integral_sub hint1 hint2] at hrep
  -- split `∫_Ω Φ(y−x) Δu` as well
  have hPhi_int_B : IntegrableOn (fun y => Phi m (y - x) * laplacian u y) (Metric.ball x δ) :=
    integrableOn_Phi_sub_mul hm x δ (hlap_cont.mono hBO)
  have hPhi_int_D : IntegrableOn (fun y => Phi m (y - x) * laplacian u y) (Ω \ Metric.ball x δ) := by
    refine ((hint.mono_set diff_subset).neg).congr_fun ?_ (hΩ.measurableSet.diff measurableSet_ball)
    intro y hy
    simp only [Pi.neg_apply]
    rw [hlapU y (hdiffU hy), hw_eq y (le_of_lt (hdiffU hy))]
    ring
  have hPhi_int : IntegrableOn (fun y => Phi m (y - x) * laplacian u y) Ω := by
    have := hPhi_int_D.union hPhi_int_B
    rwa [diff_union_of_subset (Metric.ball_subset_closedBall.trans hBΩ)] at this
  have hsplit2 := integral_diff measurableSet_ball hPhi_int (Metric.ball_subset_closedBall.trans hBΩ)
  -- assemble
  rw [hD] at hsplit
  linarith [hG, hGB, hrep, hsplit, hsplit2]

/-! ### The Newtonian potential `Φ ∗ f` solves `−Δu = f` -/

/-- `Φ` is measurable. -/
lemma measurable_Phi : Measurable (Phi m) := by
  unfold Phi
  exact measurable_const.div (measurable_const.mul (measurable_norm.pow_const _))

/-- `z ↦ Φ(z) g(x − z)` is integrable for `g` continuous with compact support. -/
theorem integrable_Phi_smul_sub (hm : 2 ≤ m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EN m → E} (hg : Continuous g) (hgs : HasCompactSupport g) (x : EN m) :
    Integrable (fun z => Phi m z • g (x - z)) := by
  obtain ⟨R, -, hRsupp⟩ := hgs.isCompact.isBounded.subset_ball_lt 0 0
  set ρ : ℝ := R + ‖x‖ with hρ
  have hsupp : Function.support (fun z => Phi m z • g (x - z)) ⊆ Metric.ball (0 : EN m) ρ := by
    rw [Function.support_subset_iff']
    intro z hz
    have h1 : x - z ∉ tsupport g := by
      intro h
      have h2 := hRsupp h
      rw [Metric.mem_ball, dist_zero_right] at h2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      linarith
    rw [image_eq_zero_of_notMem_tsupport h1, smul_zero]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hcont : Continuous fun z : EN m => g (x - z) := hg.comp (continuous_const.sub continuous_id)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EN m) ρ).exists_bound_of_continuousOn
    hcont.continuousOn
  refine Integrable.mono' ((integrableOn_Phi_ball hm ρ).norm.mul_const M) ?_ ?_
  · exact (measurable_Phi.aestronglyMeasurable.smul hcont.aestronglyMeasurable).restrict
  · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM z (Metric.ball_subset_closedBall hz)) (norm_nonneg _)

/-- **Differentiation under the integral sign** for `x ↦ ∫ Φ(z) g(x − z) dz`, `g ∈ C¹_c`:
the derivative is `∫ Φ(z) Dg(x − z) dz`. -/
theorem hasFDerivAt_integral_Phi_smul_sub (hm : 2 ≤ m) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : EN m → E} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (x₀ : EN m) :
    HasFDerivAt (fun x => ∫ z, Phi m z • g (x - z))
      (∫ z, Phi m z • fderiv ℝ g (x₀ - z)) x₀ := by
  obtain ⟨R, -, hRsupp⟩ := hgs.isCompact.isBounded.subset_ball_lt 0 0
  set ρ : ℝ := R + ‖x₀‖ + 1 with hρ
  have hDg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hDg_cont.bounded_above_of_compact_support (hgs.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbound_int : Integrable
      ((Metric.ball (0 : EN m) ρ).indicator fun z => ‖Phi m z‖ * M) :=
    (integrable_indicator_iff measurableSet_ball).mpr ((integrableOn_Phi_ball hm ρ).norm.mul_const M)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x₀ 1)
    (F' := fun x z => Phi m z • fderiv ℝ g (x - z)) (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_
    hbound_int ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    exact measurable_Phi.aestronglyMeasurable.smul
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact integrable_Phi_smul_sub hm hg.continuous hgs x₀
  · exact measurable_Phi.aestronglyMeasurable.smul
      (hDg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z x hx => ?_
    rw [norm_smul]
    by_cases hz : x - z ∈ tsupport g
    · have hzρ : z ∈ Metric.ball (0 : EN m) ρ := by
        have h1 := hRsupp hz
        rw [Metric.mem_ball, dist_zero_right] at h1 ⊢
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
          have := norm_sub_le x (x - z)
          rwa [sub_sub_cancel] at this
        have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
          have := norm_add_le x₀ (x - x₀)
          rwa [add_sub_cancel] at this
        linarith
      rw [Set.indicator_of_mem hzρ]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · have h0 : fderiv ℝ g (x - z) = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
        simp
      rw [h0, norm_zero, mul_zero]
      exact Set.indicator_nonneg (fun z _ => by positivity) z
  · refine Filter.Eventually.of_forall fun z x _ => ?_
    have h1 : HasFDerivAt (fun y : EN m => y - z) (ContinuousLinearMap.id ℝ (EN m)) x :=
      (hasFDerivAt_id x).sub_const z
    have h2 := ((hg.differentiable one_ne_zero) (x - z)).hasFDerivAt.comp x h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (Phi m z)

/-- The gradient of `x ↦ ∫ Φ(z) f(x − z) dz` for `f ∈ C²_c`: `∇u(x) = ∫ Φ(z) ∇f(x − z) dz`. -/
theorem gradient_integral_Phi_smul_sub (hm : 2 ≤ m) {f : EN m → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) (x₀ : EN m) :
    gradient (fun x : EN m => ∫ z, Phi m z • f (x - z)) x₀
      = ∫ z, Phi m z • gradient f (x₀ - z) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDfs : HasCompactSupport (fderiv ℝ f) := hfs.fderiv (𝕜 := ℝ)
  have h1 : HasFDerivAt (fun x : EN m => ∫ z, Phi m z • f (x - z))
      (∫ z, Phi m z • fderiv ℝ f (x₀ - z)) x₀ :=
    hasFDerivAt_integral_Phi_smul_sub hm hf1 hfs x₀
  have hint := integrable_Phi_smul_sub hm hDf.continuous hDfs x₀
  have hg1c : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EN m)).symm.continuous.comp hDf.continuous
  have hgs1 : HasCompactSupport (gradient f) :=
    hDfs.comp_left (g := (InnerProductSpace.toDual ℝ (EN m)).symm) (map_zero _)
  have hint' := integrable_Phi_smul_sub hm hg1c hgs1 x₀
  refine ext_inner_left ℝ fun v => ?_
  rw [real_inner_comm _ v, inner_gradient_apply, h1.fderiv, ContinuousLinearMap.integral_apply hint v,
    ← integral_inner hint' v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  beta_reduce
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right, real_inner_comm (gradient f (x₀ - z)) v,
    inner_gradient_apply, smul_eq_mul]

/-- `∫ Φ(z) Δf(x − z) dz = −f(x)` for `f ∈ C²_c` (the representation formula in convolution
form). -/
theorem integral_Phi_mul_laplacian_sub (hm : 2 ≤ m) {f : EN m → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) (x : EN m) :
    ∫ z, Phi m z * laplacian f (x - z) = -f x := by
  have h5 : ∫ z, Phi m z * laplacian f (x - z) = ∫ y, Phi m (y - x) * laplacian f y := by
    have := integral_sub_left_eq_self (fun z => Phi m z * laplacian f (x - z)) volume x
    simp only [sub_sub_cancel] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show Phi m (x - y) * laplacian f y = Phi m (y - x) * laplacian f y
    rw [Phi_def, Phi_def, norm_sub_rev]
  rw [h5, representation_of_hasCompactSupport hm hf hfs x, neg_neg]

/-- **The Newtonian potential solves Poisson's equation** (Evans, Thm 2.2.1, `n ≥ 3`): for
`f ∈ C²_c(ℝⁿ)` and `u(x) = ∫ Φ(x − y) f(y) dy`, `Δu(x) = −f(x)` for every `x`. -/
theorem laplacian_newtonianPotential (hm : 2 ≤ m) {f : EN m → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) (x : EN m) :
    laplacian (fun x : EN m => ∫ y, Phi m (x - y) * f y) x = -f x := by
  -- rewrite `u` as `∫ Φ(z) f(x − z) dz`
  have hU : (fun x : EN m => ∫ y, Phi m (x - y) * f y)
      = fun x : EN m => ∫ z, Phi m z • f (x - z) := by
    funext x
    have := integral_sub_left_eq_self (fun z => Phi m z • f (x - z)) volume x
    simp only [sub_sub_cancel, smul_eq_mul] at this ⊢
    exact this
  rw [hU]
  -- the gradient field `∇f` is `C¹` with compact support
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDfs : HasCompactSupport (fderiv ℝ f) := hfs.fderiv (𝕜 := ℝ)
  have hg1 : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ (EN m)).symm.contDiff.comp hDf
  have hgs1 : HasCompactSupport (gradient f) :=
    hDfs.comp_left (g := (InnerProductSpace.toDual ℝ (EN m)).symm) (map_zero _)
  have hDg_cont : Continuous (fderiv ℝ (gradient f)) := hg1.continuous_fderiv one_ne_zero
  have hDgs : HasCompactSupport (fderiv ℝ (gradient f)) := hgs1.fderiv (𝕜 := ℝ)
  -- `∇u(x₀) = ∫ Φ(z) ∇f(x₀ − z) dz` and its derivative
  have hgrad : (fun x₀ => gradient (fun x : EN m => ∫ z, Phi m z • f (x - z)) x₀)
      = fun x₀ => ∫ z, Phi m z • gradient f (x₀ - z) :=
    funext fun x₀ => gradient_integral_Phi_smul_sub hm hf hfs x₀
  have h2 : HasFDerivAt (fun x₀ : EN m => ∫ z, Phi m z • gradient f (x₀ - z))
      (∫ z, Phi m z • fderiv ℝ (gradient f) (x - z)) x :=
    hasFDerivAt_integral_Phi_smul_sub hm hg1 hgs1 x
  have hint := integrable_Phi_smul_sub hm hDg_cont hDgs x
  -- the Laplacian as the divergence of the gradient field
  unfold GeneralizedDivergenceStandalone.laplacian GeneralizedDivergenceStandalone.div
  rw [hgrad, h2.fderiv]
  set b := stdOrthonormalBasis ℝ (EN m) with hb
  have h3 : ∀ i, ⟪(∫ z, Phi m z • fderiv ℝ (gradient f) (x - z)) (b i), b i⟫
      = ∫ z, Phi m z * ⟪fderiv ℝ (gradient f) (x - z) (b i), b i⟫ := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i), real_inner_comm (b i),
      ← integral_inner (hint.apply_continuousLinearMap (b i)) (b i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_right,
      real_inner_comm (fderiv ℝ (gradient f) (x - z) (b i)) (b i)]
  simp_rw [h3]
  have hint_i : ∀ i, Integrable (fun z => Phi m z * ⟪fderiv ℝ (gradient f) (x - z) (b i), b i⟫)
      volume := by
    intro i
    have := (hint.apply_continuousLinearMap (b i)).inner_const (𝕜 := ℝ) (b i)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  rw [← integral_finset_sum _ fun i _ => hint_i i]
  have h4 : ∀ z, ∑ i, Phi m z * ⟪fderiv ℝ (gradient f) (x - z) (b i), b i⟫
      = Phi m z * laplacian f (x - z) := by
    intro z
    rw [← Finset.mul_sum]
    rfl
  simp_rw [h4]
  exact integral_Phi_mul_laplacian_sub hm hf hfs x

/-- **Poisson's equation for the Newtonian potential**: `−Δ(Φ ∗ f) = f` for `f ∈ C²_c(ℝⁿ)`,
`n ≥ 3`. -/
theorem neg_laplacian_newtonianPotential (hm : 2 ≤ m) {f : EN m → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) (x : EN m) :
    -laplacian (fun x : EN m => ∫ y, Phi m (x - y) * f y) x = f x := by
  rw [laplacian_newtonianPotential hm hf hfs x, neg_neg]

end Laplace.RepresentationND
