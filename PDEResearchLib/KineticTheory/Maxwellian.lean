import PDEResearchLib.KineticTheory.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Maxwellians: moments, scaling, derivatives and Gaussian decay

Generic facts about the Maxwellian
`M_{ρ,u,θ}(v) = ρ (2πθ)^{−d/2} exp(−|v − u|²/(2θ))` on `ℝᵈ` (`KineticTheory.maxwellian`, defined
in `KineticTheory/Basic.lean`), as used e.g. in BCGJVY §2.2 (eq. (2.4)–(2.5)).

## Main definitions

* `stdMaxwellian d`: the standard Gaussian `μ(w) = (2π)^{−d/2} e^{−|w|²/2}` (`= M_{1,0,1}`);
* `PolyGrowth F`: `F` is continuous with `‖F v‖ ≤ C (1 + |v|)^k`; such weights are integrable
  against every Maxwellian;
* tactics `poly_growth` (proves `PolyGrowth F` for polynomial-type expressions) and
  `maxwellian_integrable` (proves `Integrable (fun v => M v * P v)` and linear combinations).

## Main statements

* Scaling: `maxwellian_add_smul` (`M_{ρ,u,θ}(u + √θ w) = ρ θ^{−d/2} μ(w)`), `maxwellian_smul`
  (`M_{ρ,u,θ}(λv) = λ^{−d} M_{ρ,u/λ,θ/λ²}(v)`), `maxwellian_eq_mul`, `maxwellian_eq_sub`, and the
  change of variables `integral_maxwellian_smul`
  (`∫ M_{ρ,u,θ} F = ρ ∫ μ(w) F(u + √θ w) dw`).
* Derivatives: `hasFDerivAt_maxwellian`, `gradient_maxwellian` (`∇_v M = −(v − u)/θ · M`),
  `hasDerivAt_maxwellian_density` (`∂_ρ M = M_{1,u,θ} = M/ρ`), `hasGradientAt_maxwellian_bulk`
  (`∇_u M = (v − u)/θ · M`), `hasDerivAt_maxwellian_temperature`
  (`∂_θ M = M (|v − u|²/(2θ²) − d/(2θ))`).
* Gaussian decay: `abs_maxwellian_le` (explicit bound uniform in `|ρ| ≤ R`, `|u| ≤ U`,
  `θ₀ ≤ θ ≤ θ₁`) and `exists_abs_maxwellian_le_of_isCompact` (`|M| ≤ C e^{−c|v|²}` uniformly for
  parameters in a compact subset of `ℝ × ℝᵈ × (0, ∞)`).
* Integrability: `PolyGrowth.integrable_maxwellian_smul`, `integrable_maxwellian`.
* Gaussian integration by parts: `integral_maxwellian_mul_inner_mul`
  (`∫ M ⟪a, v − u⟫ φ = θ ∫ M ∂_a φ`).
* Centred moments (`w = v − u`): `∫ M ⟪a,w⟫ = 0`, `∫ M ⟪a,w⟫⟪b,w⟫ = ρθ⟪a,b⟫`,
  `∫ M |w|² = ρdθ`, `∫ M ⟪a,w⟫|w|² = 0`, `∫ M ⟪a,w⟫⟪b,w⟫|w|² = ρθ²(d+2)⟪a,b⟫`,
  `∫ M |w|⁴ = ρd(d+2)θ²`.
* Hydrodynamic moments (BCGJVY (2.5) in dimension `d`): `mass_maxwellian` (`ρ`),
  `momentum_maxwellian` (`ρu`), `integral_maxwellian_mul_inner_mul_inner`
  (`∫ M ⟪a,v⟫⟪b,v⟫ = ρ(θ⟪a,b⟫ + ⟪a,u⟫⟪b,u⟫)`, i.e. `∫ M v⊗v = ρ(θI + u⊗u)`),
  `integral_maxwellian_mul_apply_mul_apply` (coordinates), `energy_maxwellian` (`ρ(dθ + |u|²)`),
  `integral_maxwellian_mul_norm_sq_smul` (`∫ M |v|² v = ρ((d+2)θ + |u|²) u`).

The moments are computed by Gaussian integration by parts (Mathlib's
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) rather than by coordinates.
-/

open MeasureTheory Real

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {d : ℕ} {ρ θ : ℝ} {u : Vel d}

/-! ### Algebraic identities -/

/-- `maxwellian ρ u θ v` equals `ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 *
θ))`. -/
theorem maxwellian_def (ρ : ℝ) (u : Vel d) (θ : ℝ) (v : Vel d) :
    maxwellian ρ u θ v = ρ * (2 * π * θ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) :=
  rfl

/-- If `0 ≤ ρ` and `0 ≤ θ`, then `maxwellian ρ u θ v` is nonnegative. -/
theorem maxwellian_nonneg (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) (v : Vel d) : 0 ≤ maxwellian ρ u θ v :=
  mul_nonneg (mul_nonneg hρ (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le

/-- The Maxwellian is linear in the density. -/
theorem maxwellian_eq_mul (ρ : ℝ) (u : Vel d) (θ : ℝ) (v : Vel d) :
    maxwellian ρ u θ v = ρ * maxwellian 1 u θ v := by
  simp only [maxwellian]; ring

/-- The Maxwellian is a translate of a centred Maxwellian. -/
theorem maxwellian_eq_sub (ρ : ℝ) (u : Vel d) (θ : ℝ) (v : Vel d) :
    maxwellian ρ u θ v = maxwellian ρ 0 θ (v - u) := by
  simp [maxwellian]

/-- The standard Gaussian `μ(w) = (2π)^{−d/2} e^{−|w|²/2}`, i.e. `maxwellian 1 0 1`. -/
def stdMaxwellian (d : ℕ) (w : Vel d) : ℝ := maxwellian 1 0 1 w

/-- `stdMaxwellian d w` equals `(2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 2)`. -/
theorem stdMaxwellian_def (w : Vel d) :
    stdMaxwellian d w = (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 2) := by
  simp [stdMaxwellian, maxwellian]

/-- `stdMaxwellian d w` is positive. -/
theorem stdMaxwellian_pos (w : Vel d) : 0 < stdMaxwellian d w :=
  maxwellian_pos one_pos one_pos w

/-- `∫ w, stdMaxwellian d w` equals one. -/
theorem integral_stdMaxwellian : ∫ w, stdMaxwellian d w = 1 :=
  integral_maxwellian one_pos

/-- Translation and dilation to the standard Gaussian:
`M_{ρ,u,θ}(u + √θ w) = ρ θ^{−d/2} μ(w)`. -/
theorem maxwellian_add_smul (hθ : 0 < θ) (w : Vel d) :
    maxwellian ρ u θ (u + √θ • w) = ρ * θ ^ (-(d : ℝ) / 2) * stdMaxwellian d w := by
  rw [stdMaxwellian_def, maxwellian_def, add_sub_cancel_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hθ.le,
    Real.mul_rpow (by positivity) hθ.le]
  have : -(θ * ‖w‖ ^ 2) / (2 * θ) = -‖w‖ ^ 2 / 2 := by field_simp
  rw [this]; ring

/-- Dilation of velocities: `M_{ρ,u,θ}(λ v) = λ^{−d} M_{ρ, u/λ, θ/λ²}(v)` for `λ > 0`. -/
theorem maxwellian_smul {l : ℝ} (hl : 0 < l) (hθ : 0 < θ) (v : Vel d) :
    maxwellian ρ u θ (l • v) = (l ^ d)⁻¹ * maxwellian ρ (l⁻¹ • u) (θ / l ^ 2) v := by
  simp only [maxwellian_def]
  have h1 : l • v - u = l • (v - l⁻¹ • u) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have h2 : -‖l • v - u‖ ^ 2 / (2 * θ) = -‖v - l⁻¹ • u‖ ^ 2 / (2 * (θ / l ^ 2)) := by
    rw [h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp
  have h3 : (2 * π * (θ / l ^ 2)) ^ (-(d : ℝ) / 2) = (2 * π * θ) ^ (-(d : ℝ) / 2) * l ^ d := by
    have hl2 : (l ^ 2) ^ ((d : ℝ) / 2) = l ^ d := by
      rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl.le]; push_cast
      rw [show (2 : ℝ) * (d / 2) = d by ring, Real.rpow_natCast]
    rw [mul_div_assoc', Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), neg_div, neg_neg, hl2]
  rw [h2, h3]; field_simp

/-- Change of variables: `∫ M_{ρ,u,θ}(v) F(v) dv = ρ ∫ μ(w) F(u + √θ w) dw`. -/
theorem integral_maxwellian_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hθ : 0 < θ) (F : Vel d → E) :
    ∫ v, maxwellian ρ u θ v • F v = ρ • ∫ w, stdMaxwellian d w • F (u + √θ • w) := by
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ
  rw [← integral_add_left_eq_self (fun v => maxwellian ρ u θ v • F v) u]
  have h := Measure.integral_comp_smul (volume : Measure (Vel d))
    (fun v => maxwellian ρ u θ (u + v) • F (u + v)) √θ
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hs] at h
  rw [eq_inv_smul_iff₀ (pow_ne_zero _ hs.ne')] at h
  rw [← h, ← integral_smul, ← integral_smul]
  congr 1; funext w
  rw [maxwellian_add_smul hθ, smul_smul, smul_smul]
  congr 1
  have : (√θ) ^ d * θ ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hθ.le, ← Real.rpow_add hθ,
      show (1 / 2 : ℝ) * d + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  linear_combination ρ * stdMaxwellian d w * this

/-! ### Derivatives -/

/-- Velocity derivative: `∇_v M = −(v − u)/θ · M`. -/
theorem hasFDerivAt_maxwellian (ρ : ℝ) (u : Vel d) (θ : ℝ) (v : Vel d) :
    HasFDerivAt (maxwellian ρ u θ)
      (-(maxwellian ρ u θ v / θ) • innerSL ℝ (v - u)) v := by
  have h1 : HasFDerivAt (fun v : Vel d => ‖v - u‖ ^ 2) (2 • innerSL ℝ (v - u)) v := by
    have := ((hasFDerivAt_id v).sub_const u).norm_sq
    simpa using this
  have h2 := ((h1.const_mul (-(2 * θ)⁻¹)).exp).const_mul (ρ * (2 * π * θ) ^ (-(d : ℝ) / 2))
  refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards with w
    simp only [maxwellian_def]; congr 2; ring
  · ext h
    simp only [maxwellian_def, smul_apply, innerSL_apply_apply, smul_eq_mul, neg_div]
    rcases eq_or_ne θ 0 with rfl | hθ
    · simp
    · field_simp; ring

/-- `fderiv ℝ (maxwellian ρ u θ) v h` equals `-(maxwellian ρ u θ v / θ) * ⟪v - u, h⟫`. -/
theorem fderiv_maxwellian_apply (v h : Vel d) :
    fderiv ℝ (maxwellian ρ u θ) v h = -(maxwellian ρ u θ v / θ) * ⟪v - u, h⟫ := by
  rw [(hasFDerivAt_maxwellian ρ u θ v).fderiv]; simp [inner_sub_left]

/-- The gradient of `maxwellian ρ u θ` at `v` is `-(maxwellian ρ u θ v / θ) • (v - u)`. -/
theorem hasGradientAt_maxwellian (v : Vel d) :
    HasGradientAt (maxwellian ρ u θ) (-(maxwellian ρ u θ v / θ) • (v - u)) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_maxwellian ρ u θ v).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp

/-- `∇_v M = −(v − u)/θ · M`. -/
theorem gradient_maxwellian (v : Vel d) :
    gradient (maxwellian ρ u θ) v = -(maxwellian ρ u θ v / θ) • (v - u) :=
  (hasGradientAt_maxwellian v).gradient

/-- `maxwellian (d := d) ρ u θ` is differentiable. -/
theorem differentiable_maxwellian : Differentiable ℝ (maxwellian (d := d) ρ u θ) :=
  fun v => (hasFDerivAt_maxwellian ρ u θ v).differentiableAt

/-- `maxwellian (d := d) ρ u θ` is continuous. -/
theorem continuous_maxwellian : Continuous (maxwellian (d := d) ρ u θ) :=
  differentiable_maxwellian.continuous

/-- Density derivative: `∂_ρ M = M_{1,u,θ}` (`= M/ρ` for `ρ ≠ 0`). -/
theorem hasDerivAt_maxwellian_density (u : Vel d) (θ : ℝ) (v : Vel d) (ρ : ℝ) :
    HasDerivAt (fun ρ => maxwellian ρ u θ v) (maxwellian 1 u θ v) ρ := by
  have := (hasDerivAt_id ρ).mul_const (maxwellian 1 u θ v)
  simp only [id, one_mul] at this
  exact this.congr_of_eventuallyEq (by filter_upwards with r; exact maxwellian_eq_mul r u θ v)

/-- If `ρ ≠ 0`, then `maxwellian 1 u θ v` equals `maxwellian ρ u θ v / ρ`. -/
theorem maxwellian_one_eq_div (hρ : ρ ≠ 0) (v : Vel d) :
    maxwellian 1 u θ v = maxwellian ρ u θ v / ρ := by
  rw [maxwellian_eq_mul ρ, mul_div_cancel_left₀ _ hρ]

/-- Mean-velocity derivative: `∇_u M = (v − u)/θ · M`. -/
theorem hasFDerivAt_maxwellian_bulk (ρ θ : ℝ) (v u : Vel d) :
    HasFDerivAt (fun u => maxwellian ρ u θ v)
      ((maxwellian ρ u θ v / θ) • innerSL ℝ (v - u)) u := by
  have h := (hasFDerivAt_maxwellian ρ 0 θ (v - u)).comp u
    ((hasFDerivAt_const v u).sub (hasFDerivAt_id u))
  refine (h.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards with w
    simp [Function.comp, ← maxwellian_eq_sub]
  · ext h
    simp [← maxwellian_eq_sub]

/-- The gradient of the map `fun u => maxwellian ρ u θ v` at `u` is `(maxwellian ρ u θ v / θ) • (v
- u)`. -/
theorem hasGradientAt_maxwellian_bulk (ρ θ : ℝ) (v u : Vel d) :
    HasGradientAt (fun u => maxwellian ρ u θ v) ((maxwellian ρ u θ v / θ) • (v - u)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_maxwellian_bulk ρ θ v u).congr_fderiv
    (ContinuousLinearMap.ext fun h => ?_)
  simp

/-- Temperature derivative: `∂_θ M = M (|v − u|²/(2θ²) − d/(2θ))` for `θ > 0`. -/
theorem hasDerivAt_maxwellian_temperature (ρ : ℝ) (u v : Vel d) (hθ : 0 < θ) :
    HasDerivAt (fun θ => maxwellian ρ u θ v)
      (maxwellian ρ u θ v * (‖v - u‖ ^ 2 / (2 * θ ^ 2) - d / (2 * θ))) θ := by
  have hc : 0 < 2 * π * θ := by positivity
  have h1 : HasDerivAt (fun θ => (2 * π * θ) ^ (-(d : ℝ) / 2))
      (2 * π * (-(d : ℝ) / 2) * (2 * π * θ) ^ (-(d : ℝ) / 2 - 1)) θ := by
    have := ((hasDerivAt_id θ).const_mul (2 * π)).rpow_const (p := -(d : ℝ) / 2)
      (Or.inl hc.ne')
    simpa using this
  have h2 : HasDerivAt (fun θ => -‖v - u‖ ^ 2 / (2 * θ))
      (‖v - u‖ ^ 2 / (2 * θ ^ 2)) θ := by
    have h := (hasDerivAt_inv hθ.ne').const_mul (-‖v - u‖ ^ 2 / 2)
    have e : (fun y : ℝ => -‖v - u‖ ^ 2 / 2 * y⁻¹) = fun θ => -‖v - u‖ ^ 2 / (2 * θ) := by
      funext t; ring
    rw [e] at h
    exact h.congr_deriv (by ring)
  have h := (h1.const_mul ρ).mul h2.exp
  have e : (fun θ => maxwellian ρ u θ v) = ((fun y => ρ * (2 * π * y) ^ (-(d : ℝ) / 2)) *
      fun x => Real.exp (-‖v - u‖ ^ 2 / (2 * x))) := rfl
  rw [e]
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hc.ne']
  simp only [maxwellian_def]
  field_simp
  ring

/-! ### Gaussian decay -/

/-- Gaussian upper bound, uniform for `|ρ| ≤ R`, `|u| ≤ U`, `θ₀ ≤ θ ≤ θ₁`:
`|M_{ρ,u,θ}(v)| ≤ R (2πθ₀)^{−d/2} e^{U²/(2θ₀)} e^{−|v|²/(4θ₁)}`. -/
theorem abs_maxwellian_le {R U θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hρ : |ρ| ≤ R) (hu : ‖u‖ ≤ U)
    (h0 : θ₀ ≤ θ) (h1 : θ ≤ θ₁) (v : Vel d) :
    |maxwellian ρ u θ v| ≤ R * (2 * π * θ₀) ^ (-(d : ℝ) / 2) * Real.exp (U ^ 2 / (2 * θ₀)) *
      Real.exp (-‖v‖ ^ 2 / (4 * θ₁)) := by
  have hθ : 0 < θ := hθ₀.trans_le h0
  have hθ₁ : 0 < θ₁ := hθ.trans_le h1
  have hp : (2 * π * θ) ^ (-(d : ℝ) / 2) ≤ (2 * π * θ₀) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by
      have : (0 : ℝ) ≤ d := d.cast_nonneg
      linarith)
  have hv : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have h := norm_le_norm_sub_add v u
    nlinarith [mul_self_le_mul_self (norm_nonneg v) h, sq_nonneg (‖v - u‖ - ‖u‖)]
  have hu2 : ‖u‖ ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  have hexp : -‖v - u‖ ^ 2 / (2 * θ) ≤ U ^ 2 / (2 * θ₀) + -‖v‖ ^ 2 / (4 * θ₁) := by
    have e1 : -‖v - u‖ ^ 2 / (2 * θ) ≤ ‖u‖ ^ 2 / (2 * θ) - ‖v‖ ^ 2 / (4 * θ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (‖u‖ ^ 2 / (2 * θ) - ‖v‖ ^ 2 / (4 * θ)) * (2 * θ) = ‖u‖ ^ 2 - ‖v‖ ^ 2 / 2 := by
        field_simp; ring
      rw [this]; linarith
    have e2 : ‖u‖ ^ 2 / (2 * θ) ≤ U ^ 2 / (2 * θ₀) :=
      div_le_div₀ (by positivity) hu2 (by positivity) (by linarith)
    have e3 : ‖v‖ ^ 2 / (4 * θ₁) ≤ ‖v‖ ^ 2 / (4 * θ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [neg_div (4 * θ₁)]
    linarith
  rw [maxwellian_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), mul_assoc (R * _), ← Real.exp_add]
  have hR : 0 ≤ R := (abs_nonneg ρ).trans hρ
  exact mul_le_mul (mul_le_mul hρ hp (Real.rpow_nonneg (by positivity) _) hR)
    (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    (mul_nonneg hR (Real.rpow_nonneg (by positivity) _))

/-- Gaussian decay, uniform for parameters `(ρ, u, θ)` in a compact set on which `θ > 0`. -/
theorem exists_abs_maxwellian_le_of_isCompact {K : Set (ℝ × Vel d × ℝ)} (hK : IsCompact K)
    (hpos : ∀ p ∈ K, 0 < p.2.2) :
    ∃ C c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ v : Vel d,
      |maxwellian p.1 p.2.1 p.2.2 v| ≤ C * Real.exp (-c * ‖v‖ ^ 2) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, one_pos, by simp⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne (continuous_snd.comp continuous_snd).continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set θ₀ := p₀.2.2
  have hθ₀ : 0 < θ₀ := hpos p₀ hp₀
  have hθR : θ₀ ≤ R := by
    have := hR p₀ hp₀
    have : θ₀ ≤ ‖p₀‖ := (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact (norm_snd_le p₀.2).trans (norm_snd_le p₀))
    linarith
  have hRpos : 0 < R := hθ₀.trans_le hθR
  refine ⟨R * (2 * π * θ₀) ^ (-(d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * θ₀)), 1 / (4 * R),
    by positivity, fun p hp v => ?_⟩
  have hpR := hR p hp
  have h := abs_maxwellian_le (R := R) (U := R) (θ₁ := R) (u := p.2.1) (ρ := p.1) hθ₀
    (by rw [← Real.norm_eq_abs]; exact (norm_fst_le p).trans hpR)
    ((norm_fst_le p.2).trans ((norm_snd_le p).trans hpR)) (hmin hp)
    ((le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact ((norm_snd_le p.2).trans (norm_snd_le p)).trans hpR)) v
  refine h.trans_eq ?_
  congr 2; ring

/-- `(1 + r)^k ≤ K e^{c r²}` for `r ≥ 0`. -/
theorem exists_one_add_pow_le_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k ≤ K * Real.exp (c * r ^ 2) := by
  refine ⟨(4 / c) ^ k * k.factorial * Real.exp (c / 2), fun r hr => ?_⟩
  set x := c * (1 + r) ^ 2 / 4
  have hx : 0 ≤ x := by positivity
  have h1 : (1 + r) ^ k ≤ ((1 + r) ^ 2) ^ k := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 + r) ^ 2 = 4 / c * x := by simp only [x]; field_simp
  have h3 : x ^ k ≤ k.factorial * Real.exp x := by
    have := Real.pow_div_factorial_le_exp (x := x) hx k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h4 : Real.exp x ≤ Real.exp (c / 2) * Real.exp (c * r ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : (1 + r) ^ 2 ≤ 2 + 2 * r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    simp only [x]; nlinarith [mul_le_mul_of_nonneg_left this hc.le, mul_nonneg hc.le (sq_nonneg r)]
  calc (1 + r) ^ k ≤ ((1 + r) ^ 2) ^ k := h1
    _ = (4 / c) ^ k * x ^ k := by rw [h2, mul_pow]
    _ ≤ (4 / c) ^ k * (k.factorial * (Real.exp (c / 2) * Real.exp (c * r ^ 2))) := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

/-- If `0 < θ`, then `maxwellian (d := d) ρ u θ` is integrable. -/
theorem integrable_maxwellian (hθ : 0 < θ) : Integrable (maxwellian (d := d) ρ u θ) := by
  by_cases hρ : ρ = 0
  · have h0 : maxwellian (d := d) ρ u θ = 0 := funext fun v => by simp [maxwellian_def, hρ]
    rw [h0]; exact integrable_zero _ _ _
  · exact Integrable.of_integral_ne_zero (by rw [integral_maxwellian hθ]; exact hρ)

/-- If `0 < c`, then `(fun v : Vel d => Real.exp (-c * ‖v‖ ^ 2))` is integrable. -/
theorem integrable_exp_neg_mul_sq_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Vel d => Real.exp (-c * ‖v‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-! ### Polynomially bounded weights -/

section PolyGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- `F` is continuous with at most polynomial growth: `‖F v‖ ≤ C (1 + |v|)^k`. Every such `F` is
integrable against a Maxwellian (`PolyGrowth.integrable_maxwellian_smul`). -/
def PolyGrowth (F : Vel d → E) : Prop :=
  Continuous F ∧ ∃ (C : ℝ) (k : ℕ), ∀ v, ‖F v‖ ≤ C * (1 + ‖v‖) ^ k

/-- If `F` is continuous and grows at most polynomially in velocity, then there exists `(C : ℝ) (k
: ℕ)` such that `C` is nonnegative and for every `v`, the norm of `F v` is bounded above by `C *
(1 + ‖v‖) ^ k`. -/
theorem PolyGrowth.exists_nonneg {F : Vel d → E} (hF : PolyGrowth F) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ v, ‖F v‖ ≤ C * (1 + ‖v‖) ^ k := by
  obtain ⟨-, C, k, h⟩ := hF
  exact ⟨max C 0, k, le_max_right _ _, fun v =>
    (h v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- `(fun _ : Vel d => c)` is continuous and grows at most polynomially in velocity. -/
theorem PolyGrowth.const (c : E) : PolyGrowth (fun _ : Vel d => c) :=
  ⟨continuous_const, ‖c‖, 0, by simp⟩

/-- `(fun v : Vel d => v)` is continuous and grows at most polynomially in velocity. -/
theorem PolyGrowth.id : PolyGrowth (fun v : Vel d => v) :=
  ⟨continuous_id, 1, 1, fun v => by simp⟩

/-- Assume `F` is continuous and grows at most polynomially in velocity and `G` is continuous and
grows at most polynomially in velocity. Then the map `fun v => F v + G v` is continuous and grows
at most polynomially in velocity. -/
theorem PolyGrowth.add {F G : Vel d → E} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth (fun v => F v + G v) := by
  obtain ⟨C₁, k₁, hC₁, h₁⟩ := hF.exists_nonneg
  obtain ⟨C₂, k₂, hC₂, h₂⟩ := hG.exists_nonneg
  refine ⟨hF.1.add hG.1, C₁ + C₂, k₁ + k₂, fun v => ?_⟩
  have hv : (1 : ℝ) ≤ 1 + ‖v‖ := by simp
  calc ‖F v + G v‖ ≤ ‖F v‖ + ‖G v‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖v‖) ^ k₁ + C₂ * (1 + ‖v‖) ^ k₂ := add_le_add (h₁ v) (h₂ v)
    _ ≤ C₁ * (1 + ‖v‖) ^ (k₁ + k₂) + C₂ * (1 + ‖v‖) ^ (k₁ + k₂) := by
        gcongr <;> first | exact hv | omega
    _ = _ := by ring

/-- If `F` is continuous and grows at most polynomially in velocity, then the map `fun v => -F v`
is continuous and grows at most polynomially in velocity. -/
theorem PolyGrowth.neg {F : Vel d → E} (hF : PolyGrowth F) : PolyGrowth (fun v => -F v) :=
  ⟨hF.1.neg, by obtain ⟨-, C, k, h⟩ := hF; exact ⟨C, k, fun v => by simpa using h v⟩⟩

/-- Assume `F` is continuous and grows at most polynomially in velocity and `G` is continuous and
grows at most polynomially in velocity. Then the map `fun v => F v - G v` is continuous and grows
at most polynomially in velocity. -/
theorem PolyGrowth.sub {F G : Vel d → E} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth (fun v => F v - G v) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

/-- Assume `f` is continuous and grows at most polynomially in velocity and `G` is continuous and
grows at most polynomially in velocity. Then the map `fun v => f v • G v` is continuous and grows
at most polynomially in velocity. -/
theorem PolyGrowth.smul [NormedSpace ℝ E] {f : Vel d → ℝ} {G : Vel d → E} (hf : PolyGrowth f)
    (hG : PolyGrowth G) :
    PolyGrowth (fun v => f v • G v) := by
  obtain ⟨C₁, k₁, hC₁, h₁⟩ := hf.exists_nonneg
  obtain ⟨C₂, k₂, hC₂, h₂⟩ := hG.exists_nonneg
  refine ⟨hf.1.smul hG.1, C₁ * C₂, k₁ + k₂, fun v => ?_⟩
  rw [norm_smul, pow_add]
  calc ‖f v‖ * ‖G v‖ ≤ (C₁ * (1 + ‖v‖) ^ k₁) * (C₂ * (1 + ‖v‖) ^ k₂) :=
        mul_le_mul (h₁ v) (h₂ v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Assume `f` is continuous and grows at most polynomially in velocity and `g` is continuous and
grows at most polynomially in velocity. Then the map `fun v => f v * g v` is continuous and grows
at most polynomially in velocity. -/
theorem PolyGrowth.mul {f g : Vel d → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun v => f v * g v) :=
  hf.smul hg

/-- Assume `F` is continuous and grows at most polynomially in velocity and `G` is continuous and
grows at most polynomially in velocity. Then the map `fun v => ⟪F v, G v⟫` is continuous and grows
at most polynomially in velocity. -/
theorem PolyGrowth.inner {F G : Vel d → Vel d} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth (fun v => ⟪F v, G v⟫) := by
  obtain ⟨C₁, k₁, hC₁, h₁⟩ := hF.exists_nonneg
  obtain ⟨C₂, k₂, hC₂, h₂⟩ := hG.exists_nonneg
  refine ⟨hF.1.inner hG.1, C₁ * C₂, k₁ + k₂, fun v => ?_⟩
  rw [Real.norm_eq_abs, pow_add]
  calc |⟪F v, G v⟫| ≤ ‖F v‖ * ‖G v‖ := abs_real_inner_le_norm _ _
    _ ≤ (C₁ * (1 + ‖v‖) ^ k₁) * (C₂ * (1 + ‖v‖) ^ k₂) :=
        mul_le_mul (h₁ v) (h₂ v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- If `F` is continuous and grows at most polynomially in velocity, then the map `fun v => ‖F v‖`
is continuous and grows at most polynomially in velocity. -/
theorem PolyGrowth.norm {F : Vel d → E} (hF : PolyGrowth F) : PolyGrowth (fun v => ‖F v‖) :=
  ⟨hF.1.norm, by obtain ⟨-, C, k, h⟩ := hF; exact ⟨C, k, fun v => by simpa using h v⟩⟩

/-- If `f` is continuous and grows at most polynomially in velocity, then the map `fun v => f v ^
n` is continuous and grows at most polynomially in velocity. -/
theorem PolyGrowth.pow {f : Vel d → ℝ} (hf : PolyGrowth f) (n : ℕ) :
    PolyGrowth (fun v => f v ^ n) := by
  induction n with
  | zero => simpa using PolyGrowth.const (1 : ℝ)
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- If `∀ i ∈ s, PolyGrowth (F i)`, then `(fun v => ∑ i ∈ s, F i v)` is continuous and grows at
most polynomially in velocity. -/
theorem PolyGrowth.sum {ι : Type*} (s : Finset ι) {F : ι → Vel d → E}
    (hF : ∀ i ∈ s, PolyGrowth (F i)) : PolyGrowth (fun v => ∑ i ∈ s, F i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyGrowth.const (0 : E)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (by simp)).add (ih fun i hi => hF i (by simp [hi]))

/-- Polynomially growing functions are integrable against Maxwellians. -/
theorem PolyGrowth.integrable_maxwellian_smul [NormedSpace ℝ E] {F : Vel d → E} (hF : PolyGrowth F)
    (hθ : 0 < θ) : Integrable (fun v => maxwellian ρ u θ v • F v) := by
  obtain ⟨C, k, hC, hb⟩ := hF.exists_nonneg
  have hc : 0 < 1 / (8 * θ) := by positivity
  obtain ⟨K, hK⟩ := exists_one_add_pow_le_exp hc k
  set A := |ρ| * (2 * π * θ) ^ (-(d : ℝ) / 2) * Real.exp (‖u‖ ^ 2 / (2 * θ))
  refine ((integrable_exp_neg_mul_sq_norm hc).const_mul (A * C * K)).mono'
    (continuous_maxwellian.smul hF.1).aestronglyMeasurable (Filter.Eventually.of_forall
      fun v => ?_)
  have hM := abs_maxwellian_le (R := |ρ|) (U := ‖u‖) (u := u) hθ le_rfl le_rfl le_rfl le_rfl v
  have hA : 0 ≤ A := by positivity
  rw [norm_smul, Real.norm_eq_abs]
  calc |maxwellian ρ u θ v| * ‖F v‖
      ≤ (A * Real.exp (-‖v‖ ^ 2 / (4 * θ))) * (C * (K * Real.exp (1 / (8 * θ) * ‖v‖ ^ 2))) :=
        mul_le_mul hM ((hb v).trans (mul_le_mul_of_nonneg_left (hK _ (norm_nonneg v)) hC))
          (norm_nonneg _) (by positivity)
    _ = A * C * K * (Real.exp (-‖v‖ ^ 2 / (4 * θ)) * Real.exp (1 / (8 * θ) * ‖v‖ ^ 2)) := by
        ring
    _ = A * C * K * Real.exp (-(1 / (8 * θ)) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]; congr 2; field_simp; ring

/-- If `f` is continuous and grows at most polynomially in velocity and `0 < θ`, then `fun v =>
maxwellian ρ u θ v * f v` is integrable. -/
theorem PolyGrowth.integrable_maxwellian_mul {f : Vel d → ℝ} (hf : PolyGrowth f) (hθ : 0 < θ) :
    Integrable (fun v => maxwellian ρ u θ v * f v) :=
  hf.integrable_maxwellian_smul hθ

/-- If `f` is integrable and `g` is integrable, then `fun v => f v + g v` is integrable. -/
theorem PolyGrowth.integrable_add {f g : Vel d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun v => f v + g v) :=
  hf.add hg

/-- If `f` is integrable and `g` is integrable, then `fun v => f v - g v` is integrable. -/
theorem PolyGrowth.integrable_sub {f g : Vel d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun v => f v - g v) :=
  hf.sub hg

section Tactic

open Lean Meta Elab Tactic

/-- Engine of `poly_growth`: dispatches on the head symbol of the body of `F` in
`PolyGrowth F`. -/
partial def polyGrowthCore (g : MVarId) : MetaM Unit := do
  let ty ← instantiateMVars (← g.getType)
  let F ← etaExpand (← instantiateMVars ty.appArg!)
  let lem : Name ← match F with
    | .lam _ _ body _ =>
      let body := body.headBeta
      if !body.hasLooseBVars then pure ``PolyGrowth.const
      else if body.isBVar then pure ``PolyGrowth.id
      else match body.getAppFn.constName? with
        | some ``HAdd.hAdd => pure ``PolyGrowth.add
        | some ``HSub.hSub => pure ``PolyGrowth.sub
        | some ``HMul.hMul => pure ``PolyGrowth.mul
        | some ``HSMul.hSMul => pure ``PolyGrowth.smul
        | some ``Inner.inner => pure ``PolyGrowth.inner
        | some ``Norm.norm => pure ``PolyGrowth.norm
        | some ``HPow.hPow => pure ``PolyGrowth.pow
        | some ``Neg.neg => pure ``PolyGrowth.neg
        | _ => throwError "poly_growth: cannot handle {F}"
    | _ => throwError "poly_growth: not a λ-term {F}"
  let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
  for g' in gs do
    unless ← g'.isAssigned do polyGrowthCore g'

/-- Engine of `maxwellian_integrable`. -/
partial def maxwellianIntegrableCore (g : MVarId) : MetaM Unit := do
  let ty ← instantiateMVars (← g.getType)
  let F ← instantiateMVars ty.appFn!.appArg!
  let maxw : MetaM Unit := do
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``integrable_maxwellian)
    for g' in gs do unless ← g'.isAssigned do g'.assumption
  match F with
  | .lam _ _ body _ =>
    let body := body.headBeta
    match body.getAppFn.constName? with
    | some ``HAdd.hAdd => recurse ``PolyGrowth.integrable_add
    | some ``HSub.hSub => recurse ``PolyGrowth.integrable_sub
    | some ``HMul.hMul =>
      if !body.appFn!.appArg!.hasLooseBVars then recurse ``Integrable.const_mul
      else
        let gs ← g.apply (← mkConstWithFreshMVarLevels ``PolyGrowth.integrable_maxwellian_mul)
        for g' in gs do
          unless ← g'.isAssigned do
            if (← instantiateMVars (← g'.getType)).isAppOf ``PolyGrowth then polyGrowthCore g'
            else g'.assumption
    | some ``maxwellian => maxw
    | _ => throwError "maxwellian_integrable: cannot handle {F}"
  | _ => maxw
where
  /-- Apply an integrability lemma to the current goal and recursively discharge its remaining
  integrability subgoals. -/
  recurse (lem : Name) : MetaM Unit := do
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
    for g' in gs do unless ← g'.isAssigned do maxwellianIntegrableCore g'

/-- Proves `PolyGrowth F` for `F` built from constants, `v`, `+`, `-`, `*`, `•`, `⟪·, ·⟫`, `‖·‖`
and natural powers. -/
elab "poly_growth" : tactic => do
  liftMetaTactic fun g => do polyGrowthCore g; pure []

/-- Proves `Integrable (fun v => …)` for sums, differences and constant multiples of
`M v * P v` with `P` polynomial-type, using a hypothesis `0 < θ` from the context. -/
elab "maxwellian_integrable" : tactic => do
  liftMetaTactic fun g => do maxwellianIntegrableCore g; pure []

end Tactic

end PolyGrowth

/-! ### Moments -/

/-- Gaussian integration by parts (Stein's identity) for the Maxwellian:
`∫ M ⟪a, v − u⟫ φ = θ ∫ M ∂_a φ`. -/
theorem integral_maxwellian_mul_inner_mul (hθ : 0 < θ) (a : Vel d) {φ : Vel d → ℝ}
    {φ' : Vel d → Vel d →L[ℝ] ℝ} (hφ : ∀ v, HasFDerivAt φ (φ' v) v)
    (h1 : Integrable fun v => maxwellian ρ u θ v * φ' v a)
    (h2 : Integrable fun v => maxwellian ρ u θ v * (⟪a, v - u⟫ * φ v))
    (h3 : Integrable fun v => maxwellian ρ u θ v * φ v) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * φ v) = θ * ∫ v, maxwellian ρ u θ v * φ' v a := by
  have e1 : (fun x => maxwellian ρ u θ x * fderiv ℝ φ x a) =
      fun x => maxwellian ρ u θ x * φ' x a := by
    funext x; rw [(hφ x).fderiv]
  have e2 : (fun x => fderiv ℝ (maxwellian ρ u θ) x a * φ x) =
      fun x => -θ⁻¹ * (maxwellian ρ u θ x * (⟪a, x - u⟫ * φ x)) := by
    funext x; rw [fderiv_maxwellian_apply, real_inner_comm]; ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := maxwellian ρ u θ) (g := φ) (v := a) (by rw [e2]; exact h2.const_mul _)
    (by rw [e1]; exact h1) h3 (fun x _ => differentiable_maxwellian x)
    (fun x _ => (hφ x).differentiableAt)
  rw [e1, e2, integral_const_mul] at key
  rw [key]; field_simp

/-- The Fréchet derivative of `(fun v : Vel d => ⟪a, v - u⟫)` at `v` is `innerSL ℝ a`. -/
theorem hasFDerivAt_inner_sub (a u v : Vel d) :
    HasFDerivAt (fun v : Vel d => ⟪a, v - u⟫) (innerSL ℝ a) v := by
  simpa [inner_sub_right] using (innerSL ℝ a).hasFDerivAt.sub_const ⟪a, u⟫

/-- The Fréchet derivative of `(fun v : Vel d => ‖v - u‖ ^ 2)` at `v` is `2 • innerSL ℝ (v - u)`.
-/
theorem hasFDerivAt_norm_sub_sq (u v : Vel d) :
    HasFDerivAt (fun v : Vel d => ‖v - u‖ ^ 2) (2 • innerSL ℝ (v - u)) v := by
  simpa using ((hasFDerivAt_id v).sub_const u).norm_sq

/-- `|w|² = ∑ᵢ ⟪eᵢ, w⟫²` in the standard basis. -/
theorem norm_sq_eq_sum_inner (w : Vel d) :
    ‖w‖ ^ 2 = ∑ i, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, w⟫ *
      ⟪EuclideanSpace.basisFun (Fin d) ℝ i, w⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner w w]
  congr 1; funext i; rw [real_inner_comm]

/-- `⟪EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i⟫` equals one. -/
theorem inner_basisFun_self (i : Fin d) :
    ⟪EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i]; simp

/-- `(2 • innerSL ℝ w) a` equals `2 * ⟪w, a⟫`. -/
theorem smul_apply_two_innerSL (w a : Vel d) : (2 • innerSL ℝ w) a = 2 * ⟪w, a⟫ := by
  simp [two_smul, two_mul]

/-- First centred moment: `∫ M ⟪a, v − u⟫ = 0`. -/
theorem integral_maxwellian_mul_inner_sub (hθ : 0 < θ) (a : Vel d) :
    ∫ v, maxwellian ρ u θ v * ⟪a, v - u⟫ = 0 := by
  have h := integral_maxwellian_mul_inner_mul (ρ := ρ) (u := u) hθ a (φ := fun _ => 1)
    (φ' := fun _ => 0) (fun v => hasFDerivAt_const _ _) (by simp) (by maxwellian_integrable)
    (by maxwellian_integrable)
  simpa using h

/-- Second centred moments: `∫ M ⟪a, v − u⟫⟪b, v − u⟫ = ρ θ ⟪a, b⟫`. -/
theorem integral_maxwellian_mul_inner_sub_mul_inner_sub (hθ : 0 < θ) (a b : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * ⟪b, v - u⟫) = ρ * θ * ⟪a, b⟫ := by
  rw [integral_maxwellian_mul_inner_mul hθ a (fun v => hasFDerivAt_inner_sub b u v)
    (by simp only [innerSL_apply_apply]; maxwellian_integrable) (by maxwellian_integrable)
    (by maxwellian_integrable)]
  simp only [innerSL_apply_apply]
  rw [integral_mul_const, integral_maxwellian hθ, real_inner_comm]; ring

/-- `∫ M |v − u|² = ρ d θ`. -/
theorem integral_maxwellian_mul_norm_sub_sq (hθ : 0 < θ) :
    ∫ v, maxwellian ρ u θ v * ‖v - u‖ ^ 2 = ρ * d * θ := by
  simp_rw [norm_sq_eq_sum_inner (_ - u), Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => by maxwellian_integrable]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub hθ, inner_basisFun_self]
  simp; ring

/-- Odd third moment: `∫ M ⟪a, v − u⟫ |v − u|² = 0`. -/
theorem integral_maxwellian_mul_inner_sub_mul_norm_sub_sq (hθ : 0 < θ) (a : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * ‖v - u‖ ^ 2) = 0 := by
  rw [integral_maxwellian_mul_inner_mul hθ a (fun v => hasFDerivAt_norm_sub_sq u v)
    (by simp only [smul_apply_two_innerSL]; maxwellian_integrable) (by maxwellian_integrable)
    (by maxwellian_integrable)]
  simp only [smul_apply_two_innerSL]
  have : ∀ v, maxwellian ρ u θ v * (2 * ⟪v - u, a⟫) = 2 * (maxwellian ρ u θ v * ⟪a, v - u⟫) := by
    intro v; rw [real_inner_comm]; ring
  simp_rw [this]
  rw [integral_const_mul, integral_maxwellian_mul_inner_sub hθ]; ring

/-- Fourth moments: `∫ M ⟪a, v − u⟫⟪b, v − u⟫|v − u|² = ρ θ² (d + 2) ⟪a, b⟫`. -/
theorem integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq (hθ : 0 < θ)
    (a b : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * (⟪b, v - u⟫ * ‖v - u‖ ^ 2)) =
      ρ * θ ^ 2 * (d + 2) * ⟪a, b⟫ := by
  rw [integral_maxwellian_mul_inner_mul hθ a (φ := fun v => ⟪b, v - u⟫ * ‖v - u‖ ^ 2)
    (fun v => (hasFDerivAt_inner_sub b u v).mul (hasFDerivAt_norm_sub_sq u v))
    (by simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat]; maxwellian_integrable)
    (by maxwellian_integrable) (by maxwellian_integrable)]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have : ∀ v, maxwellian ρ u θ v * (⟪b, v - u⟫ * (2 * ⟪v - u, a⟫) + ‖v - u‖ ^ 2 * ⟪b, a⟫) =
      2 * (maxwellian ρ u θ v * (⟪a, v - u⟫ * ⟪b, v - u⟫)) +
        ⟪a, b⟫ * (maxwellian ρ u θ v * ‖v - u‖ ^ 2) := by
    intro v; rw [real_inner_comm a (v - u), real_inner_comm a b]; ring
  simp_rw [this]
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_maxwellian_mul_inner_sub_mul_inner_sub hθ, integral_maxwellian_mul_norm_sub_sq hθ]
  · ring
  all_goals maxwellian_integrable

/-- `∫ M |v − u|⁴ = ρ d (d + 2) θ²`. -/
theorem integral_maxwellian_mul_norm_sub_pow_four (hθ : 0 < θ) :
    ∫ v, maxwellian ρ u θ v * ‖v - u‖ ^ 4 = ρ * d * (d + 2) * θ ^ 2 := by
  have : ∀ v : Vel d, maxwellian ρ u θ v * ‖v - u‖ ^ 4 = ∑ i, maxwellian ρ u θ v *
      (⟪EuclideanSpace.basisFun (Fin d) ℝ i, v - u⟫ *
        (⟪EuclideanSpace.basisFun (Fin d) ℝ i, v - u⟫ * ‖v - u‖ ^ 2)) := by
    intro v
    rw [show ‖v - u‖ ^ 4 = ‖v - u‖ ^ 2 * ‖v - u‖ ^ 2 by ring, norm_sq_eq_sum_inner (v - u),
      Finset.sum_mul, Finset.mul_sum, ← norm_sq_eq_sum_inner (v - u)]
    congr 1; funext i; ring
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => by maxwellian_integrable]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ,
    inner_basisFun_self]
  simp; ring

/-! ### Hydrodynamic moments of a Maxwellian -/

/-- If `0 < θ`, then `mass (maxwellian ρ u θ)` equals `ρ`. -/
theorem mass_maxwellian (hθ : 0 < θ) : mass (maxwellian ρ u θ) = ρ :=
  integral_maxwellian hθ

/-- `∫ M (v − u) = 0`. -/
theorem integral_maxwellian_smul_sub (hθ : 0 < θ) :
    ∫ v, maxwellian ρ u θ v • (v - u) = 0 := by
  have hI : Integrable fun v => maxwellian ρ u θ v • (v - u) :=
    (by poly_growth : PolyGrowth fun v : Vel d => v - u).integrable_maxwellian_smul hθ
  refine ext_inner_left ℝ fun a => ?_
  rw [← integral_inner hI, inner_zero_right]
  simp_rw [real_inner_smul_right]
  exact integral_maxwellian_mul_inner_sub hθ a

/-- `∫ M v = ρ u`. -/
theorem momentum_maxwellian (hθ : 0 < θ) : momentum (maxwellian ρ u θ) = ρ • u := by
  have h1 : Integrable fun v => maxwellian ρ u θ v • (v - u) :=
    (by poly_growth : PolyGrowth fun v : Vel d => v - u).integrable_maxwellian_smul hθ
  have h2 : Integrable fun v => maxwellian ρ u θ v • u :=
    (PolyGrowth.const u).integrable_maxwellian_smul hθ
  have e : ∀ v, maxwellian ρ u θ v • v = maxwellian ρ u θ v • (v - u) + maxwellian ρ u θ v • u :=
    fun v => by rw [← smul_add, sub_add_cancel]
  simp_rw [momentum, e]
  rw [integral_add h1 h2, integral_maxwellian_smul_sub hθ, integral_smul_const,
    integral_maxwellian hθ, zero_add]

/-- Second moments: `∫ M ⟪a, v⟫⟪b, v⟫ = ρ (θ ⟪a, b⟫ + ⟪a, u⟫⟪b, u⟫)`, i.e.
`∫ M v ⊗ v = ρ (θ I + u ⊗ u)`. -/
theorem integral_maxwellian_mul_inner_mul_inner (hθ : 0 < θ) (a b : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v⟫ * ⟪b, v⟫) = ρ * (θ * ⟪a, b⟫ + ⟪a, u⟫ * ⟪b, u⟫) := by
  have e : ∀ v, maxwellian ρ u θ v * (⟪a, v⟫ * ⟪b, v⟫) =
      maxwellian ρ u θ v * (⟪a, v - u⟫ * ⟪b, v - u⟫) +
        ⟪b, u⟫ * (maxwellian ρ u θ v * ⟪a, v - u⟫) +
        ⟪a, u⟫ * (maxwellian ρ u θ v * ⟪b, v - u⟫) + ⟪a, u⟫ * ⟪b, u⟫ * maxwellian ρ u θ v := by
    intro v; simp only [inner_sub_right]; ring
  simp_rw [e]
  rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_maxwellian_mul_inner_sub_mul_inner_sub hθ,
    integral_maxwellian_mul_inner_sub hθ, integral_maxwellian_mul_inner_sub hθ,
    integral_maxwellian hθ]
  · ring
  all_goals maxwellian_integrable

/-- Second moments in coordinates: `∫ M vᵢ vⱼ = ρ (θ δᵢⱼ + uᵢ uⱼ)`. -/
theorem integral_maxwellian_mul_apply_mul_apply (hθ : 0 < θ) (i j : Fin d) :
    ∫ v, maxwellian ρ u θ v * (v i * v j) =
      ρ * (θ * (if i = j then 1 else 0) + u i * u j) := by
  have h := integral_maxwellian_mul_inner_mul_inner (ρ := ρ) (u := u) hθ
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply] at h
  rw [h]

/-- `∫ M |v|² = ρ (d θ + |u|²)`. -/
theorem energy_maxwellian (hθ : 0 < θ) :
    energy (maxwellian ρ u θ) = ρ * (d * θ + ‖u‖ ^ 2) := by
  have e : ∀ v, maxwellian ρ u θ v * ‖v‖ ^ 2 = maxwellian ρ u θ v * ‖v - u‖ ^ 2 +
      2 * (maxwellian ρ u θ v * ⟪u, v - u⟫) + ‖u‖ ^ 2 * maxwellian ρ u θ v := by
    intro v
    have h := norm_add_sq_real (v - u) u
    rw [sub_add_cancel] at h
    rw [h, real_inner_comm]; ring
  simp_rw [energy, e]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_maxwellian_mul_norm_sub_sq hθ, integral_maxwellian_mul_inner_sub hθ,
    integral_maxwellian hθ]
  · ring
  all_goals maxwellian_integrable

/-- Energy flux: `∫ M |v|² v = ρ ((d + 2) θ + |u|²) u` (`= ρ u (5θ + |u|²)` for `d = 3`). -/
theorem integral_maxwellian_mul_norm_sq_smul (hθ : 0 < θ) :
    ∫ v, (maxwellian ρ u θ v * ‖v‖ ^ 2) • v = (ρ * ((d + 2) * θ + ‖u‖ ^ 2)) • u := by
  simp_rw [mul_smul]
  have hI : Integrable fun v => maxwellian ρ u θ v • ‖v‖ ^ 2 • v :=
    (by poly_growth : PolyGrowth fun v : Vel d => ‖v‖ ^ 2 • v).integrable_maxwellian_smul hθ
  refine ext_inner_left ℝ fun a => ?_
  rw [← integral_inner hI]
  simp_rw [real_inner_smul_right]
  have e : ∀ v, maxwellian ρ u θ v * (‖v‖ ^ 2 * ⟪a, v⟫) =
      maxwellian ρ u θ v * (⟪a, v - u⟫ * ‖v - u‖ ^ 2) +
        ⟪a, u⟫ * (maxwellian ρ u θ v * ‖v - u‖ ^ 2) +
        2 * (maxwellian ρ u θ v * (⟪u, v - u⟫ * ⟪a, v - u⟫)) +
        2 * ⟪a, u⟫ * (maxwellian ρ u θ v * ⟪u, v - u⟫) +
        ‖u‖ ^ 2 * (maxwellian ρ u θ v * ⟪a, v - u⟫) +
        ‖u‖ ^ 2 * ⟪a, u⟫ * maxwellian ρ u θ v := by
    intro v
    have h := norm_add_sq_real (v - u) u
    rw [sub_add_cancel] at h
    have h' : ⟪a, v⟫ = ⟪a, v - u⟫ + ⟪a, u⟫ := by rw [inner_sub_right]; ring
    rw [h, h', real_inner_comm u (v - u)]; ring
  simp_rw [e]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_maxwellian_mul_inner_sub_mul_norm_sub_sq hθ,
    integral_maxwellian_mul_norm_sub_sq hθ, integral_maxwellian_mul_inner_sub_mul_inner_sub hθ,
    integral_maxwellian_mul_inner_sub hθ, integral_maxwellian_mul_inner_sub hθ,
    integral_maxwellian hθ, real_inner_comm u a]
  · ring
  all_goals maxwellian_integrable

end KineticTheory
