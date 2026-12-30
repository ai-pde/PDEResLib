import PDEResLib.KineticTheory.Foundations.Basic.Maxwellian
import PDEResLib.KineticTheory.Foundations.Basic.Moments

/-!
# Moments of Maxwellians

## Main statements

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
* `isCollisionInvariant_log_maxwellian`: `log M` is a collision invariant.

The moments are computed by Gaussian integration by parts (Mathlib's
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) rather than by coordinates.
-/

open MeasureTheory Real

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {d : ℕ} {ρ θ : ℝ} {u : Vel d}

/-! ### Moments -/

/-- Gaussian integration by parts (Stein's identity) for the Maxwellian:
`∫ M ⟪a, v − u⟫ φ = θ ∫ M ∂_a φ`. -/
theorem integral_maxwellian_mul_inner_mul (hθ : θ ≠ 0) (a : Vel d) {φ : Vel d → ℝ}
    {φ' : Vel d → Vel d →L[ℝ] ℝ} (hφ : ∀ v, HasFDerivAt φ (φ' v) v)
    (h1 : Integrable fun v ↦ maxwellian ρ u θ v * φ' v a)
    (h2 : Integrable fun v ↦ maxwellian ρ u θ v * (⟪a, v - u⟫ * φ v))
    (h3 : Integrable fun v ↦ maxwellian ρ u θ v * φ v) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * φ v) = θ * ∫ v, maxwellian ρ u θ v * φ' v a := by
  have e1 : (fun x ↦ maxwellian ρ u θ x * fderiv ℝ φ x a) =
      fun x ↦ maxwellian ρ u θ x * φ' x a := by
    funext x; rw [(hφ x).fderiv]
  have e2 : (fun x ↦ fderiv ℝ (maxwellian ρ u θ) x a * φ x) =
      fun x ↦ -θ⁻¹ * (maxwellian ρ u θ x * (⟪a, x - u⟫ * φ x)) := by
    funext x; rw [fderiv_maxwellian_apply, real_inner_comm]; ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := maxwellian ρ u θ) (g := φ) (v := a) (by rw [e2]; exact h2.const_mul _)
    (by rw [e1]; exact h1) h3 (fun x _ ↦ differentiable_maxwellian x)
    (fun x _ ↦ (hφ x).differentiableAt)
  rw [e1, e2, integral_const_mul] at key
  rw [key]; field_simp

/-- The derivative of `v ↦ ⟪a, v - u⟫`. -/
theorem hasFDerivAt_inner_sub (a u v : Vel d) :
    HasFDerivAt (fun v : Vel d ↦ ⟪a, v - u⟫) (innerSL ℝ a) v := by
  simpa [inner_sub_right] using (innerSL ℝ a).hasFDerivAt.sub_const ⟪a, u⟫

/-- The derivative of `v ↦ ‖v - u‖²`. -/
theorem hasFDerivAt_norm_sub_sq (u v : Vel d) :
    HasFDerivAt (fun v : Vel d ↦ ‖v - u‖ ^ 2) (2 • innerSL ℝ (v - u)) v := by
  simpa using ((hasFDerivAt_id v).sub_const u).norm_sq

/-- `|w|² = ∑ᵢ ⟪eᵢ, w⟫²` in the standard basis. -/
theorem norm_sq_eq_sum_inner (w : Vel d) :
    ‖w‖ ^ 2 = ∑ i, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, w⟫ *
      ⟪EuclideanSpace.basisFun (Fin d) ℝ i, w⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner w w]
  congr 1; funext i; rw [real_inner_comm]

/-- The standard basis vectors have norm one. -/
theorem inner_basisFun_self (i : Fin d) :
    ⟪EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i]; simp

/-- Twice the inner product with `w`, applied to `a`. -/
theorem smul_apply_two_innerSL (w a : Vel d) : (2 • innerSL ℝ w) a = 2 * ⟪w, a⟫ := by
  simp [two_smul, two_mul]

/-- First centred moment: `∫ M ⟪a, v − u⟫ = 0`. -/
theorem integral_maxwellian_mul_inner_sub (hθ : 0 < θ) (a : Vel d) :
    ∫ v, maxwellian ρ u θ v * ⟪a, v - u⟫ = 0 := by
  have h := integral_maxwellian_mul_inner_mul (ρ := ρ) (u := u) hθ.ne' a (φ := fun _ ↦ 1)
    (φ' := fun _ ↦ 0) (fun v ↦ hasFDerivAt_const _ _) (by simp) (by maxwellian_integrable)
    (by maxwellian_integrable)
  simpa using h

/-- Second centred moments: `∫ M ⟪a, v − u⟫⟪b, v − u⟫ = ρ θ ⟪a, b⟫`. -/
theorem integral_maxwellian_mul_inner_sub_mul_inner_sub (hθ : 0 < θ) (a b : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * ⟪b, v - u⟫) = ρ * θ * ⟪a, b⟫ := by
  rw [integral_maxwellian_mul_inner_mul hθ.ne' a (fun v ↦ hasFDerivAt_inner_sub b u v)
    (by simp only [innerSL_apply_apply]; maxwellian_integrable) (by maxwellian_integrable)
    (by maxwellian_integrable)]
  simp only [innerSL_apply_apply]
  rw [integral_mul_const, integral_maxwellian hθ, real_inner_comm]; ring

/-- `∫ M |v − u|² = ρ d θ`. -/
theorem integral_maxwellian_mul_norm_sub_sq (hθ : 0 < θ) :
    ∫ v, maxwellian ρ u θ v * ‖v - u‖ ^ 2 = ρ * d * θ := by
  simp_rw [norm_sq_eq_sum_inner (_ - u), Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ by maxwellian_integrable]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub hθ, inner_basisFun_self]
  simp; ring

/-- Odd third moment: `∫ M ⟪a, v − u⟫ |v − u|² = 0`. -/
theorem integral_maxwellian_mul_inner_sub_mul_norm_sub_sq (hθ : 0 < θ) (a : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * ‖v - u‖ ^ 2) = 0 := by
  rw [integral_maxwellian_mul_inner_mul hθ.ne' a (fun v ↦ hasFDerivAt_norm_sub_sq u v)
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
  rw [integral_maxwellian_mul_inner_mul hθ.ne' a (φ := fun v ↦ ⟪b, v - u⟫ * ‖v - u‖ ^ 2)
    (fun v ↦ (hasFDerivAt_inner_sub b u v).mul (hasFDerivAt_norm_sub_sq u v))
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
  rw [integral_finsetSum _ fun i _ ↦ by maxwellian_integrable]
  simp_rw [integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ,
    inner_basisFun_self]
  simp; ring

/-! ### Hydrodynamic moments of a Maxwellian -/

/-- The mass of the Maxwellian is its density `ρ`. -/
theorem mass_maxwellian (hθ : 0 < θ) : mass (maxwellian ρ u θ) = ρ :=
  integral_maxwellian hθ

/-- `∫ M (v − u) = 0`. -/
theorem integral_maxwellian_smul_sub (hθ : 0 < θ) :
    ∫ v, maxwellian ρ u θ v • (v - u) = 0 := by
  have hI : Integrable fun v ↦ maxwellian ρ u θ v • (v - u) :=
    (by poly_growth : PolyGrowth fun v : Vel d ↦ v - u).integrable_maxwellian_smul hθ
  refine ext_inner_left ℝ fun a ↦ ?_
  rw [← integral_inner hI, inner_zero_right]
  simp_rw [real_inner_smul_right]
  exact integral_maxwellian_mul_inner_sub hθ a

/-- `∫ M v = ρ u`. -/
theorem momentum_maxwellian (hθ : 0 < θ) : momentum (maxwellian ρ u θ) = ρ • u := by
  have h1 : Integrable fun v ↦ maxwellian ρ u θ v • (v - u) :=
    (by poly_growth : PolyGrowth fun v : Vel d ↦ v - u).integrable_maxwellian_smul hθ
  have h2 : Integrable fun v ↦ maxwellian ρ u θ v • u :=
    (PolyGrowth.const u).integrable_maxwellian_smul hθ
  have e : ∀ v, maxwellian ρ u θ v • v = maxwellian ρ u θ v • (v - u) + maxwellian ρ u θ v • u :=
    fun v ↦ by rw [← smul_add, sub_add_cancel]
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
  have hI : Integrable fun v ↦ maxwellian ρ u θ v • ‖v‖ ^ 2 • v :=
    (by poly_growth : PolyGrowth fun v : Vel d ↦ ‖v‖ ^ 2 • v).integrable_maxwellian_smul hθ
  refine ext_inner_left ℝ fun a ↦ ?_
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

/-- `log M` is a collision invariant (Maxwellians are exponentials of collision invariants). -/
theorem isCollisionInvariant_log_maxwellian (hρ : 0 < ρ) (hθ : 0 < θ) :
    IsCollisionInvariant (fun v ↦ Real.log (maxwellian ρ u θ v)) := by
  have hc : 0 < (2 * π * θ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Real.log ρ + Real.log ((2 * π * θ) ^ (-(d : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * θ),
    θ⁻¹ • u, -(2 * θ)⁻¹, fun v ↦ ?_⟩
  simp only [maxwellian]
  rw [Real.log_mul (mul_pos hρ hc).ne' (Real.exp_pos _).ne', Real.log_mul hρ.ne' hc.ne',
    Real.log_exp, norm_sub_sq_real, real_inner_smul_left, real_inner_comm u v]
  field_simp
  ring

end KineticTheory
