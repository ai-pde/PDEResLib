import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.ModeOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap

/-!
# The transport of macroscopic states

On the `n`-th Fourier mode the transport `Aₙ = -2πi ⟪n, v⟫` acts on the null space
`span{Φᵢ} = span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}` of `L(µ)`. Writing a macroscopic state as
`x = Σᵢ cᵢ Φᵢ = (P_R + i P_I) µ^{1/2}` with real quadratic polynomials
`P = α + ⟪β, v⟫ + γ |v|²`, the Gaussian moments give, with `a = n`:

* the macroscopic transport `⟪Φᵢ, Aₙ x⟫ = -2πi (Lᵢ(P_R) + i Lᵢ(P_I))`, where
  `L_mass(P) = ⟪a, β⟫`, `L_momⱼ(P) = aⱼ (α + 5γ)`, `L_energy(P) = (2/√6) ⟪a, β⟫`
  (`integral_maxwellian_mul_inner_mul_quad_mul_quad`). It is not zero: this is the linear acoustic
  system, so the hypothesis `P T P = 0` of Dolbeault–Mouhot–Schmeiser fails here;
* `‖Aₙ x‖² = 4π² (Q(P_R) + Q(P_I))` with
  `Q(P) = |a|² (α² + 10 α γ + 35 γ²) + |a|² |β|² + 2 ⟪a, β⟫²`
  (`integral_maxwellian_mul_inner_sq_mul_quad_sq`);
* hence the microscopic part `‖(1 - Π) Aₙ x‖² = 4π² Σ (|a|² |β|² + ⟪a, β⟫²/3 + 10 |a|² γ²)`
  over the real and imaginary parts: momentum and energy are seen, the density is not.

## Main results

* `integral_maxwellian_mul_inner_sub_sq_mul_norm_sub_pow_four`,
  `integral_maxwellian_mul_inner_sub_sq_mul_inner_sub_sq`: sixth and fourth Gaussian moments;
* `integral_maxwellian_mul_inner_mul_quad_mul_quad`, `integral_maxwellian_mul_inner_sq_mul_quad_sq`:
  transport moments of quadratic polynomials.
-/

open MeasureTheory Filter Set PDEResLib Complex
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory

variable {d : ℕ} {ρ θ : ℝ} {u : Vel d}

/-! ### Gaussian moments -/

/-- Sixth moments: `∫ M ⟪a, v - u⟫² |v - u|⁴ = ρ θ³ (d + 2)(d + 4) |a|²`. -/
theorem integral_maxwellian_mul_inner_sub_sq_mul_norm_sub_pow_four (hθ : 0 < θ) (a : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * (⟪a, v - u⟫ * (‖v - u‖ ^ 2) ^ 2)) =
      ρ * θ ^ 3 * (d + 2) * (d + 4) * ⟪a, a⟫ := by
  rw [integral_maxwellian_mul_inner_mul hθ a (φ := fun v => ⟪a, v - u⟫ * (‖v - u‖ ^ 2) ^ 2)
    (fun v => (hasFDerivAt_inner_sub a u v).mul ((hasFDerivAt_norm_sub_sq u v).pow 2))
    (by simp only [add_apply, smul_apply, smul_eq_mul,
          nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]; maxwellian_integrable)
    (by maxwellian_integrable) (by maxwellian_integrable)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]
  have e : ∀ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * (2 * (‖v - u‖ ^ 2) ^ (2 - 1) *
      (2 * ⟪v - u, a⟫)) + (‖v - u‖ ^ 2) ^ 2 * ⟪a, a⟫) =
      4 * (maxwellian ρ u θ v * (⟪a, v - u⟫ * (⟪a, v - u⟫ * ‖v - u‖ ^ 2))) +
        ⟪a, a⟫ * (maxwellian ρ u θ v * ‖v - u‖ ^ 4) := by
    intro v; rw [real_inner_comm a (v - u)]; ring
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq hθ,
    integral_maxwellian_mul_norm_sub_pow_four hθ]
  · ring
  all_goals maxwellian_integrable

/-- Fourth moments: `∫ M ⟪a, v - u⟫² ⟪b, v - u⟫² = ρ θ² (|a|² |b|² + 2 ⟪a, b⟫²)`. -/
theorem integral_maxwellian_mul_inner_sub_sq_mul_inner_sub_sq (hθ : 0 < θ) (a b : Vel d) :
    ∫ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * (⟪a, v - u⟫ * ⟪b, v - u⟫ ^ 2)) =
      ρ * θ ^ 2 * (⟪a, a⟫ * ⟪b, b⟫ + 2 * ⟪a, b⟫ ^ 2) := by
  rw [integral_maxwellian_mul_inner_mul hθ a (φ := fun v => ⟪a, v - u⟫ * ⟪b, v - u⟫ ^ 2)
    (fun v => (hasFDerivAt_inner_sub a u v).mul ((hasFDerivAt_inner_sub b u v).pow 2))
    (by simp only [add_apply, smul_apply, smul_eq_mul,
          nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]; maxwellian_integrable)
    (by maxwellian_integrable) (by maxwellian_integrable)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]
  have e : ∀ v, maxwellian ρ u θ v * (⟪a, v - u⟫ * (2 * ⟪b, v - u⟫ ^ (2 - 1) * ⟪b, a⟫) +
      ⟪b, v - u⟫ ^ 2 * ⟪a, a⟫) =
      (2 * ⟪a, b⟫) * (maxwellian ρ u θ v * (⟪a, v - u⟫ * ⟪b, v - u⟫)) +
        ⟪a, a⟫ * (maxwellian ρ u θ v * (⟪b, v - u⟫ * ⟪b, v - u⟫)) := by
    intro v; rw [real_inner_comm b a]; ring
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_maxwellian_mul_inner_sub_mul_inner_sub hθ,
    integral_maxwellian_mul_inner_sub_mul_inner_sub hθ]
  · ring
  all_goals maxwellian_integrable

/-- Odd moments of the centred Maxwellian vanish. -/
theorem integral_maxwellian_mul_of_odd {F : Vel d → ℝ} (hF : ∀ v, F (-v) = -F v) :
    ∫ v, maxwellian ρ 0 θ v * F v = 0 := by
  have heven : ∀ v : Vel d, maxwellian ρ 0 θ (-v) = maxwellian ρ 0 θ v := fun v => by
    simp [maxwellian_def]
  have h := integral_neg_eq_self (fun v : Vel d => maxwellian ρ 0 θ v * F v) volume
  simp only [heven, hF, mul_neg, integral_neg] at h
  linarith

/-- Integrability of sums of constant multiples of `M × polynomial` for the standard
Maxwellian. -/
local macro "gauss_int" : tactic =>
  `(tactic| repeat' (first
    | exact PolyGrowth.integrable_maxwellian_mul (by poly_growth) one_pos
    | apply Integrable.const_mul
    | apply PolyGrowth.integrable_add))

/-! ### Transport moments of quadratic polynomials -/

/-- `∫ M ⟪a, v⟫ (α + ⟪β, v⟫ + γ|v|²)(α' + ⟪β', v⟫ + γ'|v|²)
= ⟪a, β⟫ (α' + (d + 2) γ') + ⟪a, β'⟫ (α + (d + 2) γ)` for the standard Maxwellian. -/
theorem integral_maxwellian_mul_inner_mul_quad_mul_quad (a : Vel d) (α : ℝ) (β : Vel d)
    (γ α' : ℝ) (β' : Vel d) (γ' : ℝ) :
    ∫ v, maxwellian 1 0 1 v * (⟪a, v⟫ * ((α + ⟪β, v⟫ + γ * ‖v‖ ^ 2) *
      (α' + ⟪β', v⟫ + γ' * ‖v‖ ^ 2))) =
      ⟪a, β⟫ * (α' + (d + 2) * γ') + ⟪a, β'⟫ * (α + (d + 2) * γ) := by
  have e : ∀ v, maxwellian 1 0 1 v * (⟪a, v⟫ * ((α + ⟪β, v⟫ + γ * ‖v‖ ^ 2) *
      (α' + ⟪β', v⟫ + γ' * ‖v‖ ^ 2))) =
      maxwellian 1 0 1 v * (⟪a, v⟫ * (α * α' + (α * γ' + α' * γ) * ‖v‖ ^ 2 + γ * γ' * ‖v‖ ^ 4 +
        ⟪β, v⟫ * ⟪β', v⟫)) +
      (α' * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * ⟪β, v - 0⟫)) +
        α * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * ⟪β', v - 0⟫)) +
        γ' * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * (⟪β, v - 0⟫ * ‖v - 0‖ ^ 2))) +
        γ * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * (⟪β', v - 0⟫ * ‖v - 0‖ ^ 2)))) := by
    intro v; simp only [sub_zero]; ring
  simp_rw [e]
  rw [integral_add, integral_maxwellian_mul_of_odd (fun v => by
      simp only [inner_neg_right, norm_neg]; ring),
    integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_maxwellian_mul_inner_sub_mul_inner_sub one_pos,
    integral_maxwellian_mul_inner_sub_mul_inner_sub one_pos,
    integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq one_pos,
    integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq one_pos]
  · ring
  all_goals gauss_int

/-- `∫ M ⟪a, v⟫² (α + ⟪β, v⟫ + γ|v|²)²
= |a|² (α² + 2(d + 2) α γ + (d + 2)(d + 4) γ²) + |a|² |β|² + 2 ⟪a, β⟫²` for the standard
Maxwellian. -/
theorem integral_maxwellian_mul_inner_sq_mul_quad_sq (a : Vel d) (α : ℝ) (β : Vel d) (γ : ℝ) :
    ∫ v, maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * (α + ⟪β, v⟫ + γ * ‖v‖ ^ 2) ^ 2) =
      ⟪a, a⟫ * (α ^ 2 + 2 * (d + 2) * α * γ + (d + 2) * (d + 4) * γ ^ 2) +
        ⟪a, a⟫ * ⟪β, β⟫ + 2 * ⟪a, β⟫ ^ 2 := by
  have e : ∀ v, maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * (α + ⟪β, v⟫ + γ * ‖v‖ ^ 2) ^ 2) =
      maxwellian 1 0 1 v * (⟪β, v⟫ * (2 * ⟪a, v⟫ ^ 2 * (α + γ * ‖v‖ ^ 2))) +
      (α ^ 2 * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * ⟪a, v - 0⟫)) +
        2 * α * γ * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * (⟪a, v - 0⟫ * ‖v - 0‖ ^ 2))) +
        γ ^ 2 * (maxwellian 1 0 1 v * (⟪a, v - 0⟫ * (⟪a, v - 0⟫ * (‖v - 0‖ ^ 2) ^ 2))) +
        maxwellian 1 0 1 v * (⟪a, v - 0⟫ * (⟪a, v - 0⟫ * ⟪β, v - 0⟫ ^ 2))) := by
    intro v; simp only [sub_zero]; ring
  simp_rw [e]
  rw [integral_add, integral_maxwellian_mul_of_odd (fun v => by
      simp only [inner_neg_right, norm_neg]; ring),
    integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_maxwellian_mul_inner_sub_mul_inner_sub one_pos,
    integral_maxwellian_mul_inner_sub_mul_inner_sub_mul_norm_sub_sq one_pos,
    integral_maxwellian_mul_inner_sub_sq_mul_norm_sub_pow_four one_pos,
    integral_maxwellian_mul_inner_sub_sq_mul_inner_sub_sq one_pos]
  · ring
  all_goals gauss_int

end KineticTheory

namespace KineticTheory.Boltzmann.AMSY

/-! ### Quadratic polynomials of macroscopic states -/

section Quad

/-- Constant coefficient of `Σᵢ cᵢ pᵢ`, for the hydrodynamic polynomials `pᵢ` at
`(u, θ) = (0, 1)`. -/
def quadA (c : HydroIdx 3 → ℝ) : ℝ := ∑ i, c i * hydroCoeffA 3 i

/-- Linear coefficient of `Σᵢ cᵢ pᵢ`. -/
def quadB (c : HydroIdx 3 → ℝ) : Vel 3 := ∑ i, c i • hydroCoeffB (d := 3) 1 i

/-- Quadratic coefficient of `Σᵢ cᵢ pᵢ`. -/
def quadC (c : HydroIdx 3 → ℝ) : ℝ := ∑ i, c i * hydroCoeffC (d := 3) 1 i

/-- `∑ i, c i * hydroPoly 0 1 i v` equals `quadA c + ⟪quadB c, v⟫ + quadC c * ‖v‖ ^ 2`. -/
theorem sum_mul_hydroPoly (c : HydroIdx 3 → ℝ) (v : Vel 3) :
    ∑ i, c i * hydroPoly 0 1 i v = quadA c + ⟪quadB c, v⟫ + quadC c * ‖v‖ ^ 2 := by
  simp_rw [hydroPoly_eq (u := (0 : Vel 3)) (θ := 1), sub_zero, mul_add, Finset.sum_add_distrib,
    quadA, quadB, quadC, sum_inner, real_inner_smul_left, Finset.sum_mul, mul_assoc]

/-- `√(6 : ℝ)` is nonzero. -/
private theorem sqrt_six_ne : √(6 : ℝ) ≠ 0 := by positivity

/-- `hydroCoeffA 3 HydroIdx.energy` equals `-3 / √6`. -/
private theorem hydroCoeffA_energy : hydroCoeffA 3 HydroIdx.energy = -3 / √6 := by
  simp only [hydroCoeffA]; norm_num

/-- `hydroCoeffC (d := 3) 1 HydroIdx.energy` equals `1 / √6`. -/
private theorem hydroCoeffC_energy : hydroCoeffC (d := 3) 1 HydroIdx.energy = 1 / √6 := by
  simp only [hydroCoeffC]; norm_num

/-- `hydroCoeffB (d := 3) 1 (HydroIdx.mom j)` equals `EuclideanSpace.single j 1`. -/
private theorem hydroCoeffB_mom (j : Fin 3) :
    hydroCoeffB (d := 3) 1 (HydroIdx.mom j) = EuclideanSpace.single j 1 := by
  simp [hydroCoeffB]

/-- `quadA c` equals `c HydroIdx.mass - 3 / √6 * c HydroIdx.energy`. -/
theorem quadA_eq (c : HydroIdx 3 → ℝ) :
    quadA c = c HydroIdx.mass - 3 / √6 * c HydroIdx.energy := by
  rw [quadA, HydroIdx.sum_eq, hydroCoeffA_energy]
  simp [hydroCoeffA]
  ring

/-- `quadC c` equals `c HydroIdx.energy / √6`. -/
theorem quadC_eq (c : HydroIdx 3 → ℝ) : quadC c = c HydroIdx.energy / √6 := by
  rw [quadC, HydroIdx.sum_eq, hydroCoeffC_energy]
  simp [hydroCoeffC]
  ring

/-- `quadB c j` equals `c (HydroIdx.mom j)`. -/
theorem quadB_apply (c : HydroIdx 3 → ℝ) (j : Fin 3) : quadB c j = c (HydroIdx.mom j) := by
  rw [quadB, HydroIdx.sum_eq]
  simp [hydroCoeffB, Pi.single_apply]

/-- `⟪a, quadB c⟫` expands as the sum `∑ j, a j * c (HydroIdx.mom j)`. -/
theorem inner_quadB (a : Vel 3) (c : HydroIdx 3 → ℝ) :
    ⟪a, quadB c⟫ = ∑ j, a j * c (HydroIdx.mom j) := by
  simp [PiLp.inner_apply, quadB_apply, mul_comm]

/-- The squared norm of `quadB c` expands as the sum `∑ j, c (HydroIdx.mom j) ^ 2`. -/
theorem norm_quadB_sq (c : HydroIdx 3 → ℝ) : ‖quadB c‖ ^ 2 = ∑ j, c (HydroIdx.mom j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [quadB_apply]

/-- `quadA c + 3 * quadC c` equals `c HydroIdx.mass`. -/
theorem quadA_add_three_mul_quadC (c : HydroIdx 3 → ℝ) :
    quadA c + 3 * quadC c = c HydroIdx.mass := by
  rw [quadA_eq, quadC_eq]; field_simp; ring

/-- `Σᵢ cᵢ² = (α + 3γ)² + |β|² + 6 γ²` for `Σᵢ cᵢ pᵢ = α + ⟪β, v⟫ + γ |v|²`. -/
theorem sum_sq_eq_quad (c : HydroIdx 3 → ℝ) :
    ∑ i, c i ^ 2 = (quadA c + 3 * quadC c) ^ 2 + ‖quadB c‖ ^ 2 + 6 * quadC c ^ 2 := by
  have h6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have e1 := quadA_add_three_mul_quadC c
  have e2 : 6 * quadC c ^ 2 = c HydroIdx.energy ^ 2 := by
    rw [quadC_eq, div_pow, h6]; field_simp
  rw [HydroIdx.sum_eq, norm_quadB_sq, e1, e2]

/-- The macroscopic transport coefficient `∫ M ⟪a, v⟫ pᵢ P` of `P = α + ⟪β, v⟫ + γ |v|²`. -/
def transportCoeff (a : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) (i : HydroIdx 3) : ℝ :=
  ⟪a, hydroCoeffB (d := 3) 1 i⟫ * (α + 5 * γ) + ⟪a, β⟫ * (hydroCoeffA 3 i + 5 * hydroCoeffC 1 i)

/-- `transportCoeff a α β γ HydroIdx.mass` equals `⟪a, β⟫`. -/
theorem transportCoeff_mass (a : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    transportCoeff a α β γ HydroIdx.mass = ⟪a, β⟫ := by
  simp [transportCoeff, hydroCoeffA, hydroCoeffB, hydroCoeffC]

/-- `transportCoeff a α β γ (HydroIdx.mom j)` equals `a j * (α + 5 * γ)`. -/
theorem transportCoeff_mom (a : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) (j : Fin 3) :
    transportCoeff a α β γ (HydroIdx.mom j) = a j * (α + 5 * γ) := by
  simp [transportCoeff, hydroCoeffA, hydroCoeffB_mom, hydroCoeffC,
    EuclideanSpace.inner_single_right]

/-- `Σᵢ Lᵢ² = (5/3) ⟪a, β⟫² + |a|² (α + 5γ)²`. -/
theorem sum_transportCoeff_sq (a : Vel 3) (α : ℝ) (β : Vel 3) (γ : ℝ) :
    ∑ i, transportCoeff a α β γ i ^ 2 = 5 / 3 * ⟪a, β⟫ ^ 2 + ‖a‖ ^ 2 * (α + 5 * γ) ^ 2 := by
  rw [HydroIdx.sum_eq]
  simp only [transportCoeff, hydroCoeffB_mom, hydroCoeffA_energy, hydroCoeffC_energy]
  simp only [hydroCoeffA, hydroCoeffB, hydroCoeffC, inner_zero_right, zero_mul, zero_add,
    EuclideanSpace.inner_single_right, one_mul, add_zero, mul_zero, conj_trivial]
  rw [EuclideanSpace.norm_sq_eq]
  have h6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [Real.norm_eq_abs, sq_abs]
  have e : (-3 / √6 + 5 * (1 / √6)) ^ 2 = 2 / 3 := by
    field_simp; rw [h6]; norm_num
  have hs : ∑ j : Fin 3, (a j * (α + 5 * γ)) ^ 2 = (∑ j : Fin 3, a j ^ 2) * (α + 5 * γ) ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  linear_combination ⟪a, β⟫ ^ 2 * e

end Quad

/-! ### Macroscopic states in `L²` -/

section L2

/-- Real parts of the coefficients `⟪Φᵢ, f⟫`. -/
def macroRe (f : GaussianVelocitySpace 3) (i : HydroIdx 3) : ℝ := (⟪macroBasisL2 i, f⟫_ℂ).re

/-- Imaginary parts of the coefficients `⟪Φᵢ, f⟫`. -/
def macroIm (f : GaussianVelocitySpace 3) (i : HydroIdx 3) : ℝ := (⟪macroBasisL2 i, f⟫_ℂ).im

/-- The quadratic polynomial `Σᵢ cᵢ pᵢ` of real coefficients. -/
def quadPoly (c : HydroIdx 3 → ℝ) (v : Vel 3) : ℝ := quadA c + ⟪quadB c, v⟫ + quadC c * ‖v‖ ^ 2

/-- The underlying function of `macroProjL2 f` agrees with the map `fun v => ((quadPoly (macroRe
f) v : ℂ) + (quadPoly (macroIm f) v : ℂ) * I) * (√(maxwellian 1 0 1 v) : ℂ)` almost everywhere
with respect to `volume`. -/
theorem coeFn_macroProjL2_quad (f : GaussianVelocitySpace 3) :
    ⇑(macroProjL2 f) =ᵐ[volume] fun v =>
      ((quadPoly (macroRe f) v : ℂ) + (quadPoly (macroIm f) v : ℂ) * I) *
        (√(maxwellian 1 0 1 v) : ℂ) := by
  rw [macroProjL2_apply]
  have hsum := Lp.coeFn_finsetSum Finset.univ
    (fun i : HydroIdx 3 => ⟪macroBasisL2 i, f⟫_ℂ • macroBasisL2 i)
  have hsm : ∀ᵐ v ∂volume, ∀ i : HydroIdx 3,
      (⟪macroBasisL2 i, f⟫_ℂ • macroBasisL2 i : GaussianVelocitySpace 3) v =
        ⟪macroBasisL2 i, f⟫_ℂ * (macroBasis 0 1 i v : ℂ) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul ⟪macroBasisL2 i, f⟫_ℂ (macroBasisL2 i),
      coeFn_macroBasisL2 i] with v h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [hsum, hsm] with v h1 h2
  rw [h1, Finset.sum_apply]
  simp_rw [h2]
  have hR := sum_mul_hydroPoly (macroRe f) v
  have hI := sum_mul_hydroPoly (macroIm f) v
  simp only [quadPoly, ← hR, ← hI, macroBasis]
  push_cast
  rw [Finset.sum_mul _ _ I, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ⟪macroBasisL2 i, f⟫_ℂ = (macroRe f i : ℂ) + (macroIm f i : ℂ) * I := by
    simp [macroRe, macroIm]
  rw [hc]
  ring

/-- `macroSubspace 3` is bounded above by `(transportOp n).domain`. -/
theorem macroSubspace_le_transportOp_domain (n : Fin 3 → ℤ) :
    macroSubspace 3 ≤ (transportOp n).domain := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨φ, hφ⟩ := mem_schwartzCore.1 (macroBasisL2_mem_schwartzCore i)
  rw [← hφ]
  exact toLp_mem_transportOp_domain n φ

/-- The macroscopic projection of `f` belongs to `(transportOp n).domain`. -/
theorem macroProjL2_mem_transportOp_domain (n : Fin 3 → ℤ) (f : GaussianVelocitySpace 3) :
    macroProjL2 f ∈ (transportOp n).domain :=
  macroSubspace_le_transportOp_domain n (macroProjL2_mem f)

/-- `‖Π h‖² = Σᵢ |⟪Φᵢ, h⟫|²`. -/
theorem norm_macroProjL2_sq (h : GaussianVelocitySpace 3) :
    ‖macroProjL2 h‖ ^ 2 = ∑ i, ‖⟪macroBasisL2 i, h⟫_ℂ‖ ^ 2 := by
  have h1 : (‖macroProjL2 h‖ ^ 2 : ℝ) = RCLike.re ⟪macroProjL2 h, macroProjL2 h⟫_ℂ :=
    (inner_self_eq_norm_sq _).symm
  rw [h1, macroProjL2_apply, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_macroBasisL2 (by norm_num : 0 < 3),
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- `‖Π h‖² = Σᵢ (Re cᵢ)² + Σᵢ (Im cᵢ)²`. -/
theorem norm_macroProjL2_sq' (h : GaussianVelocitySpace 3) :
    ‖macroProjL2 h‖ ^ 2 = ∑ i, macroRe h i ^ 2 + ∑ i, macroIm h i ^ 2 := by
  rw [norm_macroProjL2_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, macroRe, macroIm]
  ring

/-- `‖h‖² = ∫ |h|²` in `L²(ℝ³; ℂ)`. -/
private theorem norm_sq_eq_integral (h : GaussianVelocitySpace 3) :
    ‖h‖ ^ 2 = ∫ v, ‖(h : Vel 3 → ℂ) v‖ ^ 2 := by
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) h
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) h h)] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact inner_self_eq_norm_sq _

/-- If `F` is integrable and `G` is integrable, then `∫ v, c * ((F v : ℂ) + (G v : ℂ) * I)` equals
`c * (((∫ v, F v : ℝ) : ℂ) + ((∫ v, G v : ℝ) : ℂ) * I)`. -/
private theorem integral_mul_ofReal_add (c : ℂ) {F G : Vel 3 → ℝ} (hF : Integrable F)
    (hG : Integrable G) :
    ∫ v, c * ((F v : ℂ) + (G v : ℂ) * I) =
      c * (((∫ v, F v : ℝ) : ℂ) + ((∫ v, G v : ℝ) : ℂ) * I) := by
  rw [integral_const_mul, integral_add (f := fun v => (F v : ℂ)) (g := fun v => (G v : ℂ) * I)
    (by exact hF.ofReal) (by exact hG.ofReal.mul_const I), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

/-- The quadratic form `Q(P) = ∫ M ⟪a, v⟫² P²` of `P = α + ⟪β, v⟫ + γ |v|²`. -/
def transportQuad (a : Vel 3) (c : HydroIdx 3 → ℝ) : ℝ :=
  ⟪a, a⟫ * (quadA c ^ 2 + 10 * quadA c * quadC c + 35 * quadC c ^ 2) +
    ⟪a, a⟫ * ⟪quadB c, quadB c⟫ + 2 * ⟪a, quadB c⟫ ^ 2

/-- `∫ v, maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * quadPoly c v ^ 2)` equals `transportQuad a c`. -/
private theorem integral_transportQuad (a : Vel 3) (c : HydroIdx 3 → ℝ) :
    ∫ v, maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * quadPoly c v ^ 2) = transportQuad a c := by
  simp only [quadPoly]
  rw [integral_maxwellian_mul_inner_sq_mul_quad_sq, transportQuad]
  push_cast
  ring

/-- **`‖Aₙ Π f‖² = 4π² (Q(P_R) + Q(P_I))`.** -/
theorem norm_transportOp_macroProjL2_sq (n : Fin 3 → ℤ) (f : GaussianVelocitySpace 3) :
    ‖transportOp n ⟨macroProjL2 f, macroProjL2_mem_transportOp_domain n f⟩‖ ^ 2 =
      4 * Real.pi ^ 2 * (transportQuad (waveVector n) (macroRe f) +
        transportQuad (waveVector n) (macroIm f)) := by
  set a := waveVector n
  set h := transportOp n ⟨macroProjL2 f, macroProjL2_mem_transportOp_domain n f⟩
  have hpt : ∀ᵐ v ∂(volume : Measure (Vel 3)), ‖(h : Vel 3 → ℂ) v‖ ^ 2 =
      4 * Real.pi ^ 2 * (maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * quadPoly (macroRe f) v ^ 2) +
        maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * quadPoly (macroIm f) v ^ 2)) := by
    filter_upwards [coeFn_transportOp n ⟨macroProjL2 f, macroProjL2_mem_transportOp_domain n f⟩,
      coeFn_macroProjL2_quad f] with v h1 h2
    rw [h1, h2, transportSymbol, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hM := maxwellian_nonneg (u := (0 : Vel 3)) zero_le_one zero_le_one v
    have hz : ‖(quadPoly (macroRe f) v : ℂ) + (quadPoly (macroIm f) v : ℂ) * I‖ ^ 2 =
        quadPoly (macroRe f) v ^ 2 + quadPoly (macroIm f) v ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [mul_pow, mul_pow, hz, sq_abs, Real.sq_sqrt hM]
    ring
  have hR : Integrable fun v => maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * quadPoly (macroRe f) v ^ 2) :=
    PolyGrowth.integrable_maxwellian_mul (by simp only [quadPoly]; poly_growth) one_pos
  have hI : Integrable fun v => maxwellian 1 0 1 v * (⟪a, v⟫ ^ 2 * quadPoly (macroIm f) v ^ 2) :=
    PolyGrowth.integrable_maxwellian_mul (by simp only [quadPoly]; poly_growth) one_pos
  rw [norm_sq_eq_integral, integral_congr_ae hpt, integral_const_mul, integral_add hR hI,
    integral_transportQuad, integral_transportQuad]

/-- The macroscopic transport coefficient of a real coefficient vector. -/
def macroTransportCoeff (a : Vel 3) (c : HydroIdx 3 → ℝ) (i : HydroIdx 3) : ℝ :=
  transportCoeff a (quadA c) (quadB c) (quadC c) i

/-- `∫ v, maxwellian 1 0 1 v * (⟪a, v⟫ * (hydroPoly 0 1 i v * quadPoly c v))` equals
`macroTransportCoeff a c i`. -/
private theorem integral_macroTransportCoeff (a : Vel 3) (c : HydroIdx 3 → ℝ) (i : HydroIdx 3) :
    ∫ v, maxwellian 1 0 1 v * (⟪a, v⟫ * (hydroPoly 0 1 i v * quadPoly c v)) =
      macroTransportCoeff a c i := by
  simp only [quadPoly, hydroPoly_eq (u := (0 : Vel 3)) (θ := 1), sub_zero]
  rw [integral_maxwellian_mul_inner_mul_quad_mul_quad, macroTransportCoeff, transportCoeff]
  push_cast
  ring

/-- **The macroscopic transport** `⟪Φᵢ, Aₙ Π f⟫ = -2πi (Lᵢ(P_R) + i Lᵢ(P_I))`. -/
theorem inner_macroBasisL2_transportOp_macroProjL2 (n : Fin 3 → ℤ) (f : GaussianVelocitySpace 3)
    (i : HydroIdx 3) :
    ⟪macroBasisL2 i, transportOp n ⟨macroProjL2 f, macroProjL2_mem_transportOp_domain n f⟩⟫_ℂ =
      (-(2 * Real.pi : ℝ) * I : ℂ) * ((macroTransportCoeff (waveVector n) (macroRe f) i : ℂ) +
        (macroTransportCoeff (waveVector n) (macroIm f) i : ℂ) * I) := by
  set a := waveVector n
  set FR : Vel 3 → ℝ := fun v =>
    maxwellian 1 0 1 v * (⟪a, v⟫ * (hydroPoly 0 1 i v * quadPoly (macroRe f) v))
  set FI : Vel 3 → ℝ := fun v =>
    maxwellian 1 0 1 v * (⟪a, v⟫ * (hydroPoly 0 1 i v * quadPoly (macroIm f) v))
  have hpt : ∀ᵐ v ∂(volume : Measure (Vel 3)), (macroBasis 0 1 i v : ℂ) *
      (transportOp n ⟨macroProjL2 f, macroProjL2_mem_transportOp_domain n f⟩ : Vel 3 → ℂ) v =
      (-(2 * Real.pi : ℝ) * I : ℂ) * ((FR v : ℂ) + (FI v : ℂ) * I) := by
    filter_upwards [coeFn_transportOp n ⟨macroProjL2 f, macroProjL2_mem_transportOp_domain n f⟩,
      coeFn_macroProjL2_quad f] with v h1 h2
    rw [h1, h2, transportSymbol]
    simp only [FR, FI, macroBasis]
    have hM := maxwellian_nonneg (u := (0 : Vel 3)) zero_le_one zero_le_one v
    have hs : (√(maxwellian 1 0 1 v) : ℂ) * (√(maxwellian 1 0 1 v) : ℂ) =
        (maxwellian 1 0 1 v : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM]
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ)) * I * (⟪a, v⟫ : ℂ) * (hydroPoly 0 1 i v : ℂ) *
      ((quadPoly (macroRe f) v : ℂ) + (quadPoly (macroIm f) v : ℂ) * I)) * hs
  have hR : Integrable FR := PolyGrowth.integrable_maxwellian_mul
    (((PolyGrowth.inner (PolyGrowth.const a) PolyGrowth.id)).mul
      ((polyGrowth_hydroPoly i).mul (by unfold quadPoly; poly_growth))) one_pos
  have hI : Integrable FI := PolyGrowth.integrable_maxwellian_mul
    (((PolyGrowth.inner (PolyGrowth.const a) PolyGrowth.id)).mul
      ((polyGrowth_hydroPoly i).mul (by unfold quadPoly; poly_growth))) one_pos
  rw [inner_macroBasisL2_left, integral_congr_ae hpt, integral_mul_ofReal_add _ hR hI]
  simp only [FR, FI, integral_macroTransportCoeff]

end L2

end KineticTheory.Boltzmann.AMSY
