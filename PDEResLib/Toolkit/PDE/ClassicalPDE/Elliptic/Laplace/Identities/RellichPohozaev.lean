import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Representation

/-!
# The Rellich–Pohozaev identity for harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's
Laplacian, `σ = μHE[n - 1]` the surface measure on spheres and `div V = tr (DV)` the divergence
of a vector field. For a harmonic function `u` we carry out the classical Rellich–Pohozaev
computation with the dilation multiplier `x · ∇u`.

## Main results

* `PDEResLib.Laplace.dilationField`: the vector field
  `F(y) = (2 ⟪∇u(y), y⟫ + (n − 2) u(y)) ∇u(y) − ‖∇u(y)‖² y`;
  `PDEResLib.Laplace.trace_fderiv_dilationField_eq_zero`: **the pointwise Rellich–Pohozaev
  identity** `div F = 0` wherever `u` is `C²` and `Δu = 0`; its coordinate form
  `Σᵢ ∂ᵢ{[2 ∇u·x + (n−2) u] ∂ᵢu − |∇u|² xᵢ} = 0` is
  `PDEResLib.Laplace.sum_fderiv_dilationField_coord_eq_zero`.
* `PDEResLib.Laplace.dilation_identity_ball` (and `dilation_identity_ball_unitRadial`):
  **Rellich's identity on a ball**
  `(n − 2) ∫_{B(0,r)} |∇u|² = r ∫_{∂B(0,r)} (|∇u|² − 2 u_r²) dσ`, `u_r = ⟪∇u, x/r⟫`.
* `PDEResLib.Laplace.hasDerivAt_scaled_energy_ball` (and
  `hasDerivAt_scaled_energy_ball_of_closedBall_subset`, `hasDerivAt_scaled_energy_ball_unitRadial`):
  **the monotonicity formula**
  `d/dr [ r^{2−n} ∫_{B(0,r)} |∇u|² ] = (2 / r^{n−2}) ∫_{∂B(0,r)} u_r² dσ` for `n ≥ 2`.

## Implementation notes

The pointwise identity uses the product rule `div (f V) = Df(V) + f div V`, `div ∇u = Δu`
(`PDEResLib.Laplace.laplacian_eq_trace_fderiv_gradient`) and the symmetry of the Hessian
(`ContDiffAt.isSymmSndFDerivAt`). The ball identity integrates it with the divergence theorem
(`HasCkBoundary.setIntegral_divergence_eq`) and Green's first identity on the ball, and the
monotonicity formula differentiates `ρ ↦ ∫_{B(0,ρ)} |∇u|²` by
`PDEResLib.Laplace.hasDerivAt_integral_ball`.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace Bornology
open scoped RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The Hessian and its symmetry -/

section Hessian

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `⟪D(∇u)(x) a, b⟫ = D²u(x)[a][b]`. -/
theorem inner_fderiv_gradient [CompleteSpace E] (u : E → ℝ) (x a b : E) :
    ⟪fderiv ℝ (gradient u) x a, b⟫ = fderiv ℝ (fderiv ℝ u) x a b := by
  have hgrad : gradient u = ⇑(toDual ℝ E).symm ∘ fderiv ℝ u := rfl
  rw [hgrad, LinearIsometryEquiv.comp_fderiv]
  exact toDual_symm_apply

/-- **Symmetry of the Hessian** of a `C²` function: `⟪D(∇u)(x) a, b⟫ = ⟪D(∇u)(x) b, a⟫`. -/
theorem inner_fderiv_gradient_symm [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (a b : E) :
    ⟪fderiv ℝ (gradient u) x a, b⟫ = ⟪fderiv ℝ (gradient u) x b, a⟫ := by
  rw [inner_fderiv_gradient, inner_fderiv_gradient]
  exact (hu.isSymmSndFDerivAt (by simp)).eq a b

end Hessian

/-! ### The dilation field -/

section Pointwise

omit [MeasurableSpace E] [BorelSpace E]

/-- The gradient field of a function `C²` on an open set is `C¹` there. -/
private theorem contDiffOn_gradient {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : ContDiffOn ℝ 1 (gradient u) O :=
  ((toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen (m := 1) hO (by norm_num)) :)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `div (f G) = Df(G) + f div G`. -/
private theorem trace_fderiv_smul [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {G : E → E} {x : E} (hf : DifferentiableAt ℝ f x)
    (hG : DifferentiableAt ℝ G x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ f y • G y) x : E →ₗ[ℝ] E) =
      fderiv ℝ f x (G x) + f x * LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) := by
  have hd : HasFDerivAt (fun y ↦ f y • G y) (f x • fderiv ℝ G x + (fderiv ℝ f x).smulRight (G x))
      x := hf.hasFDerivAt.smul hG.hasFDerivAt
  rw [hd.fderiv]
  have : ((f x • fderiv ℝ G x + (fderiv ℝ f x).smulRight (G x) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      f x • (fderiv ℝ G x : E →ₗ[ℝ] E) + (fderiv ℝ f x : E →ₗ[ℝ] ℝ).smulRight (G x) := by
    ext; simp
  rw [this, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, add_comm]
  rfl

/-- The **dilation field** of the Rellich–Pohozaev identity,
`F(y) = (2 ⟪∇u(y), y⟫ + (n − 2) u(y)) ∇u(y) − ‖∇u(y)‖² y`, `n = dim E`. -/
def dilationField (u : E → ℝ) (y : E) : E :=
  (2 * ⟪gradient u y, y⟫ + ((finrank ℝ E : ℝ) - 2) * u y) • gradient u y -
    ‖gradient u y‖ ^ 2 • y

/-- The dilation field of a `C²` function is `C¹`. -/
theorem contDiffOn_dilationField {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : ContDiffOn ℝ 1 (dilationField u) O := by
  have hG : ContDiffOn ℝ 1 (gradient u) O := contDiffOn_gradient hO hu
  have hA : ContDiffOn ℝ 1
      (fun y ↦ 2 * ⟪gradient u y, y⟫ + ((finrank ℝ E : ℝ) - 2) * u y) O :=
    (contDiffOn_const.mul (hG.inner ℝ contDiffOn_id)).add
      (contDiffOn_const.mul (hu.of_le (by norm_num)))
  exact (hA.smul hG).sub ((hG.norm_sq ℝ).smul contDiffOn_id)

/-- **The pointwise Rellich–Pohozaev identity**: for `u ∈ C²(O)` harmonic on the open set `O`,
`div F = tr (DF) = 0` on `O`, where `F = (2 ⟪∇u, y⟫ + (n − 2) u) ∇u − ‖∇u‖² y`. -/
theorem trace_fderiv_dilationField_eq_zero {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) {x : E} (hx : x ∈ O) :
    LinearMap.trace ℝ E (fderiv ℝ (dilationField u) x : E →ₗ[ℝ] E) = 0 := by
  set c : ℝ := (finrank ℝ E : ℝ) - 2 with hc
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hO.mem_nhds hx)
  have hdu : DifferentiableAt ℝ u x := hux.differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (gradient u) x :=
    ((contDiffOn_gradient hO hu).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
  have hid : DifferentiableAt ℝ (fun y : E ↦ y) x := differentiableAt_id
  have hI : DifferentiableAt ℝ (fun y ↦ ⟪gradient u y, y⟫) x := hG.inner ℝ hid
  have hA : DifferentiableAt ℝ (fun y ↦ 2 * ⟪gradient u y, y⟫ + c * u y) x :=
    (hI.const_mul 2).add (hdu.const_mul _)
  have hB : DifferentiableAt ℝ (fun y ↦ ‖gradient u y‖ ^ 2) x := hG.norm_sq ℝ
  have hAG : DifferentiableAt ℝ (fun y ↦ (2 * ⟪gradient u y, y⟫ + c * u y) • gradient u y) x :=
    hA.smul hG
  have hBx : DifferentiableAt ℝ (fun y ↦ ‖gradient u y‖ ^ 2 • y) x := hB.smul hid
  have hgr : ∀ v, fderiv ℝ u x v = ⟪gradient u x, v⟫ := fun v ↦ by
    rw [gradient, toDual_symm_apply]
  -- the divergence splits
  have h1 : LinearMap.trace ℝ E (fderiv ℝ (dilationField u) x : E →ₗ[ℝ] E) =
      (fderiv ℝ (fun y ↦ 2 * ⟪gradient u y, y⟫ + c * u y) x (gradient u x) +
          (2 * ⟪gradient u x, x⟫ + c * u x) * Δ u x) -
        (fderiv ℝ (fun y ↦ ‖gradient u y‖ ^ 2) x x + ‖gradient u x‖ ^ 2 * finrank ℝ E) := by
    have hfun : dilationField u = fun y ↦ (2 * ⟪gradient u y, y⟫ + c * u y) • gradient u y -
        ‖gradient u y‖ ^ 2 • y := rfl
    rw [hfun, fderiv_fun_sub hAG hBx, ContinuousLinearMap.toLinearMap_sub, map_sub,
      trace_fderiv_smul hA hG, trace_fderiv_smul hB hid, laplacian_eq_trace_fderiv_gradient,
      fderiv_fun_id]
    simp [LinearMap.trace_id]
  -- the derivative of `A = 2 ⟪∇u, y⟫ + (n − 2) u` in the direction `∇u(x)`
  have h2 : fderiv ℝ (fun y ↦ 2 * ⟪gradient u y, y⟫ + c * u y) x (gradient u x) =
      2 * (⟪gradient u x, gradient u x⟫ + ⟪fderiv ℝ (gradient u) x (gradient u x), x⟫) +
        c * ⟪gradient u x, gradient u x⟫ := by
    rw [fderiv_fun_add (hI.const_mul 2) (hdu.const_mul _), fderiv_const_mul hI,
      fderiv_const_mul hdu, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, fderiv_inner_apply ℝ hG hid, fderiv_fun_id, ContinuousLinearMap.id_apply, hgr]
  -- the derivative of `B = ‖∇u‖²` in the direction `x`
  have h3 : fderiv ℝ (fun y ↦ ‖gradient u y‖ ^ 2) x x =
      2 * ⟪gradient u x, fderiv ℝ (gradient u) x x⟫ := by
    rw [hG.hasFDerivAt.norm_sq.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hsymm : ⟪fderiv ℝ (gradient u) x (gradient u x), x⟫ =
      ⟪gradient u x, fderiv ℝ (gradient u) x x⟫ := by
    rw [inner_fderiv_gradient_symm hux, real_inner_comm]
  rw [h1, h2, h3, hharm x hx, hsymm, real_inner_self_eq_norm_sq, hc]
  ring

/-- Components of the dilation field:
`⟪F(y), w⟫ = (2 ⟪∇u(y), y⟫ + (n − 2) u(y)) ⟪∇u(y), w⟫ − ‖∇u(y)‖² ⟪y, w⟫`. -/
theorem inner_dilationField (u : E → ℝ) (y w : E) :
    ⟪dilationField u y, w⟫ =
      (2 * ⟪gradient u y, y⟫ + ((finrank ℝ E : ℝ) - 2) * u y) * ⟪gradient u y, w⟫ -
        ‖gradient u y‖ ^ 2 * ⟪y, w⟫ := by
  rw [dilationField, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

/-- **The pointwise Rellich–Pohozaev identity in coordinates**: for `u ∈ C²(O)` harmonic on the
open set `O`, at every `x ∈ O`,
`Σᵢ ∂_{xᵢ}{[2 ∇u·x + (n − 2) u] u_{xᵢ} − |∇u|² xᵢ} = 0`,
with `u_{xᵢ} = ⟪∇u, eᵢ⟫` and `xᵢ = ⟪x, eᵢ⟫` in the standard orthonormal basis `eᵢ`. -/
theorem sum_fderiv_dilationField_coord_eq_zero {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0) {x : E} (hx : x ∈ O) :
    ∑ i, fderiv ℝ (fun y ↦
        (2 * ⟪gradient u y, y⟫ + ((finrank ℝ E : ℝ) - 2) * u y) *
            ⟪gradient u y, stdOrthonormalBasis ℝ E i⟫ -
          ‖gradient u y‖ ^ 2 * ⟪y, stdOrthonormalBasis ℝ E i⟫) x
        (stdOrthonormalBasis ℝ E i) = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hF : DifferentiableAt ℝ (dilationField u) x :=
    ((contDiffOn_dilationField hO hu).contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
  have h := trace_fderiv_dilationField_eq_zero hO hu hharm hx
  rw [LinearMap.trace_eq_sum_inner _ b] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (2 * ⟪gradient u y, y⟫ + ((finrank ℝ E : ℝ) - 2) * u y) *
      ⟪gradient u y, b i⟫ - ‖gradient u y‖ ^ 2 * ⟪y, b i⟫) =
      fun y ↦ ⟪dilationField u y, b i⟫ := funext fun y ↦ (inner_dilationField u y (b i)).symm
  rw [hfun, fderiv_inner_apply ℝ hF (differentiableAt_const (b i))]
  simp only [fderiv_fun_const, _root_.zero_apply, inner_zero_right,
    zero_add]
  rw [real_inner_comm]
  rfl

end Pointwise

/-! ### Rellich's identity on a ball -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the sphere `‖x‖ = r`, the flux density of the dilation field is
`2 r u_r² + (n − 2) u u_r − r ‖∇u‖²`, with `u_r = ⟪∇u, x/r⟫`. -/
theorem inner_dilationField_normal [FiniteDimensional ℝ E] {u : E → ℝ} {r : ℝ} (hr : r ≠ 0)
    {x : E} (hx : x ∈ sphere (0 : E) r) :
    ⟪dilationField u x, r⁻¹ • x⟫ =
      2 * r * ⟪gradient u x, r⁻¹ • x⟫ ^ 2 +
        ((finrank ℝ E : ℝ) - 2) * u x * ⟪gradient u x, r⁻¹ • x⟫ - r * ‖gradient u x‖ ^ 2 := by
  have hxn : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
  have hxx : ⟪x, r⁻¹ • x⟫ = r := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hxn]
    field_simp
  have hGx : ⟪gradient u x, x⟫ = r * ⟪gradient u x, r⁻¹ • x⟫ := by
    rw [real_inner_smul_right]
    field_simp
  rw [inner_dilationField, hxx, hGx]
  ring

/-- Auxiliary: `(n − 2) ∫_{B(0,r)} ‖∇u‖² = r ∫_{∂B(0,r)} ‖∇u‖² dσ − 2 r ∫_{∂B(0,r)} u_r² dσ`. -/
theorem dilation_identity_ball_split {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, Δ u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : closedBall (0 : E) r ⊆ U) :
    ((finrank ℝ E : ℝ) - 2) * ∫ x in ball (0 : E) r, ‖gradient u x‖ ^ 2 =
      r * (∫ x in sphere (0 : E) r, ‖gradient u x‖ ^ 2 ∂μHE[finrank ℝ E - 1]) -
        2 * r * ∫ x in sphere (0 : E) r, ⟪gradient u x, r⁻¹ • x⟫ ^ 2 ∂μHE[finrank ℝ E - 1] := by
  set c : ℝ := (finrank ℝ E : ℝ) - 2 with hc_def
  set σ : Measure E := μHE[finrank ℝ E - 1] with hσ
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (gradient u) U := contDiffOn_gradient hU hu
  have hS : sphere (0 : E) r ⊆ U := sphere_subset_closedBall.trans hU'
  have hcl : closure (ball (0 : E) r) ⊆ U := by rwa [closure_ball 0 hr.ne']
  have hB := hasCkBoundary_ball (0 : E) r 1
  -- continuity of the integrands on the sphere
  have hGc : ContinuousOn (gradient u) (sphere (0 : E) r) := hG.continuousOn.mono hS
  have huc : ContinuousOn u (sphere (0 : E) r) := hu1.continuousOn.mono hS
  have hur : ContinuousOn (fun x ↦ ⟪gradient u x, r⁻¹ • x⟫) (sphere (0 : E) r) :=
    hGc.inner (continuous_const_smul _).continuousOn
  have hi1 : IntegrableOn (fun x ↦ ⟪gradient u x, r⁻¹ • x⟫ ^ 2) (sphere (0 : E) r) σ :=
    integrableOn_sphere_of_continuousOn 0 hr (hur.pow 2)
  have hi2 : IntegrableOn (fun x ↦ u x * ⟪gradient u x, r⁻¹ • x⟫) (sphere (0 : E) r) σ :=
    integrableOn_sphere_of_continuousOn 0 hr (huc.mul hur)
  have hi3 : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (sphere (0 : E) r) σ :=
    integrableOn_sphere_of_continuousOn 0 hr (hGc.norm.pow 2)
  -- the divergence theorem for the dilation field
  have hdiv := hB.setIntegral_divergence_eq isBounded_ball hU hcl (contDiffOn_dilationField hU hu)
  rw [boundaryMeasure_ball 0 hr.ne'] at hdiv
  have hlhs : ∫ x in ball (0 : E) r,
      LinearMap.trace ℝ E (fderiv ℝ (dilationField u) x : E →ₗ[ℝ] E) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      trace_fderiv_dilationField_eq_zero hU hu hharm (hU' (ball_subset_closedBall hx))
  have hrhs : ∫ x in sphere (0 : E) r, ⟪dilationField u x, outwardNormal (ball (0 : E) r) x⟫ ∂σ =
      ∫ x in sphere (0 : E) r, (2 * r * ⟪gradient u x, r⁻¹ • x⟫ ^ 2 +
        c * (u x * ⟪gradient u x, r⁻¹ • x⟫) - r * ‖gradient u x‖ ^ 2) ∂σ := by
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    simp only [outwardNormal_ball hr hx, sub_zero]
    rw [inner_dilationField_normal hr.ne' hx]
    ring
  have h12 : IntegrableOn (fun x ↦ 2 * r * ⟪gradient u x, r⁻¹ • x⟫ ^ 2 +
      c * (u x * ⟪gradient u x, r⁻¹ • x⟫)) (sphere (0 : E) r) σ :=
    (hi1.const_mul _).add (hi2.const_mul _)
  have hsplit : ∫ x in sphere (0 : E) r, (2 * r * ⟪gradient u x, r⁻¹ • x⟫ ^ 2 +
        c * (u x * ⟪gradient u x, r⁻¹ • x⟫) - r * ‖gradient u x‖ ^ 2) ∂σ =
      2 * r * (∫ x in sphere (0 : E) r, ⟪gradient u x, r⁻¹ • x⟫ ^ 2 ∂σ) +
        c * (∫ x in sphere (0 : E) r, u x * ⟪gradient u x, r⁻¹ • x⟫ ∂σ) -
          r * ∫ x in sphere (0 : E) r, ‖gradient u x‖ ^ 2 ∂σ := by
    rw [integral_sub h12 (hi3.const_mul _), integral_add (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  -- Green's first identity: `∫_B ‖∇u‖² = ∫_S u u_r`
  have hgreen := hB.setIntegral_mul_laplacian_add_inner_gradient_eq isBounded_ball hU hcl hu1 hu
  rw [boundaryMeasure_ball 0 hr.ne'] at hgreen
  have hgreen' : ∫ x in ball (0 : E) r, ‖gradient u x‖ ^ 2 =
      ∫ x in sphere (0 : E) r, u x * ⟪gradient u x, r⁻¹ • x⟫ ∂σ := by
    have hl : ∫ x in ball (0 : E) r, (u x * Δ u x + ⟪gradient u x, gradient u x⟫) =
        ∫ x in ball (0 : E) r, ‖gradient u x‖ ^ 2 := by
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
      rw [hharm x (hU' (ball_subset_closedBall hx)), mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
    rw [← hl, hgreen]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    simp only [outwardNormal_ball hr hx, sub_zero]
  rw [hlhs, hrhs, hsplit, ← hgreen'] at hdiv
  linarith

/-- **Rellich's identity on a ball**: for `u ∈ C²(U)` harmonic on the open set `U ⊇ B̄(0,r)`,
`(n − 2) ∫_{B(0,r)} |∇u|² = r ∫_{∂B(0,r)} (|∇u|² − 2 u_r²) dσ`, `u_r = ⟪∇u, x/r⟫`. -/
theorem dilation_identity_ball {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, Δ u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : closedBall (0 : E) r ⊆ U) :
    ((finrank ℝ E : ℝ) - 2) * ∫ x in ball (0 : E) r, ‖gradient u x‖ ^ 2 =
      r * ∫ x in sphere (0 : E) r,
        (‖gradient u x‖ ^ 2 - 2 * ⟪gradient u x, r⁻¹ • x⟫ ^ 2) ∂μHE[finrank ℝ E - 1] := by
  have hS : sphere (0 : E) r ⊆ U := sphere_subset_closedBall.trans hU'
  have hGc : ContinuousOn (gradient u) (sphere (0 : E) r) :=
    (contDiffOn_gradient hU hu).continuousOn.mono hS
  have hur : ContinuousOn (fun x ↦ ⟪gradient u x, r⁻¹ • x⟫) (sphere (0 : E) r) :=
    hGc.inner (continuous_const_smul _).continuousOn
  have hi1 : IntegrableOn (fun x ↦ ⟪gradient u x, r⁻¹ • x⟫ ^ 2) (sphere (0 : E) r)
      μHE[finrank ℝ E - 1] := integrableOn_sphere_of_continuousOn 0 hr (hur.pow 2)
  have hi3 : IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (sphere (0 : E) r)
      μHE[finrank ℝ E - 1] := integrableOn_sphere_of_continuousOn 0 hr (hGc.norm.pow 2)
  rw [dilation_identity_ball_split hU hu hharm hr hU', integral_sub hi3 (hi1.const_mul 2),
    integral_const_mul]
  ring

/-- **Rellich's identity on a ball**, with the radial derivative written as
`u_r = ⟪∇u, x/|x|⟫` (the form `∇u · x/|x|`). -/
theorem dilation_identity_ball_unitRadial {U : Set E} (hU : IsOpen U) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, Δ u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : closedBall (0 : E) r ⊆ U) :
    ((finrank ℝ E : ℝ) - 2) * ∫ x in ball (0 : E) r, ‖gradient u x‖ ^ 2 =
      r * ∫ x in sphere (0 : E) r,
        (‖gradient u x‖ ^ 2 - 2 * ⟪gradient u x, ‖x‖⁻¹ • x⟫ ^ 2) ∂μHE[finrank ℝ E - 1] := by
  rw [dilation_identity_ball hU hu hharm hr hU']
  congr 1
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm.mp hx]

/-! ### The monotonicity formula -/

/-- **Monotonicity formula** (Rellich–Pohozaev): for `n = dim E ≥ 2`, `u ∈ C²(U)` harmonic on
`U ⊇ B̄(0,R)` and `0 < r < R`, with `a(ρ) = ρ^{2−n} ∫_{B(0,ρ)} |∇u|²`,
`a'(r) = (2 / r^{n−2}) ∫_{∂B(0,r)} u_r² dσ`, `u_r = ⟪∇u, x/r⟫`. -/
theorem hasDerivAt_scaled_energy_ball (hn : 2 ≤ finrank ℝ E) {U : Set E} (hU : IsOpen U)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, Δ u x = 0) {R : ℝ}
    (hU' : closedBall (0 : E) R ⊆ U) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ ↦ (ρ ^ (finrank ℝ E - 2))⁻¹ * ∫ x in ball (0 : E) ρ, ‖gradient u x‖ ^ 2)
      (2 / r ^ (finrank ℝ E - 2) *
        ∫ x in sphere (0 : E) r, ⟪gradient u x, r⁻¹ • x⟫ ^ 2 ∂μHE[finrank ℝ E - 1]) r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hh : ContinuousOn (fun x ↦ ‖gradient u x‖ ^ 2) (closedBall (0 : E) R) :=
    ((contDiffOn_gradient hU hu).continuousOn.norm.pow 2).mono hU'
  have hE := hasDerivAt_integral_ball hh hr hrR
  have hsplit := dilation_identity_ball_split hU hu hharm hr
    ((closedBall_subset_closedBall hrR.le).trans hU')
  set S₁ := ∫ x in sphere (0 : E) r, ‖gradient u x‖ ^ 2 ∂μHE[finrank ℝ E - 1] with hS₁
  set S₂ := ∫ x in sphere (0 : E) r, ⟪gradient u x, r⁻¹ • x⟫ ^ 2 ∂μHE[finrank ℝ E - 1] with hS₂
  set I := ∫ x in ball (0 : E) r, ‖gradient u x‖ ^ 2 with hI
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 2 := ⟨finrank ℝ E - 2, by omega⟩
  have hk' : finrank ℝ E - 2 = k := by omega
  have hkR : (finrank ℝ E : ℝ) - 2 = k := by rw [hk]; push_cast; ring
  rw [hk']
  rw [hkR] at hsplit
  have hpow : HasDerivAt (fun ρ : ℝ ↦ (ρ ^ k)⁻¹) (-((k : ℝ) * r ^ (k - 1)) / (r ^ k) ^ 2) r :=
    (hasDerivAt_pow k r).inv (pow_ne_zero _ hr.ne')
  refine (hpow.mul hE).congr_deriv ?_
  rcases k with _ | k
  · -- `n = 2`: `S₁ = 2 S₂`
    simp only [CharP.cast_eq_zero, zero_mul] at hsplit
    have hS : S₁ = 2 * S₂ := by
      have h0 : r * (S₁ - 2 * S₂) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hr.ne'
      · linarith
    simp [hS]
  · -- `n ≥ 3`
    simp only [Nat.add_sub_cancel]
    push_cast at hsplit ⊢
    have hrk : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    have hrk' : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    linear_combination (-(r ^ k)) * hsplit

/-- **Monotonicity formula** on a single closed ball: for `n = dim E ≥ 2` and `u ∈ C²(U)`
harmonic on the open set `U ⊇ B̄(0,r)`, `r > 0`, `a(ρ) = ρ^{2−n} ∫_{B(0,ρ)} |∇u|²` has derivative
`a'(r) = (2 / r^{n−2}) ∫_{∂B(0,r)} u_r² dσ`, `u_r = ⟪∇u, x/r⟫` (the larger ball
`B̄(0,R) ⊆ U`, `R > r`, of `hasDerivAt_scaled_energy_ball` is produced from the openness of
`U`). -/
theorem hasDerivAt_scaled_energy_ball_of_closedBall_subset (hn : 2 ≤ finrank ℝ E) {U : Set E}
    (hU : IsOpen U) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, Δ u x = 0) {r : ℝ}
    (hr : 0 < r) (hU' : closedBall (0 : E) r ⊆ U) :
    HasDerivAt (fun ρ ↦ (ρ ^ (finrank ℝ E - 2))⁻¹ * ∫ x in ball (0 : E) ρ, ‖gradient u x‖ ^ 2)
      (2 / r ^ (finrank ℝ E - 2) *
        ∫ x in sphere (0 : E) r, ⟪gradient u x, r⁻¹ • x⟫ ^ 2 ∂μHE[finrank ℝ E - 1]) r := by
  obtain ⟨R, hrR, hUR⟩ := exists_closedBall_subset hU hr.le hU'
  exact hasDerivAt_scaled_energy_ball hn hU hu hharm hUR hr hrR

/-- **Monotonicity formula** on a single closed ball, with `u_r = ⟪∇u, x/|x|⟫`. -/
theorem hasDerivAt_scaled_energy_ball_unitRadial (hn : 2 ≤ finrank ℝ E) {U : Set E}
    (hU : IsOpen U) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, Δ u x = 0) {r : ℝ}
    (hr : 0 < r) (hU' : closedBall (0 : E) r ⊆ U) :
    HasDerivAt (fun ρ ↦ (ρ ^ (finrank ℝ E - 2))⁻¹ * ∫ x in ball (0 : E) ρ, ‖gradient u x‖ ^ 2)
      (2 / r ^ (finrank ℝ E - 2) *
        ∫ x in sphere (0 : E) r, ⟪gradient u x, ‖x‖⁻¹ • x⟫ ^ 2 ∂μHE[finrank ℝ E - 1]) r := by
  refine (hasDerivAt_scaled_energy_ball_of_closedBall_subset hn hU hu hharm hr hU').congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm.mp hx]

end PDEResLib.Laplace
