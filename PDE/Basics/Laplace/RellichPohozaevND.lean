import PDE.Basics.Laplace.MeanValuePropertyND
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Rellich–Pohozaev identity for harmonic functions on balls

On the divergence-theorem model space `EN m = ℝᵐ × ℝ` (Euclidean `ℝⁿ`, `n = m + 1 ≥ 2`) we
carry out the classical Rellich–Pohozaev computation for a harmonic function `u`.

* `pohozaevField u y = (2 ⟪∇u(y), y⟫ + (n − 2) u(y)) ∇u(y) − ‖∇u(y)‖² y`, and
  `div_pohozaevField_eq_zero`: **the pointwise identity**
  `Σᵢ ∂ᵢ{[2 ∇u·x + (n−2) u] ∂ᵢu − |∇u|² xᵢ} = 0` at every point where `u` is `C²` and `Δu = 0`
  (uses the symmetry of the Hessian, `ContDiffAt.isSymmSndFDerivAt`); its coordinate form
  `Σᵢ ∂_{xᵢ} Fᵢ = 0` is `sum_fderiv_pohozaevField_coord_eq_zero` (via `div_eq_sum_fderiv_inner`);
* `pohozaev_ball`: integrating over `B(0,r)` (divergence theorem on the ball and Green's first
  identity) gives **Rellich's identity**
  `(n − 2) ∫_{B(0,r)} |∇u|² = r ∫_{∂B(0,r)} (|∇u|² − 2 u_r²) dS`, `u_r = ∇u · x/|x|`;
* `hasDerivAt_integral_ball`: `d/dr ∫_{B(0,r)} h = ∫_{∂B(0,r)} h dS` for `h ∈ C¹`
  (polar coordinates + fundamental theorem of calculus);
* `hasDerivAt_pohozaev_ratio` (and `hasDerivAt_pohozaev_ratio_of_closedBall_subset`,
  `hasDerivAt_pohozaev_ratio_unitRadial` on a single closed ball, `u_r = ⟪∇u, x/|x|⟫`):
  **the monotonicity formula**
  `d/dr [ r^{2−n} ∫_{B(0,r)} |∇u|² ] = (2 / r^{n−2}) ∫_{∂B(0,r)} u_r² dS`.

Notation: `laplacian = div ∘ gradient` is the Laplacian of `GeneralizedDivergenceStandalone`
(equal to Mathlib's `Δ`), `μHE[m]` the surface measure on spheres.
-/

namespace GeneralizedDivergenceStandalone

namespace PohozaevND

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The Hessian and its symmetry -/

/-- `⟪D(∇u)(x) a, b⟫ = D²u(x)[a][b]`. -/
theorem inner_fderiv_gradient (u : EN m → ℝ) (x a b : EN m) :
    ⟪fderiv ℝ (fun y => gradient u y) x a, b⟫ = fderiv ℝ (fderiv ℝ u) x a b := by
  have hgrad : (fun y => gradient u y) = ⇑(toDual ℝ (EN m)).symm ∘ fderiv ℝ u := rfl
  rw [hgrad, LinearIsometryEquiv.comp_fderiv]
  exact toDual_symm_apply

/-- **Symmetry of the Hessian** of a `C²` function: `⟪D(∇u)(x) a, b⟫ = ⟪D(∇u)(x) b, a⟫`. -/
theorem inner_fderiv_gradient_symm {u : EN m → ℝ} {x : EN m} (hu : ContDiffAt ℝ 2 u x)
    (a b : EN m) :
    ⟪fderiv ℝ (fun y => gradient u y) x a, b⟫ = ⟪fderiv ℝ (fun y => gradient u y) x b, a⟫ := by
  rw [inner_fderiv_gradient, inner_fderiv_gradient]
  exact (hu.isSymmSndFDerivAt (by simp)).eq a b

/-! ### Linearity of the divergence and the divergence of the identity field -/

/-- `div (F − G) = div F − div G` at points of differentiability. -/
theorem div_sub {F G : EN m → EN m} {x : EN m} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    div (fun y => F y - G y) x = div F x - div G x := by
  unfold div
  rw [fderiv_fun_sub hF hG]
  simp only [ContinuousLinearMap.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

/-- `div (y ↦ y) = n = m + 1`. -/
theorem div_id (x : EN m) : div (fun y : EN m => y) x = (m : ℝ) + 1 := by
  have h := MeanValueND.div_sub_const (0 : EN m) x
  simpa using h

/-! ### The Pohozaev vector field -/

/-- The Rellich–Pohozaev vector field
`F(y) = (2 ⟪∇u(y), y⟫ + (n − 2) u(y)) ∇u(y) − ‖∇u(y)‖² y`, `n = m + 1`. -/
noncomputable def pohozaevField (u : EN m → ℝ) (y : EN m) : EN m :=
  (2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) • gradient u y - ‖gradient u y‖ ^ 2 • y

/-- The Pohozaev field of a `C²` function is `C¹`. -/
theorem contDiffOn_pohozaevField {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) : ContDiffOn ℝ 1 (pohozaevField u) O := by
  have hG : ContDiffOn ℝ 1 (fun y => gradient u y) O := contDiffOn_gradient hO hu
  have hu1 : ContDiffOn ℝ 1 u O := hu.of_le (by norm_num)
  have hA : ContDiffOn ℝ 1 (fun y => 2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) O :=
    (contDiffOn_const.mul (hG.inner ℝ contDiffOn_id)).add (contDiffOn_const.mul hu1)
  have hB : ContDiffOn ℝ 1 (fun y => ‖gradient u y‖ ^ 2) O := hG.norm_sq ℝ
  exact (hA.smul hG).sub (hB.smul contDiffOn_id)

/-- **The pointwise Rellich–Pohozaev identity**: for `u ∈ C²(O)` harmonic on the open set `O`,
`div F = 0` on `O`, where `F = (2 ⟪∇u, y⟫ + (n − 2) u) ∇u − ‖∇u‖² y`. -/
theorem div_pohozaevField_eq_zero {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) {x : EN m} (hx : x ∈ O) :
    div (pohozaevField u) x = 0 := by
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hO.mem_nhds hx)
  have hdu : DifferentiableAt ℝ u x :=
    differentiableAt_of_contDiffOn hO (hu.of_le (by norm_num)) hx
  have hG : DifferentiableAt ℝ (fun y => gradient u y) x :=
    differentiableAt_of_contDiffOn' hO (contDiffOn_gradient hO hu) hx
  have hI : DifferentiableAt ℝ (fun y => ⟪gradient u y, y⟫) x := hG.inner ℝ differentiableAt_id
  have hA : DifferentiableAt ℝ (fun y => 2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) x :=
    (hI.const_mul 2).add (hdu.const_mul _)
  have hB : DifferentiableAt ℝ (fun y => ‖gradient u y‖ ^ 2) x := hG.norm_sq ℝ
  have hAG : DifferentiableAt ℝ
      (fun y => (2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) • gradient u y) x := hA.smul hG
  have hid : DifferentiableAt ℝ (fun y : EN m => y) x := differentiableAt_id
  have hBx : DifferentiableAt ℝ (fun y => ‖gradient u y‖ ^ 2 • y) x := hB.smul hid
  -- the divergence splits
  have h1 : div (pohozaevField u) x
      = (⟪gradient (fun y => 2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) x, gradient u x⟫
          + (2 * ⟪gradient u x, x⟫ + ((m : ℝ) + 1 - 2) * u x) * laplacian u x)
        - (⟪gradient (fun y => ‖gradient u y‖ ^ 2) x, x⟫ + ‖gradient u x‖ ^ 2 * ((m : ℝ) + 1)) := by
    unfold pohozaevField
    rw [div_sub hAG hBx, div_smul_eq hA hG, div_smul_eq hB hid, div_id]
    rfl
  -- the derivative of `A = 2 ⟪∇u, y⟫ + (n − 2) u` in the direction `∇u(x)`
  have h2 : ⟪gradient (fun y => 2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) x, gradient u x⟫
      = 2 * (⟪gradient u x, gradient u x⟫
          + ⟪fderiv ℝ (fun y => gradient u y) x (gradient u x), x⟫)
        + ((m : ℝ) + 1 - 2) * ⟪gradient u x, gradient u x⟫ := by
    rw [inner_gradient_apply, fderiv_fun_add (hI.const_mul 2) (hdu.const_mul _),
      fderiv_const_mul hI, fderiv_const_mul hdu, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_inner_apply ℝ hG hid, fderiv_fun_id, ContinuousLinearMap.id_apply,
      ← inner_gradient_apply]
  -- the derivative of `B = ‖∇u‖²` in the direction `x`
  have h3 : ⟪gradient (fun y => ‖gradient u y‖ ^ 2) x, x⟫
      = 2 * ⟪gradient u x, fderiv ℝ (fun y => gradient u y) x x⟫ := by
    rw [inner_gradient_apply, hG.hasFDerivAt.norm_sq.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat]
  have hsymm : ⟪fderiv ℝ (fun y => gradient u y) x (gradient u x), x⟫
      = ⟪gradient u x, fderiv ℝ (fun y => gradient u y) x x⟫ := by
    rw [inner_fderiv_gradient_symm hux, real_inner_comm]
  rw [h1, h2, h3, hharm x hx, hsymm, real_inner_self_eq_norm_sq]
  ring

/-! ### Rellich's identity on a ball -/

/-- On the sphere `‖x‖ = r`, the flux density of the Pohozaev field is
`2 r u_r² + (n − 2) u u_r − r ‖∇u‖²`, with `u_r = ⟪∇u, x/r⟫`. -/
theorem inner_pohozaevField_normal {u : EN m → ℝ} {r : ℝ} (hr : 0 < r) {x : EN m}
    (hx : x ∈ Metric.sphere (0 : EN m) r) :
    ⟪pohozaevField u x, (1 / r) • x⟫
      = 2 * r * ⟪gradient u x, (1 / r) • x⟫ ^ 2
        + ((m : ℝ) + 1 - 2) * u x * ⟪gradient u x, (1 / r) • x⟫
        - r * ‖gradient u x‖ ^ 2 := by
  have hxn : ‖x‖ = r := by simpa using hx
  have hxx : ⟪x, (1 / r) • x⟫ = r := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hxn]
    field_simp
  have hGx : ⟪gradient u x, x⟫ = r * ⟪gradient u x, (1 / r) • x⟫ := by
    rw [real_inner_smul_right]
    field_simp
  unfold pohozaevField
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hxx, hGx]
  ring

/-- Auxiliary: `(n − 2) ∫_{B(0,r)} ‖∇u‖² = r ∫_{∂B(0,r)} ‖∇u‖² − 2 r ∫_{∂B(0,r)} u_r²`. -/
theorem pohozaev_ball_split (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    ((m : ℝ) + 1 - 2) * ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2
      = r * (∫ x in Metric.sphere (0 : EN m) r, ‖gradient u x‖ ^ 2 ∂μHE[m])
        - 2 * r * ∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, (1 / r) • x⟫ ^ 2 ∂μHE[m] := by
  set c : ℝ := (m : ℝ) + 1 - 2 with hc_def
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun y => gradient u y) U := contDiffOn_gradient hU hu
  have hS : Metric.sphere (0 : EN m) r ⊆ U := Metric.sphere_subset_closedBall.trans hU'
  -- continuity of the integrands on the sphere
  have hGc : ContinuousOn (fun y => gradient u y) (Metric.sphere (0 : EN m) r) :=
    hG.continuousOn.mono hS
  have huc : ContinuousOn u (Metric.sphere (0 : EN m) r) := hu1.continuousOn.mono hS
  have hν : Continuous (fun x : EN m => (1 / r) • x) := by fun_prop
  have hur : ContinuousOn (fun x => ⟪gradient u x, (1 / r) • x⟫) (Metric.sphere (0 : EN m) r) :=
    hGc.inner hν.continuousOn
  have hi1 : IntegrableOn (fun x => ⟪gradient u x, (1 / r) • x⟫ ^ 2)
      (Metric.sphere (0 : EN m) r) μHE[m] :=
    MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr (hur.pow 2)
  have hi2 : IntegrableOn (fun x => u x * ⟪gradient u x, (1 / r) • x⟫)
      (Metric.sphere (0 : EN m) r) μHE[m] :=
    MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr (huc.mul hur)
  have hi3 : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) (Metric.sphere (0 : EN m) r) μHE[m] :=
    MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr (hGc.norm.pow 2)
  -- the divergence theorem for the Pohozaev field
  have hdiv := BallND.divergence_theorem_ball_vector_field hm (0 : EN m) hr hU hU'
    (contDiffOn_pohozaevField hU hu)
  have hlhs : ∫ x in Metric.ball (0 : EN m) r, div (pohozaevField u) x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      div_pohozaevField_eq_zero hU hu hharm (hU' (Metric.ball_subset_closedBall hx))
  have hrhs : ∫ x in Metric.sphere (0 : EN m) r, ⟪pohozaevField u x, (1 / r) • (x - 0)⟫ ∂μHE[m]
      = ∫ x in Metric.sphere (0 : EN m) r,
          (2 * r * ⟪gradient u x, (1 / r) • x⟫ ^ 2 + c * (u x * ⟪gradient u x, (1 / r) • x⟫)
            - r * ‖gradient u x‖ ^ 2) ∂μHE[m] := by
    refine setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 r) fun x hx => ?_
    simp only [sub_zero]
    rw [inner_pohozaevField_normal hr hx]
    ring
  have h12 : IntegrableOn (fun x => 2 * r * ⟪gradient u x, (1 / r) • x⟫ ^ 2
      + c * (u x * ⟪gradient u x, (1 / r) • x⟫)) (Metric.sphere (0 : EN m) r) μHE[m] :=
    (hi1.const_mul _).add (hi2.const_mul _)
  have hsplit : ∫ x in Metric.sphere (0 : EN m) r,
      (2 * r * ⟪gradient u x, (1 / r) • x⟫ ^ 2 + c * (u x * ⟪gradient u x, (1 / r) • x⟫)
        - r * ‖gradient u x‖ ^ 2) ∂μHE[m]
      = 2 * r * (∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, (1 / r) • x⟫ ^ 2 ∂μHE[m])
        + c * (∫ x in Metric.sphere (0 : EN m) r, u x * ⟪gradient u x, (1 / r) • x⟫ ∂μHE[m])
        - r * ∫ x in Metric.sphere (0 : EN m) r, ‖gradient u x‖ ^ 2 ∂μHE[m] := by
    rw [integral_sub h12 (hi3.const_mul _), integral_add (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  -- Green's first identity: `∫_B ‖∇u‖² = ∫_S u u_r`
  have hgreen := BallND.green_first_identity_ball hm (0 : EN m) hr hU hU' hu1 hu
  have hgreen' : ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2
      = ∫ x in Metric.sphere (0 : EN m) r, u x * ⟪gradient u x, (1 / r) • x⟫ ∂μHE[m] := by
    have hl : ∫ x in Metric.ball (0 : EN m) r, (u x * laplacian u x + ⟪gradient u x, gradient u x⟫)
        = ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2 := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
      show u x * laplacian u x + ⟪gradient u x, gradient u x⟫ = ‖gradient u x‖ ^ 2
      rw [hharm x (hU' (Metric.ball_subset_closedBall hx)), mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
    rw [← hl, hgreen]
    simp only [sub_zero]
  rw [hlhs, hrhs, hsplit, ← hgreen'] at hdiv
  linarith

/-- **Rellich's identity on a ball** (Pohozaev): for `u ∈ C²(U)` harmonic on the open set
`U ⊇ B̄(0,r)`,
`(n − 2) ∫_{B(0,r)} |∇u|² = r ∫_{∂B(0,r)} (|∇u|² − 2 u_r²) dS`, `u_r = ⟪∇u, x/r⟫`. -/
theorem pohozaev_ball (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    ((m : ℝ) + 1 - 2) * ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2
      = r * ∫ x in Metric.sphere (0 : EN m) r,
          (‖gradient u x‖ ^ 2 - 2 * ⟪gradient u x, (1 / r) • x⟫ ^ 2) ∂μHE[m] := by
  have hS : Metric.sphere (0 : EN m) r ⊆ U := Metric.sphere_subset_closedBall.trans hU'
  have hGc : ContinuousOn (fun y => gradient u y) (Metric.sphere (0 : EN m) r) :=
    (contDiffOn_gradient hU hu).continuousOn.mono hS
  have hν : Continuous (fun x : EN m => (1 / r) • x) := by fun_prop
  have hur : ContinuousOn (fun x => ⟪gradient u x, (1 / r) • x⟫) (Metric.sphere (0 : EN m) r) :=
    hGc.inner hν.continuousOn
  have hi1 : IntegrableOn (fun x => ⟪gradient u x, (1 / r) • x⟫ ^ 2)
      (Metric.sphere (0 : EN m) r) μHE[m] :=
    MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr (hur.pow 2)
  have hi3 : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) (Metric.sphere (0 : EN m) r) μHE[m] :=
    MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr (hGc.norm.pow 2)
  rw [pohozaev_ball_split hm hU hu hharm hr hU', integral_sub hi3 (hi1.const_mul 2),
    integral_const_mul]
  ring

/-! ### Differentiating integrals over expanding balls -/

/-- **Differentiation of ball integrals**: for `h ∈ C¹(O)` with `B̄(0,R) ⊆ O` and `0 < r < R`,
`d/dρ ∫_{B(0,ρ)} h |_{ρ=r} = ∫_{∂B(0,r)} h dS`. -/
theorem hasDerivAt_integral_ball (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {R : ℝ}
    (hO' : Metric.closedBall (0 : EN m) R ⊆ O) {h : EN m → ℝ} (hh : ContDiffOn ℝ 1 h O)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ => ∫ x in Metric.ball (0 : EN m) ρ, h x)
      (∫ x in Metric.sphere (0 : EN m) r, h x ∂μHE[m]) r := by
  set ψ := MeanValueND.sphericalMean h (0 : EN m) with hψ_def
  set g : ℝ → ℝ := fun ρ => ρ ^ m * ψ ρ with hg_def
  set R' : ℝ := (r + R) / 2 with hR'_def
  have hrR' : r < R' := by rw [hR'_def]; linarith
  have hR'R : R' < R := by rw [hR'_def]; linarith
  have hR'0 : 0 < R' := by linarith
  -- `g` is continuous on `[0, R']`
  have hψc : ContinuousOn ψ (Icc 0 R') :=
    MeanValueND.continuousOn_sphericalMean hm hO hO' hh le_rfl hR'R
  have hgc : ContinuousOn g (Icc 0 R') := (continuousOn_pow m).mul hψc
  -- the sphere integral equals `g`
  have hg_eq : ∀ ρ : ℝ, 0 < ρ → ∫ x in Metric.sphere (0 : EN m) ρ, h x ∂μHE[m] = g ρ :=
    fun ρ hρ => MeanValueND.integral_sphere_eq_sphericalMean h 0 hρ
  -- the ball integral is the primitive of `g`
  have hE : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∫ x in Metric.ball (0 : EN m) ρ, h x = ∫ t in (0 : ℝ)..ρ, g t := by
    intro ρ hρ hρR
    have hsub : Metric.closedBall (0 : EN m) ρ ⊆ O :=
      (Metric.closedBall_subset_closedBall hρR.le).trans hO'
    rw [MeanValueND.integral_ball_eq_polar hm 0 hρ (hh.continuousOn.mono hsub),
      intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => hg_eq t ht.1
  have hev : (fun ρ => ∫ x in Metric.ball (0 : EN m) ρ, h x)
      =ᶠ[𝓝 r] fun ρ => ∫ t in (0 : ℝ)..ρ, g t := by
    filter_upwards [Ioo_mem_nhds hr hrR] with ρ hρ
    exact hE ρ hρ.1 hρ.2
  -- the fundamental theorem of calculus
  have hint : IntervalIntegrable g volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.le]
    exact hgc.mono (Icc_subset_Icc le_rfl hrR'.le)
  have hgo : ContinuousOn g (Ioo 0 R') := hgc.mono Ioo_subset_Icc_self
  have hmeas : StronglyMeasurableAtFilter g (𝓝 r) volume :=
    hgo.stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr, hrR'⟩
  have hcont : ContinuousAt g r := hgc.continuousAt (Icc_mem_nhds hr hrR')
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  rw [hg_eq r hr]
  exact hderiv.congr_of_eventuallyEq hev

/-! ### The monotonicity formula -/

/-- **Monotonicity formula** (Rellich–Pohozaev): for `u ∈ C²(U)` harmonic on `U ⊇ B̄(0,R)` and
`0 < r < R`, with `a(ρ) = ρ^{2−n} ∫_{B(0,ρ)} |∇u|²` (`n = m + 1`, so `ρ^{2−n} = (ρ^{m−1})⁻¹`),
`a'(r) = (2 / r^{n−2}) ∫_{∂B(0,r)} u_r² dS`, `u_r = ⟪∇u, x/r⟫`. -/
theorem hasDerivAt_pohozaev_ratio (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ => (ρ ^ (m - 1))⁻¹ * ∫ x in Metric.ball (0 : EN m) ρ, ‖gradient u x‖ ^ 2)
      (2 / r ^ (m - 1) *
        ∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, (1 / r) • x⟫ ^ 2 ∂μHE[m]) r := by
  have hh : ContDiffOn ℝ 1 (fun x => ‖gradient u x‖ ^ 2) U := (contDiffOn_gradient hU hu).norm_sq ℝ
  have hE := hasDerivAt_integral_ball hm hU hU' hh hr hrR
  have hpow : HasDerivAt (fun ρ : ℝ => (ρ ^ (m - 1))⁻¹)
      (-(((m - 1 : ℕ) : ℝ) * r ^ (m - 1 - 1)) / (r ^ (m - 1)) ^ 2) r :=
    (hasDerivAt_pow (m - 1) r).inv (pow_ne_zero _ hr.ne')
  have hprod := hpow.mul hE
  refine hprod.congr_deriv ?_
  have hsplit := pohozaev_ball_split hm hU hu hharm hr
    ((Metric.closedBall_subset_closedBall hrR.le).trans hU')
  set S₁ := ∫ x in Metric.sphere (0 : EN m) r, ‖gradient u x‖ ^ 2 ∂μHE[m] with hS₁
  set S₂ := ∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, (1 / r) • x⟫ ^ 2 ∂μHE[m] with hS₂
  set E := ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2 with hE_def
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hsplit ⊢
  push_cast at hsplit
  rcases k with _ | k
  · -- `n = 2`: `S₁ = 2 S₂`
    simp only [pow_zero, inv_one, one_mul, CharP.cast_eq_zero, zero_mul, neg_zero, zero_div,
      zero_add, div_one] at hsplit ⊢
    have h0 : (0 : ℝ) = r * (S₁ - 2 * S₂) := by linarith
    have hS : S₁ = 2 * S₂ := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact absurd h hr.ne'
      · linarith
    norm_num [hS]
  · -- `n ≥ 3`
    simp only [Nat.add_sub_cancel] at hsplit ⊢
    push_cast at hsplit ⊢
    have hrk : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    have hrk' : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
    have hsplit' : ((k : ℝ) + 1) * E = r * S₁ - 2 * r * S₂ := by
      have : ((k : ℝ) + 1 + 1 + 1 - 2) = (k : ℝ) + 1 := by ring
      rw [this] at hsplit
      exact hsplit
    field_simp
    linear_combination (-(r ^ k)) * hsplit'

/-! ### Coordinate form of the divergence and of the pointwise identity -/

/-- `∂_v ⟪F, w⟫ = ⟪∂_v F, w⟫` for a constant vector `w` (`F` differentiable at `x`). -/
theorem fderiv_inner_const_right {F : EN m → EN m} {x : EN m} (hF : DifferentiableAt ℝ F x)
    (v w : EN m) :
    fderiv ℝ (fun y => ⟪F y, w⟫) x v = ⟪fderiv ℝ F x v, w⟫ := by
  rw [fderiv_inner_apply ℝ hF (differentiableAt_const w) v]
  simp

/-- **Coordinate form of the divergence**: `div F x = Σᵢ ∂_{xᵢ} Fᵢ(x)`, where `Fᵢ = ⟪F, eᵢ⟫` are
the components of `F` in the standard orthonormal basis `eᵢ` of `EN m`. -/
theorem div_eq_sum_fderiv_inner {F : EN m → EN m} {x : EN m} (hF : DifferentiableAt ℝ F x) :
    div F x = ∑ i, fderiv ℝ (fun y => ⟪F y, stdOrthonormalBasis ℝ (EN m) i⟫) x
      (stdOrthonormalBasis ℝ (EN m) i) := by
  unfold div
  exact Finset.sum_congr rfl fun i _ => (fderiv_inner_const_right hF _ _).symm

/-- Components of the Pohozaev field:
`⟪F(y), w⟫ = (2 ⟪∇u(y), y⟫ + (n − 2) u(y)) ⟪∇u(y), w⟫ − ‖∇u(y)‖² ⟪y, w⟫`. -/
theorem inner_pohozaevField (u : EN m → ℝ) (y w : EN m) :
    ⟪pohozaevField u y, w⟫
      = (2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y) * ⟪gradient u y, w⟫
        - ‖gradient u y‖ ^ 2 * ⟪y, w⟫ := by
  unfold pohozaevField
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]

/-- **The pointwise Rellich–Pohozaev identity in coordinates**: for `u ∈ C²(O)` harmonic on the
open set `O`, at every `x ∈ O`,
`Σᵢ ∂_{xᵢ}{[2 ∇u·x + (n − 2) u] u_{xᵢ} − |∇u|² xᵢ} = 0`,
with `u_{xᵢ} = ⟪∇u, eᵢ⟫` and `xᵢ = ⟪x, eᵢ⟫` in the standard orthonormal basis `eᵢ`. -/
theorem sum_fderiv_pohozaevField_coord_eq_zero {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) {x : EN m} (hx : x ∈ O) :
    ∑ i, fderiv ℝ (fun y =>
        (2 * ⟪gradient u y, y⟫ + ((m : ℝ) + 1 - 2) * u y)
            * ⟪gradient u y, stdOrthonormalBasis ℝ (EN m) i⟫
          - ‖gradient u y‖ ^ 2 * ⟪y, stdOrthonormalBasis ℝ (EN m) i⟫) x
        (stdOrthonormalBasis ℝ (EN m) i) = 0 := by
  have hF : DifferentiableAt ℝ (pohozaevField u) x :=
    differentiableAt_of_contDiffOn' hO (contDiffOn_pohozaevField hO hu) hx
  have h := div_pohozaevField_eq_zero hO hu hharm hx
  rw [div_eq_sum_fderiv_inner hF] at h
  simp_rw [inner_pohozaevField] at h
  exact h

/-! ### The identities with the unit radial vector `x/|x|` and on a single closed ball -/

/-- On the sphere `∂B(0,r)`, the unit radial vector `x/|x|` is `x/r`. -/
theorem inv_norm_smul_eq_of_mem_sphere {r : ℝ} {x : EN m}
    (hx : x ∈ Metric.sphere (0 : EN m) r) : ‖x‖⁻¹ • x = (1 / r) • x := by
  have hxn : ‖x‖ = r := by simpa using hx
  rw [hxn, one_div]

/-- **Rellich's identity on a ball**, with the radial derivative written as
`u_r = ⟪∇u, x/|x|⟫` (the form `∇u · x/|x|`). -/
theorem pohozaev_ball_unitRadial (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    ((m : ℝ) + 1 - 2) * ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2
      = r * ∫ x in Metric.sphere (0 : EN m) r,
          (‖gradient u x‖ ^ 2 - 2 * ⟪gradient u x, ‖x‖⁻¹ • x⟫ ^ 2) ∂μHE[m] := by
  rw [pohozaev_ball hm hU hu hharm hr hU']
  congr 1
  refine setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 r) fun x hx => ?_
  simp only [inv_norm_smul_eq_of_mem_sphere hx]

/-- **Monotonicity formula** on a single closed ball: for `u ∈ C²(U)` harmonic on the open set
`U ⊇ B̄(0,r)`, `r > 0`, `a(ρ) = ρ^{2−n} ∫_{B(0,ρ)} |∇u|²` has derivative
`a'(r) = (2 / r^{n−2}) ∫_{∂B(0,r)} u_r² dS`, `u_r = ⟪∇u, x/r⟫` (the larger ball
`B̄(0,R) ⊆ U`, `R > r`, of `hasDerivAt_pohozaev_ratio` is produced from the openness of `U`). -/
theorem hasDerivAt_pohozaev_ratio_of_closedBall_subset (hm : 0 < m) {U : Set (EN m)}
    (hU : IsOpen U) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0)
    {r : ℝ} (hr : 0 < r) (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    HasDerivAt (fun ρ => (ρ ^ (m - 1))⁻¹ * ∫ x in Metric.ball (0 : EN m) ρ, ‖gradient u x‖ ^ 2)
      (2 / r ^ (m - 1) *
        ∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, (1 / r) • x⟫ ^ 2 ∂μHE[m]) r := by
  obtain ⟨R, hrR, hUR⟩ := MeanValueND.exists_closedBall_subset hU hr.le hU'
  exact hasDerivAt_pohozaev_ratio hm hU hu hharm hUR hr hrR

/-- **Monotonicity formula** on a single closed ball, with `u_r = ⟪∇u, x/|x|⟫`. -/
theorem hasDerivAt_pohozaev_ratio_unitRadial (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ}
    (hr : 0 < r) (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    HasDerivAt (fun ρ => (ρ ^ (m - 1))⁻¹ * ∫ x in Metric.ball (0 : EN m) ρ, ‖gradient u x‖ ^ 2)
      (2 / r ^ (m - 1) *
        ∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, ‖x‖⁻¹ • x⟫ ^ 2 ∂μHE[m]) r := by
  refine (hasDerivAt_pohozaev_ratio_of_closedBall_subset hm hU hu hharm hr hU').congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 r) fun x hx => ?_
  simp only [inv_norm_smul_eq_of_mem_sphere hx]

end PohozaevND

end GeneralizedDivergenceStandalone
