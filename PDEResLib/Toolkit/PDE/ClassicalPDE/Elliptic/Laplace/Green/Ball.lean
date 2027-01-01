import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Representation
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Green's function and Poisson kernel of the ball

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's
Laplacian, `σ = μHE[n - 1]` the surface measure on spheres, `σₙ = σ(S(0,1))` and `Φ` the
fundamental solution of `−Δ` (`Potentials/FundamentalSolution.lean`). For the ball
`B = B(0,R)` we construct the Dirichlet Green function by the method of images (Evans §2.2.4)
and derive the Poisson integral formula. With the **Kelvin reflection** `x* = R² x/‖x‖²`
(Mathlib's sphere inversion `EuclideanGeometry.inversion 0 R x`):

* `corrector R x y = φˣ(y) = Φ((‖x‖/R) (y − x*))` (`= Φ` at radius `R` if `x = 0`) is harmonic
  in `y` on a neighbourhood of `B̄` and equals `Φ(y − x)` on `∂B`; for `n ≥ 3` it is
  `(R/‖x‖)^{n−2} Φ(y − x*)`;
* `green R x y = G(x,y) = Φ(y − x) − φˣ(y)` is the Green function: `G(x,·) = 0` on `∂B`;
* `poissonKernel R x y = K(x,y) = (R² − ‖x‖²)/(σₙ R ‖x − y‖ⁿ) = −∂_{ν_y} G(x,y)` on `∂B`
  (`inner_gradient_green_sphere`).

## Main results

* `PDEResLib.Laplace.representation` (`n ≥ 2`): for `u ∈ C²` near `B̄` and `x ∈ B`,
  `u(x) = ∫_{∂B} K(x,y) u(y) dσ(y) − ∫_B G(x,y) Δu(y) dy`; `eq_integral_sphere_poissonKernel_mul`:
  `u(x) = ∫_{∂B} K(x,y) u(y) dσ(y)` for `u` harmonic in `B`, and
  `eq_integral_sphere_poissonKernel_mul_of_continuousOn` for `u ∈ C²(B) ∩ C(B̄)`;
* `PDEResLib.Laplace.laplacian_poissonKernel`: `x ↦ K(x,y)` is harmonic, from
  `K(x,y) = R⁻¹ (⟪w, ∇Φ(w)⟫ + 2 ∂_y Φ(w))`, `w = x − y`; `laplacian_inv_pow_norm_sub`:
  `Δ‖x−y‖^{−n} = 2n‖x−y‖^{−n−2}`;
  `PDEResLib.Laplace.integral_poissonKernel`: `∫_{∂B} K(x,y) dσ(y) = 1` (every dimension, via the
  swap identity `poissonKernel_swap` and the mean value property); `poissonKernel_pos`;
* `PDEResLib.Laplace.mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere`,
  `mul_apply_zero_le_and_le_mul_of_nonneg`: the explicit **Harnack inequality** `R^{n−2}
  (R−‖x‖)/(R+‖x‖)^{n−1} u(0) ≤ u(x) ≤ R^{n−2} (R+‖x‖)/(R−‖x‖)^{n−1} u(0)` for nonnegative harmonic
  `u` (Evans, Problem 2.7), and `apply_le_mul_apply_of_mem_ball_half`;
* `PDEResLib.Laplace.fderiv_apply_eq_sphere_integral_of_continuousOn`:
  `Du(x₀)·w = (n/(σₙR^{n+1})) ∫_{∂B(x₀,R)} ⟪y−x₀,w⟫ u`, and `norm_gradient_le_of_continuousOn`:
  `‖∇u(z)‖ ≤ (n/(R−‖z−x₀‖)) max_{∂B} |u|`.

The Poisson integral of boundary data is in `Green/BallPoisson.lean`.

## Implementation notes

The corrector `Φ((‖x‖/R)(y − x*))` is the dimension-free form of the method of images: on the
sphere `‖(‖x‖/R)(y − x*)‖ = ‖y − x‖` (`norm_mul_norm_sub_inversion`), and the scaled translate of
`Φ` is harmonic (`laplacian_fundamentalSolution_smul_sub`), also for the logarithm (`n = 2`).
Formulas for `u ∈ C²(B) ∩ C(B̄)` follow from those for `C²` functions near `B̄` by applying them to
the dilations `u(x₀ + l (· − x₀))` and letting `l ↑ 1` (`tendsto_setIntegral_sphere_mul_dilation`).
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace EuclideanGeometry
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Kelvin reflection, corrector, Green function and Poisson kernel -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Kelvin reflection in the sphere `∂B(0,R)` is Mathlib's inversion
`EuclideanGeometry.inversion 0 R`: `x* = R² x / ‖x‖²`. -/
theorem inversion_zero_eq (R : ℝ) (x : E) : inversion (0 : E) R x = (R ^ 2 / ‖x‖ ^ 2) • x := by
  simp [inversion, div_pow]

open Classical in
/-- The harmonic corrector `φˣ(y) = Φ((‖x‖/R) (y − x*))` (Evans §2.2.4); for `x = 0` it is the
constant value `Φ̃(R)` of `Φ` on the sphere of radius `R`. -/
def corrector (R : ℝ) (x y : E) : ℝ :=
  if x = 0 then fundamentalSolutionRadial E R
  else fundamentalSolution ((‖x‖ / R) • (y - inversion 0 R x))

/-- The Dirichlet Green function of `B(0,R)`: `G(x,y) = Φ(y − x) − φˣ(y)`. -/
def green (R : ℝ) (x y : E) : ℝ := fundamentalSolution (y - x) - corrector R x y

/-- The Poisson kernel of `B(0,R)`: `K(x,y) = (R² − ‖x‖²) / (σₙ R ‖x − y‖ⁿ)`. -/
def poissonKernel (R : ℝ) (x y : E) : ℝ :=
  (R ^ 2 - ‖x‖ ^ 2) /
    ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R * ‖x - y‖ ^ finrank ℝ E)

omit [FiniteDimensional ℝ E] in
/-- `corrector R (0 : E) y` equals `fundamentalSolutionRadial E R`. -/
theorem corrector_zero (R : ℝ) (y : E) :
    corrector R (0 : E) y = fundamentalSolutionRadial E R := by
  simp [corrector]

omit [FiniteDimensional ℝ E] in
/-- If `x ≠ 0`, then `corrector R x y` equals `fundamentalSolution ((‖x‖ / R) • (y - inversion 0 R
x))`. -/
theorem corrector_of_ne (R : ℝ) {x : E} (hx : x ≠ 0) (y : E) :
    corrector R x y = fundamentalSolution ((‖x‖ / R) • (y - inversion 0 R x)) := by
  simp [corrector, hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖x*‖ = R² / ‖x‖` (Mathlib's `dist_inversion_center` at the centre `0`). -/
private theorem norm_inversion_zero (R : ℝ) (x : E) : ‖inversion (0 : E) R x‖ = R ^ 2 / ‖x‖ := by
  simpa using dist_inversion_center (0 : E) x R

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The inversion of a point of the open ball lies outside the closed ball. -/
theorem inversion_notMem_closedBall {R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ 0)
    (hxR : x ∈ ball (0 : E) R) : inversion 0 R x ∉ closedBall (0 : E) R := by
  rw [mem_ball, dist_zero_right] at hxR
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [mem_closedBall, dist_zero_right, norm_inversion_zero R x, not_le, lt_div_iff₀ h0]
  nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The key identity of the method of images: for `‖y‖ = R`, `‖x‖ ‖y − x*‖ = R ‖y − x‖`. -/
theorem norm_mul_norm_sub_inversion {R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ 0) {y : E}
    (hy : y ∈ sphere (0 : E) R) : ‖x‖ * ‖y - inversion 0 R x‖ = R * ‖y - x‖ := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : (‖x‖ * ‖y - inversion 0 R x‖) ^ 2 = (R * ‖y - x‖) ^ 2 := by
    rw [mul_pow, mul_pow, norm_sub_sq_real, norm_sub_sq_real, inversion_zero_eq, norm_smul,
      real_inner_smul_right, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, hyR]
    field_simp
    ring
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hsq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖(‖x‖/R) (y − x*)‖ = ‖y − x‖` on the sphere `‖y‖ = R`. -/
theorem norm_smul_sub_inversion_of_mem_sphere {R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ 0) {y : E}
    (hy : y ∈ sphere (0 : E) R) : ‖(‖x‖ / R) • (y - inversion 0 R x)‖ = ‖y - x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    norm_mul_norm_sub_inversion hR hx hy]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- On the sphere the corrector equals the fundamental solution: `φˣ(y) = Φ(y − x)` for
`‖y‖ = R`. -/
theorem corrector_eq_fundamentalSolution_sub_of_mem_sphere {R : ℝ} (hR : 0 < R) (x : E)
    {y : E} (hy : y ∈ sphere (0 : E) R) : corrector R x y = fundamentalSolution (y - x) := by
  by_cases hx : x = 0
  · subst hx
    rw [corrector_zero, sub_zero, fundamentalSolution, mem_sphere_zero_iff_norm.mp hy]
  · rw [corrector_of_ne R hx, fundamentalSolution, fundamentalSolution,
      norm_smul_sub_inversion_of_mem_sphere hR hx hy]

omit [FiniteDimensional ℝ E] in
/-- `G(x,·) = 0` on `∂B(0,R)`. -/
theorem green_eq_zero_of_mem_sphere {R : ℝ} (hR : 0 < R) (x : E) {y : E}
    (hy : y ∈ sphere (0 : E) R) : green R x y = 0 := by
  rw [green, corrector_eq_fundamentalSolution_sub_of_mem_sphere hR x hy, sub_self]

/-! ### Regularity and harmonicity of the corrector -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The open set on which `φˣ` is smooth: everything if `x = 0`, the complement of `{x*}`
otherwise. -/
def correctorDomain (R : ℝ) (x : E) : Set E := {y | x = 0 ∨ y ≠ inversion 0 R x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `correctorDomain R x` is open. -/
theorem isOpen_correctorDomain (R : ℝ) (x : E) : IsOpen (correctorDomain R x) := by
  by_cases hx : x = 0
  · have : correctorDomain R x = univ := eq_univ_of_forall fun y ↦ Or.inl hx
    rw [this]; exact isOpen_univ
  · have : correctorDomain R x = {y | y ≠ inversion 0 R x} := by
      ext y; simp [correctorDomain, hx]
    rw [this]; exact isOpen_ne

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `0 < R` and `x ∈ ball (0 : E) R`, then `closedBall (0 : E) R` is contained in
`correctorDomain R x`. -/
theorem closedBall_subset_correctorDomain {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ ball (0 : E) R) : closedBall (0 : E) R ⊆ correctorDomain R x := by
  intro y hy
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · refine Or.inr fun h ↦ inversion_notMem_closedBall hR hx0 hx ?_
    rw [← h]; exact hy

omit [FiniteDimensional ℝ E] in
/-- On its domain, the corrector is locally a constant or a scaled translate of `Φ` off its
pole. -/
private theorem corrector_cases (R : ℝ) {x : E} {y : E} (hy : y ∈ correctorDomain R x) :
    (∀ z, corrector R x z = corrector R x y) ∨
      (x ≠ 0 ∧ ‖x‖ / R ≠ 0 ∧ (‖x‖ / R) • (y - inversion 0 R x) ≠ 0 ∧
        corrector R x = fun z ↦ fundamentalSolution ((‖x‖ / R) • (z - inversion 0 R x))) := by
  by_cases hx : x = 0
  · left; intro z; simp [corrector, hx]
  · by_cases hc : ‖x‖ / R = 0
    · left; intro z; rw [corrector_of_ne R hx, corrector_of_ne R hx, hc, zero_smul, zero_smul]
    · have hy' : y ≠ inversion 0 R x := hy.resolve_left hx
      exact Or.inr ⟨hx, hc, smul_ne_zero hc (sub_ne_zero.mpr hy'),
        funext fun z ↦ corrector_of_ne R hx z⟩

omit [FiniteDimensional ℝ E] in
/-- The corrector is `C^∞` on its domain. -/
theorem contDiffOn_corrector (R : ℝ) (x : E) :
    ContDiffOn ℝ ∞ (corrector R x) (correctorDomain R x) := fun y hy ↦ by
  rcases corrector_cases R hy with h | ⟨-, -, hne, h⟩
  · rw [show corrector R x = fun _ ↦ corrector R x y from funext h]
    exact contDiffWithinAt_const
  · rw [h]
    exact (contDiffAt_fundamentalSolution_smul_sub hne).contDiffWithinAt

/-- `φˣ` is harmonic on its domain. -/
theorem laplacian_corrector (R : ℝ) (x : E) {y : E} (hy : y ∈ correctorDomain R x) :
    Δ (corrector R x) y = 0 := by
  rcases corrector_cases R hy with h | ⟨-, -, hne, h⟩
  · rw [show corrector R x = fun _ ↦ corrector R x y from funext h, laplacian_const]
    rfl
  · rw [h]
    exact laplacian_fundamentalSolution_smul_sub hne

/-- The gradient of the corrector: `∇φˣ(y) = −(‖x‖/R)² (y − x*) / (σₙ ‖(‖x‖/R)(y − x*)‖ⁿ)`
for `x ≠ 0`, `y ≠ x*`. -/
theorem gradient_corrector_of_ne (R : ℝ) {x : E} (hx : x ≠ 0) {y : E} (hy : y ≠ inversion 0 R x) :
    gradient (corrector R x) y =
      -((‖x‖ / R) ^ 2 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) *
        ‖(‖x‖ / R) • (y - inversion 0 R x)‖ ^ finrank ℝ E)) • (y - inversion 0 R x) := by
  have hcor := funext (corrector_of_ne R hx)
  by_cases hc : ‖x‖ / R = 0
  · rw [hcor, hc]
    simp [gradient_fun_const]
  have hA : HasFDerivAt (fun z : E ↦ (‖x‖ / R) • (z - inversion 0 R x))
      ((‖x‖ / R) • ContinuousLinearMap.id ℝ E) y := ((hasFDerivAt_id y).sub_const _).const_smul _
  have h := (hasGradientAt_fundamentalSolution
    (smul_ne_zero hc (sub_ne_zero.2 hy))).hasFDerivAt.comp y hA
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (hcor ▸ h.congr_fderiv ?_))
  ext v
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ### The normal derivative of the Green function is the Poisson kernel -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `x ∈ ball (0 : E) R` and `y ∈ sphere (0 : E) R`, then `y` differs from `x`. -/
theorem ne_of_mem_ball_of_mem_sphere {R : ℝ} {x y : E} (hx : x ∈ ball (0 : E) R)
    (hy : y ∈ sphere (0 : E) R) : y ≠ x := by
  intro h
  rw [mem_ball, dist_zero_right] at hx
  rw [mem_sphere_zero_iff_norm] at hy
  rw [h] at hy
  linarith

/-- The Poisson kernel is `−∂_{ν_y} G(x,y)`: for `x ∈ B(0,R)` and `y ∈ ∂B(0,R)`, with `ν = y/R`,
`⟪∇_y Φ(y − x), ν⟫ − ⟪∇_y φˣ(y), ν⟫ = −K(x,y)`. -/
theorem inner_gradient_green_sphere {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ ball (0 : E) R)
    {y : E} (hy : y ∈ sphere (0 : E) R) :
    ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • y⟫ -
      ⟪gradient (corrector R x) y, R⁻¹ • y⟫ = -poissonKernel R x y := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  have hyx : y ≠ x := ne_of_mem_ball_of_mem_sphere hx hy
  have : Nontrivial E := ⟨⟨y, x, hyx⟩⟩
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  rw [gradient_fundamentalSolution_sub hyx, poissonKernel, norm_sub_rev x y]
  by_cases hx0 : x = 0
  · subst hx0
    rw [show corrector R (0 : E) = fun _ ↦ fundamentalSolutionRadial E R from
        funext (corrector_zero R), gradient_fun_const, inner_zero_left, sub_zero,
      real_inner_smul_left, real_inner_smul_right, sub_zero, real_inner_self_eq_norm_sq, hyR,
      norm_zero]
    field_simp
    ring
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hyk : y ≠ inversion 0 R x := fun h ↦
      inversion_notMem_closedBall hR hx0 hx (h ▸ sphere_subset_closedBall hy)
    rw [gradient_corrector_of_ne R hx0 hyk, norm_smul_sub_inversion_of_mem_sphere hR hx0 hy]
    have hinner : ⟪y - inversion 0 R x, y⟫ = R ^ 2 - (R ^ 2 / ‖x‖ ^ 2) * ⟪x, y⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hyR, inversion_zero_eq, real_inner_smul_left]
    have hinner' : ⟪y - x, y⟫ = R ^ 2 - ⟪x, y⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hyR]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [hinner, hinner']
    field_simp
    ring

/-! ### The representation formula -/

/-- `Φ(· − x) f` is integrable on `B(0,R)` for `f` continuous on `B̄(0,R)` (any pole `x`). -/
theorem integrableOn_fundamentalSolution_sub_mul_ball (x : E) {R : ℝ} {f : E → ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) :
    IntegrableOn (fun y ↦ fundamentalSolution (y - x) * f y) (ball (0 : E) R) := by
  have hsub : ball (0 : E) R ⊆ ball x (R + dist 0 x) := ball_subset_ball' le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf
  exact ((integrableOn_fundamentalSolution_sub_ball x _).mono_set hsub).mul_bdd
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ hM y (ball_subset_closedBall hy))

/-- **Green's representation formula for the ball** (`n ≥ 2`): for `u ∈ C²(O)` with
`O ⊇ B̄(0,R)` open and `x ∈ B(0,R)`,

  `u(x) = ∫_{∂B(0,R)} K(x,y) u(y) dσ(y) − ∫_{B(0,R)} G(x,y) Δu(y) dy`. -/
theorem representation (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {O : Set E} (hO : IsOpen O)
    (hO' : closedBall (0 : E) R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    u x = (∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1]) -
      ∫ y in ball (0 : E) R, green R x y * Δ u y := by
  have hBx := closedBall_subset_correctorDomain hR hx
  have hS : sphere (0 : E) R ⊆ closedBall 0 R := sphere_subset_closedBall
  have hφ : ContDiffOn ℝ 2 (corrector R x) (correctorDomain R x) :=
    (contDiffOn_corrector R x).of_le (by simp)
  have hΔu : ContinuousOn (Δ u) (closedBall (0 : E) R) := (hu.continuousOn_laplacian hO).mono hO'
  -- Green's representation formula for `u`, and Green's second identity for `(u, φˣ)`
  have hrep := eq_integral_sphere_sub_integral_ball_of_mem_ball hn hO hO' hu hx
  have hG := setIntegral_mul_laplacian_sub_ball_eq hR (hO.inter (isOpen_correctorDomain R x))
    (subset_inter hO' hBx) (hu.mono inter_subset_left) (hφ.mono inter_subset_right)
  rw [setIntegral_congr_fun (g := fun y ↦ -(corrector R x y * Δ u y)) measurableSet_ball
    fun y hy ↦ by simp [laplacian_corrector R x (hBx (ball_subset_closedBall hy))],
    integral_neg] at hG
  have h1 := integrableOn_sphere_mul_inner_gradient hR (isOpen_correctorDomain R x) (hS.trans hBx)
    hφ (hu.continuousOn.mono (hS.trans hO'))
  have h2 := integrableOn_sphere_mul_inner_gradient hR hO (hS.trans hO') hu
    (hφ.continuousOn.mono (hS.trans hBx))
  have hne : sphere (0 : E) R ⊆ {y | y ≠ x} := fun y ↦ ne_of_mem_ball_of_mem_sphere hx
  have h3 := integrableOn_sphere_mul_inner_gradient hR isOpen_ne hne
    ((contDiffOn_fundamentalSolution_sub x).of_le (by simp)) (hu.continuousOn.mono (hS.trans hO'))
  have hK : ∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere (0 : E) R, ((fundamentalSolution (y - x) * ⟪gradient u y, R⁻¹ • (y - 0)⟫ -
          u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • (y - 0)⟫) +
        (u y * ⟪gradient (corrector R x) y, R⁻¹ • (y - 0)⟫ -
          corrector R x y * ⟪gradient u y, R⁻¹ • (y - 0)⟫)) ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      simp only [corrector_eq_fundamentalSolution_sub_of_mem_sphere hR x hy, sub_zero]
      linear_combination u y * inner_gradient_green_sphere hR hx hy
  have h2' := h2.congr_fun (g := fun y ↦ fundamentalSolution (y - x) *
    ⟪gradient u y, R⁻¹ • (y - 0)⟫) (fun y hy ↦ by
      simp only [corrector_eq_fundamentalSolution_sub_of_mem_sphere hR x hy])
    isClosed_sphere.measurableSet
  rw [hK, integral_add (h2'.fun_sub h3) (h1.fun_sub h2), integral_sub h1 h2]
  simp only [green, sub_mul]
  rw [integral_sub (integrableOn_fundamentalSolution_sub_mul_ball x hΔu)
    (integrableOn_ball_of_continuousOn ((hφ.continuousOn.mono hBx).fun_mul hΔu))]
  linarith

/-! ### Consequences: positivity, the Poisson formula -/

/-- **Positivity of the Poisson kernel** for `x ∈ B(0,R)`, `y ∈ ∂B(0,R)`. -/
theorem poissonKernel_pos {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ ball (0 : E) R) {y : E}
    (hy : y ∈ sphere (0 : E) R) : 0 < poissonKernel R x y := by
  have : Nontrivial E := ⟨⟨y, x, ne_of_mem_ball_of_mem_sphere hx hy⟩⟩
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hxR : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
  have hr : 0 < ‖x - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_ball_of_mem_sphere hx hy).symm)
  have hnum : 0 < R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  unfold poissonKernel
  positivity

/-- Assume `0 < R`, `x ∈ ball (0 : E) R`, and `y ∈ sphere (0 : E) R`. Then `poissonKernel R x y`
is nonnegative. -/
theorem poissonKernel_nonneg {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ ball (0 : E) R) {y : E}
    (hy : y ∈ sphere (0 : E) R) : 0 ≤ poissonKernel R x y := (poissonKernel_pos hR hx hy).le

/-- `K(0,y) = 1/(σₙ R^{n−1})` on the sphere (`n ≥ 1`). -/
theorem poissonKernel_zero_left (hn : 1 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {y : E}
    (hy : y ∈ sphere (0 : E) R) :
    poissonKernel R (0 : E) y =
      1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R ^ (finrank ℝ E - 1)) := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  rw [poissonKernel, zero_sub, norm_neg, hyR, norm_zero,
    show R ^ finrank ℝ E = R * R ^ (finrank ℝ E - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have := pow_pos hR (finrank ℝ E - 1)
  field_simp
  ring

/-- **The Poisson integral formula** for `u ∈ C²(O)` harmonic on `B(0,R)`, `O ⊇ B̄(0,R)` open
(`n ≥ 2`): `u(x) = ∫_{∂B(0,R)} K(x,y) u(y) dσ(y)` for `x ∈ B(0,R)`. -/
theorem eq_integral_sphere_poissonKernel_mul (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {O : Set E}
    (hO : IsOpen O) (hO' : closedBall (0 : E) R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ y ∈ ball (0 : E) R, Δ u y = 0) {x : E} (hx : x ∈ ball (0 : E) R) :
    u x = ∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1] := by
  rw [representation hn hR hO hO' hu hx]
  have h0 : ∫ y in ball (0 : E) R, green R x y * Δ u y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hharm y hy, mul_zero]
  rw [h0, sub_zero]

/-! ### Continuity of the kernel and the Harnack comparison -/

/-- `K(x,·)` is continuous away from `x`. -/
theorem continuousOn_poissonKernel {R : ℝ} (hR : R ≠ 0) (x : E) :
    ContinuousOn (poissonKernel R x) {y | y ≠ x} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro y hy; exact absurd (Subsingleton.elim y x) hy
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
      measureReal_sphere_pos 0 one_pos
  unfold poissonKernel
  have hc : Continuous (fun y : E ↦
      ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R) *
        ‖x - y‖ ^ finrank ℝ E) :=
    continuous_const.mul ((continuous_const.sub continuous_id').norm.pow _)
  refine continuousOn_const.div hc.continuousOn fun y hy ↦ ?_
  exact mul_ne_zero (mul_ne_zero hσ.ne' hR)
    (pow_ne_zero _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))).ne')

/-- `K(x,·)` is continuous on the sphere for `x` in the ball. -/
theorem continuousOn_poissonKernel_sphere {R : ℝ} (hR : R ≠ 0) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    ContinuousOn (poissonKernel R x) (sphere (0 : E) R) :=
  (continuousOn_poissonKernel hR x).mono fun _ hy ↦ ne_of_mem_ball_of_mem_sphere hx hy

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Distance bounds on the sphere: `R − ‖x‖ ≤ ‖x − y‖ ≤ R + ‖x‖` for `‖y‖ = R`. -/
theorem norm_sub_bounds_sphere {R : ℝ} {x y : E} (hy : y ∈ sphere (0 : E) R) :
    R - ‖x‖ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R + ‖x‖ := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  constructor
  · have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le x y
    linarith

/-- The comparison factors in closed form: `R^{n−2} (R+s)/(R−s)^{n−1} · K(0,y) =
(R² − s²)/(σₙ R (R−s)ⁿ)`. -/
private theorem mul_poissonKernel_zero_left (hn : 2 ≤ finrank ℝ E) {R s : ℝ} (hR : 0 < R)
    (hs : 0 < R - s) {y : E} (hy : y ∈ sphere (0 : E) R) :
    R ^ (finrank ℝ E - 2) * (R + s) / (R - s) ^ (finrank ℝ E - 1) * poissonKernel R (0 : E) y =
      (R ^ 2 - s ^ 2) /
        ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R * (R - s) ^ finrank ℝ E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  rw [poissonKernel_zero_left (by omega) hR hy]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
  simp only [hk, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl] at hσ ⊢
  field_simp
  ring

/-- **Upper kernel comparison**: `K(x,y) ≤ R^{n−2} (R+‖x‖)/(R−‖x‖)^{n−1} · K(0,y)`. -/
theorem poissonKernel_le (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ ball (0 : E) R) {y : E} (hy : y ∈ sphere (0 : E) R) :
    poissonKernel R x y
      ≤ R ^ (finrank ℝ E - 2) * (R + ‖x‖) / (R - ‖x‖) ^ (finrank ℝ E - 1) *
        poissonKernel R (0 : E) y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hxR : 0 < R - ‖x‖ := sub_pos.2 (mem_ball_zero_iff.1 hx)
  have hnum : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [mul_poissonKernel_zero_left hn hR hxR hy, poissonKernel]
  gcongr
  exact (norm_sub_bounds_sphere hy).1

/-- **Lower kernel comparison**: `R^{n−2} (R−‖x‖)/(R+‖x‖)^{n−1} · K(0,y) ≤ K(x,y)`. -/
theorem le_poissonKernel (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ ball (0 : E) R) {y : E} (hy : y ∈ sphere (0 : E) R) :
    R ^ (finrank ℝ E - 2) * (R - ‖x‖) / (R + ‖x‖) ^ (finrank ℝ E - 1) * poissonKernel R (0 : E) y
      ≤ poissonKernel R x y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hxR : 0 < R - ‖x‖ := sub_pos.2 (mem_ball_zero_iff.1 hx)
  have hnum : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hxy : 0 < ‖x - y‖ := hxR.trans_le (norm_sub_bounds_sphere hy).1
  have h := mul_poissonKernel_zero_left hn hR (s := -‖x‖) (by rw [sub_neg_eq_add]; positivity) hy
  rw [sub_neg_eq_add, ← sub_eq_add_neg, neg_sq] at h
  rw [h, poissonKernel]
  gcongr
  exact (norm_sub_bounds_sphere hy).2

/-- **Explicit Harnack inequality** (Evans, Problem 2.7) for `u ∈ C²(O)` harmonic in `B(0,R)`,
`O ⊇ B̄(0,R)`, with `u ≥ 0` on `∂B(0,R)`: for `x ∈ B(0,R)`,

  `R^{n−2} (R−‖x‖)/(R+‖x‖)^{n−1} u(0) ≤ u(x) ≤ R^{n−2} (R+‖x‖)/(R−‖x‖)^{n−1} u(0)`

(`n ≥ 2`). -/
theorem mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R)
    {O : Set E} (hO : IsOpen O)
    (hO' : closedBall (0 : E) R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ y ∈ ball (0 : E) R, Δ u y = 0)
    (hu0 : ∀ y ∈ sphere (0 : E) R, 0 ≤ u y) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    R ^ (finrank ℝ E - 2) * (R - ‖x‖) / (R + ‖x‖) ^ (finrank ℝ E - 1) * u 0 ≤ u x ∧
      u x ≤ R ^ (finrank ℝ E - 2) * (R + ‖x‖) / (R - ‖x‖) ^ (finrank ℝ E - 1) * u 0 := by
  have h0 : (0 : E) ∈ ball (0 : E) R := mem_ball_self hR
  have hint {z : E} (hz : z ∈ ball (0 : E) R) := integrableOn_sphere_of_continuousOn 0 hR
    ((continuousOn_poissonKernel_sphere hR.ne' hz).fun_mul
      (hu.continuousOn.mono (sphere_subset_closedBall.trans hO')))
  rw [eq_integral_sphere_poissonKernel_mul hn hR hO hO' hu hharm hx,
    eq_integral_sphere_poissonKernel_mul hn hR hO hO' hu hharm h0, ← integral_const_mul,
    ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on ((hint h0).const_mul _) (hint hx) isClosed_sphere.measurableSet
      fun y hy ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_poissonKernel hn hR hx hy) (hu0 y hy)
  · refine setIntegral_mono_on (hint hx) ((hint h0).const_mul _) isClosed_sphere.measurableSet
      fun y hy ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le hn hR hx hy) (hu0 y hy)

/-! ### The Poisson formula for `u ∈ C²(B) ∩ C(B̄)` -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Dilations move the boundary away**: if `u` is `C²` and harmonic in `B(x₀,R)` and `0 < l < 1`,
then `y ↦ u(x₀ + l (y − x₀))` is `C²` and harmonic in `B(x₀,R/l)`, a neighbourhood of `B̄(x₀,R)`. -/
theorem contDiffOn_and_laplacian_eq_zero_dilation {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball x₀ R)) (hharm : ∀ y ∈ ball x₀ R, Δ u y = 0) {l : ℝ} (hl : 0 < l) :
    ContDiffOn ℝ 2 (fun y ↦ u (x₀ + l • (y - x₀))) (ball x₀ (R / l)) ∧
      ∀ y ∈ ball x₀ (R / l), Δ (fun y ↦ u (x₀ + l • (y - x₀))) y = 0 := by
  have hmaps : MapsTo (fun y ↦ x₀ + l • (y - x₀)) (ball x₀ (R / l)) (ball x₀ R) := fun y hy ↦ by
    rw [mem_ball_iff_norm] at hy ⊢
    rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le, ← lt_div_iff₀' hl]
  refine ⟨hu.comp (by fun_prop) hmaps, fun y hy ↦ ?_⟩
  have h (y : E) : x₀ + l • (y - x₀) = l • y + (x₀ - l • x₀) := by rw [smul_sub]; abel
  simp only [h]
  rw [laplacian_comp_const_smul (fun z ↦ u (z + (x₀ - l • x₀))) hl.ne', laplacian_comp_add_right,
    ← h, hharm _ (hmaps hy), mul_zero]

/-- Integrals over `∂B(x₀,R)` of the dilations `u(x₀ + l (· − x₀))`, `l ↑ 1`, against a continuous
weight converge, for `u` continuous on `B̄(x₀,R)`. -/
theorem tendsto_setIntegral_sphere_mul_dilation (x₀ : E) {R : ℝ} (hR : 0 < R) {g u : E → ℝ}
    (hg : ContinuousOn g (sphere x₀ R)) (hu : ContinuousOn u (closedBall x₀ R)) :
    Tendsto (fun l : ℝ ↦ ∫ y in sphere x₀ R, g y * u (x₀ + l • (y - x₀)) ∂μHE[finrank ℝ E - 1])
      (𝓝[<] 1) (𝓝 (∫ y in sphere x₀ R, g y * u y ∂μHE[finrank ℝ E - 1])) := by
  have hmaps : MapsTo (fun p : E × ℝ ↦ x₀ + p.2 • (p.1 - x₀)) (sphere x₀ R ×ˢ Icc (0 : ℝ) 1)
      (closedBall x₀ R) := fun p hp ↦ by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, mem_sphere_iff_norm.1 hp.1,
      Real.norm_of_nonneg hp.2.1]
    exact mul_le_of_le_one_left hR.le hp.2.2
  have h := ParametricIntegral.continuousOn_setIntegral_of_continuousOn
    (μ := (μHE[finrank ℝ E - 1] : Measure E)) (isCompact_sphere x₀ R) subset_rfl
    isClosed_sphere.measurableSet (euclideanHausdorffMeasure_sphere_lt_top x₀ hR).ne isCompact_Icc
    (f := fun y l ↦ g y * u (x₀ + l • (y - x₀)))
    ((hg.comp continuousOn_fst mapsTo_fst_prod).mul (hu.comp (by fun_prop) hmaps))
  simpa using (h 1 (right_mem_Icc.2 zero_le_one)).tendsto.mono_left
    (nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ) ▸ nhdsWithin_mono _ Ioo_subset_Icc_self)

/-- **The Poisson integral formula for `u ∈ C²(B(0,R)) ∩ C(B̄(0,R))` harmonic in `B(0,R)`**:
`u(x) = ∫_{∂B(0,R)} K(x,y) u(y) dσ(y)` for `x ∈ B(0,R)`. -/
theorem eq_integral_sphere_poissonKernel_mul_of_continuousOn (hn : 2 ≤ finrank ℝ E) {R : ℝ}
    (hR : 0 < R)
    {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball (0 : E) R))
    (huc : ContinuousOn u (closedBall (0 : E) R))
    (hharm : ∀ y ∈ ball (0 : E) R, Δ u y = 0) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    u x = ∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1] := by
  refine tendsto_nhds_unique ?_ (tendsto_setIntegral_sphere_mul_dilation 0 hR
    (continuousOn_poissonKernel_sphere hR.ne' hx) huc)
  have hux : Tendsto (fun l : ℝ ↦ u (0 + l • (x - 0))) (𝓝[<] 1) (𝓝 (u x)) := by
    refine (hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp
      (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine hux.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with l hl
  obtain ⟨h1, h2⟩ := contDiffOn_and_laplacian_eq_zero_dilation hu hharm hl.1
  have hRl : R < R / l := (lt_div_iff₀ hl.1).2 (mul_lt_of_lt_one_right hR hl.2)
  exact eq_integral_sphere_poissonKernel_mul hn hR isOpen_ball (closedBall_subset_ball hRl) h1
    (fun y hy ↦ h2 y (ball_subset_ball hRl.le hy)) hx

/-- **Explicit Harnack inequality on the open ball** (Evans, Problem 2.7): if `u ∈ C²(B(0,r))` is
harmonic and nonnegative in `B(0,r)`, then for `x ∈ B(0,r)`

  `r^{n−2} (r−‖x‖)/(r+‖x‖)^{n−1} u(0) ≤ u(x) ≤ r^{n−2} (r+‖x‖)/(r−‖x‖)^{n−1} u(0)`.

No boundary regularity is assumed: the estimate is proved on `B(0,ρ)`, `‖x‖ < ρ < r`, and
`ρ ↑ r`. -/
theorem mul_apply_zero_le_and_le_mul_of_nonneg (hn : 2 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball (0 : E) r))
    (hharm : ∀ y ∈ ball (0 : E) r, Δ u y = 0)
    (hu0 : ∀ y ∈ ball (0 : E) r, 0 ≤ u y) {x : E}
    (hx : x ∈ ball (0 : E) r) :
    r ^ (finrank ℝ E - 2) * (r - ‖x‖) / (r + ‖x‖) ^ (finrank ℝ E - 1) * u 0 ≤ u x ∧
      u x ≤ r ^ (finrank ℝ E - 2) * (r + ‖x‖) / (r - ‖x‖) ^ (finrank ℝ E - 1) * u 0 := by
  have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx
  have hne1 : r + ‖x‖ ≠ 0 := by positivity
  have hne2 : r - ‖x‖ ≠ 0 := (sub_pos.2 hxr).ne'
  have hρ : ∀ᶠ ρ in 𝓝[<] r,
      ρ ^ (finrank ℝ E - 2) * (ρ - ‖x‖) / (ρ + ‖x‖) ^ (finrank ℝ E - 1) * u 0 ≤ u x ∧
        u x ≤ ρ ^ (finrank ℝ E - 2) * (ρ + ‖x‖) / (ρ - ‖x‖) ^ (finrank ℝ E - 1) * u 0 := by
    filter_upwards [Ioo_mem_nhdsLT hxr] with ρ hρ
    have hcb : closedBall (0 : E) ρ ⊆ ball (0 : E) r := closedBall_subset_ball hρ.2
    exact mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere hn ((norm_nonneg x).trans_lt hρ.1)
      isOpen_ball hcb hu (fun y hy ↦ hharm y (hcb (ball_subset_closedBall hy)))
      (fun y hy ↦ hu0 y (hcb (sphere_subset_closedBall hy))) (mem_ball_zero_iff.2 hρ.1)
  have hlim (s t : ℝ) (ht : r + t ≠ 0) : Tendsto
      (fun ρ ↦ ρ ^ (finrank ℝ E - 2) * (ρ + s) / (ρ + t) ^ (finrank ℝ E - 1) * u 0) (𝓝[<] r)
      (𝓝 (r ^ (finrank ℝ E - 2) * (r + s) / (r + t) ^ (finrank ℝ E - 1) * u 0)) :=
    ((((continuousAt_id.pow _).mul (continuousAt_id.add_const s)).div
      ((continuousAt_id.add_const t).pow _) (pow_ne_zero _ ht)).mul_const _).tendsto.mono_left
        nhdsWithin_le_nhds
  exact ⟨le_of_tendsto (hlim (-‖x‖) ‖x‖ hne1) (hρ.mono fun _ h ↦ h.1),
    ge_of_tendsto (hlim ‖x‖ (-‖x‖) hne2) (hρ.mono fun _ h ↦ h.2)⟩

/-! ### The gradient at the centre as a boundary integral -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function continuous on `[a,b]` and constant `= c` on `(a,b)` takes the value `c` at `b`. -/
theorem eq_of_continuousOn_Icc_of_eqOn_Ioo {F : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (h : ∀ ρ ∈ Ioo a b, F ρ = c) : F b = c := by
  refine EqOn.of_subset_closure (s := Ioo a b) (g := fun _ ↦ c) h hF continuousOn_const
    Ioo_subset_Icc_self ?_ (right_mem_Icc.2 hab.le)
  rw [closure_Ioo hab.ne]

/-- **Gradient formula at the centre** (smooth version): for `u ∈ C²(O)` harmonic on
`O ⊇ B̄(x₀,R)`,
`Du(x₀)·w = (n / (σₙ R^{n+1})) ∫_{∂B(x₀,R)} ⟪y − x₀, w⟫ u(y) dσ(y)`. -/
theorem fderiv_apply_eq_sphere_integral (hn : 2 ≤ finrank ℝ E) {O : Set E} (hO : IsOpen O)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hO' : closedBall x₀ R ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ y ∈ O, Δ u y = 0) (w : E) :
    fderiv ℝ u x₀ w = ((finrank ℝ E : ℝ) / ((μHE[finrank ℝ E - 1] : Measure E).real
        (sphere 0 1) * R ^ (finrank ℝ E + 1))) *
      ∫ y in sphere x₀ R, ⟪y - x₀, w⟫ * u y ∂μHE[finrank ℝ E - 1] := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hv := finrank_mul_measureReal_ball x₀ hR
  rw [measureReal_sphere_eq_mul _ x₀ hR] at hv
  have hvol := measureReal_ball_pos x₀ hR
  have hn0 : (0 : ℝ) < finrank ℝ E := by positivity
  have hsph : ∫ x in sphere x₀ R, ⟪w, outwardNormal (ball x₀ R) x⟫ • u x ∂μHE[finrank ℝ E - 1] =
      R⁻¹ * ∫ y in sphere x₀ R, ⟪y - x₀, w⟫ * u y ∂μHE[finrank ℝ E - 1] := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    simp only [outwardNormal_ball hR hx, smul_eq_mul, real_inner_smul_right, real_inner_comm w]
    ring
  rw [fderiv_apply_mean_value_ball hO hR hO' hu hharm w, setAverage_eq, smul_eq_mul,
    (hasCkBoundary_ball x₀ R 1).setIntegral_fderiv_apply_eq isBounded_ball hO
      (by rwa [closure_ball x₀ hR.ne']) (hu.of_le one_le_two) w, boundaryMeasure_ball x₀ hR.ne',
    hsph, ← mul_assoc]
  congr 1
  rw [show finrank ℝ E + 1 = finrank ℝ E - 1 + 2 by have := finrank_pos (R := ℝ) (M := E); omega]
  field_simp
  linear_combination -R * hv

/-- **Gradient formula at the centre** for `u ∈ C²(B(x₀,R)) ∩ C(B̄(x₀,R))` harmonic in the ball:
`Du(x₀)·w = (n / (σₙ R^{n+1})) ∫_{∂B(x₀,R)} ⟪y − x₀, w⟫ u(y) dσ(y)`. -/
theorem fderiv_apply_eq_sphere_integral_of_continuousOn (hn : 2 ≤ finrank ℝ E) {x₀ : E} {R : ℝ}
    (hR : 0 < R) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (huc : ContinuousOn u (closedBall x₀ R))
    (hharm : ∀ y ∈ ball x₀ R, Δ u y = 0) (w : E) :
    fderiv ℝ u x₀ w = ((finrank ℝ E : ℝ) / ((μHE[finrank ℝ E - 1] : Measure E).real
        (sphere 0 1) * R ^ (finrank ℝ E + 1))) *
      ∫ y in sphere x₀ R, ⟪y - x₀, w⟫ * u y ∂μHE[finrank ℝ E - 1] := by
  have hg : ContinuousOn (fun y ↦ ⟪y - x₀, w⟫) (sphere x₀ R) := by fun_prop
  refine tendsto_nhds_unique ?_ ((tendsto_setIntegral_sphere_mul_dilation x₀ hR hg huc).const_mul _)
  have hw : Tendsto (fun l : ℝ ↦ l * fderiv ℝ u x₀ w) (𝓝[<] 1) (𝓝 (fderiv ℝ u x₀ w)) :=
    ((continuous_mul_const _).tendsto' _ _ (one_mul _)).mono_left nhdsWithin_le_nhds
  refine hw.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with l hl
  obtain ⟨h1, h2⟩ := contDiffOn_and_laplacian_eq_zero_dilation hu hharm hl.1
  have hRl : R < R / l := (lt_div_iff₀ hl.1).2 (mul_lt_of_lt_one_right hR hl.2)
  rw [← fderiv_apply_eq_sphere_integral hn isOpen_ball hR (closedBall_subset_ball hRl) h1 h2 w]
  have hd : HasFDerivAt (fun y ↦ x₀ + l • (y - x₀)) (l • ContinuousLinearMap.id ℝ E) x₀ :=
    (((hasFDerivAt_id x₀).sub_const x₀).const_smul l).const_add x₀
  have hu₀ : DifferentiableAt ℝ u x₀ :=
    (hu.contDiffAt (ball_mem_nhds x₀ hR)).differentiableAt two_ne_zero
  have h : HasFDerivAt (fun y ↦ u (x₀ + l • (y - x₀))) _ x₀ :=
    HasFDerivAt.comp x₀ (g := u) (by simpa using hu₀.hasFDerivAt) hd
  simp [h.fderiv]

/-- **Interior gradient bound** for `u ∈ C²(B(x₀,R)) ∩ C(B̄(x₀,R))` harmonic in the ball with
`|u| ≤ M` on `∂B(x₀,R)`: `‖∇u(z)‖ ≤ (n/(R − ‖z − x₀‖)) M` for `z ∈ B(x₀,R)`. -/
theorem norm_gradient_le_of_continuousOn {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (huc : ContinuousOn u (closedBall x₀ R))
    (hharm : ∀ y ∈ ball x₀ R, Δ u y = 0) {M : ℝ}
    (hM : ∀ y ∈ sphere x₀ R, |u y| ≤ M) {z : E} (hz : z ∈ ball x₀ R) :
    ‖gradient u z‖ ≤ ((finrank ℝ E : ℝ) / (R - ‖z - x₀‖)) * M := by
  have hzR : 0 < R - ‖z - x₀‖ := sub_pos.2 (mem_ball_iff_norm.1 hz)
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (gradient u z) 0, finrank_zero_of_subsingleton]
  have hM' : ∀ y ∈ closedBall x₀ R, |u y| ≤ M := fun y hy ↦
    abs_le_boundary_of_laplacian_eq_zero isOpen_ball isBounded_ball (nonempty_ball.2 hR)
      (by rwa [hcl]) (fun y hy ↦ hu.contDiffAt (isOpen_ball.mem_nhds hy)) hharm
      (by rwa [hcl, closedBall_sdiff_ball]) (hcl ▸ hy)
  have hlim : Tendsto (fun r : ℝ ↦ ((finrank ℝ E : ℝ) / r) * M) (𝓝[<] (R - ‖z - x₀‖))
      (𝓝 (((finrank ℝ E : ℝ) / (R - ‖z - x₀‖)) * M)) :=
    (((continuousAt_const.div continuousAt_id hzR.ne')).mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hzR] with r hr
  have hcb : closedBall z r ⊆ ball x₀ R := closedBall_subset_ball' (by
    rw [dist_eq_norm]
    linarith [hr.2])
  exact norm_gradient_le_sup isOpen_ball hr.1 hcb hu hharm
    fun y hy ↦ hM' y (ball_subset_closedBall (hcb hy))

/-- **Harnack inequality on the half unit ball** (`n ≥ 2`): for `u ∈ C²(O)` harmonic in `B(0,1)`,
`O ⊇ B̄(0,1)`, with `u ≥ 0` on `∂B(0,1)`, and `x₁, x₂ ∈ B(0,1/2)`, `u(x₁) ≤ 4 · 3^{n−1} u(x₂)`
(from the explicit Harnack bounds, which even give `3ⁿ ≤ 4 · 3^{n−1}`). -/
theorem apply_le_mul_apply_of_mem_ball_half (hn : 2 ≤ finrank ℝ E) {O : Set E} (hO : IsOpen O)
    (hO' : closedBall (0 : E) 1 ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ y ∈ ball (0 : E) 1, Δ u y = 0)
    (hu0 : ∀ y ∈ sphere (0 : E) 1, 0 ≤ u y) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ ball (0 : E) (1 / 2)) (hx₂ : x₂ ∈ ball (0 : E) (1 / 2)) :
    u x₁ ≤ 4 * 3 ^ (finrank ℝ E - 1) * u x₂ := by
  rw [mem_ball_zero_iff] at hx₁ hx₂
  have hb {x : E} (hx : ‖x‖ < 1 / 2) : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (by linarith)
  have hharnack {x : E} (hx : ‖x‖ < 1 / 2) := mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere
    hn one_pos hO hO' hu hharm hu0 (hb hx)
  have hpos {x : E} (hx : ‖x‖ < 1 / 2) : 0 ≤ u x :=
    eq_integral_sphere_poissonKernel_mul hn one_pos hO hO' hu hharm (hb hx) ▸
      setIntegral_nonneg isClosed_sphere.measurableSet fun y hy ↦
        mul_nonneg (poissonKernel_nonneg one_pos (hb hx) hy) (hu0 y hy)
  have h0 : 0 ≤ u 0 := hpos (by simp)
  have hx₂' : 0 ≤ 1 - ‖x₂‖ := by linarith
  have hup := (hharnack hx₁).2
  have hlo := (hharnack hx₂).1
  simp only [one_pow, one_mul] at hup hlo
  generalize finrank ℝ E - 1 = m at hup hlo ⊢
  calc u x₁ ≤ (1 + ‖x₁‖) / (1 - ‖x₁‖) ^ m * u 0 := hup
    _ ≤ (1 + 1 / 2) / (1 - 1 / 2) ^ m * u 0 := by gcongr
    _ = 3 * 3 ^ m * ((1 - 1 / 2) / (1 + 1 / 2) ^ m * u 0) := by
        rw [show (1 + 1 / 2 : ℝ) = 3 * (1 - 1 / 2) by norm_num, mul_pow]
        field_simp
    _ ≤ 3 * 3 ^ m * ((1 - ‖x₂‖) / (1 + ‖x₂‖) ^ m * u 0) := by gcongr
    _ ≤ 3 * 3 ^ m * u x₂ := by gcongr
    _ ≤ 4 * 3 ^ m * u x₂ := by
        linarith [mul_nonneg (pow_nonneg (zero_le_three (α := ℝ)) m) (hpos hx₂)]

/-! ### The Poisson kernel is harmonic in `x` -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- `∇ ‖x − y‖^{−(k+1)} = −(k+1) ‖x − y‖^{−(k+3)} (x − y)`. -/
theorem hasGradientAt_inv_pow_norm_sub (k : ℕ) {y x : E} (hx : x ≠ y) :
    HasGradientAt (fun z ↦ (‖z - y‖ ^ (k + 1))⁻¹)
      (-(((k : ℝ) + 1) * (‖x - y‖ ^ (k + 2 + 1))⁻¹) • (x - y)) x := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hf : HasDerivAt (fun r : ℝ ↦ (r ^ (k + 1))⁻¹)
      (-(((k + 1 : ℕ) : ℝ) * ‖x - y‖ ^ (k + 1 - 1)) / (‖x - y‖ ^ (k + 1)) ^ 2) ‖x - y‖ :=
    (hasDerivAt_pow (k + 1) ‖x - y‖).inv (pow_ne_zero _ hr.ne')
  have h : HasGradientAt (fun z ↦ (‖z - y‖ ^ (k + 1))⁻¹)
      ((-(((k + 1 : ℕ) : ℝ) * ‖x - y‖ ^ (k + 1 - 1)) / (‖x - y‖ ^ (k + 1)) ^ 2 / ‖x - y‖) •
        (x - y)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasGradientAt_comp_norm (sub_ne_zero.mpr hx) hf).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)
  convert h using 2
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ ‖x − y‖^{−n} = 2n ‖x − y‖^{−n−2}`, `n = dim E`, for `x ≠ y`. -/
theorem laplacian_inv_pow_norm_sub {y x : E} (hx : x ≠ y) :
    Δ (fun z ↦ (‖z - y‖ ^ finrank ℝ E)⁻¹) x =
      2 * finrank ℝ E * (‖x - y‖ ^ (finrank ℝ E + 2))⁻¹ := by
  have hx' : x - y ≠ 0 := sub_ne_zero.mpr hx
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr hx'
  have hd1 {m : ℕ} {s : ℝ} (hs : 0 < s) : HasDerivAt (fun r : ℝ ↦ (r ^ m)⁻¹)
      (-(m : ℝ) * (s ^ (m + 1))⁻¹) s := by
    refine ((hasDerivAt_zpow (-(m : ℤ)) s (.inl hs.ne')).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun r ↦ by simp)
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    simp
  have hd : deriv (fun r : ℝ ↦ (r ^ finrank ℝ E)⁻¹) =ᶠ[𝓝 ‖x - y‖]
      fun s ↦ -(finrank ℝ E : ℝ) * (s ^ (finrank ℝ E + 1))⁻¹ := by
    filter_upwards [lt_mem_nhds hr] with s hs using (hd1 hs).deriv
  have h1 := laplacian_comp_add_right (fun z : E ↦ (‖z‖ ^ finrank ℝ E)⁻¹) (-y) x
  simp only [← sub_eq_add_neg] at h1
  rw [h1, laplacian_comp_norm (φ := fun r ↦ (r ^ finrank ℝ E)⁻¹) hx'
      ((contDiffAt_id.pow _).inv (pow_ne_zero _ hr.ne')),
    hd.deriv_eq, ((hd1 hr).const_mul _).deriv, (hd1 hr).deriv]
  push_cast
  field_simp
  ring

/-- **Directional derivatives of the fundamental solution are harmonic** off the origin. -/
theorem laplacian_fderiv_fundamentalSolution {x : E} (hx : x ≠ 0) (v : E) :
    Δ (fun w : E ↦ fderiv ℝ fundamentalSolution w v) x = 0 :=
  laplacian_fderiv_eq_zero isOpen_ne (contDiffOn_fundamentalSolution.of_le (by simp))
    (fun _ ↦ laplacian_fundamentalSolution) v x hx

/-- **The Poisson kernel is harmonic in `x`**: `Δ_x K(x,y) = 0` for `y ∈ ∂B(0,R)`, `x ≠ y`. -/
theorem laplacian_poissonKernel {R : ℝ} {y : E} (hy : y ∈ sphere (0 : E) R) {x : E}
    (hx : x ≠ y) : Δ (fun z ↦ poissonKernel R z y) x = 0 := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.1 hy
  have hw : x - y ≠ 0 := sub_ne_zero.2 hx
  set G₁ : E → ℝ := fun w ↦ ⟪w, gradient fundamentalSolution w⟫
  set G₂ : E → ℝ := fun w ↦ fderiv ℝ fundamentalSolution w y
  -- `K(z, y) = R⁻¹ (⟪w, ∇Φ(w)⟫ + 2 ∂_y Φ(w))` with `w = z - y`
  have hK : (fun z ↦ poissonKernel R z y) =ᶠ[𝓝 x]
      fun z ↦ (R⁻¹ • (G₁ + (2 : ℝ) • G₂)) (z + -y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    have h := norm_add_sq_real (z - y) y
    rw [sub_add_cancel, hyR] at h
    simp only [G₁, G₂, poissonKernel, Pi.add_apply, Pi.smul_apply, ← sub_eq_add_neg,
      ← inner_gradient_left, (hasGradientAt_fundamentalSolution (sub_ne_zero.2 hz)).gradient,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul,
      div_eq_mul_inv, mul_inv, h]
    ring
  have hΦ := contDiffAt_fundamentalSolution hw
  have hΔ : Δ (fundamentalSolution : E → ℝ) =ᶠ[𝓝 (x - y)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w hw using laplacian_fundamentalSolution hw
  have h1 : Δ G₁ (x - y) = 0 := by
    rw [laplacian_inner_gradient (hΦ.of_le (by simp)), hΔ.eq_of_nhds, hΔ.gradient_eq]
    simp
  have h2 : Δ G₂ (x - y) = 0 := laplacian_fderiv_fundamentalSolution hw y
  have hΦ' : ContDiffAt ℝ 2 (fderiv ℝ (fundamentalSolution : E → ℝ)) (x - y) :=
    hΦ.fderiv_right (by simp)
  have hG₁ : ContDiffAt ℝ 2 G₁ (x - y) :=
    contDiffAt_id.inner ℝ ((toDual ℝ E).symm.contDiff.contDiffAt.comp _ hΦ')
  have hG₂ : ContDiffAt ℝ 2 G₂ (x - y) := hΦ'.clm_apply contDiffAt_const
  have hG₃ : ContDiffAt ℝ 2 ((2 : ℝ) • G₂) (x - y) := ContDiffAt.const_smul (2 : ℝ) hG₂
  rw [(laplacian_congr_nhds hK).eq_of_nhds, laplacian_comp_add_right, ← sub_eq_add_neg,
    laplacian_smul (f := G₁ + (2 : ℝ) • G₂) _ (hG₁.add hG₃), hG₁.laplacian_add hG₃,
    laplacian_smul _ hG₂, h1, h2]
  simp

/-- `x ↦ K(x,y)` is `C²` on `B(0,R)` for a boundary point `y ∈ ∂B(0,R)`. -/
theorem contDiffOn_poissonKernel_left {R : ℝ} (hR : 0 < R) {y : E}
    (hy : y ∈ sphere (0 : E) R) :
    ContDiffOn ℝ 2 (fun z : E ↦ poissonKernel R z y) (ball (0 : E) R) := by
  have : Nontrivial E := ⟨⟨y, 0, ne_of_mem_sphere hy hR.ne'⟩⟩
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
    measureReal_sphere_pos 0 one_pos
  have hnum : ContDiff ℝ 2 (fun z : E ↦ R ^ 2 - ‖z‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hnorm : ContDiffOn ℝ 2 (fun z : E ↦ ‖z - y‖) (ball (0 : E) R) := fun z hz ↦
    ((contDiffAt_norm ℝ (sub_ne_zero.mpr (ne_of_mem_ball_of_mem_sphere hz hy).symm)).comp z
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  unfold poissonKernel
  refine hnum.contDiffOn.div (contDiffOn_const.mul (hnorm.pow _)) fun z hz ↦ ?_
  have : 0 < ‖z - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_ball_of_mem_sphere hz hy).symm)
  positivity

/-! ### Normalisation of the Poisson kernel -/

omit [FiniteDimensional ℝ E] in
/-- **Swap identity for the Poisson kernel**: for `x ≠ 0` and `‖y‖ = R`,
`K(x,y) = K((‖x‖/R) y, (R/‖x‖) x)`, i.e. the roles of the interior point and the boundary point
can be exchanged along the rays through `x` and `y` (`‖(‖x‖/R) y − (R/‖x‖) x‖ = ‖x − y‖`). -/
theorem poissonKernel_swap {R : ℝ} (hR : 0 < R) {x : E} (hx0 : x ≠ 0) {y : E}
    (hy : y ∈ sphere (0 : E) R) :
    poissonKernel R x y = poissonKernel R ((‖x‖ / R) • y) ((R / ‖x‖) • x) := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1 : ‖(‖x‖ / R) • y‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hyR]
    field_simp
  have h2 : ‖(‖x‖ / R) • y - (R / ‖x‖) • x‖ = ‖x - y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, h1,
      norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left, real_inner_smul_right,
      hyR, real_inner_comm]
    field_simp
  unfold poissonKernel
  rw [h1, h2]

/-- **Normalisation of the Poisson kernel** (every dimension): `∫_{∂B(0,R)} K(x,y) dσ(y) = 1` for
`x ∈ B(0,R)`.

Proof (mean value route): for `x ≠ 0` put `x' = (R/‖x‖) x ∈ ∂B(0,R)`; by `poissonKernel_swap`,
`K(x,y) = h((‖x‖/R) y)` with `h = K(·, x')` harmonic in `B(0,R)`; rescaling the sphere turns the
integral into `R^{n−1}` times the spherical mean of `h` at radius `‖x‖`, which is
`σₙ h(0) = R^{1−n}` by the mean value property. -/
theorem integral_poissonKernel [Nontrivial E] {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    ∫ y in sphere (0 : E) R, poissonKernel R x y ∂μHE[finrank ℝ E - 1] = 1 := by
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [setIntegral_congr_fun isClosed_sphere.measurableSet
      (fun y hy ↦ poissonKernel_zero_left hn hR hy), setIntegral_const, smul_eq_mul,
      measureReal_sphere_eq_mul _ 0 hR]
    field_simp
  have hρ : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hx' : (R / ‖x‖) • x ∈ sphere (0 : E) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  -- the mean value property of `K(·, x')` on the sphere of radius `‖x‖`
  have hmv := mean_value_sphere (c := (0 : E)) isOpen_ball
    (closedBall_subset_ball (mem_ball_zero_iff.1 hx)) (contDiffOn_poissonKernel_left hR hx')
    (fun z hz ↦ laplacian_poissonKernel hx' (ne_of_mem_ball_of_mem_sphere hz hx').symm) hρ
  rw [setAverage_sphere_eq_sphericalMean _ 0 hρ, poissonKernel_zero_left hn hR hx',
    eq_inv_mul_iff_mul_eq₀ hσ.ne'] at hmv
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ poissonKernel_swap hR hx0 hy,
    setIntegral_sphere_eq_sphericalMean _ 0 hR]
  simp only [sphericalMean, zero_add, smul_smul, div_mul_cancel₀ _ hR.ne'] at hmv ⊢
  rw [← hmv]
  field_simp

end PDEResLib.Laplace
