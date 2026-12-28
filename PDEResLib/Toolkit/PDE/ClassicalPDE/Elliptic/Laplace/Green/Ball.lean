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
  `laplacian_inv_pow_norm_sub` (`Δ‖x−y‖^{−n} = 2n‖x−y‖^{−n−2}`);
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
  by_cases hc : ‖x‖ / R = 0
  · have h : corrector R x = fun _ ↦ fundamentalSolution (0 : E) := funext fun z ↦ by
      rw [corrector_of_ne R hx, hc, zero_smul]
    rw [h, gradient_fun_const, hc]
    simp
  · have hne : (‖x‖ / R) • (y - inversion 0 R x) ≠ 0 := smul_ne_zero hc (sub_ne_zero.mpr hy)
    rw [show corrector R x = fun z ↦ fundamentalSolution ((‖x‖ / R) • (z - inversion 0 R x)) from
      funext (corrector_of_ne R hx)]
    have hA : HasFDerivAt (fun z : E ↦ (‖x‖ / R) • (z - inversion 0 R x))
        ((‖x‖ / R) • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).sub_const _).const_smul _
    have hG := ((hasGradientAt_fundamentalSolution hne).hasFDerivAt.comp y hA)
    have h2 : HasGradientAt (fun z : E ↦ fundamentalSolution ((‖x‖ / R) • (z - inversion 0 R x)))
        ((‖x‖ / R) • (-(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) *
          ‖(‖x‖ / R) • (y - inversion 0 R x)‖ ^ finrank ℝ E)) •
            ((‖x‖ / R) • (y - inversion 0 R x)))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hG.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
    rw [h2.gradient, smul_smul, smul_smul]
    congr 1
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
  haveI : Nontrivial E := ⟨⟨y, x, hyx⟩⟩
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
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf
  have hsub : ball (0 : E) R ⊆ ball x (R + ‖x‖ + 1) := by
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ < R + ‖x‖ + 1 := by linarith
  have hΦ : IntegrableOn (fun y ↦ fundamentalSolution (y - x)) (ball (0 : E) R) :=
    (integrableOn_fundamentalSolution_sub_ball x _).mono_set hsub
  refine Integrable.mono' (hΦ.norm.mul_const M) ?_ ?_
  · exact hΦ.aestronglyMeasurable.mul
      ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM y (ball_subset_closedBall hy)) (norm_nonneg _)

/-- **Green's representation formula for the ball** (`n ≥ 2`): for `u ∈ C²(O)` with
`O ⊇ B̄(0,R)` open and `x ∈ B(0,R)`,

  `u(x) = ∫_{∂B(0,R)} K(x,y) u(y) dσ(y) − ∫_{B(0,R)} G(x,y) Δu(y) dy`. -/
theorem representation (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {O : Set E} (hO : IsOpen O)
    (hO' : closedBall (0 : E) R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    u x = (∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1]) -
      ∫ y in ball (0 : E) R, green R x y * Δ u y := by
  have hclos : closure (ball (0 : E) R) ⊆ O := by rw [closure_ball _ hR.ne']; exact hO'
  -- Green's representation formula on the ball
  have hrep := eq_integral_boundaryMeasure_sub_integral_fundamentalSolution hn isOpen_ball
      isBounded_ball (hasCkBoundary_ball 0 R 1)
    hO hclos hu hx
  rw [boundaryMeasure_ball 0 hR.ne'] at hrep
  have hν : ∀ f : E → ℝ, ∫ y in sphere (0 : E) R, f y * ⟪gradient u y,
      outwardNormal (ball (0 : E) R) y⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere (0 : E) R, f y * ⟪gradient u y, R⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1] :=
    fun f ↦ setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [outwardNormal_ball hR hy, sub_zero]
  have hν' : ∫ y in sphere (0 : E) R, u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y,
      outwardNormal (ball (0 : E) R) y⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere (0 : E) R, u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y,
        R⁻¹ • y⟫ ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [outwardNormal_ball hR hy, sub_zero]
  rw [hν, hν'] at hrep
  -- Green's second identity for `(u, φˣ)` on the ball
  set O₂ := O ∩ correctorDomain R x with hO₂def
  have hO₂ : IsOpen O₂ := hO.inter (isOpen_correctorDomain R x)
  have hO₂' : closedBall (0 : E) R ⊆ O₂ :=
    subset_inter hO' (closedBall_subset_correctorDomain hR hx)
  have hφ : ContDiffOn ℝ 2 (corrector R x) O₂ :=
    ((contDiffOn_corrector R x).of_le (WithTop.coe_le_coe.mpr le_top)).mono inter_subset_right
  have hG := setIntegral_mul_laplacian_sub_ball_eq hR hO₂ hO₂' (hu.mono inter_subset_left) hφ
  simp only [sub_zero] at hG
  have hlap0 : ∀ y ∈ ball (0 : E) R, Δ (corrector R x) y = 0 := fun y hy ↦
    laplacian_corrector R x (closedBall_subset_correctorDomain hR hx (ball_subset_closedBall hy))
  have hL : ∫ y in ball (0 : E) R, (u y * Δ (corrector R x) y - corrector R x y * Δ u y) =
      -∫ y in ball (0 : E) R, corrector R x y * Δ u y := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    rw [hlap0 y hy]; ring
  have hS2 : ∫ y in sphere (0 : E) R, corrector R x y * ⟪gradient u y, R⁻¹ • y⟫
      ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere (0 : E) R, fundamentalSolution (y - x) * ⟪gradient u y, R⁻¹ • y⟫
        ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [corrector_eq_fundamentalSolution_sub_of_mem_sphere hR x hy]
  rw [hL, hS2] at hG
  -- integrability on the sphere
  have hsph : sphere (0 : E) R ⊆ O₂ := sphere_subset_closedBall.trans hO₂'
  have hsphO : sphere (0 : E) R ⊆ O := hsph.trans inter_subset_left
  have hu_c : ContinuousOn u (sphere (0 : E) R) := hu.continuousOn.mono hsphO
  have hgφ_c : ContinuousOn (gradient (corrector R x)) (sphere (0 : E) R) :=
    ((toDual ℝ E).symm.continuous.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hO₂ (by norm_num))).mono hsph
  have hΦ2 : ContDiffOn ℝ 2 (fun z : E ↦ fundamentalSolution (z - x)) {y | y ≠ x} :=
    (contDiffOn_fundamentalSolution_sub x).of_le (WithTop.coe_le_coe.mpr le_top)
  have hgΦ_c : ContinuousOn (gradient fun z : E ↦ fundamentalSolution (z - x))
      (sphere (0 : E) R) :=
    ((toDual ℝ E).symm.continuous.comp_continuousOn
      (hΦ2.continuousOn_fderiv_of_isOpen isOpen_ne (by norm_num))).mono
      fun y hy ↦ ne_of_mem_ball_of_mem_sphere hx hy
  have hν_c : Continuous fun y : E ↦ R⁻¹ • y := by fun_prop
  have hint1 : IntegrableOn
      (fun y ↦ u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • y⟫)
      (sphere (0 : E) R) μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR (hu_c.mul (hgΦ_c.inner hν_c.continuousOn))
  have hint2 : IntegrableOn (fun y ↦ u y * ⟪gradient (corrector R x) y, R⁻¹ • y⟫)
      (sphere (0 : E) R) μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR (hu_c.mul (hgφ_c.inner hν_c.continuousOn))
  -- integrability on the ball
  have hlap_c : ContinuousOn (Δ u) (closedBall (0 : E) R) :=
    (hu.continuousOn_laplacian hO).mono hO'
  have hint3 : IntegrableOn (fun y ↦ fundamentalSolution (y - x) * Δ u y) (ball (0 : E) R) :=
    integrableOn_fundamentalSolution_sub_mul_ball x hlap_c
  have hint4 : IntegrableOn (fun y ↦ corrector R x y * Δ u y) (ball (0 : E) R) :=
    integrableOn_ball_of_continuousOn ((hφ.continuousOn.mono hO₂').mul hlap_c)
  -- the kernel identity on the sphere
  have hK : ∀ y ∈ sphere (0 : E) R, poissonKernel R x y * u y =
      -(u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • y⟫) +
        u y * ⟪gradient (corrector R x) y, R⁻¹ • y⟫ := by
    intro y hy
    have h := inner_gradient_green_sphere hR hx hy
    have hK' : poissonKernel R x y = ⟪gradient (corrector R x) y, R⁻¹ • y⟫ -
        ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • y⟫ := by linarith
    rw [hK']; ring
  have hS : ∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1] =
      -(∫ y in sphere (0 : E) R,
          u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • y⟫
          ∂μHE[finrank ℝ E - 1]) +
        ∫ y in sphere (0 : E) R, u y * ⟪gradient (corrector R x) y, R⁻¹ • y⟫
          ∂μHE[finrank ℝ E - 1] := by
    have hint1' : IntegrableOn
        (fun y ↦ -(u y * ⟪gradient (fun z ↦ fundamentalSolution (z - x)) y, R⁻¹ • y⟫))
        (sphere (0 : E) R) μHE[finrank ℝ E - 1] := hint1.neg
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hK, integral_add hint1' hint2,
      integral_neg]
  have hB : ∫ y in ball (0 : E) R, green R x y * Δ u y =
      (∫ y in ball (0 : E) R, fundamentalSolution (y - x) * Δ u y) -
        ∫ y in ball (0 : E) R, corrector R x y * Δ u y := by
    simp only [green, sub_mul]
    exact integral_sub hint3 hint4
  rw [hS, hB]
  linarith [hrep, hG]

/-! ### Consequences: positivity, the Poisson formula -/

/-- **Positivity of the Poisson kernel** for `x ∈ B(0,R)`, `y ∈ ∂B(0,R)`. -/
theorem poissonKernel_pos {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ ball (0 : E) R) {y : E}
    (hy : y ∈ sphere (0 : E) R) : 0 < poissonKernel R x y := by
  haveI : Nontrivial E := ⟨⟨y, x, ne_of_mem_ball_of_mem_sphere hx hy⟩⟩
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
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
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
theorem continuousOn_poissonKernel {R : ℝ} (hR : 0 < R) (x : E) :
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
  exact mul_ne_zero (mul_ne_zero hσ.ne' hR.ne')
    (pow_ne_zero _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))).ne')

/-- `K(x,·)` is continuous on the sphere for `x` in the ball. -/
theorem continuousOn_poissonKernel_sphere {R : ℝ} (hR : 0 < R) {x : E}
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

/-- **Upper kernel comparison**: `K(x,y) ≤ R^{n−2} (R+‖x‖)/(R−‖x‖)^{n−1} · K(0,y)`. -/
theorem poissonKernel_le (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ ball (0 : E) R) {y : E} (hy : y ∈ sphere (0 : E) R) :
    poissonKernel R x y
      ≤ R ^ (finrank ℝ E - 2) * (R + ‖x‖) / (R - ‖x‖) ^ (finrank ℝ E - 1) *
        poissonKernel R (0 : E) y := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
      measureReal_sphere_pos 0 one_pos
  have hxR : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  obtain ⟨h1, -⟩ := norm_sub_bounds_sphere (x := x) hy
  have hpos : 0 < R - ‖x‖ := by linarith
  rw [poissonKernel_zero_left (by omega) hR hy, poissonKernel]
  have hpow : (R - ‖x‖) ^ finrank ℝ E ≤ ‖x - y‖ ^ finrank ℝ E := pow_le_pow_left₀ hpos.le h1 _
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) with hσdef
  calc (R ^ 2 - ‖x‖ ^ 2) / (σ * R * ‖x - y‖ ^ finrank ℝ E)
      ≤ (R ^ 2 - ‖x‖ ^ 2) / (σ * R * (R - ‖x‖) ^ finrank ℝ E) := by
        apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = R ^ (finrank ℝ E - 2) * (R + ‖x‖) / (R - ‖x‖) ^ (finrank ℝ E - 1) *
        (1 / (σ * R ^ (finrank ℝ E - 1))) := by
        obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 2 := ⟨finrank ℝ E - 2, by omega⟩
        simp only [hk, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl] at hσ ⊢
        have : R ^ 2 - ‖x‖ ^ 2 = (R - ‖x‖) * (R + ‖x‖) := by ring
        rw [this]
        field_simp
        ring

/-- **Lower kernel comparison**: `R^{n−2} (R−‖x‖)/(R+‖x‖)^{n−1} · K(0,y) ≤ K(x,y)`. -/
theorem le_poissonKernel (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {x : E}
    (hx : x ∈ ball (0 : E) R) {y : E} (hy : y ∈ sphere (0 : E) R) :
    R ^ (finrank ℝ E - 2) * (R - ‖x‖) / (R + ‖x‖) ^ (finrank ℝ E - 1) * poissonKernel R (0 : E) y
      ≤ poissonKernel R x y := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
      measureReal_sphere_pos 0 one_pos
  have hxR : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  obtain ⟨h1, h2⟩ := norm_sub_bounds_sphere (x := x) hy
  have hpos : 0 < R - ‖x‖ := by linarith
  have hr : 0 < ‖x - y‖ := by linarith
  rw [poissonKernel_zero_left (by omega) hR hy, poissonKernel]
  have hpow : ‖x - y‖ ^ finrank ℝ E ≤ (R + ‖x‖) ^ finrank ℝ E := pow_le_pow_left₀ hr.le h2 _
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) with hσdef
  calc R ^ (finrank ℝ E - 2) * (R - ‖x‖) / (R + ‖x‖) ^ (finrank ℝ E - 1) *
        (1 / (σ * R ^ (finrank ℝ E - 1)))
      = (R ^ 2 - ‖x‖ ^ 2) / (σ * R * (R + ‖x‖) ^ finrank ℝ E) := by
        obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 2 := ⟨finrank ℝ E - 2, by omega⟩
        simp only [hk, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl] at hσ ⊢
        have : R ^ 2 - ‖x‖ ^ 2 = (R - ‖x‖) * (R + ‖x‖) := by ring
        rw [this]
        field_simp
        ring
    _ ≤ (R ^ 2 - ‖x‖ ^ 2) / (σ * R * ‖x - y‖ ^ finrank ℝ E) := by
        apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)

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
  have hux := eq_integral_sphere_poissonKernel_mul hn hR hO hO' hu hharm hx
  have hu0' := eq_integral_sphere_poissonKernel_mul hn hR hO hO' hu hharm h0
  have hu_c : ContinuousOn u (sphere (0 : E) R) :=
    hu.continuousOn.mono (sphere_subset_closedBall.trans hO')
  have hintx : IntegrableOn (fun y ↦ poissonKernel R x y * u y) (sphere (0 : E) R)
      μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR ((continuousOn_poissonKernel_sphere hR
          hx).mul hu_c)
  have hint0 : IntegrableOn (fun y ↦ poissonKernel R (0 : E) y * u y)
      (sphere (0 : E) R) μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR ((continuousOn_poissonKernel_sphere hR
          h0).mul hu_c)
  constructor
  · rw [hux, hu0', ← integral_const_mul]
    refine setIntegral_mono_on (hint0.const_mul
        _) hintx (isClosed_sphere.measurableSet) fun y hy ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_poissonKernel hn hR hx hy) (hu0 y hy)
  · rw [hux, hu0', ← integral_const_mul]
    refine setIntegral_mono_on hintx (hint0.const_mul
        _) (isClosed_sphere.measurableSet) fun y hy ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le hn hR hx hy) (hu0 y hy)


/-! ### The Poisson formula for `u ∈ C²(B) ∩ C(B̄)` -/

/-- **The Poisson integral formula for `u ∈ C²(B(0,R)) ∩ C(B̄(0,R))` harmonic in `B(0,R)`**:
`u(x) = ∫_{∂B(0,R)} K(x,y) u(y) dσ(y)` for `x ∈ B(0,R)`. Proved by applying the smooth version on
the balls `B(0,ρ)`, `‖x‖ < ρ < R`, and letting `ρ ↑ R` (continuity of the parametric sphere
integral and of `u` on the closed ball). -/
theorem eq_integral_sphere_poissonKernel_mul_of_continuousOn (hn : 2 ≤ finrank ℝ E) {R : ℝ}
    (hR : 0 < R)
    {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball (0 : E) R))
    (huc : ContinuousOn u (closedBall (0 : E) R))
    (hharm : ∀ y ∈ ball (0 : E) R, Δ u y = 0) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    u x = ∫ y in sphere (0 : E) R, poissonKernel R x y * u y ∂μHE[finrank ℝ E - 1] := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
      measureReal_sphere_pos 0 one_pos
  have hxR : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  set ρ₀ : ℝ := (‖x‖ + R) / 2 with hρ₀
  have hρ₀x : ‖x‖ < ρ₀ := by rw [hρ₀]; linarith
  have hρ₀R : ρ₀ < R := by rw [hρ₀]; linarith
  have hρ₀pos : 0 < ρ₀ := by linarith
  -- the family of rescaled Poisson integrals
  set F : ℝ → ℝ := fun ρ ↦ ρ ^ (finrank ℝ E - 1) *
    ∫ θ in sphere (0 : E) 1,
      poissonKernel ρ x ((0 : E) + ρ • θ) * u ((0 : E) + ρ • θ) ∂μHE[finrank ℝ E - 1] with hFdef
  -- `F ρ = u x` for `‖x‖ < ρ < R`
  have hFu : ∀ ρ ∈ Ioo ‖x‖ R, F ρ = u x := by
    intro ρ hρ
    have hρpos : 0 < ρ := lt_of_le_of_lt hx0 hρ.1
    have hcb : closedBall (0 : E) ρ ⊆ ball (0 : E) R :=
      closedBall_subset_ball hρ.2
    have hxρ : x ∈ ball (0 : E) ρ := by
      rw [mem_ball, dist_zero_right]; exact hρ.1
    have h := eq_integral_sphere_poissonKernel_mul hn hρpos isOpen_ball hcb hu
      (fun y hy ↦ hharm y (hcb (ball_subset_closedBall hy))) hxρ
    rw [h, setIntegral_sphere_eq_smul _ (0 : E) hρpos, smul_eq_mul]
  -- continuity of `F` on `[ρ₀, R]`
  have hmap : ∀ p ∈ Icc ρ₀ R ×ˢ sphere (0 : E) 1,
      (0 : E) + p.1 • p.2 ∈ closedBall (0 : E) R := fun p hp ↦
    add_smul_mem_closedBall 0 hp.2
      (by rw [abs_of_nonneg (hρ₀pos.le.trans hp.1.1)]; exact hp.1.2)
  have hmap_cont : Continuous (fun p : ℝ × E ↦ (0 : E) + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have hden : ∀ p ∈ Icc ρ₀ R ×ˢ sphere (0 : E) 1,
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * p.1 *
        ‖x - ((0 : E) + p.1 • p.2)‖ ^ finrank ℝ E ≠ 0 := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    have hρpos : 0 < ρ := hρ₀pos.trans_le hρ.1
    have hn : 0 < ‖x - ((0 : E) + ρ • θ)‖ := by
      have h1 : ‖ρ • θ‖ = ρ := by
        rw [norm_smul, hθ1, mul_one, Real.norm_eq_abs, abs_of_pos hρpos]
      have h2 := norm_sub_norm_le (ρ • θ) x
      rw [norm_sub_rev, zero_add]
      linarith [hρ.1]
    positivity
  have hG : ContinuousOn (fun p : ℝ × E ↦
      poissonKernel p.1 x ((0 : E) + p.1 • p.2) * u ((0 : E) + p.1 • p.2))
      (Icc ρ₀ R ×ˢ sphere (0 : E) 1) := by
    refine ContinuousOn.mul ?_ (huc.comp hmap_cont.continuousOn hmap)
    have hnum : Continuous (fun p : ℝ × E ↦ p.1 ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ)) :=
      (continuous_fst.pow 2).sub continuous_const
    have hden_cont : Continuous (fun p : ℝ × E ↦
        (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * p.1 *
          ‖x - ((0 : E) + p.1 • p.2)‖ ^ finrank ℝ E) :=
      (continuous_const.mul continuous_fst).mul ((continuous_const.sub hmap_cont).norm.pow _)
    exact ContinuousOn.div hnum.continuousOn hden_cont.continuousOn hden
  have hI_cont : ContinuousOn (fun ρ ↦ ∫ θ in sphere (0 : E) 1,
      poissonKernel ρ x ((0 : E) + ρ • θ) * u ((0 : E) + ρ • θ) ∂μHE[finrank ℝ E - 1]) (Icc ρ₀ R) :=
    continuousOn_integral_sphere_param
      (F := fun ρ θ ↦ poissonKernel ρ x ((0 : E) + ρ • θ) * u ((0 : E) + ρ • θ)) hG
  have hF_cont : ContinuousOn F (Icc ρ₀ R) := (continuousOn_pow (finrank ℝ E - 1)).mul hI_cont
  -- pass to the limit `ρ ↑ R`
  have hFR : F R = u x := by
    have hle : 𝓝[Ioo ρ₀ R] R ≤ 𝓝[Icc ρ₀ R] R := nhdsWithin_mono _ Ioo_subset_Icc_self
    haveI : (𝓝[Ioo ρ₀ R] R).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hρ₀R]; infer_instance
    have h1 : Tendsto F (𝓝[Ioo ρ₀ R] R) (𝓝 (F R)) :=
      (hF_cont R (right_mem_Icc.mpr hρ₀R.le)).tendsto.mono_left hle
    have h2 : Tendsto F (𝓝[Ioo ρ₀ R] R) (𝓝 (u x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact (hFu ρ ⟨hρ₀x.trans hρ.1, hρ.2⟩).symm
    exact tendsto_nhds_unique h1 h2
  rw [← hFR, hFdef]
  simp only
  rw [setIntegral_sphere_eq_smul _ (0 : E) hR, smul_eq_mul]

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
  have hxr : ‖x‖ < r := by rwa [mem_ball, dist_zero_right] at hx
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  -- the estimate on `B(0,ρ)`
  have hρ : ∀ ρ ∈ Ioo ‖x‖ r,
      ρ ^ (finrank ℝ E - 2) * (ρ - ‖x‖) / (ρ + ‖x‖) ^ (finrank ℝ E - 1) * u 0 ≤ u x ∧
        u x ≤ ρ ^ (finrank ℝ E - 2) * (ρ + ‖x‖) / (ρ - ‖x‖) ^ (finrank ℝ E - 1) * u 0 := by
    intro ρ hρ
    have hρpos : 0 < ρ := lt_of_le_of_lt hx0 hρ.1
    have hcb : closedBall (0 : E) ρ ⊆ ball (0 : E) r :=
      closedBall_subset_ball hρ.2
    have hxρ : x ∈ ball (0 : E) ρ := by
      rw [mem_ball, dist_zero_right]; exact hρ.1
    exact mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere hn hρpos isOpen_ball hcb hu
      (fun y hy ↦ hharm y (hcb (ball_subset_closedBall hy)))
      (fun y hy ↦ hu0 y (hcb (sphere_subset_closedBall hy))) hxρ
  have hev : Ioo ‖x‖ r ∈ 𝓝[<] r := Ioo_mem_nhdsLT hxr
  have hne1 : r + ‖x‖ ≠ 0 := by positivity
  have hne2 : r - ‖x‖ ≠ 0 := by linarith
  have hc1 : Tendsto
      (fun ρ : ℝ ↦ ρ ^ (finrank ℝ E - 2) * (ρ - ‖x‖) / (ρ + ‖x‖) ^ (finrank ℝ E - 1) * u 0)
      (𝓝[<] r)
      (𝓝 (r ^ (finrank ℝ E - 2) * (r - ‖x‖) / (r + ‖x‖) ^ (finrank ℝ E - 1) * u 0)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact (((continuousAt_id.pow _).mul (continuousAt_id.sub continuousAt_const)).div
      ((continuousAt_id.add continuousAt_const).pow _) (pow_ne_zero _ hne1)).mul continuousAt_const
  have hc2 : Tendsto
      (fun ρ : ℝ ↦ ρ ^ (finrank ℝ E - 2) * (ρ + ‖x‖) / (ρ - ‖x‖) ^ (finrank ℝ E - 1) * u 0)
      (𝓝[<] r)
      (𝓝 (r ^ (finrank ℝ E - 2) * (r + ‖x‖) / (r - ‖x‖) ^ (finrank ℝ E - 1) * u 0)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact (((continuousAt_id.pow _).mul (continuousAt_id.add continuousAt_const)).div
      ((continuousAt_id.sub continuousAt_const).pow _) (pow_ne_zero _ hne2)).mul continuousAt_const
  constructor
  · exact le_of_tendsto hc1 (by filter_upwards [hev] with ρ hρ' using (hρ ρ hρ').1)
  · exact ge_of_tendsto hc2 (by filter_upwards [hev] with ρ hρ' using (hρ ρ hρ').2)


/-! ### The gradient at the centre as a boundary integral -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function continuous on `[a,b]` and constant `= c` on `(a,b)` takes the value `c` at `b`. -/
theorem eq_of_continuousOn_Icc_of_eqOn_Ioo {F : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (h : ∀ ρ ∈ Ioo a b, F ρ = c) : F b = c := by
  have hle : 𝓝[Ioo a b] b ≤ 𝓝[Icc a b] b := nhdsWithin_mono _ Ioo_subset_Icc_self
  haveI : (𝓝[Ioo a b] b).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hab]; infer_instance
  have h1 : Tendsto F (𝓝[Ioo a b] b) (𝓝 (F b)) :=
    (hF b (right_mem_Icc.mpr hab.le)).tendsto.mono_left hle
  have h2 : Tendsto F (𝓝[Ioo a b] b) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (h ρ hρ).symm
  exact tendsto_nhds_unique h1 h2

/-- **Gradient formula at the centre** (smooth version): for `u ∈ C²(O)` harmonic on
`O ⊇ B̄(x₀,R)`,
`Du(x₀)·w = (n / (σₙ R^{n+1})) ∫_{∂B(x₀,R)} ⟪y − x₀, w⟫ u(y) dσ(y)`. -/
theorem fderiv_apply_eq_sphere_integral (hn : 2 ≤ finrank ℝ E) {O : Set E} (hO : IsOpen O)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hO' : closedBall x₀ R ⊆ O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ y ∈ O, Δ u y = 0) (w : E) :
    fderiv ℝ u x₀ w = ((finrank ℝ E : ℝ) / ((μHE[finrank ℝ E - 1] : Measure E).real
        (sphere 0 1) * R ^ (finrank ℝ E + 1))) *
      ∫ y in sphere x₀ R, ⟪y - x₀, w⟫ * u y ∂μHE[finrank ℝ E - 1] := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) with hσdef
  have hσ : 0 < σ := measureReal_sphere_pos 0 one_pos
  have hvol := measureReal_ball_pos x₀ hR
  have hVS := finrank_mul_measureReal_ball x₀ hR
  rw [measureReal_sphere_eq_mul _ x₀ hR, ← hσdef] at hVS
  have hdiv : ∫ x in ball x₀ R, fderiv ℝ u x w =
      ∫ x in sphere x₀ R, ⟪w, R⁻¹ • (x - x₀)⟫ * u x ∂μHE[finrank ℝ E - 1] := by
    rw [(hasCkBoundary_ball x₀ R 1).setIntegral_fderiv_apply_eq isBounded_ball hO
      (by rwa [closure_ball x₀ hR.ne']) (hu.of_le (by norm_num)) w, boundaryMeasure_ball x₀ hR.ne']
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    rw [outwardNormal_ball hR hx, smul_eq_mul]
  have hpt : ∀ y ∈ sphere x₀ R, ⟪w, R⁻¹ • (y - x₀)⟫ * u y = R⁻¹ * (⟪y - x₀, w⟫ * u y) := by
    intro y _
    rw [real_inner_smul_right, real_inner_comm]; ring
  rw [fderiv_apply_mean_value_ball hO hR hO' hu hharm w, setAverage_eq, smul_eq_mul, hdiv,
    setIntegral_congr_fun isClosed_sphere.measurableSet hpt, integral_const_mul]
  have hv : (volume : Measure E).real (ball x₀ R) =
      R * (R ^ (finrank ℝ E - 1) * σ) / finrank ℝ E := by
    rw [← hVS]; field_simp
  have hRn : R ^ (finrank ℝ E + 1) = R * R ^ (finrank ℝ E - 1) * R := by
    rw [mul_comm R, ← pow_succ, ← pow_succ, show finrank ℝ E - 1 + 1 + 1 = finrank ℝ E + 1 by
      omega]
  rw [hv, hRn]
  have : R ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp

/-- **Gradient formula at the centre** for `u ∈ C²(B(x₀,R)) ∩ C(B̄(x₀,R))` harmonic in the ball:
`Du(x₀)·w = (n / (σₙ R^{n+1})) ∫_{∂B(x₀,R)} ⟪y − x₀, w⟫ u(y) dσ(y)`. -/
theorem fderiv_apply_eq_sphere_integral_of_continuousOn (hn : 2 ≤ finrank ℝ E) {x₀ : E} {R : ℝ}
    (hR : 0 < R) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (huc : ContinuousOn u (closedBall x₀ R))
    (hharm : ∀ y ∈ ball x₀ R, Δ u y = 0) (w : E) :
    fderiv ℝ u x₀ w = ((finrank ℝ E : ℝ) / ((μHE[finrank ℝ E - 1] : Measure E).real
        (sphere 0 1) * R ^ (finrank ℝ E + 1))) *
      ∫ y in sphere x₀ R, ⟪y - x₀, w⟫ * u y ∂μHE[finrank ℝ E - 1] := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
      measureReal_sphere_pos 0 one_pos
  set F : ℝ → ℝ := fun ρ ↦ ((finrank ℝ E : ℝ) /
      ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ρ)) *
    ∫ θ in sphere (0 : E) 1, ⟪θ, w⟫ * u (x₀ + ρ • θ) ∂μHE[finrank ℝ E - 1] with hFdef
  -- the rescaled boundary integral at radius `ρ`
  have hresc : ∀ ρ : ℝ, 0 < ρ →
      ((finrank ℝ E : ℝ) / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) *
        ρ ^ (finrank ℝ E + 1))) * ∫ y in sphere x₀ ρ, ⟪y - x₀, w⟫ * u y ∂μHE[finrank ℝ E - 1] =
        F ρ := by
    intro ρ hρ
    rw [setIntegral_sphere_eq_smul _ x₀ hρ, smul_eq_mul]
    have hpt : ∀ θ : E, ⟪x₀ + ρ • θ - x₀, w⟫ * u (x₀ + ρ • θ)
        = ρ * (⟪θ, w⟫ * u (x₀ + ρ • θ)) := by
      intro θ
      rw [add_sub_cancel_left, real_inner_smul_left]; ring
    simp only [hpt]
    rw [integral_const_mul, hFdef]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    rw [show ρ ^ (finrank ℝ E + 1) = ρ * ρ ^ (finrank ℝ E - 1) * ρ by
      rw [mul_comm ρ, ← pow_succ, ← pow_succ, show finrank ℝ E - 1 + 1 + 1 = finrank ℝ E + 1 by
        omega]]
    field_simp
  have hFu : ∀ ρ ∈ Ioo (R / 2) R, F ρ = fderiv ℝ u x₀ w := by
    intro ρ hρ
    have hρpos : 0 < ρ := by linarith [hρ.1]
    have hcb : closedBall x₀ ρ ⊆ ball x₀ R := closedBall_subset_ball hρ.2
    rw [← hresc ρ hρpos]
    exact (fderiv_apply_eq_sphere_integral hn isOpen_ball hρpos hcb hu hharm w).symm
  -- continuity of `F` on `[R/2, R]`
  have hmap : ∀ p ∈ Icc (R / 2) R ×ˢ sphere (0 : E) 1,
      x₀ + p.1 • p.2 ∈ closedBall x₀ R := fun p hp ↦
    add_smul_mem_closedBall x₀ hp.2
      (by rw [abs_of_nonneg (by linarith [hp.1.1])]; exact hp.1.2)
  have hmap_cont : Continuous (fun p : ℝ × E ↦ x₀ + p.1 • p.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have hG : ContinuousOn (fun p : ℝ × E ↦ ⟪p.2, w⟫ * u (x₀ + p.1 • p.2))
      (Icc (R / 2) R ×ˢ sphere (0 : E) 1) :=
    (by fun_prop : Continuous fun p : ℝ × E ↦ ⟪p.2, w⟫).continuousOn.mul
      (huc.comp hmap_cont.continuousOn hmap)
  have hI_cont : ContinuousOn (fun ρ ↦ ∫ θ in sphere (0 : E) 1,
      ⟪θ, w⟫ * u (x₀ + ρ • θ) ∂μHE[finrank ℝ E - 1]) (Icc (R / 2) R) :=
    continuousOn_integral_sphere_param (F := fun ρ θ ↦ ⟪θ, w⟫ * u (x₀ + ρ • θ)) hG
  have hF_cont : ContinuousOn F (Icc (R / 2) R) := by
    refine ContinuousOn.mul ?_ hI_cont
    refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun ρ hρ ↦ ?_
    have hρ' : 0 < ρ := (half_pos hR).trans_le hρ.1
    exact mul_ne_zero hσ.ne' hρ'.ne'
  rw [hresc R hR]
  exact (eq_of_continuousOn_Icc_of_eqOn_Ioo (by linarith) hF_cont hFu).symm

/-- **Interior gradient bound** for `u ∈ C²(B(x₀,R)) ∩ C(B̄(x₀,R))` harmonic in the ball with
`|u| ≤ M` on `∂B(x₀,R)`: `‖∇u(z)‖ ≤ (n/(R − ‖z − x₀‖)) M` for `z ∈ B(x₀,R)`. -/
theorem norm_gradient_le_of_continuousOn {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (huc : ContinuousOn u (closedBall x₀ R))
    (hharm : ∀ y ∈ ball x₀ R, Δ u y = 0) {M : ℝ}
    (hM : ∀ y ∈ sphere x₀ R, |u y| ≤ M) {z : E} (hz : z ∈ ball x₀ R) :
    ‖gradient u z‖ ≤ ((finrank ℝ E : ℝ) / (R - ‖z - x₀‖)) * M := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim (gradient u z) 0, norm_zero, finrank_zero_of_subsingleton]
    simp
  have hzR : ‖z - x₀‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
  set ρ : ℝ := R - ‖z - x₀‖ with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : closure (ball x₀ R) \ ball x₀ R = sphere x₀ R := by
    rw [hcl, closedBall_sdiff_ball]
  have hM' : ∀ y ∈ closedBall x₀ R, |u y| ≤ M := fun y hy ↦
    abs_le_boundary_of_laplacian_eq_zero isOpen_ball isBounded_ball (nonempty_ball.mpr hR)
      (by rwa [hcl]) (fun y hy ↦ hu.contDiffAt (isOpen_ball.mem_nhds hy)) hharm
      (by rwa [hfr]) (by rwa [hcl])
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' z (ball_subset_closedBall hz))
  have hbound : ∀ r ∈ Ioo (0 : ℝ) ρ, ‖gradient u z‖ ≤ ((finrank ℝ E : ℝ) / r) * M := by
    intro r hr
    have hcb : closedBall z r ⊆ ball x₀ R := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_ball, dist_eq_norm]
      calc ‖y - x₀‖ = ‖(y - z) + (z - x₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y - z‖ + ‖z - x₀‖ := norm_add_le _ _
        _ < R := by linarith [hr.2]
    exact norm_gradient_le_sup isOpen_ball hr.1 hcb hu hharm
      fun y hy ↦ hM' y (ball_subset_closedBall (hcb hy))
  have hlim : Tendsto (fun r : ℝ ↦ ((finrank ℝ E : ℝ) / r) * M) (𝓝[<] ρ)
      (𝓝 (((finrank ℝ E : ℝ) / ρ) * M)) := by
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    exact ((continuousAt_const.div continuousAt_id hρ.ne')).mul continuousAt_const
  exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsLT hρ] with r hr using hbound r hr)

/-- **Harnack inequality on the half unit ball** (`n ≥ 2`): for `u ∈ C²(O)` harmonic in `B(0,1)`,
`O ⊇ B̄(0,1)`, with `u ≥ 0` on `∂B(0,1)`, and `x₁, x₂ ∈ B(0,1/2)`, `u(x₁) ≤ 4 · 3^{n−1} u(x₂)`
(from the explicit Harnack bounds, which even give `3ⁿ ≤ 4 · 3^{n−1}`). -/
theorem apply_le_mul_apply_of_mem_ball_half (hn : 2 ≤ finrank ℝ E) {O : Set E} (hO : IsOpen O)
    (hO' : closedBall (0 : E) 1 ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ y ∈ ball (0 : E) 1, Δ u y = 0)
    (hu0 : ∀ y ∈ sphere (0 : E) 1, 0 ≤ u y) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ ball (0 : E) (1 / 2)) (hx₂ : x₂ ∈ ball (0 : E) (1 / 2)) :
    u x₁ ≤ 4 * 3 ^ (finrank ℝ E - 1) * u x₂ := by
  have hn₁ : ‖x₁‖ < 1 / 2 := by rwa [mem_ball, dist_zero_right] at hx₁
  have hn₂ : ‖x₂‖ < 1 / 2 := by rwa [mem_ball, dist_zero_right] at hx₂
  have hb₁ : x₁ ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right]; linarith
  have hb₂ : x₂ ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right]; linarith
  have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hu00 : 0 ≤ u 0 := by
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have hcl : closure (ball (0 : E) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
    obtain ⟨z, hz, hmin⟩ := exists_boundary_min_of_laplacian_nonpos isOpen_ball isBounded_ball
      (nonempty_ball.mpr one_pos) (by rw [hcl]; exact hu.continuousOn.mono hO')
      (fun y hy ↦ hu.contDiffAt (hO.mem_nhds (hO' (ball_subset_closedBall hy))))
      (fun y hy ↦ (hharm y hy).le)
    rw [hcl, closedBall_sdiff_ball] at hz
    exact (hu0 z hz).trans (hmin 0 (subset_closure h0))
  obtain ⟨-, hup⟩ :=
    mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere hn one_pos hO hO' hu hharm hu0 hb₁
  obtain ⟨hlo, -⟩ :=
    mul_apply_zero_le_and_le_mul_of_nonneg_on_sphere hn one_pos hO hO' hu hharm hu0 hb₂
  simp only [one_pow, one_mul] at hup hlo
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E - 1 = m := ⟨_, rfl⟩
  rw [hm] at hup hlo ⊢
  have hx₁0 : 0 ≤ ‖x₁‖ := norm_nonneg _
  have hx₂0 : 0 ≤ ‖x₂‖ := norm_nonneg _
  -- `(1 + ‖x₁‖)/(1 − ‖x₁‖)^m ≤ (3/2) · 2^m` and `(1 − ‖x₂‖)/(1 + ‖x₂‖)^m ≥ (1/2) · (2/3)^m`
  have hA : (1 + ‖x₁‖) / (1 - ‖x₁‖) ^ m ≤ 3 / 2 * 2 ^ m := by
    have hpos : 0 < (1 - ‖x₁‖) ^ m := pow_pos (by linarith) _
    rw [div_le_iff₀ hpos]
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 - ‖x₁‖) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
  have hB : 1 / 2 * (2 / 3) ^ m ≤ (1 - ‖x₂‖) / (1 + ‖x₂‖) ^ m := by
    have hpos : 0 < (1 + ‖x₂‖) ^ m := pow_pos (by linarith) _
    rw [le_div_iff₀ hpos]
    have h1 : (1 + ‖x₂‖) ^ m ≤ (3 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : (2 / 3 : ℝ) ^ m * (3 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 3) m]
  have hkey : (3 / 2 * 2 ^ m : ℝ) = 3 ^ (m + 1) * (1 / 2 * (2 / 3) ^ m) := by
    rw [pow_succ, div_pow]
    field_simp
  calc u x₁ ≤ (1 + ‖x₁‖) / (1 - ‖x₁‖) ^ m * u 0 := hup
    _ ≤ 3 / 2 * 2 ^ m * u 0 := mul_le_mul_of_nonneg_right hA hu00
    _ = 3 ^ (m + 1) * (1 / 2 * (2 / 3) ^ m * u 0) := by rw [hkey]; ring
    _ ≤ 3 ^ (m + 1) * u x₂ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hlo) (by positivity)
        exact mul_le_mul_of_nonneg_right hB hu00
    _ ≤ 4 * 3 ^ m * u x₂ := by
        have hux₂ : 0 ≤ u x₂ :=
          le_trans (mul_nonneg (div_nonneg (by linarith) (by positivity)) hu00) hlo
        rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) m]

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
  haveI : Nontrivial E := ⟨⟨x - y, 0, hx'⟩⟩
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr hx'
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := ⟨finrank ℝ E - 1, by
    have := finrank_pos (R := ℝ) (M := E); omega⟩
  have h1 := laplacian_comp_add_right (fun z : E ↦ (‖z‖ ^ finrank ℝ E)⁻¹) (-y) x
  simp only [← sub_eq_add_neg] at h1
  rw [h1, hk]
  have hd1 : ∀ s : ℝ, 0 < s → HasDerivAt (fun r : ℝ ↦ (r ^ (k + 1))⁻¹)
      (-((k : ℝ) + 1) * (s ^ (k + 2))⁻¹) s := fun s hs ↦ by
    refine ((hasDerivAt_pow (k + 1) s).inv (pow_ne_zero _ hs.ne')).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hd : deriv (fun r : ℝ ↦ (r ^ (k + 1))⁻¹) =ᶠ[𝓝 ‖x - y‖]
      fun s ↦ -((k : ℝ) + 1) * (s ^ (k + 2))⁻¹ := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact (hd1 s hs).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ -((k : ℝ) + 1) * (s ^ (k + 2))⁻¹)
      (-((k : ℝ) + 1) * (-(((k + 2 : ℕ) : ℝ) * ‖x - y‖ ^ (k + 2 - 1)) /
        (‖x - y‖ ^ (k + 2)) ^ 2)) ‖x - y‖ :=
    ((hasDerivAt_pow (k + 2) ‖x - y‖).inv (pow_ne_zero _ hr.ne')).const_mul _
  have hC : ContDiffAt ℝ 2 (fun r : ℝ ↦ (r ^ (k + 1))⁻¹) ‖x - y‖ :=
    (contDiffAt_id.pow _).inv (pow_ne_zero _ hr.ne')
  rw [laplacian_comp_norm hx' hC, hd.deriv_eq, hd2.deriv, (hd1 _ hr).deriv, hk]
  simp only [show k + 2 - 1 = k + 1 from rfl]
  push_cast
  field_simp
  ring

/-- **The Poisson kernel is harmonic in `x`**: `Δ_x K(x,y) = 0` for `y ∈ ∂B(0,R)`, `x ≠ y`. -/
theorem laplacian_poissonKernel {R : ℝ} {y : E} (hy : y ∈ sphere (0 : E) R) {x : E}
    (hx : x ≠ y) : Δ (fun z ↦ poissonKernel R z y) x = 0 := by
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  haveI : Nontrivial E := ⟨⟨x, y, hx⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := ⟨finrank ℝ E - 1, by
    have := finrank_pos (R := ℝ) (M := E); omega⟩
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  set c : ℝ := ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R)⁻¹ with hc
  set A : E → ℝ := fun z ↦ R ^ 2 - ‖z‖ ^ 2 with hA
  set B : E → ℝ := fun z ↦ (‖z - y‖ ^ (k + 1))⁻¹ with hB
  have hK : (fun z ↦ poissonKernel R z y) = c • fun z ↦ A z * B z := by
    funext z
    simp only [poissonKernel, Pi.smul_apply, smul_eq_mul, hk, div_eq_mul_inv, mul_inv, hc, hA,
      hB]
    ring
  rw [hK]
  have hAc : ContDiffAt ℝ 2 A x := (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt
  have hBc : ContDiffAt ℝ 2 B x :=
    (((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x
      (contDiffAt_id.sub contDiffAt_const)).pow (k + 1)).inv (pow_ne_zero _ hr.ne')
  have hΔA : Δ A x = -(2 * ((k : ℝ) + 1)) := by
    have h := laplacian_const_add_mul_norm_sub_sq (R ^ 2) (-1) (0 : E) x
    rw [show (fun y : E ↦ R ^ 2 + -1 * ‖y - 0‖ ^ 2) = A by
      funext z; simp only [hA, sub_zero]; ring, hk] at h
    rw [h]
    push_cast
    ring
  have hΔB : Δ B x = 2 * ((k : ℝ) + 1) * (‖x - y‖ ^ (k + 1 + 2))⁻¹ := by
    have h := laplacian_inv_pow_norm_sub (E := E) hx
    rw [hk] at h
    rw [h]
    push_cast
    ring
  have hgA : gradient A x = (-2 : ℝ) • x := by
    have h1 : HasFDerivAt A (0 - (2 : ℕ) • innerSL ℝ x) x :=
      (hasFDerivAt_const _ _).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 : HasGradientAt A ((-2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine h1.congr_fderiv ?_
      ext v
      simp only [toDual_apply_apply, _root_.sub_apply,
        zero_apply, _root_.smul_apply, innerSL_apply_apply,
        real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    exact h2.gradient
  have hgB : gradient B x = (-(((k : ℝ) + 1) * (‖x - y‖ ^ (k + 2 + 1))⁻¹)) • (x - y) :=
    (hasGradientAt_inv_pow_norm_sub k hx).gradient
  rw [laplacian_smul c (hAc.mul hBc), laplacian_mul hAc hBc, hΔA, hΔB, hgA, hgB,
    real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  simp only [hA, hB, smul_eq_mul]
  have hpow : (‖x - y‖ ^ (k + 1))⁻¹ = (‖x - y‖ ^ (k + 2 + 1))⁻¹ * ‖x - y‖ ^ 2 := by
    field_simp
    ring
  rw [hpow, show k + 1 + 2 = k + 2 + 1 from rfl, norm_sub_sq_real, hyR]
  ring

/-- `x ↦ K(x,y)` is `C²` on `B(0,R)` for a boundary point `y ∈ ∂B(0,R)`. -/
theorem contDiffOn_poissonKernel_left {R : ℝ} (hR : 0 < R) {y : E}
    (hy : y ∈ sphere (0 : E) R) :
    ContDiffOn ℝ 2 (fun z : E ↦ poissonKernel R z y) (ball (0 : E) R) := by
  haveI : Nontrivial E := ⟨⟨y, 0, ne_of_mem_sphere hy hR.ne'⟩⟩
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
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) with hσdef
  have hσ : 0 < σ := measureReal_sphere_pos 0 one_pos
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hxR : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
  have hRn : R ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hR.ne'
  by_cases hx0 : x = 0
  · subst hx0
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet
      (fun y hy ↦ poissonKernel_zero_left hn hR hy), setIntegral_const, smul_eq_mul,
      measureReal_sphere_eq_mul _ 0 hR, ← hσdef]
    field_simp
  · have hρ0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set x' : E := (R / ‖x‖) • x with hx'
    have hx'R : ‖x'‖ = R := by
      rw [hx', norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hx's : x' ∈ sphere (0 : E) R := mem_sphere_zero_iff_norm.mpr hx'R
    have hswap : ∀ y ∈ sphere (0 : E) R,
        poissonKernel R x y = poissonKernel R ((‖x‖ / R) • y) x' :=
      fun y hy ↦ poissonKernel_swap hR hx0 hy
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hswap,
      setIntegral_sphere_eq_smul _ 0 hR, smul_eq_mul]
    have hsimp : ∀ θ : E, (‖x‖ / R) • ((0 : E) + R • θ) = (0 : E) + ‖x‖ • θ := fun θ ↦ by
      rw [zero_add, zero_add, smul_smul, div_mul_cancel₀ _ hR.ne']
    simp_rw [hsimp]
    -- `K(·, x')` is `C²` and harmonic in `B(0,R)`
    have hC2 : ContDiffOn ℝ 2 (fun z : E ↦ poissonKernel R z x') (ball (0 : E) R) :=
      contDiffOn_poissonKernel_left hR hx's
    have hharm : ∀ z ∈ ball (0 : E) R, Δ (fun z : E ↦ poissonKernel R z x') z = 0 :=
      fun z hz ↦ laplacian_poissonKernel hx's (ne_of_mem_ball_of_mem_sphere hz hx's).symm
    have hmv := mean_value_sphere (c := (0 : E)) isOpen_ball (closedBall_subset_ball hxR) hC2
      hharm hρ0
    rw [setAverage_sphere_eq_sphericalMean _ 0 hρ0, poissonKernel_zero_left hn hR hx's,
      ← hσdef] at hmv
    change R ^ (finrank ℝ E - 1) * sphericalMean (fun z ↦ poissonKernel R z x') 0 ‖x‖ = 1
    have hψ : sphericalMean (fun z ↦ poissonKernel R z x') 0 ‖x‖ =
        σ * (1 / (σ * R ^ (finrank ℝ E - 1))) := by
      rw [hmv, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
    rw [hψ]
    field_simp

end PDEResLib.Laplace
